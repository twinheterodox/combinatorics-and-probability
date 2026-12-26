module
public import ArrowTime.DrawChecks
@[expose] public section

/-! A seed field per row and incident variable. A shift can be applied
at every site simultaneously. It then cancels in every comparison, and
only the projected set of readings counts against the hiding budget. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Drawing

variable {E V : Type} {n w L : ℕ} [Fintype E] [Nonempty E] (a : Drawing E V n)
    (anchor : a.Pos → Site w L) (offset : Bool → E → Bit)

abbrev Fields (E : Type) := E × Fin 3 → Bit

def seeds (z : Site w L → Fields E) (v : V) (j : ℕ) : Bit :=
  z (anchor (a.system.read (a.owner v) j)) (a.owner v,a.index v)

def outer (c : Bool) (z : Site w L → Fields E) := a.system.clean (offset c) (a.seeds anchor z)

def shift (x : V → Bit) : Fields E :=
  fun p => if h : ∃ v, a.Used v ∧ (a.owner v,a.index v) = p then x h.choose else 0

theorem shift_used (x : V → Bit) (v : V) (hv : a.Used v) :
    a.shift x (a.owner v,a.index v) = x v := by
  have h : ∃ u, a.Used u ∧ (a.owner u,a.index u) = (a.owner v,a.index v) := ⟨v,hv,rfl⟩
  rw [shift,dite_eq_left h]
  obtain ⟨ho,hi⟩ := Prod.mk.inj h.choose_spec.2
  rw [a.index_unique h.choose_spec.1 hv ho hi]

def bump (offset : Bool → E → Bit) (e : E) := offset true e + offset false e

def mask (x : V → Bit) (p : a.Pos) :=
  Sum.elim (a.system.row (bump offset) x) (fun _ => 0) p.val.1

theorem shifted (x : V → Bit) (c : Bool) (z : Site w L → Fields E) (p : a.Pos) :
    a.outer anchor offset c (z + fun _ => a.shift x) p =
      a.mask offset x p + a.outer anchor offset (!c) z p := by
  have add (v : V) (j : ℕ) :
      a.seeds anchor (z + fun _ => a.shift x) v j =
        a.seeds anchor z v j + a.shift x (a.owner v,a.index v) := rfl
  rcases p with ⟨⟨e|v,j⟩,h⟩
  · change a.system.row (offset c) (fun u => a.seeds anchor (z + fun _ => a.shift x) u j) e =
      a.system.row (bump offset) x e +
        a.system.row (offset (!c)) (fun u => a.seeds anchor z u j) e
    have eq (u : V) (hu : u ∈ a.system.vars e) :
        a.seeds anchor (z + fun _ => a.shift x) u j = a.seeds anchor z u j + x u := by
      rw [add,a.shift_used x u ⟨e,hu⟩]
    have flip : offset c e = bump offset e + offset (!c) e := by
      cases c <;> simp [bump,add_comm,add_left_comm,← add_assoc,bit_dbl]
    rw [Parallel.row,Parallel.row,Parallel.row,sum_congr rfl eq,sum_add_distrib,flip]
    ac_rfl
  · change a.seeds anchor (z + fun _ => a.shift x) v j +
        a.seeds anchor (z + fun _ => a.shift x) v (j+1) =
      0 + (a.seeds anchor z v j + a.seeds anchor z v (j+1))
    rw [add,add,add_add_add_comm,bit_dbl,add_zero,zero_add]

def Hidden (t : ℕ) : Prop :=
  ∀ T : Finset E, T.card < t → ∃ x : V → Bit,
    ∀ e ∈ T, a.system.row (bump offset) x e = 0

theorem shield {t M k : ℕ} (h : a.Hidden offset t) (small : 16*k < M*t) :
    Code.Shield (a.outer anchor offset) M k := by
  intro T ht
  have lt : (T.image a.line).card < t :=
    lt_of_not_ge fun ge => small.not_ge ((Nat.mul_le_mul_left _ (ge.trans card_image_le)).trans ht)
  obtain ⟨x,hx⟩ := h _ lt
  refine ⟨fun _ => a.shift x,a.mask offset x,?_,a.shifted anchor offset x⟩
  rintro ⟨⟨e|v,j⟩,h⟩ hp
  · exact hx _ (mem_image_of_mem a.line hp)
  · rfl

end ArrowTime.Drawing
