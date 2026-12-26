module
public import ArrowTime.Pixels
@[expose] public section

/-! A drawing of affine rows. Each row has room for one reading and
three vertical comparisons per level. Each variable takes its comparison
slots beside a widest row that uses it. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime

structure Drawing (E V : Type) (lanes : ℕ) where
  vars : E → Finset V
  width : E → ℕ
  pos : ∀ e, 0 < width e
  three : ∀ e, (vars e).card ≤ 3
  pix : E → Pixel
  lane : E → Fin lanes
  local_vars : ∀ e f, ∀ v ∈ vars e, v ∈ vars f → (pix e).Near (pix f) 2
  free : ∀ e f i j, i < width e → j < width f →
    (pix e).move i = (pix f).move j → lane e = lane f → e = f ∧ i = j

namespace Drawing
variable {E V : Type} {n : ℕ} [Fintype E] [Nonempty E] (a : Drawing E V n)

def Used (v : V) := ∃ e, v ∈ a.vars e

theorem widest (v : V) :
    ∃ f, a.Used v → v ∈ a.vars f ∧ ∀ e, v ∈ a.vars e → a.width e ≤ a.width f := by
  by_cases h : a.Used v
  · obtain ⟨e,he⟩ := h
    let F := univ.filter fun i => v ∈ a.vars i
    obtain ⟨f,hf,hmax⟩ := exists_max_image F a.width ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    exact ⟨f,fun _ => ⟨(mem_filter.mp hf).2,fun i hi => hmax i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩⟩
  · exact ⟨Classical.arbitrary E,fun e => False.elim (h e)⟩

def owner (v : V) : E := (a.widest v).choose
def height (v : V) : ℕ := if a.Used v then a.width (a.owner v) else 0

theorem tall (e : E) (v : V) (hv : v ∈ a.vars e) : a.width e ≤ a.height v := by
  have hu : a.Used v := ⟨e,hv⟩
  rw [height,ite_eq_left hu]
  exact ((a.widest v).choose_spec hu).2 e hv

theorem used_of_height (v : V) (h : 0 < a.height v) : a.Used v := by
  by_contra e
  simp [height,e] at h

theorem in_owner (v : V) (h : a.Used v) : v ∈ a.vars (a.owner v) :=
  ((a.widest v).choose_spec h).1

omit [Fintype E] [Nonempty E] in
def number (e : E) : ↥(a.vars e) ↪ Fin 3 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using a.three e))

def index (v : V) : Fin 3 :=
  if h : a.Used v then a.number (a.owner v) ⟨v,a.in_owner v h⟩ else 0

theorem index_unique {v w : V} (hv : a.Used v) (hw : a.Used w)
    (e : a.owner v = a.owner w) (g : a.index v = a.index w) : v = w := by
  have eq (i j : E) (h : i = j) (hi : v ∈ a.vars i) (hj : w ∈ a.vars j)
      (hn : a.number i ⟨v,hi⟩ = a.number j ⟨w,hj⟩) : v = w := by
    subst j
    exact congrArg Subtype.val ((a.number i).injective hn)
  rw [index,index,dite_eq_left hv,dite_eq_left hw] at g
  exact eq _ _ e _ _ g

def levels : E ⊕ V → ℕ := Sum.elim a.width (fun v => a.height v - 1)
def carrier : E ⊕ V → E := Sum.elim id a.owner
def track : E ⊕ V → Fin 4 := Sum.elim (fun _ => 0) (fun v => (a.index v).succ)

abbrev Pos := {z : (E ⊕ V) × ℕ // z.2 < a.levels z.1}

def line (p : a.Pos) : E := a.carrier p.val.1
def level (p : a.Pos) := p.val.2

theorem below (p : a.Pos) : a.level p < a.width (a.line p) := by
  rcases p with ⟨⟨e|v,j⟩,h⟩
  · exact h
  change j < a.height v - 1 at h
  have hu := a.used_of_height v (by omega)
  rw [height,ite_eq_left hu] at h
  change j < a.width (a.owner v)
  omega

theorem pos_ext (p q : a.Pos) (he : a.line p = a.line q) (hj : a.level p = a.level q)
    (ht : a.track p.val.1 = a.track q.val.1) : p = q := by
  rcases p with ⟨⟨e|v,j⟩,h⟩ <;> rcases q with ⟨⟨f|w,k⟩,g⟩
  · exact Subtype.ext (Prod.ext (congrArg Sum.inl he) hj)
  · exact False.elim ((Fin.succ_ne_zero _ ) ht.symm)
  · exact False.elim ((Fin.succ_ne_zero _ ) ht)
  · change j < a.height v - 1 at h
    change k < a.height w - 1 at g
    have eq := a.index_unique (a.used_of_height v (by omega))
      (a.used_of_height w (by omega)) he (Fin.succ_injective _ ht)
    exact Subtype.ext (Prod.ext (congrArg Sum.inr eq) hj)

instance : Fintype a.Pos :=
  let f : a.Pos → (Σ e : E, Fin (a.width e)) × Fin 4 := fun p =>
    (⟨a.line p,⟨a.level p,a.below p⟩⟩,a.track p.val.1)
  Fintype.ofInjective f (fun p q h => a.pos_ext p q
    (congrArg (fun t => t.1.1) h) (congrArg (fun t => t.1.2.val) h) (congrArg Prod.snd h))

end Drawing
end ArrowTime
