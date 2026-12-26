module
public import ArrowTime.Parallel
@[expose] public section

/-! A component of size n misses some level among 0 through n.
Transport to that level once for the whole component. This gives a single
change of variables working for all rows wider than the component. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Parallel
open Clusters
variable {E V P : Type} (a : Parallel E V P)

def Touch (e : E) (p : P) : Prop :=
  (a.slot p).1 = .inl e ∨ ∃ v ∈ a.vars e, (a.slot p).1 = .inr v

theorem missing (C : Finset P) : ∃ j, j ≤ C.card ∧ ∀ p ∈ C, (a.slot p).2 ≠ j := by
  obtain ⟨j,hj,absent⟩ := exists_mem_notMem_of_card_lt_card
    (show (C.image fun p => (a.slot p).2).card < (range (C.card+1)).card by
      rw [card_range]
      exact Nat.lt_succ_of_le card_image_le)
  exact ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),fun p hp e => absent (mem_image.mpr ⟨p,hp,e⟩)⟩

def gap (C : Finset P) := (a.missing C).choose

variable [DecidableEq P]

def shift (C : Finset P) (v : V) : Bit :=
  if a.gap C < a.height v then ∑ j ∈ range (a.gap C), flag C (a.diff v j) else 0

theorem wide (C : Finset P) (pass : Pass a.checks (flag C)) (e : E)
    (ht : C.card < a.width e) :
    a.first (flag C) e = ∑ v ∈ a.vars e, a.shift C v := by
  have hgap : a.gap C < a.width e := (a.missing C).choose_spec.1.trans_lt ht
  have hz : a.read e (a.gap C) ∉ C := by
    intro h
    exact (a.missing C).choose_spec.2 _ h (by rw [a.row_at e _ hgap]; rfl)
  have eq := a.transport _ pass e hgap
  rw [show flag C (a.read e (a.gap C)) = 0 from ite_eq_right hz] at eq
  refine ((show ∀ x y : Bit, x+y = 0 → x = y by decide) _ _ eq).trans ?_
  refine sum_congr rfl fun v hv => ?_
  rw [shift,ite_eq_left (hgap.trans_le (a.tall _ _ hv))]

theorem untouched (C : Finset P) (e : E) (h : ∀ p ∈ C, ¬a.Touch e p) :
    a.first (flag C) e = ∑ v ∈ a.vars e, a.shift C v := by
  have h0 : a.read e 0 ∉ C := fun hp => h _ hp
    (Or.inl (by rw [a.row_at e _ (a.pos e)]))
  rw [first,flag,ite_eq_right h0]
  symm
  refine sum_eq_zero fun v hv => ?_
  unfold shift
  split
  · rename_i small
    apply sum_eq_zero
    intro j hj
    have hj' := Nat.lt_of_le_of_lt (mem_range.mp hj) small
    exact ite_eq_right fun hp => h _ hp
      (Or.inr ⟨v,hv,by rw [a.cmp_at v _ hj']⟩)
  · rfl

variable [Fintype P] {N : P → Finset P}

theorem single_part (sym : Sym N) {R C : Finset P} (hc : C ∈ parts N R)
    (pass : Pass a.checks (flag C)) (e : E)
    (bad : a.first (flag C) e ≠ ∑ v ∈ a.vars e, a.shift C v) :
    ∃ p ∈ R, a.Touch e p ∧ a.width e ≤ (reach N R {p}).card := by
  have hsize := le_of_not_gt (fun ht => bad (a.wide C pass e ht))
  by_contra! hn
  apply bad (a.untouched C e _)
  intro p hp touch
  have h := hn p (part_sub N R hc hp) touch
  rw [← part_eq N R sym hc hp] at h
  exact h.not_ge hsize

end ArrowTime.Parallel
