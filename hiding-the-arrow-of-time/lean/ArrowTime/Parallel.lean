module
public import ArrowTime.Repair
@[expose] public section

/-! Parallel versions of affine rows. The position type can carry an
arbitrary physical layout. Row levels and comparison levels start at zero. -/

noncomputable section
open Finset
namespace ArrowTime
open Clusters

structure Parallel (E V P : Type) where
  vars : E → Finset V
  width : E → ℕ
  height : V → ℕ
  pos : ∀ e, 0 < width e
  tall : ∀ e, ∀ v ∈ vars e, width e ≤ height v
  slot : P → (E ⊕ V) × ℕ
  read : E → ℕ → P
  diff : V → ℕ → P
  row_at : ∀ e j, j < width e → slot (read e j) = (.inl e, j)
  cmp_at : ∀ v j, j+1 < height v → slot (diff v j) = (.inr v, j)

namespace Parallel
variable {E V P : Type} (a : Parallel E V P)

def row (b : E → Bit) (x : V → Bit) (e : E) : Bit :=
  b e + ∑ v ∈ a.vars e, x v

def clean (b : E → Bit) (x : V → ℕ → Bit) (p : P) : Bit :=
  match a.slot p with
  | (.inl e,j) => a.row b (fun v => x v j) e
  | (.inr v,j) => x v j + x v (j+1)

def first (y : P → Bit) (e : E) := y (a.read e 0)

theorem clean_first (b : E → Bit) (x : V → ℕ → Bit) (e : E) :
    a.first (a.clean b x) e = a.row b (fun v => x v 0) e := by
  simp only [first,clean,a.row_at e 0 (a.pos e)]

variable [DecidableEq P]

def check (e : E) (j : ℕ) : Finset P :=
  insert (a.read e j) (insert (a.read e (j+1)) ((a.vars e).image (fun v => a.diff v j)))

def checks : Set (Finset P) := {B | ∃ e j, j+1 < a.width e ∧ B = a.check e j}

theorem check_sum (y : P → Bit) (e : E) {j : ℕ} (hj : j+1 < a.width e) :
    ∑ i ∈ a.check e j, y i =
      y (a.read e j) + (y (a.read e (j+1)) + ∑ v ∈ a.vars e, y (a.diff v j)) := by
  let f := fun v => a.diff v j
  have cmp (v : V) (hv : v ∈ a.vars e) : a.slot (f v) = (.inr v,j) :=
    a.cmp_at _ _ (hj.trans_le (a.tall _ _ hv))
  have inj : Set.InjOn f (↑(a.vars e)) := by
    intro v hv w hw eq
    have h := congrArg a.slot eq
    simpa only [cmp v hv,cmp w hw,Prod.mk.injEq,Sum.inr.injEq,and_true] using h
  have notin (i : ℕ) (hi : i < a.width e) : a.read e i ∉ (a.vars e).image f := by
    intro h
    obtain ⟨v,hv,eq⟩ := mem_image.mp h
    have bad := congrArg a.slot eq
    rw [cmp v hv,a.row_at e i hi] at bad
    cases bad
  have hlt := Nat.lt_of_succ_lt hj
  have ne : a.read e j ≠ a.read e (j+1) := by
    intro eq
    have bad := congrArg a.slot eq
    rw [a.row_at e j hlt,a.row_at e _ hj] at bad
    exact Nat.ne_of_lt (Nat.lt_succ_self j) (Prod.mk.inj bad).2
  rw [check,sum_insert (by simpa only [mem_insert,not_or] using And.intro ne (notin _ hlt)),
    sum_insert (notin _ hj),sum_image inj]

theorem clean_pass (b : E → Bit) (x : V → ℕ → Bit) : Pass a.checks (a.clean b x) := by
  rintro B ⟨e,j,hj,rfl⟩
  rw [a.check_sum _ _ hj]
  have cmp (v : V) (hv : v ∈ a.vars e) :
      a.clean b x (a.diff v j) = x v j + x v (j+1) := by
    simp only [clean,a.cmp_at v _ (hj.trans_le (a.tall _ _ hv))]
  rw [sum_congr rfl cmp,sum_add_distrib]
  simp only [clean,a.row_at e _ hj,a.row_at e _ (Nat.lt_of_succ_lt hj),row]
  exact (show ∀ u v w : Bit, u+v+(u+w+(v+w)) = 0 by decide) _ _ _

theorem transport (y : P → Bit) (hy : Pass a.checks y) (e : E) {n : ℕ}
    (hn : n < a.width e) :
    a.first y e + ∑ v ∈ a.vars e, ∑ j ∈ range n, y (a.diff v j) = y (a.read e n) := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    simp_rw [sum_range_succ]
    rw [sum_add_distrib,← add_assoc,ih (Nat.lt_of_succ_lt hn)]
    have eq := hy _ ⟨e,n,hn,rfl⟩
    rw [a.check_sum y e hn] at eq
    exact (show ∀ u v w : Bit, u + (v+w) = 0 → u+w = v by decide) _ _ _ eq

end Parallel
end ArrowTime
