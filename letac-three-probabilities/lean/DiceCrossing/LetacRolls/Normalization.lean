module

public import DiceCrossing.LetacRolls.Dimension

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset

def weightField (A : Die) := Subfield.closure (A.weight '' (A.labels : Set ℤ))

variable {A B : Die}

theorem included (h : uniform A B) : weightField B ≤ weightField A := by
  apply Subfield.closure_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  change j ∈ B.labels at hj
  change B.weight j ∈ weightField A
  induction n : (j-base B).toNat using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    have hi : base A ∈ A.labels := min'_mem ..
    have hp : (base A,j) ∈ pairs A B (base A+j) := mem_pairs.mpr ⟨hi,hj,rfl⟩
    have he := h.normalized ⟨_,hp⟩
    rw [← add_sum_erase _ _ hp] at he
    dsimp only at he
    rw [h.unit hi (h.maximal (least A B)).1,one_mul] at he
    rw [eq_sub_of_add_eq he]
    refine (weightField A).sub_mem (one_mem _) (sum_mem ?_)
    rintro ⟨x,y⟩ hm
    obtain ⟨hne,hm⟩ := mem_erase.mp hm
    obtain ⟨hx,hy,hxy⟩ := mem_pairs.mp hm
    have : base A ≤ x := A.labels.min'_le _ hx
    have : base B ≤ y := B.labels.min'_le _ hy
    have : y ≠ j := fun e ↦ hne (Prod.ext (by dsimp;omega) e)
    exact (weightField A).mul_mem (Subfield.subset_closure ⟨x,hx,rfl⟩)
      (ih _ (by omega) y hy rfl)

theorem same_field (h : uniform A B) : weightField A = weightField B :=
  le_antisymm (included h.swap) (included h)

theorem normalize (h : uniform A B) :
    A.weight (base A) = 1 ∧ A.weight (A.labels.max' A.nonempty) = 1 ∧
    (∀ i ∈ A.labels, IsIntegral ℤ (A.weight i)) ∧
    (∀ k, (pairs A B k).Nonempty → ∑ p ∈ pairs A B k, A.weight p.1 * B.weight p.2 = 1) ∧
    (A.fair ↔ B.fair) ∧ weightField A = weightField B :=
  ⟨h.unit (min'_mem ..) (h.maximal (least A B)).1,
   h.unit (max'_mem ..) (h.maximal (greatest A B)).1,fun _ hi ↦ h.integral hi,
   fun _ hk ↦ h.normalized hk,h.fair_iff,same_field h⟩

theorem common_first (h : uniform A B) (ha : A.light.Nonempty) (hb : B.light.Nonempty) :
    A.light.min' ha - base A = B.light.min' hb - base B ∧
    A.weight (A.light.min' ha) + B.weight (B.light.min' hb) = 1 :=
  ⟨h.first_light ha hb,h.endpoint ha hb true⟩

end Letac.Rolls
