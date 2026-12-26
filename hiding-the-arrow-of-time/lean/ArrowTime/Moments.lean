module
public import Mathlib
@[expose] public section

/-! The block equations in parity-check form. Any d child symbols at
distinct points can realize d prescribed moments. A vanishing initial
segment detects every nonzero vector supported on at most that many sites. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace ArrowTime.Moments
variable {I K : Type} [Fintype I] [Field K] {d : ℕ} {α : I → K}

def moment (α x : I → K) (j : ℕ) := ∑ i, x i * α i ^ j

theorem restrict_sum (S : Finset I) (e : Fin d ≃ ↥S) (f : I → K)
    (h : ∀ i, i ∉ S → f i = 0) : ∑ i, f i = ∑ j, f (e j) := by
  rw [← sum_subset (subset_univ S) (fun i _ hi => h i hi),← S.sum_attach f]
  exact (Equiv.sum_comp e (fun i => f i.val)).symm

theorem solve (inj : Function.Injective α) (S : Finset I) (size : d ≤ S.card)
    (b : Fin d → K) :
    ∃ x : I → K, (∀ i, i ∉ S → x i = 0) ∧ ∀ j : Fin d, moment α x j.val = b j := by
  obtain ⟨T,sub,eq⟩ := exists_subset_card_eq size
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥T = d by simpa)).symm
  let a : Fin d → K := fun j => α (e j)
  have ha : Function.Injective a := inj.comp (Subtype.val_injective.comp e.injective)
  have unit : IsUnit (vandermonde a) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ha))
  obtain ⟨v,hv⟩ := vecMul_surjective_iff_isUnit.mpr unit b
  let x : I → K := fun i => if hi : i ∈ T then v (e.symm ⟨i,hi⟩) else 0
  have zero (i : I) (hi : i ∉ T) : x i = 0 := dite_eq_right hi
  refine ⟨x,fun i hi => zero i (fun ht => hi (sub ht)),fun j => ?_⟩
  unfold moment
  rw [restrict_sum T e _ (fun i hi => by rw [zero i hi,zero_mul]),← hv]
  change _ = ∑ k, v k * a k ^ j.val
  apply sum_congr rfl
  intro k _
  simp [x,a,(e k).property]

theorem detect (inj : Function.Injective α) (x : I → K) (S : Finset I)
    (small : S.card ≤ d) (supp : ∀ i, i ∉ S → x i = 0)
    (vanish : ∀ j < d, moment α x j = 0) : x = 0 := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = S.card by simp)).symm
  let a : Fin S.card → K := fun j => α (e j)
  have ha : Function.Injective a := inj.comp (Subtype.val_injective.comp e.injective)
  have eq : (fun j => x (e j)) = 0 := by
    apply eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha
    intro j
    exact (restrict_sum S e (fun i => x i * α i ^ j.val)
      (fun i hi => by rw [supp i hi,zero_mul])).symm.trans (vanish _ (j.isLt.trans_le small))
  funext i
  by_cases hi : i ∈ S
  · simpa using congrFun eq (e.symm ⟨i,hi⟩)
  · exact supp i hi

end ArrowTime.Moments
