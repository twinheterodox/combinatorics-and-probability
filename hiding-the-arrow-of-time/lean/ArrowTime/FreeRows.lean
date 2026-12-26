module
public import ArrowTime.Tile
@[expose] public section

/-! Deleting a small set of source rows leaves the transpose onto.
Any obstruction would give a nonzero input of small output weight. -/

noncomputable section
open Finset
namespace ArrowTime.Code
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (A : I → Option J → Bit)

def selectCols (T : Finset J) : Option J → Bit := fun j => j.elim 0 (mark T)

omit [Fintype I] [DecidableEq I] in
theorem selectCols_apply (T : Finset J) (i : I) :
    linear A (selectCols T) i = ∑ j ∈ T, A i (some j) := by
  simp [linear_apply, Fintype.sum_option,selectCols,mark,mul_ite]

omit [Fintype J] [DecidableEq J] in
theorem dual_basis (S : Finset I) (i : I) (hi : i ∉ S) (j : J) :
    (dual A).comp (clip Sᶜ) (basisBit i) j = A i (some j) := by
  have eq : clip Sᶜ (basisBit i) = basisBit i := by
    funext p
    by_cases e : p = i
    · simp [clip_apply,e,hi]
    · simp [clip_apply,basisBit,e]
  rw [LinearMap.comp_apply,eq]
  simp [dual_apply,basisBit,Pi.single_apply]

theorem free_rows (h : Good A) (S : Finset I) (small : 16 * S.card ≤ Fintype.card I)
    (t : J → Bit) : ∃ z, (∀ i ∈ S, z i = (0:Bit)) ∧ dual A z = t := by
  have avoid : ∀ T ⊆ univ, ¬ Witness ((dual A).comp (clip Sᶜ)) t T := by
    intro T _ hw
    have ne : selectCols T ≠ 0 := by
      intro hz
      apply mark_ne (T := T) _ (show mark T = 0 from funext fun j => congrFun hz (some j))
      by_contra! he
      simpa [he] using hw.2
    apply h.distance _ ne
    apply le_trans _ small
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    have hn := (mem_filter.mp hi).2
    by_contra he
    apply hn
    rw [selectCols_apply]
    simpa only [dual_basis A S i he] using hw.1 (basisBit i)
  obtain ⟨z,hz⟩ := (avoid_iff _ _ _).mpr avoid
  refine ⟨clip Sᶜ z, fun i hi => ?_, funext fun j => hz j (mem_univ _)⟩
  simp [clip_apply,hi]

end ArrowTime.Code
