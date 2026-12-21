module

public import DiceCrossing.LetacReal.Real
public import DiceCrossing.LetacValues.Golden
public import DiceCrossing.LetacValues.Three

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die}

theorem quadratic_image {z : ℂ} (he : z^2+z=1) : z.im=0 := by
  rw [sq] at he
  have re := congrArg Complex.re he
  have im := congrArg Complex.im he
  simp only [Complex.add_re,Complex.mul_re,Complex.one_re] at re
  simp only [Complex.add_im,Complex.mul_im,Complex.one_im] at im
  have eq : (2*z.re+1)*z.im=0 := by linarith
  rcases mul_eq_zero.mp eq with h|h
  · nlinarith [sq_nonneg z.im]
  exact h

/-- It suffices that all lighter weights on the first side have the
specified value. There is no condition on the weights on the other die. -/
theorem uniform.no_gold (h : uniform A B)
    (ha : A.values = {(Real.sqrt 5 - 1)/2}) : False := by
  classical
  let S := A.labels.image A.weight
  let K := IntermediateField.adjoin ℚ (S:Set ℝ)
  have fi : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ S from hx)
    exact (h.integral hi).tower_top
  have all (i) (hi : i ∈ A.labels) : RealIn K (A.weight i) := by
    have hm := h.value hi
    rw [ha,mem_insert,mem_singleton] at hm
    rcases hm with hu|hg
    · rw [hu]
      exact RealIn.one
    let x : K := ⟨A.weight i,IntermediateField.subset_adjoin ℚ (S:Set ℝ)
      (show A.weight i ∈ S from mem_image_of_mem _ hi)⟩
    have eq : x^2+x=1 := by
      apply K.val.injective
      rw [map_add,map_pow,map_one]
      change A.weight i ^ 2 + A.weight i = 1
      rw [hg]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    refine ⟨x,rfl,fun σ ↦ quadratic_image ?_⟩
    rw [← map_pow,← map_add,eq,map_one]
  have fair := (h.field_fair all).1
  have hn := A.fair_iff.mp fair
  rw [card_eq_zero] at hn
  simp [Die.values,hn] at ha

theorem uniform.four_required (h : uniform A B) {x : ℤ} (hx : A.light={x}) :
    4 ≤ B.values.card := by
  have ht := h.three_values hx
  by_contra! hn
  have he := (h.golden hx (by omega)).1
  apply h.no_gold
  simp [Die.values,hx,he]

end Letac
