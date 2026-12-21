module

public import DiceCrossing.LetacValues.Integral

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die}

theorem not_fraction {a : ℝ} (ha : IsIntegral ℤ a) (hp : 0 < a) (hl : a < 1)
    (q : ℚ) : a ≠ (q : ℝ) := by
  rintro rfl
  have hq : IsIntegral ℤ q := isIntegral_ratCast_iff.mp ha
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  rw [eq_intCast] at hz
  rw [← hz,Rat.cast_intCast] at hp hl
  have : (0:ℤ) < z := by exact_mod_cast hp
  have : z < (1:ℤ) := by exact_mod_cast hl
  omega

theorem integral_not_half {a : ℝ} (ha : IsIntegral ℤ a) : a+a ≠ 1 := by
  intro h
  apply not_fraction ha (by linarith) (by linarith) (1/2)
  push_cast
  linarith

theorem uniform.not_half (h : uniform A B) {x y : ℤ} (hx : x ∈ A.labels) (hy : y ∈ B.labels) :
    A.weight x * B.weight y + A.weight x * B.weight y ≠ 1 :=
  integral_not_half ((h.integral hx).mul (h.swap.integral hy))

end Letac
