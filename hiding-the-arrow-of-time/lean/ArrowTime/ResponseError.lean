module
public import ArrowTime.PrivateUpdate
public import ArrowTime.TwoMoments
@[expose] public section

/-! In forward order the difference between predicted and actual
responses consists of the response flips. In the other direction the
prediction is uniform even after fixing the observed response. -/

noncomputable section
open Finset Real
namespace ArrowTime.Response
variable {w L : ℕ} {I J C : Type} [Fintype I] [Fintype J] [Fintype C]
  [DecidableEq J] [DecidableEq C] (a : Response w L I J C)

def law (x y : Frame w L) : ℝ := uniformMass (Frame w L) * a.kernel x y

def discrepancy (x y : Frame w L) : ℕ := hammingDist (a.predict x) (a.reply y)

theorem forward :
    ∑ x, ∑ y, a.law x y * 2^a.discrepancy x y = (101/100:ℝ)^Fintype.card J := by
  have h (x : Frame w L) :
      ∑ y, a.law x y * 2^a.discrepancy x y =
      uniformMass (Frame w L) * (101/100:ℝ)^Fintype.card J := by
    simp only [law,discrepancy,mul_assoc, ← mul_sum]
    rw [a.kernel_mean x (fun z => (2:ℝ)^hammingDist (a.predict x) z), flip_moment]
  simp_rw [h]
  rw [← sum_mul, uniformMass_sum, one_mul]

variable [DecidableEq I]

theorem backward :
    ∑ x, ∑ y, a.law y x * (1/2)^a.discrepancy x y = (3/4:ℝ)^Fintype.card J := by
  have h (y : Frame w L) :
      ∑ x, a.law y x * (1/2)^a.discrepancy x y =
      uniformMass (Frame w L) * (3/4:ℝ)^Fintype.card J := by
    have e := a.predict_mean ∅ (by simp) (a.kernel y)
      (fun x z _ hz => by rw [kernel, kernel,hz])
      (fun q => (1/2:ℝ)^hammingDist (a.reply y) q)
    rw [kernel_total,fair_moment,one_mul] at e
    simp only [law,discrepancy,mul_assoc,← mul_sum,hammingDist_comm _ (a.reply y)]
    rw [e]
  rw [sum_comm]
  simp_rw [h]
  rw [← sum_mul,uniformMass_sum,one_mul]

theorem exponential (shape : w ≤ L) :
    error ((a.rule shape).joint (fun _ => uniformMass (Frame w L))) ≤
      exp (-(Fintype.card J : ℝ) / 16) := by
  have pos : ∀ x y, 0 ≤ a.law x y := by
    intro x y
    refine mul_nonneg (uniformMass_pos _).le ?_
    rw [← rule_eq a shape]
    exact ((a.rule shape).shared.positive x y).le
  unfold PrivateRule.joint
  rw [rule_eq]
  exact two_moments a.law pos a.discrepancy _ a.forward a.backward

end ArrowTime.Response
