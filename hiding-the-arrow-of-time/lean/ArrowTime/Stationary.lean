module
public import Mathlib
@[expose] public section

/-! Finite stationary two-frame laws. A test is a real statistic on the ordered pair.
Its directional difference is linear, even for statistics with overlapping supports. -/
noncomputable section
open Finset

namespace ArrowTime

variable {Ω : Type} [Fintype Ω]

def gap (μ f : Ω → Ω → ℝ) : ℝ :=
  ∑ x, ∑ y, (μ x y - μ y x) * f x y

theorem gap_add (μ f g : Ω → Ω → ℝ) :
    gap μ (fun x y => f x y + g x y) = gap μ f + gap μ g := by
  simp only [gap, mul_add, sum_add_distrib]

theorem gap_sum {ι : Type} [Fintype ι] (μ : Ω → Ω → ℝ) (f : ι → Ω → Ω → ℝ) :
    gap μ (fun x y => ∑ i, f i x y) = ∑ i, gap μ (f i) := by
  simp only [gap, mul_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]

theorem gap_first {μ : Ω → Ω → ℝ}
    (h : ∀ x, ∑ y, μ x y = ∑ y, μ y x) (f : Ω → ℝ) :
    gap μ (fun x _ => f x) = 0 := by
  apply sum_eq_zero
  intro x _
  rw [← sum_mul, sum_sub_distrib, h x, sub_self, zero_mul]

private theorem strict_log_test {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < (a-b) * (Real.log a - Real.log b) := by
  rcases lt_or_gt_of_ne hne with hl|hg
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr (Real.log_lt_log ha hl))
  · exact mul_pos (sub_pos.mpr hg) (sub_pos.mpr (Real.log_lt_log hb hg))

/-- The vanishing logarithmic test forces equality of the two laws point by point. -/
theorem symmetric_of_log_gap {μ : Ω → Ω → ℝ} (hp : ∀ x y, 0 < μ x y)
    (hg : gap μ (fun x y => Real.log (μ x y)) = 0) : ∀ x y, μ x y = μ y x := by
  let d (x y : Ω) := (μ x y - μ y x) * (Real.log (μ x y) - Real.log (μ y x))
  have nn (x y : Ω) : 0 ≤ d x y := by
    by_cases e : μ x y = μ y x
    · simp [d,e]
    · exact (strict_log_test (hp x y) (hp y x) e).le
  have rev : (∑ x, ∑ y, (μ y x - μ x y) * Real.log (μ y x)) = 0 := by
    rw [sum_comm]
    exact hg
  have hsum : (∑ x, ∑ y, d x y) = 0 := by
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hg rev).trans (zero_add _))
    unfold gap
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold d
    ring
  intro x y
  have hx := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => nn i j)).mp
    hsum x (mem_univ _)
  have hy := (sum_eq_zero_iff_of_nonneg (fun j _ => nn x j)).mp hx y (mem_univ _)
  exact by_contra fun ne => (strict_log_test (hp x y) (hp y x) ne).ne' hy

/-- The Bayes error with equal prior probabilities for both orders. -/
def error (μ : Ω → Ω → ℝ) : ℝ := (∑ x, ∑ y, min (μ x y) (μ y x)) / 2

theorem error_half {μ : Ω → Ω → ℝ} (ht : (∑ x, ∑ y, μ x y) = 1)
    (hs : ∀ x y, μ x y = μ y x) : error μ = 1 / 2 := by
  unfold error
  congr 1
  exact (sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    min_eq_left (hs x y).le).trans ht

end ArrowTime
