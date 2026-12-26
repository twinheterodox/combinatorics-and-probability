module
public import ArrowTime.Moment
@[expose] public section

/-! Bound the two-frame Bayes error by the exponential moments of the
number of disagreements in forward and backward order. -/

noncomputable section
open Finset Real
namespace ArrowTime

theorem two_sides {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (m : ℕ) (t : ℝ) :
    min p q ≤ p * 2^m * exp (-t) + q * (1/2)^m * exp t := by
  have id : ((2:ℝ)^m * exp (-t)) * ((1/2)^m * exp t) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← exp_add]
    norm_num
  rw [mul_assoc p,mul_assoc q]
  by_cases h : 1 ≤ (2:ℝ)^m * exp (-t)
  · exact (min_le_left p q).trans ((le_mul_of_one_le_right hp h).trans
      (le_add_of_nonneg_right (by positivity)))
  · have h' : 1 ≤ (1/2:ℝ)^m * exp t := by
      calc
        _ = _ := id.symm
        _ ≤ _ := mul_le_of_le_one_left (by positivity) (le_of_not_ge h)
    exact (min_le_right p q).trans ((le_mul_of_one_le_right hq h').trans
      (le_add_of_nonneg_left (by positivity)))

theorem moment_constants (d : ℕ) :
    (101/100:ℝ)^d * exp (-(d * (log 2 / 4))) ≤ exp (-(d:ℝ) / 16) ∧
      (3/4:ℝ)^d * exp (d * (log 2 / 4)) ≤ exp (-(d:ℝ) / 16) := by
  have f : log (101/100) - log 2 / 4 ≤ -(1:ℝ)/16 := by
    linarith [log_two_gt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101/100)]
  have r : log (3/4) + log 2 / 4 ≤ -(1:ℝ)/16 := by
    linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)]
  have as_exp (v : ℝ) (h : 0 < v) : v^d = exp (d * log v) := by
    rw [exp_nat_mul,exp_log h]
  constructor
  · rw [as_exp _ (by norm_num),← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg d)]
  · rw [as_exp _ (by norm_num),← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg d)]

theorem two_moments {X : Type} [Fintype X] (μ : X → X → ℝ)
    (nonneg : ∀ x y, 0 ≤ μ x y) (D : X → X → ℕ) (d : ℕ)
    (forward : ∑ x, ∑ y, μ x y * 2^D x y = (101/100:ℝ)^d)
    (back : ∑ x, ∑ y, μ y x * (1/2)^D x y = (3/4:ℝ)^d) :
    error μ ≤ exp (-(d:ℝ) / 16) := by
  let t : ℝ := d * (log 2 / 4)
  have h := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ =>
    two_sides (nonneg x y) (nonneg y x) (D x y) t))
  simp only [sum_add_distrib, ← sum_mul,forward,back] at h
  unfold t at h
  obtain ⟨hf,hb⟩ := moment_constants d
  unfold error
  linarith

end ArrowTime
