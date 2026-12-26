module
public import ArrowTime.Noisy
@[expose] public section

/-! Exponential moments for distances from a fixed word under either the
independent flips or a uniform word. -/

noncomputable section
open Finset Real
namespace ArrowTime

variable {I : Type} [Fintype I]

theorem dist_pow (x y : I → Bool) (t : ℝ) :
    t ^ hammingDist x y = ∏ i, if x i ≠ y i then t else (1 : ℝ) := by
  rw [← prod_filter, prod_const,hammingDist]

variable [DecidableEq I]

theorem flip_moment (x : I → Bool) :
    ∑ y, noiseLaw x y * (2:ℝ)^hammingDist x y = (101/100 : ℝ)^Fintype.card I := by
  let f (i : I) (b : Bool) := channel (x i) b * (if x i ≠ b then (2:ℝ) else 1)
  have e (i : I) : ∑ b, f i b = (101:ℝ)/100 := by
    unfold f
    rw [Fintype.sum_bool]
    cases h : x i <;> norm_num [channel]
  simp only [noiseLaw, dist_pow, ← prod_mul_distrib]
  change (∑ y : I → Bool, ∏ i, f i (y i)) = _
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) f]
  simp only [e, prod_const, card_univ]

theorem fair_moment (x : I → Bool) :
    ∑ y : I → Bool, uniformMass (I → Bool) * (1/2:ℝ)^hammingDist x y =
      (3/4 : ℝ)^Fintype.card I := by
  let f (i : I) (b : Bool) := if x i ≠ b then (1/2:ℝ) else 1
  have e (i : I) : ∑ b, f i b = (3:ℝ)/2 := by
    unfold f
    rw [Fintype.sum_bool]
    cases h : x i <;> norm_num
  rw [← mul_sum]
  simp only [dist_pow]
  change uniformMass (I → Bool) * (∑ y : I → Bool, ∏ i, f i (y i)) = _
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) f]
  simp only [e, prod_const, card_univ,uniformMass,Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat, ← inv_pow, ← mul_pow]
  norm_num

def tileRate : ℝ := log 2 / 32 - log (101/100)

theorem tileRate_pos : 0 < tileRate := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (101:ℝ)/100)
  unfold tileRate
  linarith [log_two_gt_d9]

theorem exp_tileRate (n : ℕ) :
    exp (-(tileRate * n)) * exp (n * (log 2 / 32)) = (101/100:ℝ)^n := by
  rw [← exp_add, show -(tileRate * n) + n * (log 2 / 32) = n * log (101 / 100) by
    unfold tileRate; ring, exp_nat_mul, exp_log (by norm_num)]

theorem flip_tail (x : I → Bool) (bad : (I → Bool) → Prop) [DecidablePred bad]
    (large : ∀ y, bad y → Fintype.card I ≤ 32 * hammingDist x y) :
    (∑ y, if bad y then noiseLaw x y else 0) ≤ exp (-(tileRate * Fintype.card I)) := by
  apply le_of_mul_le_mul_right _ (exp_pos (Fintype.card I * (log 2 / 32)))
  rw [exp_tileRate, ← flip_moment x, sum_mul]
  apply sum_le_sum
  intro y _
  have hn : 0 ≤ noiseLaw x y := le_trans (by positivity) (noiseLaw_bounds x y).1
  split
  next h =>
    apply mul_le_mul_of_nonneg_left _ hn
    have b : (Fintype.card I : ℝ) ≤ 32 * hammingDist x y := by exact_mod_cast large y h
    calc
      _ ≤ exp (hammingDist x y * log 2) := by
        apply exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right b (log_pos (by norm_num : (1:ℝ) < 2)).le]
      _ = _ := by rw [exp_nat_mul,exp_log (by norm_num)]
  next => rw [zero_mul]; positivity

end ArrowTime
