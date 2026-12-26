module
public import ArrowTime.Capacity
public import ArrowTime.Discount
@[expose] public section

/-! Pay the union bound over all roots from half of the exponent. -/
noncomputable section
open Real
namespace ArrowTime.Ladder

def gain : ℝ := rate / (2*bandFactor)
def threshold : ℝ := 4 * bandFactor / rate

theorem gain_pos : 0 < gain := by
  have := band_pos
  have := rate_pos
  unfold gain
  positivity

theorem threshold_pos : 0 < threshold := by
  have := band_pos
  have := rate_pos
  unfold threshold
  positivity

theorem Packing.error {w L r t S q : ℕ} (P : Packing w L r t S q)
    (long : 2 ≤ L) (size : threshold * log L ≤ r * w) :
    q * (2*discount t^S) ≤ exp (-(gain*r*w)) := by
  have a : (2:ℝ) ≤ L := by exact_mod_cast long
  have b : (q:ℝ) ≤ L := by exact_mod_cast P.few
  have c : (r:ℝ)*w ≤ bandFactor*((t:ℝ)*t*S) := by exact_mod_cast P.band
  have d : (0:ℝ) < bandFactor := by exact_mod_cast band_pos
  have e : 0 < (L:ℝ) := by linarith only [a]
  unfold threshold at size
  rw [div_mul_eq_mul_div,div_le_iff₀ rate_pos] at size
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul b a (by norm_num) e.le) (pow_nonneg (discount_pos t).le S))
  unfold discount gain
  rw [← exp_nat_mul,← exp_log e,← exp_add,← exp_add,exp_le_exp]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply le_of_mul_le_mul_right _ (show 0 < 2*(bandFactor:ℝ) by positivity)
  rw [neg_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [size, mul_le_mul_of_nonneg_left c rate_pos.le]

end ArrowTime.Ladder
