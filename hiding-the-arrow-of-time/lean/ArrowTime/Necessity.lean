module
public import ArrowTime.Chance
@[expose] public section

/-! Consequences of the two converse estimates. Even a single screen
with error at most a quarter incurs a range cost. All thresholds below
are independent of both the width and the seed alphabets. -/

noncomputable section
open Filter
open Real (exp log)
namespace ArrowTime

variable {α : ℝ} {w L r : ℕ}

def rangeScale (w L : ℕ) : ℝ := max 1 (log L / w)

def rangeCoefficient : ℝ := min 1 (4 * log 99)⁻¹

theorem rangeCoefficient_pos : 0 < rangeCoefficient := by
  have lg : 0 < log 99 := Real.log_pos (by norm_num)
  unfold rangeCoefficient
  positivity

theorem cost_of_advantage (ha : 0 < α) :
    ∃ N : ℕ, ∀ (w L r : ℕ), N ≤ L → 1 ≤ w → 1 ≤ r →
      ∀ m : Movie w L r, m.hidden α → m.bayes ≤ 1/4 →
        log L < 4 * log 99 * r * w := by
  obtain ⟨N,h⟩ := thin_chance_uniform ha (by norm_num : (1 : ℝ)/2 < 1)
    (1/4) (by norm_num)
  refine ⟨N,?_⟩
  intro w L r long hw hr m hidden low
  by_contra! bad
  have thin : 2 * (r : ℝ) * w * log 99 ≤ 1/2 * log L := by linarith
  have b : |m.bayes - 1/2| < 1/4 := h w L r long hw hr thin _
    m.rule m.initial m.law hidden.fixedReads.pairBlind
  linarith [(abs_lt.mp b).1]

theorem necessary_range (ha : 0 < α) :
    ∃ N : ℕ, ∀ (w L r : ℕ), N ≤ L → 1 ≤ w → 1 ≤ r →
      ∀ m : Movie w L r, m.hidden α → m.bayes ≤ 1/4 →
        rangeCoefficient * rangeScale w L ≤ r := by
  obtain ⟨N,h⟩ := cost_of_advantage ha
  refine ⟨N,?_⟩
  intro w L r long hw hr m hidden low
  have b := h w L r long hw hr m hidden low
  have lg : 0 < log 99 := Real.log_pos (by norm_num)
  have wp : 0 < (w : ℝ) := by positivity
  unfold rangeScale
  rw [mul_max_of_nonneg _ _ rangeCoefficient_pos.le]
  apply max_le
  · rw [mul_one]
    exact le_trans (min_le_left _ _) (by exact_mod_cast hr)
  · by_cases hn : 0 ≤ log L / w
    · calc
        _ ≤ (4 * log 99)⁻¹ * (log L / w) := mul_le_mul_of_nonneg_right (min_le_right _ _) hn
        _ ≤ _ := by rw [inv_mul_le_iff₀ (by positivity), div_le_iff₀ wp]; exact b.le
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos rangeCoefficient_pos.le
        (le_of_not_ge hn)) (by positivity)

namespace Movie
variable (m : Movie w L r)

theorem exponent_upper (ha : 0 < α) (long : ⌈4 / α⌉₊ ≤ L) (hw : 1 ≤ w)
    (hr : 1 ≤ r) (range : r ≤ L) (h : m.hidden α) :
    -log m.bayes ≤ lowerConstant α * r * w := by
  have b := Real.log_le_log (Real.exp_pos _) (m.lower ha long hw hr range h)
  rw [Real.log_exp] at b
  linarith

end Movie

theorem width_necessary (ha : 0 < α) {R : ℕ} (hR : 1 ≤ R)
    (w L r : ℕ → ℕ) (m : ∀ n, Movie (w n) (L n) (r n))
    (long : Tendsto L atTop atTop)
    (valid : ∀ᶠ n in atTop, 1 ≤ w n ∧ 1 ≤ r n ∧ r n ≤ R ∧ (m n).hidden α)
    (success : Tendsto (fun n => (m n).bayes) atTop (nhds 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ * log (L n) ≤ w n := by
  have lg : 0 < log 99 := Real.log_pos (by norm_num)
  have cp : 0 < 4 * log 99 * R := by positivity
  obtain ⟨N,h⟩ := cost_of_advantage ha
  refine ⟨(4 * log 99 * R)⁻¹, inv_pos.mpr cp, ?_⟩
  have small := (tendsto_order.mp success).2 (1/4) (by norm_num)
  filter_upwards [long.eventually (eventually_ge_atTop N), valid, small] with n hn hv lo
  obtain ⟨hw,hr,bnd,hidden⟩ := hv
  rw [inv_mul_le_iff₀ cp]
  apply (h _ _ _ hn hw hr (m n) hidden lo.le).le.trans
  gcongr

end ArrowTime
