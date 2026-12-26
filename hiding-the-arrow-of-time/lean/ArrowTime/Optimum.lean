module
public import ArrowTime.Construction
public import ArrowTime.GeneralMovie
@[expose] public section

/-! At and above the sufficient scale the optimal error exponent has
matching lower and upper bounds, uniformly in the aspect ratio. -/
noncomputable section
open Real Filter
namespace ArrowTime
variable {w L r : ℕ} {α : ℝ}

def cutoff : ℝ := max minimumRange (max hurdle (3 / exponentRate))

theorem cutoff_floor : 1 ≤ cutoff := by
  apply le_trans _ (le_max_left _ _)
  exact_mod_cast (show 1 ≤ minimumRange from (by decide : 1 ≤ 68).trans minimumRange_big)

theorem cutoff_pos : 0 < cutoff := zero_lt_one.trans_le cutoff_floor

theorem criteria (hw : 1 ≤ w) (reach : cutoff * rangeScale w L ≤ r) :
    minimumRange ≤ r ∧ hurdle * log L ≤ r*w ∧ 3 ≤ exponentRate*r*w := by
  have e : cutoff ≤ r :=
    (le_mul_of_one_le_right cutoff_pos.le (le_max_left _ _)).trans reach
  have wp : 0 < (w:ℝ) := by positivity
  have h : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have s : hurdle * (log L / w) ≤ r :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hurdle_pos.le).trans
      ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (zero_le_one.trans (le_max_left _ _))).trans reach)
  have hp : 3 / exponentRate ≤ r :=
    le_trans ((le_max_right _ _).trans (le_max_right _ _)) e
  refine ⟨by exact_mod_cast (show (minimumRange:ℝ) ≤ r from (le_max_left _ _).trans e),?_,?_⟩
  · rwa [← mul_div_assoc,div_le_iff₀ wp] at s
  · apply le_trans _ (le_mul_of_one_le_right (mul_nonneg exponentRate_pos.le (by positivity)) h)
    rw [mul_comm]
    exact (div_le_iff₀ exponentRate_pos).mp hp

theorem exponent_achieved (hw : 1 ≤ w) (shape : w ≤ L) (hr : minimumRange ≤ r)
    (range : r ≤ L) (size : hurdle * log L ≤ r*w) (long : ⌈4 / fraction⌉₊ ≤ L) :
    ∃ m : Movie w L r, m.uniform ∧ m.hidden fraction ∧
      exponentRate*r*w ≤ -log m.bayes ∧ m.bayes ≤ exp (-(exponentRate*r*w)) := by
  obtain ⟨m,u,h,b⟩ := construction hw shape hr range size
  have hr' : 1 ≤ r := (by decide : 1 ≤ 68).trans (minimumRange_big.trans hr)
  have p := (exp_pos _).trans_le (m.lower fraction_pos long hw hr' range h)
  have eq := log_le_log p b
  rw [log_exp] at eq
  exact ⟨m,u,h,by linarith,b⟩

theorem optimum (hw : 1 ≤ w) (shape : w ≤ L) (range : r ≤ L)
    (long : ⌈4 / fraction⌉₊ ≤ L) (reach : cutoff * rangeScale w L ≤ r) :
    (∀ a : GeneralMovie w L r, a.hidden fraction →
      -log a.bayes ≤ lowerConstant fraction * r * w) ∧
    (∃ m : Movie w L r, m.uniform ∧ m.hidden fraction ∧
      exponentRate*r*w ≤ -log m.bayes ∧ m.bayes ≤ 1/4) := by
  obtain ⟨hr,size,p⟩ := criteria hw reach
  have hr' : 1 ≤ r := (by decide : 1 ≤ 68).trans (minimumRange_big.trans hr)
  constructor
  · intro a h
    have b := log_le_log (exp_pos _) (a.lower fraction_pos long hw hr' range h)
    rw [log_exp] at b
    linarith
  obtain ⟨m,u,h,le,b⟩ := exponent_achieved hw shape hr range size long
  refine ⟨m,u,h,le,b.trans ?_⟩
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (exponentRate*r*w)])

end ArrowTime
