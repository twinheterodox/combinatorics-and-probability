module
public import ArrowTime.Capacity
@[expose] public section

/-! A single fraction for the wide, narrow and private constructions. -/
noncomputable section
namespace ArrowTime
open Ladder

def fraction := min (1/128 : ℝ) (1/(32*areaFactor))

theorem fraction_pos : 0 < fraction := by
  have := area_pos
  unfold fraction
  positivity

theorem fraction_small : fraction ≤ 1/128 := min_le_left _ _
theorem fraction_lt : fraction < 1 := fraction_small.trans_lt (by norm_num)

theorem affordable {w L t q m : ℕ} (hw : 0 < w) (hl : 0 < L)
    (area : w*L ≤ areaFactor*(t*t*(q*m))) :
    16 * ⌊fraction*w*L⌋₊ < t*t*(q*m) := by
  have hp := fraction_pos
  have ha := area_pos
  have wp : (0:ℝ) < w := by positivity
  have lp : (0:ℝ) < L := by positivity
  have ap : (0:ℝ) < areaFactor := by positivity
  have a : (w:ℝ)*L ≤ areaFactor*((t:ℝ)*t*(q*m)) := by exact_mod_cast area
  have b : (⌊fraction*w*L⌋₊ : ℝ) ≤ 1/(32*(areaFactor:ℝ))*w*L :=
    (Nat.floor_le (by positivity)).trans (by gcongr; exact min_le_right _ _)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at b
  have r : (16:ℝ) * ⌊fraction*w*L⌋₊ < (t:ℝ)*t*(q*m) := by
    apply lt_of_mul_lt_mul_left _ ap.le
    linarith only [a,b,mul_pos wp lp]
  exact_mod_cast r

end ArrowTime
