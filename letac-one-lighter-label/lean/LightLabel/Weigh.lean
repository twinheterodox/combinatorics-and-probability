module

public import LightLabel.Mass

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem count_min : 4 ≤ D.count := by
  unfold count
  exact_mod_cast D.size

theorem cost_pos : 0 < D.count+D.a := by linarith [D.count_min,D.wt.1]

theorem cost : D.N ≤ (D.count+D.a)*D.mass := by
  have he := D.mass_eq
  have hp := mul_pos D.cost_pos D.mass_pos
  have hi : atOne D.H ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero,mul_zero] at he
    exact hp.ne he.symm
  have hh : 1 ≤ |(atOne D.H:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |atOne D.H| by rw [abs_eq_max_neg];omega)
  calc
    _ ≤ |D.N| := le_abs_self _
    _ ≤ |D.N| * |(atOne D.H:ℝ)| := le_mul_of_one_le_right (abs_nonneg _) hh
    _ = _ := by rw [← abs_mul,← he,abs_of_pos hp]

def help (i : ℤ) := D.U.filter fun u => 0 < D.b (i+D.t-u)

def gain (i : ℤ) := ((D.help i).card:ℝ)*D.b i - D.b i

theorem gain_pos (i : ℤ) (hi : i ∈ D.S) : 0 ≤ D.gain i := by
  have hn : (D.help i).Nonempty := (mass_bound (D.dice D.symmetry)).1 i hi
  exact sub_nonneg.mpr (le_mul_of_one_le_left (D.bounds i).1
    (by exact_mod_cast card_pos.mpr hn))

theorem profit {i : ℤ} (hi : 1 < (D.help i).card) : D.b i ≤ D.gain i := by
  have h : (2:ℝ) ≤ (D.help i).card := by exact_mod_cast hi
  unfold gain
  nlinarith [(D.bounds i).1]

theorem mass_gain : D.mass + ∑ i ∈ D.S, D.gain i ≤ D.lights.card := by
  simp only [gain,sum_sub_distrib,mass,add_sub_cancel]
  exact (mass_bound (D.dice D.symmetry)).2.2

theorem enough (h : 300*(D.count+1) ≤ D.N) : 301 ≤ D.lights.card := by
  have hm := D.mass_gain
  have hz := sum_nonneg (D.gain_pos)
  have hp : 300 < D.mass := by
    apply lt_of_mul_lt_mul_left _ D.cost_pos.le
    linarith [D.cost,D.wt.2]
  exact_mod_cast (show (300:ℝ) < D.lights.card by linarith)
end Table
end LightLabel
