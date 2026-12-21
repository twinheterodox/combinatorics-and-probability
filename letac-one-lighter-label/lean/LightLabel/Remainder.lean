module

public import LightLabel.Induction

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def contribution (i : ℕ) := (D.e i:ℝ)*D.count^(D.d-i)

theorem N_sum : D.N = ∑ i ∈ range (D.d+1), D.contribution i := by
  rw [sum_range_succ',N,add_comm]
  congr 1
  · exact sum_congr rfl (fun i _ => by
      rw [contribution,show D.d-1-i=D.d-(i+1) by omega])
  · simp [contribution,D.e_zero]

theorem initial_sum : (∑ i ∈ range 4, D.contribution i) = D.count^D.d*D.base := by
  have hp := D.count_pos
  have hd := D.deg_five
  obtain ⟨h₁,h₂,h₃⟩ := D.coeffs
  have he (i : ℕ) (hi : i ≤ D.d) : D.count^(D.d-i) = D.count^D.d/D.count^i := by
    rw [eq_div_iff (pow_pos hp i).ne',← pow_add,Nat.sub_add_cancel hi]
  norm_num [sum_range_succ,contribution,D.e_zero,h₁,h₂,h₃,base]
  rw [he 1 (by omega),he 2 (by omega),he 3 (by omega)]
  ring

theorem absolute (i : ℕ) (hi : i ≤ D.d) :
    |D.contribution i| = D.count^D.d*D.base*D.z i := by
  have hp := D.count_pos
  have hm := D.base_pos
  rw [contribution,abs_mul,abs_of_pos (pow_pos hp _),z,
    show D.count^D.d = D.count^(D.d-i)*D.count^i by rw [← pow_add,Nat.sub_add_cancel hi]]
  field_simp

theorem N_lower (ht : D.t < D.s) (hu : D.d ≤ 51) {x : ℝ} (hx : 0 ≤ x)
    (h : (∑ i ∈ Ico 4 (D.d+1), Majorant.R i) ≤ 1-x) :
    D.count^D.d*x ≤ D.N := by
  have hd := D.deg_five
  have hp := D.count_pos
  have hm := D.base_pos
  have he : -(∑ i ∈ Ico 4 (D.d+1), D.contribution i) ≤
      D.count^D.d*D.base*(1-x) := by
    refine (neg_le_abs _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    rw [D.absolute i (by omega)]
    exact mul_le_mul_of_nonneg_left (D.upper_z ht i (by omega) (by omega) (by omega))
      (by positivity)
  rw [D.N_sum,← sum_range_add_sum_Ico _ (show 4 ≤ D.d+1 by omega),D.initial_sum]
  have : D.count^D.d*x ≤ D.count^D.d*D.base*x := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) D.base_ge) hx
  linarith
end Table
end LightLabel
