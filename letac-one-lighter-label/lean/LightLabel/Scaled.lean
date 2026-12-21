module

public import LightLabel.FourthRange

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def base := 1+1/D.count+1/D.count^2+1/D.count^3
def z (i : ℕ) := |(D.e i:ℝ)| / D.count^i / D.base
def rate (j i : ℕ) := |(D.toll j i:ℝ)| / D.count^(j-i)

theorem count_pos : 0 < D.count := by linarith [D.count_min]

theorem base_ge : 1 ≤ D.base := by
  have := D.count_pos
  unfold base
  exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))

theorem base_pos : 0 < D.base := lt_of_lt_of_le zero_lt_one D.base_ge

theorem z_pos (i : ℕ) : 0 ≤ D.z i := by
  have := D.base_pos
  have := D.count_pos
  unfold z
  positivity

theorem rate_pos (j i : ℕ) : 0 ≤ D.rate j i := by
  have := D.count_pos
  unfold rate
  positivity

theorem z_bound (ht : D.t < D.s) {j : ℕ} (hj : j ≤ D.d) (hj' : 5 ≤ j) :
    D.z j ≤ ∑ i ∈ range j, D.z i * D.rate j i := by
  have hp := D.count_pos
  rw [z,D.filtered ht hj (by omega),Int.cast_sum]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (abs_sum_le_sum_abs _ _) (pow_nonneg hp.le j)) D.base_pos.le).trans ?_
  rw [div_eq_mul_inv,div_eq_mul_inv,sum_mul,sum_mul]
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  rw [Int.cast_mul,abs_mul,z,rate]
  have he : D.count^j = D.count^i * D.count^(j-i) := by
    rw [← pow_add,Nat.add_sub_of_le (mem_range.mp hi).le]
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem z_zero : D.z 0 = 1/D.base := by simp [z,D.e_zero]

theorem z_one : D.z 1 ≤ 16/85 := by
  have hp := D.count_pos
  have hm := D.count_min
  rw [z,D.coeffs.1,Int.cast_one,abs_one,pow_one,div_le_iff₀ D.base_pos,base]
  field_simp
  have h : 0 ≤ (D.count-4)*(16*D.count^2-5*D.count-4) := by
    apply mul_nonneg <;> nlinarith
  linarith

theorem z_next {i : ℕ} (he : D.e i=1) (hf : D.e (i+1)=1) :
    D.z (i+1) ≤ D.z i/4 := by
  have hp := D.count_pos
  have h := D.base_pos
  rw [z,z,he,hf,pow_succ]
  norm_num
  field_simp
  linarith [D.count_min]

theorem z_four (ht : D.t < D.s) : D.z 4 ≤ 1/68 := by
  have hp := D.count_pos
  have hm := D.count_min
  have he : |(D.e 4:ℝ)| ≤ D.count+1 := by unfold count;exact_mod_cast D.top4 ht
  rw [z,div_le_iff₀ D.base_pos,base]
  field_simp
  have h : 0 ≤ (D.count+1)*(D.count-4)*(D.count^2+4*D.count+17) := by
    have : 0 ≤ D.count-4 := by linarith
    positivity
  linarith
end Table
end LightLabel
