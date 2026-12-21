module

public import LightLabel.Backwards

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

open LaurentPolynomial

def V (y : ℤ) : Poly := ∑ j ∈ range D.d, C (D.e (j+1))*T y^j*D.R j
def Q (y : ℤ) : Poly := D.Ux*D.p 0+T y*D.V y

theorem Q_norm (y : ℤ) : D.Q y = D.norm D.Ux y*D.H := by
  have := D.two_le
  have he : D.Ux ^ D.d * D.H = D.Ux * D.p 0 := by
    rw [D.p_R 0,D.R_H _ (by omega),pow_zero,one_mul,Nat.sub_zero,← mul_assoc,
      ← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [Q,V,norm,add_mul,he,mul_sum,sum_mul]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [D.R_H _ (mem_range.mp hj),pow_succ]
  ring

theorem Q_t : D.Q D.t = D.cx := (D.Q_norm _).trans D.factor.symm
theorem Q_s : D.Q D.s = D.J := by rw [D.Q_norm,J,D.star_eq]; rfl

theorem V_t : D.V D.t = D.sg := by
  unfold V sg
  exact sum_congr rfl fun j _ ↦ by rw [D.p_R j,mul_assoc]

theorem V_low {y : ℤ} (hy : 0 < y) : Low (D.V y) := by
  intro i hi
  rw [V,sum_coeff]
  refine sum_eq_zero fun j hj ↦ ?_
  rw [mul_assoc,scale_coeff,T_pow,shift_coeff,
    D.R_low (mem_range.mp hj) _ (sub_neg.mpr (hi.trans_le (mul_nonneg (by omega) hy.le))),mul_zero]

theorem V_s_coeff (i : ℤ) : (D.V D.s).coeff i = D.K (D.s+i) := by
  rw [K,← D.Q_s,Q,add_coeff,shift_coeff,add_sub_cancel_left,Ux,pattern_mul]
  have := D.two_le
  simp_rw [D.p_at (j:=0) (by omega),add_sub_cancel_left]

def jump (j : ℕ) := (if j+1 < D.d then D.e (j+2) else 0)-D.e (j+1)

theorem drop0 (f : ℕ → Poly) :
    (∑ j ∈ range D.d, f j) =
      f 0 + ∑ j ∈ range D.d, if j+1 < D.d then f (j+1) else 0 := by
  have := D.two_le
  have h : (∑ j ∈ range D.d, if j+1 < D.d then f (j+1) else 0) =
      ∑ j ∈ range (D.d-1), f (j+1) := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [h,← sum_range_succ' f (D.d-1) |>.trans (add_comm _ _),Nat.sub_add_cancel (by omega)]

theorem V_diff (he : D.e 1 = 1) (y : ℤ) :
    D.Ux*D.V y-D.Q y =
      ∑ j ∈ range D.d, C (D.jump j)*T y^(j+1)*D.R j := by
  rw [Q,V,mul_sum,D.drop0]
  simp only [Nat.zero_add,he,map_one,pow_zero,one_mul,show D.R 0 = D.p 0 by
    rw [R,pow_zero,one_mul],mul_sum,add_sub_add_left_eq_sub,← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [jump,map_sub]
  by_cases hj' : j+1 < D.d
  · rw [ite_eq_left hj',ite_eq_left hj',mul_left_comm D.Ux,D.R_step hj',pow_succ]
    ring
  · rw [ite_eq_right hj',ite_eq_right hj',map_zero,pow_succ]
    ring

end Table
end LightLabel
