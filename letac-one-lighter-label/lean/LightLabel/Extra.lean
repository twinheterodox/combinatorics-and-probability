module

public import LightLabel.Trace

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open LaurentPolynomial
namespace Table
variable (D : Table)

def K (i : ℤ) := D.J.coeff i - ∑ u ∈ D.U, D.P 0 (i-u)

theorem K_eq (i : ℤ) :
    D.K i = D.J.coeff i - D.bit i + D.Sg (i-D.t) := by
  rw [K,D.first_eq]
  omega

theorem K_expand (i : ℤ) :
    D.K i = ∑ j ∈ range D.d, D.e (j+1)*(D.R j).coeff (i-↑(j+1)*D.s) := by
  have := D.two_le
  have he : D.Ux ^ D.d * D.H = D.Ux * D.p 0 := by
    rw [D.p_R 0,D.R_H _ (by omega),pow_zero,one_mul,Nat.sub_zero,← mul_assoc,
      ← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [K,J,D.star_eq,norm,add_mul,he,add_coeff,Ux,pattern_mul]
  simp_rw [D.p_at (j:=0) (by omega),add_sub_cancel_left]
  rw [sum_mul,sum_coeff]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mul_assoc,mul_assoc,scale_coeff,T_pow,shift_coeff,D.R_H _ (mem_range.mp hj)]
  rfl

theorem K_short (i : ℤ) (n : ℕ) (hn : n ≤ D.d) (hi : i < (↑n+1)*D.s) :
    D.K i = ∑ j ∈ range n, D.e (j+1)*D.P j (i-D.s-j*D.delta) := by
  rw [D.K_expand,← sum_subset (range_mono hn)]
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [R,T_pow,shift_coeff,D.p_at ((mem_range.mp hj).trans_le hn),
      show i-↑(j+1)*D.s-↑j*(-D.t)=i-D.s-j*D.delta by unfold delta; push_cast; ring]
  · intro j hj hne
    have hge : (↑n:ℤ)+1 ≤ ↑(j+1) := by simp only [mem_range] at hne; omega
    have hl := hi.trans_le (mul_le_mul_of_nonneg_right hge D.spos.le)
    rw [D.R_low (mem_range.mp hj) _ (sub_neg.mpr hl),mul_zero]

theorem K_first {i : ℤ} (he : D.e 1 = 1) (hi : i < 2*D.s) :
    D.K i = D.P 0 (i-D.s) := by
  have := D.two_le
  rw [D.K_short i 1 (by omega) (by norm_num;omega)]
  simp [he]

theorem K_second {i : ℤ} (he : D.e 1 = 1) (hi : i < 3*D.s) :
    D.K i = D.P 0 (i-D.s)+D.e 2*D.P 1 (i-D.s-D.delta) := by
  rw [D.K_short i 2 D.two_le (by norm_num;omega)]
  simp [sum_range_succ,he]

theorem K_third {i : ℤ} (he : D.e 1 = 1) (he' : D.e 2 = 1)
    (hd : 3 ≤ D.d) (hi : i < 4*D.s) :
    D.K i = D.P 0 (i-D.s)+D.P 1 (i-D.s-D.delta)+
      D.e 3*D.P 2 (i-D.s-2*D.delta) := by
  rw [D.K_short i 3 hd (by norm_num;omega)]
  simp [sum_range_succ,he,he']

theorem multAt (j : ℕ) (hj : j < D.d) : D.P j (↑j*D.t) = 1 := by
  rw [← D.p_at hj,D.p_R,T_pow,shift_coeff,sub_self,D.R_zero j hj]

theorem vanish {j : ℕ} (hj : j < D.d) {i : ℤ} (hi : i < ↑j*D.t) : D.P j i = 0 := by
  rw [← D.p_at hj]
  exact D.p_low j hj i hi

end Table

end LightLabel
