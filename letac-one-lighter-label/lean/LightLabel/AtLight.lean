module

public import LightLabel.ThirdGap

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem earlier_light {u : ℤ} (hu : u ∈ D.U) (hn : u ≠ 0) : D.b (D.t-u) = 0 := by
  apply D.exhausted _ hu hn
  rw [D.middle,sub_self,D.start]
  ring

theorem p_light : D.P 0 D.t = 0 := by
  have ht := D.tpos
  have hd := D.two_le
  have h := D.early_pair D.coeffs.1 (i:=D.t) (by omega)
  have hx : D.P 1 D.t = 1 := by simpa using D.multAt 1 (by omega)
  rw [D.middle,hx,Int.cast_one,mul_one] at h
  exact_mod_cast (by linarith : (D.P 0 D.t:ℝ) = 0)

theorem nearly (hc : D.t < 2*D.r ∨ (2*D.r ∈ D.U ∧ D.t < 3*D.r))
    {u : ℤ} (hu : u ∈ D.U) (hn : u ≠ 0) {j : ℕ} (hj : j < D.d) :
    (D.R j).coeff (D.t-u) = 0 := by
  have hp := D.r_pos
  have hd := D.two_le
  have hr := D.r_le hu hn
  by_cases he : D.t-u < D.r
  · rw [D.R_small hj _ he,D.P_zero (D.earlier_light hu hn) (by omega)]
  obtain ⟨h₂,h₃⟩ := hc.resolve_left (by omega)
  have hue := D.inner_two hu hn (by omega)
  induction j with
  | zero => rw [R,pow_zero,one_mul,D.p_at hj,D.P_zero (D.earlier_light hu hn) hj]
  | succ j ih =>
    have h := ih (by omega)
    rw [← D.R_step hj,Ux,pattern_mul,sum_eq_single_of_mem 0 D.zero,sub_zero] at h
    · exact h
    intro v hv hv'
    have hr' := D.r_le hv hv'
    by_cases he' : v = D.r
    · rw [D.R_small hj _ (by omega),show D.t-u-v=D.t-2*D.r by omega,
        D.P_zero (D.earlier_light h₂ (by omega)) (by omega)]
    have := D.next_two hv hv' he'
    exact D.R_low hj _ (by omega)

theorem R_t (hc : D.t < 2*D.r ∨ (2*D.r ∈ D.U ∧ D.t < 3*D.r))
    {j : ℕ} (hj : j < D.d) : (D.R j).coeff D.t = 0 := by
  induction j with
  | zero => rw [R,pow_zero,one_mul,D.p_at hj,D.p_light]
  | succ j ih =>
    have h := ih (by omega)
    rw [← D.R_step hj,Ux,pattern_mul,sum_eq_single_of_mem 0 D.zero,sub_zero] at h
    · exact h
    intro v hv hv'
    exact D.nearly hc hv hv' hj

theorem at_offset {j : ℕ} (hj : j < D.d) (v : ℤ) :
    D.P j (j*D.t+v) = (D.R j).coeff v := by
  rw [← D.p_at hj,D.p_R,LaurentPolynomial.T_pow,shift_coeff,add_sub_cancel_left]

theorem r_positive {j : ℕ} (hj : j < D.d) (hp : 1 ≤ j) :
    0 < (D.R j).coeff (2*D.r) ∨ j = 1 := by
  have h := D.R_two hj
  have := D.p_two
  by_cases he : j=1
  · exact .inr he
  have hj' : (2:ℤ) ≤ j := by omega
  left
  split at h <;> nlinarith

theorem r_large {j : ℕ} (hj : j < D.d) (hp : 3 ≤ j) :
    2 ≤ (D.R j).coeff (2*D.r) := by
  have h := D.R_two hj
  have := D.p_two
  have hj' : (3:ℤ) ≤ j := by omega
  split at h <;> nlinarith

theorem r_missing (h₂ : 2*D.r ∉ D.U) :
    2 ≤ (D.R 2).coeff (2*D.r) := by
  have := D.deg_five
  have h := D.R_two (j:=2) (by omega)
  rw [ite_eq_right h₂] at h
  have := D.p_two
  norm_num at h
  omega

end Table
end LightLabel
