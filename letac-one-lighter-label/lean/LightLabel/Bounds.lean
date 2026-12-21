module

public import LightLabel.Quintic

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem quintic_coeff (ht : D.t < D.s) (hd : D.d=5) (hq : D.U.card=4) :
    D.e 4=2 ∧ D.e 5=1 := by
  have he := D.e4_range ht hd hq
  have h := D.e5_eq hd
  have ha := D.wt
  have hb := D.q_three
  have hp := mul_pos ha.1 hb.1
  have hl : D.a*D.q 3 < 1 := (mul_le_of_le_one_right ha.1.le hb.2.le).trans_lt ha.2
  have h₁ : (D.e 5:ℝ) > ((D.e 4:ℝ)-1)*D.a := by nlinarith
  have h₂ : (D.e 5:ℝ) < D.e 4*D.a := by nlinarith
  have hn : D.e 5 ≠ 0 := by
    intro hz
    have hh := D.q_end
    rw [hd,show 5=4+1 from rfl,q,hz,Int.cast_zero,zero_sub,neg_eq_zero] at hh
    exact mul_ne_zero ha.1.ne' (D.q_nonzero (by omega)) hh
  have hx : -1 ≤ (D.e 4:ℝ) ∧ (D.e 4:ℝ) ≤ 2 := by exact_mod_cast he
  have hu : (-2:ℝ) < D.e 5 ∧ (D.e 5:ℝ) < 2 := by constructor <;> nlinarith
  norm_cast at hu
  have h₃ : D.e 4 ≠ -1 := by
    intro hw
    have hneg : (D.e 5:ℝ) < 0 := by rw [hw,Int.cast_neg,Int.cast_one] at h₂;linarith
    norm_cast at hneg
    rw [hw,show D.e 5 = -1 by omega] at h
    simp only [q,D.coeffs.1,D.coeffs.2.1,D.coeffs.2.2,Int.cast_one,Int.cast_neg] at h
    exact mul_ne_zero (sub_ne_zero.mpr ha.2.ne) D.no_quartic (by linarith)
  have ha' : (0:ℝ) ≤ D.e 4 := by exact_mod_cast (by omega : 0 ≤ D.e 4)
  have hb' : (-1:ℝ) < D.e 5 := by nlinarith
  norm_cast at hb'
  have hc' : 1 < (D.e 4:ℝ) := by
    rw [show D.e 5 = 1 by omega,Int.cast_one] at h₂
    nlinarith
  norm_cast at hc'
  omega

theorem quintic (ht : D.t < D.s) (hd : D.d=5) (hq : D.U.card=4) :
    1/2 < D.a ∧ D.a < 3/5 := by
  obtain ⟨h₄,h₅⟩ := D.quintic_coeff ht hd hq
  have h := D.e5_eq hd
  have ha := D.wt
  rw [h₄,h₅,Int.cast_one,Int.cast_ofNat] at h
  have hl : 1/2 < D.a := by nlinarith [mul_pos ha.1 (mul_pos ha.1 D.q_three.1)]
  refine ⟨hl,?_⟩
  by_contra! hh
  simp only [q,D.coeffs.1,D.coeffs.2.1,D.coeffs.2.2,Int.cast_one] at h
  have hx : 0 < D.a^4-2/5*D.a^3+19/25*D.a^2-68/125*D.a+1046/625 := by
    have h₁ := mul_nonneg (show 0 ≤ D.a-2/5 by linarith) (pow_nonneg ha.1.le 3)
    nlinarith
  linarith [mul_nonneg (sub_nonneg.mpr hh) hx.le]

end Table
end LightLabel
