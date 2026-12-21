module

public import LightLabel.Descent

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem signs (ht : D.t < D.s) (u : ℤ) (hu : u ∈ D.U) (hp : 0 < u) :
    0 ≤ D.Sg (2*D.t-u) ∧ 0 ≤ D.P 1 (2*D.t-D.delta-u) := by
  have hm := D.split
  have hd : D.delta = D.s-D.t := rfl
  have hr := (D.second ht).2.2 _ (D.symmetry u hu)
  rw [D.K_pair ht (by omega),show D.m-u-D.delta=2*D.t-u by omega] at hr
  have he := D.trace ht
  have hi : 2*D.t-u < 2*D.t := by omega
  have hl := D.descent ht _ hi hr.le
  have hl' : (0:ℝ) ≤ D.P 1 (2*D.t-u) := by exact_mod_cast hl
  constructor
  · have : (0:ℝ) ≤ D.Sg (2*D.t-u) := by
      rw [D.pair_sigma he (D.second ht).1 hi]
      exact add_nonneg (D.bounds _).1 (mul_nonneg D.wt.1.le hl')
    exact_mod_cast this
  · have hc := D.cap (2*D.t)
    rw [show 2*D.t-D.t=D.t by omega,D.middle] at hc
    have hlt : (D.P 0 (2*D.t-u):ℝ) < 1 := by
      have hh := D.term hu (2*D.t)
      rw [D.early_pair he hi] at hh
      linarith [mul_pos D.wt.1 (sub_pos.mpr D.wt.2),mul_nonneg (sub_nonneg.mpr D.wt.2.le) hl']
    norm_cast at hlt
    rw [show 2*D.t-D.delta-u=2*D.t-u-D.delta by omega]
    omega

theorem lead_le (f : ℤ → ℤ) (i : ℤ) (hf : ∀ u ∈ D.U, 0 < u → 0 ≤ f (i-u)) :
    f i ≤ ∑ u ∈ D.U, f (i-u) := by
  rw [← add_sum_erase D.U _ D.zero,sub_zero]
  refine le_add_of_nonneg_right (sum_nonneg fun u hu ↦ ?_)
  obtain ⟨hne,h⟩ := mem_erase.mp hu
  exact hf u h (lt_of_le_of_ne (D.first _ h) hne.symm)

theorem x_pos (ht : D.t < D.s) : 0 ≤ D.P 0 (2*D.t-D.delta) := by
  have hd := D.two_le
  have hp : 0 < D.delta := sub_pos.mpr ht
  have hl := D.lead_le (D.P 1) (2*D.t-D.delta) fun u hu h ↦ (D.signs ht u hu h).2
  rw [D.step _ 0 (by omega),show 2*D.t-D.delta-D.t=D.t-D.delta by omega,
    (D.second ht).2.1] at hl
  have hl' : (D.P 1 (2*D.t-D.delta):ℝ) ≤ 0 := by exact_mod_cast hl
  have h := (D.bounds (2*D.t-D.delta)).1
  rw [D.early_pair (D.trace ht) (by omega)] at h
  have : (0:ℝ) ≤ D.P 0 (2*D.t-D.delta) := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr D.wt.2.le) hl']
  exact_mod_cast this

theorem sum_sg (ht : D.t < D.s) : (∑ u ∈ D.U, D.Sg (2*D.t-u)) = D.e 3 := by
  have hd := D.four_le ht
  have hp := D.tpos
  have he := D.trace ht
  have he' := (D.second ht).1
  have h (u : ℤ) (hu : u ∈ D.U) : D.Sg (2*D.t-u) =
      D.P 0 (2*D.t-u)+D.P 1 (2*D.t-u)+D.e 3*D.P 2 (2*D.t-u) := by
    have := D.first _ hu
    rw [D.sg_short _ 3 (by omega) (by norm_cast; omega)]
    simp [sum_range_succ,he,he']
  have hc : D.bit (2*D.t) = 1 := by simpa using D.mult_bit 2 (by omega)
  have hx : D.P 1 D.t = 1 := by simpa using D.multAt 1 (by omega)
  have hz := D.early_sg he (i:=D.t) (by omega)
  rw [D.sg_t he,hx,mul_one] at hz
  rw [sum_congr rfl h,sum_add_distrib,sum_add_distrib,← mul_sum,D.first_eq,
    D.step _ 0 (by omega),D.step _ 1 (by omega),show 2*D.t-D.t=D.t by omega,
    hc,D.sg_t he,he',hx,mul_one]
  omega

end Table
end LightLabel
