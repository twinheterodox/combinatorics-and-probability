module

public import LightLabel.SmallWeight

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

open LaurentPolynomial

theorem V_at (ht : D.t < D.s) {h : ℕ} (hb : D.Break h) {y : ℤ}
    (hy : 0 < y) (i : ℤ) (hi : i ≤ h*y) :
    (∑ u ∈ D.U, (D.V y).coeff (i-u)) = (D.Q y).coeff i +
      if i = h*y then D.jump (h-1) else 0 := by
  have hk := hb.big
  have hd := hb.bound
  rw [← pattern_mul,← sub_eq_iff_eq_add',← show D.Ux = pattern D.U from rfl,
    ← Finsupp.sub_apply,← AddMonoidAlgebra.coeff_sub,D.V_diff (D.trace ht),sum_coeff,
    sum_eq_single_of_mem (h-1) (mem_range.mpr (by omega))]
  · rw [mul_assoc,scale_coeff,T_pow,shift_coeff,show h-1+1=h by omega]
    split
    · rename_i he
      rw [he,sub_self,D.R_zero _ (by omega),mul_one]
    · rename_i he
      rw [D.R_low (by omega) _ (sub_neg.mpr (lt_of_le_of_ne hi he)),mul_zero]
  intro j hj he
  rw [mul_assoc,scale_coeff,T_pow,shift_coeff]
  rcases lt_or_gt_of_ne he with hl|hl
  · rw [hb.earlier _ hl,zero_mul]
  · have hle := mul_lt_mul_of_pos_right (by omega : (h:ℤ)<↑(j+1)) hy
    rw [D.R_low (mem_range.mp hj) _ (sub_neg.mpr (hi.trans_lt hle)),mul_zero]

def rev (i : ℤ) := (D.V D.s).coeff i

theorem rev_zero (i : ℤ) (hi : i < 0) : D.rev i = 0 := D.V_low D.spos i hi
theorem sg_neg (i : ℤ) (hi : i < 0) : D.Sg i = 0 := D.sg_zero (D.neg i hi)

theorem sum_rev (ht : D.t < D.s) {h : ℕ} (hb : D.Break h) (i : ℤ) (hi : i < h*D.t) :
    (∑ u ∈ D.U, D.rev (i-u)) = D.J.coeff i := by
  have hl := hi.trans_le (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg _))
  rw [← D.Q_s]
  unfold rev
  simpa only [ite_eq_right hl.ne,add_zero] using D.V_at ht hb D.spos i hl.le

theorem sum_Sg (ht : D.t < D.s) {h : ℕ} (hb : D.Break h) (i : ℤ) (hi : i < h*D.t) :
    (∑ u ∈ D.U, D.Sg (i-u)) = D.bit i := by
  simpa only [D.V_t,D.sg_at,D.Q_t,D.c_at,ite_eq_right hi.ne,add_zero] using
    D.V_at ht hb D.tpos i hi.le

def residual (i : ℤ) := D.bit i - ∑ u ∈ D.U.erase 0, D.Sg (i-u)

theorem residual_eq (ht : D.t < D.s) {h : ℕ} (hb : D.Break h) {i : ℤ} (hi : i < h*D.t) :
    D.residual i = D.Sg i := by
  rw [residual,← D.sum_Sg ht hb i hi,← add_sum_erase D.U _ D.zero,sub_zero,add_sub_cancel_right]

theorem residual_edge (ht : D.t < D.s) {h : ℕ} (hb : D.Break h) :
    D.residual (h*D.t) = D.Sg (h*D.t)-D.jump (h-1) := by
  have he := D.V_at ht hb D.tpos (h*D.t) le_rfl
  simp only [D.V_t,D.sg_at,D.Q_t,D.c_at,ite_true] at he
  rw [← add_sum_erase D.U _ D.zero,sub_zero] at he
  unfold residual
  omega

theorem Z_eq (i : ℤ) : D.Z (D.t+i) = D.rev (i-D.delta)-D.Sg i := by
  rw [Z,rev,D.V_s_coeff,show D.s+(i-D.delta)=D.t+i by unfold delta;omega,
    D.K_eq,add_sub_cancel_left,add_sub_cancel_right]

end Table
end LightLabel
