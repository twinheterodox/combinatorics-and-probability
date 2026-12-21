module

public import LightLabel.FirstGap

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem U_small (f : Poly) (hf : Low f) (i : ℤ) (hi : i < D.r) :
    (D.Ux*f).coeff i = f.coeff i := by
  rw [Ux,pattern_mul]
  exact D.binary_rows _ hi hf

theorem U_gap (f : Poly) (hf : Low f) :
    (D.Ux*f).coeff D.r = f.coeff D.r + f.coeff 0 := by
  rw [Ux,pattern_mul,← add_sum_erase _ _ D.zero,sub_zero,
    sum_eq_single_of_mem D.r (mem_erase.mpr ⟨D.r_pos.ne',D.r_mem⟩),sub_self]
  intro i hi he
  have := D.r_le (mem_erase.mp hi).2 (mem_erase.mp hi).1
  exact hf _ (by omega)

theorem R_gap {j : ℕ} (hj : j < D.d) : (D.R j).coeff D.r = -(j:ℤ) := by
  induction j with
  | zero =>
    have hz := D.before_r 0
    simp only [Nat.cast_zero,zero_mul,sub_zero] at hz
    rw [R,pow_zero,one_mul,D.p_at hj,D.P_zero hz hj,Nat.cast_zero,neg_zero]
  | succ j ih =>
    have h := ih (by omega)
    rw [← D.R_step hj,D.U_gap _ (D.R_low hj),D.R_zero _ hj] at h
    omega

theorem R_small {j : ℕ} (hj : j < D.d) (i : ℤ) (hi : i < D.r) :
    (D.R j).coeff i = D.P 0 i := by
  induction j with
  | zero => rw [R,pow_zero,one_mul,D.p_at hj]
  | succ j ih =>
    rw [← D.U_small _ (D.R_low hj) i hi,D.R_step hj]
    exact ih (by omega)

theorem R_before {j : ℕ} (hj : j < D.d) (l : ℕ) (hl : 0 < l) :
    (D.R j).coeff (D.r-(l:ℤ)*D.t) = 0 := by
  rw [D.R_small hj _ (sub_lt_self _ (mul_pos (by omega) D.tpos))]
  exact D.P_zero (D.before_r l) (by omega)

theorem R_J (ht : D.t < D.s) {j : ℕ} (hj : j < D.d) (i : ℤ) (hi : i < D.r) :
    (D.R j).coeff i = D.J.coeff i := by
  have he := hi.trans (D.r_lt_s ht)
  have hu : D.starU = D.Ux := by
    rw [D.flip_pattern,Ux,Ux]
    congr 1
    ext u
    rw [D.flipped]
    exact ⟨fun h ↦ by simpa using D.symmetry _ h,D.symmetry _⟩
  rw [D.J_early _ he,hu,show D.Ux^D.d*D.H=D.Ux*D.R 0 by
    rw [D.R_H _ (by omega),Nat.sub_zero,← mul_assoc,← pow_succ',
      Nat.sub_add_cancel (by omega)]]
  rw [D.U_small _ (D.R_low (by omega)) _ hi,D.R_small hj _ hi,
    D.R_small (by omega) _ hi]

theorem R_nonneg (ht : D.t < D.s) {j : ℕ} (hj : j < D.d) (i : ℤ) (hi : i < D.r) :
    0 ≤ (D.R j).coeff i := by
  rw [D.R_J ht hj i hi]
  rcases D.J_binary i with h|h <;> omega

end Table

end LightLabel
