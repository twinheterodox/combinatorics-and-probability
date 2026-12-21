module

public import LightLabel.Extra

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem sg_short (i : ℤ) (n : ℕ) (hn : n ≤ D.d) (hi : i < ↑n*D.t) :
    D.Sg i = ∑ j ∈ range n, D.e (j+1)*D.P j i := by
  unfold Sg sigma
  symm
  refine sum_subset (range_mono hn) ?_
  intro j hj he
  have hge : (↑n:ℤ) ≤ j := by simp only [mem_range] at he; omega
  have hl := hi.trans_le (mul_le_mul_of_nonneg_right hge D.tpos.le)
  change D.e _*D.P j i = 0
  rw [D.vanish (mem_range.mp hj) hl,mul_zero]

theorem b_short (i : ℤ) (n : ℕ) (hn : n ≤ D.d) (hi : i < ↑n*D.t) :
    D.b i = ∑ j ∈ range n, (D.P j i:ℝ)*D.q j := by
  rw [← D.eval_coords,read]
  symm
  refine sum_subset (range_mono hn) ?_
  intro j hj he
  have hge : (↑n:ℤ) ≤ j := by simp only [mem_range] at he; omega
  have hl := hi.trans_le (mul_le_mul_of_nonneg_right hge D.tpos.le)
  change (D.P j i:ℝ)*D.q j = 0
  rw [D.vanish (mem_range.mp hj) hl,Int.cast_zero,zero_mul]

theorem early {i : ℤ} (hi : i < D.t) : (D.P 0 i:ℝ) = D.b i := by
  have := D.two_le
  simpa [q] using (D.b_short i 1 (by omega) (by simpa using hi)).symm

theorem early_digit {i : ℤ} (hi : i < D.t) : D.P 0 i = 0 ∨ D.P 0 i = 1 := by
  have h := D.bounds i
  rw [← D.early hi] at h
  norm_cast at h
  omega

theorem early_pair (he : D.e 1 = 1) {i : ℤ} (hi : i < 2*D.t) :
    D.b i = D.P 0 i+(1-D.a)*D.P 1 i := by
  rw [D.b_short i 2 D.two_le (by norm_cast)]
  simp [sum_range_succ,q,he,mul_comm]

theorem early_sg (he : D.e 1 = 1) {i : ℤ} (hi : i < 2*D.t) :
    D.Sg i = D.P 0 i+D.e 2*D.P 1 i := by
  rw [D.sg_short i 2 D.two_le (by norm_cast)]
  simp [sum_range_succ,he]

theorem sg_t (he : D.e 1 = 1) : D.Sg D.t = D.e 2 := by
  have := D.tpos
  have hd := D.two_le
  have h := D.early_pair he (i:=D.t) (by omega)
  have hx : D.P 1 D.t = 1 := by simpa using D.multAt 1 (by omega)
  rw [D.middle,hx,Int.cast_one,mul_one] at h
  have hz : (D.P 0 D.t:ℝ) = 0 := by linarith
  norm_cast at hz
  rw [D.early_sg he (by omega),hz,hx,mul_one,zero_add]

theorem sg_zero {i : ℤ} (h : D.b i = 0) : D.Sg i = 0 := by
  unfold Sg sigma
  refine sum_eq_zero fun j hj ↦ ?_
  change D.e _*D.P j i = 0
  rw [D.P_zero h (mem_range.mp hj),mul_zero]

theorem mult_bit (j : ℕ) (hj : j < D.d) : D.bit (↑j*D.t) = 1 := by
  simpa using D.ones hj D.zero

theorem row_shift (f : ℤ → ℤ) (i : ℤ) :
    (∑ u ∈ D.U, f (i+u)) = ∑ u ∈ D.U, f (D.m+i-u) := by
  refine sum_bij' (fun u _ ↦ D.m-u) (fun u _ ↦ D.m-u)
    (fun u hu ↦ D.symmetry _ hu) (fun u hu ↦ D.symmetry _ hu)
    (fun u _ ↦ sub_sub_cancel _ _) (fun u _ ↦ sub_sub_cancel _ _) ?_
  intro u hu
  rw [show D.m+i-(D.m-u)=i+u by omega]

end Table

end LightLabel
