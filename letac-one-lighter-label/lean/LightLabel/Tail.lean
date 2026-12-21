module

public import LightLabel.Equation

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def yb (w : ℤ) := ∑ u ∈ D.back, D.P 0 (w-u)

theorem yb_left {w : ℤ} (hw : w ≤ 2*D.t) :
    (D.Y*D.sg).coeff w = D.yb w := by
  rw [Y,pattern_mul]
  exact sum_congr rfl fun u hu => D.left_short (by have := (mem_filter.mp hu).2;omega)

theorem yb_right (ht : D.t < D.s) {w : ℤ} (hw : w ≤ 2*D.t) :
    (D.Y*D.V D.s).coeff w = D.yb w := by
  rw [Y,pattern_mul]
  exact sum_congr rfl fun u hu => D.right_short (by have := (mem_filter.mp hu).2;omega)

theorem yb_le {w : ℤ} (hw : w ≤ 2*D.t) :
    0 ≤ D.yb w ∧ D.yb w ≤ D.bit w ∧ (D.yb w = 1 → D.b (w-D.t) = 0) := by
  have he : (D.yb w:ℝ) = ∑ u ∈ D.back, D.b (w-u) := by
    rw [yb,Int.cast_sum]
    exact sum_congr rfl fun u hu => D.early (by have := (mem_filter.mp hu).2;omega)
  have hp : 0 ≤ (D.yb w:ℝ) := he.symm ▸ sum_nonneg (fun _ _ => (D.bounds _).1)
  have hl : (D.yb w:ℝ) ≤ D.row w := by
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => (D.bounds _).1
  have hc : (D.bit w:ℝ) = D.row w+D.a*D.b (w-D.t) := D.bit_val w
  have hn := mul_nonneg D.wt.1.le (D.bounds (w-D.t)).1
  refine ⟨by exact_mod_cast hp,by exact_mod_cast (show (D.yb w:ℝ) ≤ D.bit w by linarith),?_⟩
  intro hz
  rw [hz,Int.cast_one] at hl
  exact (mul_eq_zero.mp (show D.a*D.b (w-D.t) = 0 by linarith [D.cap w])).resolve_left D.wt.1.ne'

theorem j_low (ht : D.t < D.s) {w : ℤ} (hw : w < 2*D.t) :
    D.J.coeff w = D.bit w-D.P 0 (w-D.t)+D.P 0 (w-D.s) := by
  have h := D.K_eq w
  have hl := D.left_short (i:=w-D.t) (by omega)
  rw [D.sg_at] at hl
  rw [D.K_first D.coeffs.1 (by omega),hl] at h
  omega

theorem yb_full (ht : D.t < D.s) {w : ℤ} (hw : w < 2*D.t) (hy : D.yb w = 1) :
    D.J.coeff w = 1 ∧ D.P 0 (w-D.s) = 0 := by
  obtain ⟨_,hl,hf⟩ := D.yb_le hw.le
  have hd := D.two_le
  have hp := D.P_zero (hf hy) (j:=0) (by omega)
  have he := D.j_low ht hw
  have := D.bit_cases w
  have := D.J_binary w
  have := D.early_digit (i:=w-D.s) (by omega)
  omega

theorem yb_le_j (ht : D.t < D.s) {w : ℤ} (hw : w < 2*D.t) :
    0 ≤ D.yb w ∧ D.yb w ≤ D.J.coeff w := by
  have := D.bit_cases w
  have := D.yb_le hw.le
  have := D.J_binary w
  by_cases hy : D.yb w = 1
  · have := D.yb_full ht hw hy;omega
  · omega

theorem j_edge (ht : D.t < D.s) :
    (D.V D.s).coeff D.t = 0 ∧ D.J.coeff (2*D.t) = 0 ∧ D.yb (2*D.t) = 0 := by
  have hd := D.deg_five
  have hp := D.tpos
  have hc : D.bit (2*D.t) = 1 := by simpa using D.mult_bit 2 (by omega)
  have he : D.P 1 D.t = 1 := by simpa using D.multAt 1 (by omega)
  have hx := D.early_pair D.coeffs.1 (i:=D.t) (by omega)
  rw [D.middle,he,Int.cast_one] at hx
  have hz : D.P 0 D.t = 0 := by exact_mod_cast (show (D.P 0 D.t:ℝ) = 0 by linarith)
  have hk := D.K_eq (2*D.t)
  rw [D.K_first D.coeffs.1 (by omega),
    show 2*D.t-D.s=D.t-D.delta by unfold delta;omega,(D.second ht).2.1,hc,
    show 2*D.t-D.t=D.t by ring,D.sg_t D.coeffs.1,D.coeffs.2.1] at hk
  rw [D.right_short ht,hz]
  obtain ⟨hl,hu,hf⟩ := D.yb_le (w:=2*D.t) le_rfl
  have hn : D.yb (2*D.t) ≠ 1 := by
    intro hh
    have := hf hh
    rw [show 2*D.t-D.t=D.t by ring,D.middle] at this
    linarith [D.wt.2]
  omega
end Table
end LightLabel
