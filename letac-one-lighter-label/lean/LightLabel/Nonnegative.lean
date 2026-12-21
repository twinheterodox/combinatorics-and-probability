module

public import LightLabel.Force

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem p_zero_le (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) {i : ℤ}
    (hi : i < h*D.t) (hr : i < D.t+D.r) : D.P 0 i ≤ D.Sg i := by
  have haux {j : ℤ} (hj : j < D.t) : D.P 0 j = D.Sg j := by
    have := D.two_le
    rw [D.sg_short _ 1 (by omega) (by simpa using hj),sum_range_one,Nat.zero_add,
      D.trace (D.empty_gap hs).1,one_mul]
  have he : (∑ u ∈ D.U.erase 0, D.P 0 (i-u)) =
      ∑ u ∈ D.U.erase 0, D.Sg (i-u) := by
    refine sum_congr rfl fun u hu ↦ haux ?_
    have := D.r_le (mem_erase.mp hu).2 (mem_erase.mp hu).1
    omega
  have hf := D.first_eq i
  rw [← add_sum_erase D.U _ D.zero,sub_zero,he] at hf
  have hc := D.residual_eq (D.empty_gap hs).1 hb hi
  have := D.tpos
  have := D.r_pos
  have := D.sg_nonneg hs hb (i:=i-D.t) (by omega) (by omega)
  unfold residual at hc
  omega

theorem p_zero_pos (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) {i : ℤ}
    (hi : i < h*D.t) (hr : i < D.t+2*D.r) : 0 ≤ D.P 0 i := by
  have hle : (∑ u ∈ D.U.erase 0, D.P 0 (i-u)) ≤
      ∑ u ∈ D.U.erase 0, D.Sg (i-u) := by
    refine sum_le_sum fun u hu ↦ ?_
    have := D.r_le (mem_erase.mp hu).2 (mem_erase.mp hu).1
    have := D.r_pos
    exact D.p_zero_le hs hb (by omega) (by omega)
  have hf := D.first_eq i
  rw [← add_sum_erase D.U _ D.zero,sub_zero] at hf
  have hc := D.residual_eq (D.empty_gap hs).1 hb hi
  have := D.sg_mono hs hb hi hr
  unfold residual at hc
  omega

theorem rev_pos (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) {i : ℤ}
    (hi : i < h*D.t) (hr : i < D.t+2*D.r) : 0 ≤ D.rev i := by
  obtain ⟨ht,h₂,h₃⟩ := D.empty_gap hs
  have hd := D.two_le
  rw [rev,D.V_s_coeff,D.K_second (D.trace ht) (by omega),add_sub_cancel_left,
    (D.second ht).1,one_mul]
  refine add_nonneg (D.p_zero_pos hs hb hi hr) ?_
  rw [← D.p_at (j:=1) (by omega),D.p_R,pow_one,shift_coeff]
  exact D.R_nonneg ht (by omega) _ (by omega)

theorem positive_change {i : ℤ} (hz : 0 < D.Z (D.t+i)) :
    D.rev (i-D.delta) = 1 := by
  have hl := D.J_binary (D.t+i)
  have hc := D.bit_cases (D.t+i)
  have h := hz
  unfold Z at h
  have hb : D.b i = 0 := by
    rcases (D.bounds i).1.eq_or_lt with he|he
    · exact he.symm
    have := D.lit he
    omega
  rw [D.Z_eq,D.sg_zero hb,sub_zero] at hz
  have he := D.Z_eq i
  rw [Z,D.sg_zero hb,sub_zero] at he
  omega

theorem sg_rev (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) {i : ℤ}
    (hi : i < h*D.t) (hr : i-D.delta < D.t+2*D.r) :
    0 ≤ D.Sg i ∧ (D.Z (D.t+i) < 0 → 1 ≤ D.Sg i) := by
  have := (D.empty_gap hs).2.2
  have := D.r_pos
  have hp := D.rev_pos hs hb (i:=i-D.delta) (by omega) hr
  have he := D.Z_eq i
  by_cases hz : 0 < D.Z (D.t+i)
  · have := D.positive_change hz
    have := D.J_binary (D.t+i)
    have := D.bit_cases (D.t+i)
    unfold Z at *
    omega
  omega

end Table
end LightLabel
