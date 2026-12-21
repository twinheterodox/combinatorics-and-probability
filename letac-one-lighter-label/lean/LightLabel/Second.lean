module

public import LightLabel.Early

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem K_at_le (ht : D.t < D.s) (u : ℤ) (hu : u ∈ D.U) :
    D.K (D.t+u) ≤ 0 := by
  have he := D.trace ht
  have hs := D.spos
  by_cases hz : u = 0
  · rw [hz,add_zero,D.K_first he (by omega),
      D.vanish (j:=0) (by have := D.two_le; omega) (by simpa using ht)]
  have h : D.b u = 0 := by simpa using D.diff D.zero hu (Ne.symm hz)
  have hc : D.bit (D.t+u) = 1 := by simpa using D.ones (j:=1) (by have := D.two_le; omega) hu
  rw [D.K_eq,hc,add_sub_cancel_left,D.sg_zero h]
  have := D.J_binary (D.t+u)
  omega

theorem sum_K_one (ht : D.t < D.s) :
    (∑ u ∈ D.U, D.K (D.t+u)) =
      1-D.e 2+D.e 2*D.P 0 (D.t-D.delta) := by
  have hd := D.three_le ht
  have hs := D.split
  have hh := D.trace ht
  have hy : D.delta = D.s-D.t := rfl
  rw [D.row_shift]
  have h (u : ℤ) (hu : u ∈ D.U) :
      D.K (D.m+D.t-u) = D.P 0 (2*D.t-u)+D.e 2*D.P 1 (2*D.t-D.delta-u) := by
    have := D.first u hu
    rw [D.K_second hh (by omega),show D.m+D.t-u-D.s = 2*D.t-u by omega,
      show 2*D.t-u-D.delta = 2*D.t-D.delta-u by omega]
  rw [sum_congr rfl h,sum_add_distrib,← mul_sum,D.first_eq,
    D.step _ 0 (by omega),show 2*D.t-D.t=D.t by omega,D.sg_t hh,
    show 2*D.t-D.delta-D.t=D.t-D.delta by omega]
  have hc : D.bit (2*D.t) = 1 := by simpa using D.mult_bit 2 (by omega)
  rw [hc]

theorem second (ht : D.t < D.s) :
    D.e 2 = 1 ∧ D.P 0 (D.t-D.delta) = 0 ∧ ∀ u ∈ D.U, D.K (D.t+u) = 0 := by
  have hd := D.three_le ht
  have hneg := sum_nonpos (s:=D.U) (D.K_at_le ht)
  have ht' : 0 < D.delta := sub_pos.mpr ht
  rw [D.sum_K_one ht] at hneg
  have hz := (D.early_digit (i:=D.t-D.delta) (by omega)).resolve_right (by
    intro e; rw [e,mul_one] at hneg; omega)
  rw [hz,mul_zero] at hneg
  have hc : D.bit (2*D.t) = 1 := by simpa using D.mult_bit 2 (by omega)
  have hk := D.K_eq (2*D.t)
  rw [D.K_first (D.trace ht) (by omega),
    show 2*D.t-D.s=D.t-D.delta by unfold delta; omega,
    hz,hc,show 2*D.t-D.t=D.t by omega,D.sg_t (D.trace ht)] at hk
  have := D.J_binary (2*D.t)
  have he : D.e 2 = 1 := by omega
  refine ⟨he,hz,?_⟩
  apply (sum_eq_zero_iff_of_nonpos (D.K_at_le ht)).mp
  rw [D.sum_K_one ht,he,hz]
  norm_num

theorem four_le (ht : D.t < D.s) : 4 ≤ D.d := by
  obtain ⟨k,hk,hn,_⟩ := D.differs 1 (.inr rfl)
  have := D.trace ht
  have := (D.second ht).1
  rcases k with _|(_|k) <;> first | contradiction | omega

end Table

end LightLabel
