module

public import LightLabel.Signs

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem sg_light (ht : D.t < D.s) {i : ℤ} (hi : D.b i = D.a) : D.Sg i = 0 := by
  have h : D.read (D.coords i) = D.read (scalar 1-D.coords D.t) := by
    rw [D.read_sub,D.eval_coords,D.eval_coords,D.read_scalar,D.middle,hi,Int.cast_one]
    ring
  have h' : D.Sg i = D.sigma (scalar 1)-D.Sg D.t := by
    unfold Sg sigma
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [D.unique h _ (mem_range.mp hj),Pi.sub_apply,mul_sub]
  rw [h',D.sg_t (D.trace ht),(D.second ht).1]
  have hd := D.two_le
  simp [sigma,scalar,show 0 < D.d by omega,D.trace ht]

theorem K_at_two (ht : D.t < D.s) (u : ℤ) (hu : u ∈ D.U) :
    D.K (2*D.t+u) ≤ 0 := by
  have hd := D.four_le ht
  by_cases hz : u = 0
  · rw [hz,add_zero,D.K_first (D.trace ht) (by omega),
      show 2*D.t-D.s=D.t-D.delta by unfold delta; omega,(D.second ht).2.1]
  have hp := D.first _ hu
  have ha : D.b (D.t+u)=D.a ∨ D.b (D.t+u)=0 := by
    have h := chain (D.dice D.symmetry) 0 u D.zero hu (by omega)
    by_cases h' : nextUnit (D.dice D.symmetry) 0 u
    · exact .inl (by simpa [dice] using h.1 h')
    · exact .inr (by simpa [dice] using h.2 h')
  have hc : D.bit (2*D.t+u) = 1 := by simpa using D.ones (j:=2) (by omega) hu
  rw [D.K_eq,hc,show 2*D.t+u-D.t = D.t+u by omega,ha.elim (D.sg_light ht) (D.sg_zero)]
  have := D.J_binary (2*D.t+u)
  omega

theorem sum_K_two (ht : D.t < D.s) :
    (∑ u ∈ D.U, D.K (2*D.t+u)) =
      1-D.Sg (2*D.t)+D.P 0 (2*D.t-D.delta)+D.e 3*D.P 1 (2*D.t-2*D.delta) := by
  have hd := D.four_le ht
  have hs := D.split
  rw [D.row_shift]
  have h (u : ℤ) (hu : u ∈ D.U) :
      D.K (D.m+2*D.t-u) = D.P 0 (3*D.t-u)+D.P 1 (3*D.t-D.delta-u)+
        D.e 3*D.P 2 (3*D.t-2*D.delta-u) := by
    have := D.first u hu
    rw [D.K_third (D.trace ht) (D.second ht).1 (by omega) (by omega),
      show D.m+2*D.t-u-D.s = 3*D.t-u by omega,
      show 3*D.t-u-D.delta = 3*D.t-D.delta-u by omega,
      show 3*D.t-u-2*D.delta = 3*D.t-2*D.delta-u by omega]
  have hc : D.bit (3*D.t) = 1 := by simpa using D.mult_bit 3 (by omega)
  rw [sum_congr rfl h,sum_add_distrib,sum_add_distrib,← mul_sum,D.first_eq,
    D.step _ 0 (by omega),D.step _ 1 (by omega),hc,
    show 3*D.t-D.t=2*D.t by omega,show 3*D.t-D.delta-D.t=2*D.t-D.delta by omega,
    show 3*D.t-2*D.delta-D.t=2*D.t-2*D.delta by omega]

theorem third_bounds (ht : D.t < D.s) :
    1 ≤ D.e 3 ∧ D.P 1 (2*D.t-2*D.delta) ≤ 0 := by
  have hd := D.four_le ht
  have hm := D.split
  have hb : 0 < D.b (2*D.t) := by simpa using D.multiples (j:=2) (by omega)
  have hl := D.pair_le ht (by omega : 2*D.t ≤ D.m) hb
  rw [show 2*D.t-D.delta-D.delta=2*D.t-2*D.delta by omega] at hl
  have hsg := D.lead_le D.Sg (2*D.t) fun u hu h ↦ (D.signs ht u hu h).1
  rw [D.sum_sg ht] at hsg
  have hn := sum_nonpos (s:=D.U) (D.K_at_two ht)
  rw [D.sum_K_two ht] at hn
  have hx := D.x_pos ht
  have he : 1 ≤ D.e 3 := by
    by_contra! h
    have := mul_nonneg_of_nonpos_of_nonpos (by omega : D.e 3 ≤ 0)
      (by omega : D.P 1 (2*D.t-2*D.delta) ≤ 0)
    omega
  refine ⟨he,?_⟩
  by_contra! h
  have := le_mul_of_one_le_right (by omega : 0 ≤ D.e 3)
    (by omega : 1 ≤ D.P 1 (2*D.t-2*D.delta))
  omega

end Table
end LightLabel
