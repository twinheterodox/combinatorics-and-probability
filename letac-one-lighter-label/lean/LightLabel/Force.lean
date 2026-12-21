module

public import LightLabel.Heavy

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem positive_sample (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) {i : ℤ}
    (hi : i < h*D.t) (hr : i < D.t+2*D.r) {u : ℤ}
    (hu : u ∈ D.U) (hn : u ≠ 0) (hu' : D.Sg (i-u) ≠ 0) :
    (∑ v ∈ D.U.erase 0, D.Sg (i-v)) = 1 ∧ D.bit i = 1 := by
  have ht := D.tpos
  have hp := D.r_pos
  have aux (v : ℤ) (hv : v ∈ D.U) (hne : v ≠ 0) :=
    D.heavy_small hs hb (i-v) (by have := D.r_le hv hne;omega)
      (by have := D.r_le hv hne;omega)
  obtain ⟨hh,hb'⟩ := (aux _ hu hn).resolve_left (fun h ↦ hu' h.1)
  refine ⟨?_,?_⟩
  · rw [sum_eq_single_of_mem u (mem_erase.mpr ⟨hn,hu⟩),hh]
    intro v hv he
    obtain ⟨hne,hv'⟩ := mem_erase.mp hv
    exact ((aux v hv' hne).resolve_right fun h ↦ he (D.lone_heavy hv' hu h.2 hb')).1
  · simpa using D.full hu (i:=i-u) (by linarith)

theorem sg_nonneg (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) {i : ℤ}
    (hi : i < h*D.t) (hr : i < D.t+2*D.r) : 0 ≤ D.Sg i := by
  rw [← D.residual_eq (D.empty_gap hs).1 hb hi,residual]
  by_cases he : ∃ u ∈ D.U.erase 0, D.Sg (i-u) ≠ 0
  · obtain ⟨u,hu,hu'⟩ := he
    obtain ⟨hn,hu⟩ := mem_erase.mp hu
    obtain ⟨ha,hb'⟩ := D.positive_sample hs hb hi hr hu hn hu'
    omega
  push Not at he
  rw [sum_eq_zero he]
  have := D.bit_cases i
  omega

theorem sg_mono (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) {i : ℤ}
    (hi : i < h*D.t) (hr : i < D.t+2*D.r) : D.Sg (i-D.t) ≤ D.Sg i := by
  have ht := D.tpos
  have hf := (D.empty_gap hs).1
  have hi' : i-D.t < h*D.t := by omega
  by_cases hn : D.Sg (i-D.t) ≤ 0
  · exact hn.trans (D.sg_nonneg hs hb hi hr)
  obtain ⟨he,hp⟩ := D.filled hs hb hi'.le (by omega)
    (by rw [D.residual_eq hf hb hi'];omega)
  have hle := D.lead_le D.Sg (i-D.t) fun u hu h ↦ D.sg_nonneg hs hb (by omega) (by omega)
  rw [D.sum_Sg hf hb _ hi'] at hle
  have hbit := D.lit (i:=i-D.t) (by linarith)
  rw [add_sub_cancel] at hbit
  rw [← D.residual_eq hf hb hi,residual,sum_eq_zero,hbit]
  · have := D.bit_cases (i-D.t)
    omega
  intro u hu
  obtain ⟨hn',hu'⟩ := mem_erase.mp hu
  have hx := D.exhausted he hu' hn'
  have hr₁ := D.r_le hu' hn'
  have hc := D.small_total hs hb (i-u) (by omega) (by omega)
  rw [show i-u-D.t=i-D.t-u by omega,hx,mul_zero,add_zero] at hc
  rcases D.heavy_small hs hb (i-u) (by omega) (by omega) with hz|hz
  · exact hz.1
  rw [hz.1,Int.cast_one] at hc
  linarith [D.cap i,D.term hu' i,mul_pos D.wt.1 (by linarith : 0 < D.b (i-D.t))]

end Table
end LightLabel
