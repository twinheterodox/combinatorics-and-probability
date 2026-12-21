module

public import LightLabel.Gaps

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem clear_row {i : ℤ} (hf : ∀ u ∈ D.U, u ≠ 0 → D.b (i-u) = 0) :
    D.c i = D.b i+D.a*D.b (i-D.t) := by
  rw [c,total,sum_eq_single_of_mem 0 D.zero,sub_zero]
  exact hf

theorem exhausted {i : ℤ} (h : D.b i+D.a*D.b (i-D.t) = 1)
    {u : ℤ} (hu : u ∈ D.U) (hne : u ≠ 0) : D.b (i-u) = 0 := by
  have ht := D.two D.zero hu hne.symm i
  rw [sub_zero] at ht
  linarith [D.cap i,(D.bounds (i-u)).1]

theorem integral_row {i : ℤ} (hi : i < D.t+D.r) (hz : D.b (i-D.t) = 0)
    (hp : 0 < D.b i) : D.b i = 1 := by
  have he := D.clear_row (i:=i) (by
    intro u hu hn
    have hr := D.r_le hu hn
    have h := (D.two D.zero hu hn.symm i).trans (D.capRow _)
    rw [sub_zero] at h
    rcases (D.bounds (i-u)).1.eq_or_lt with hh|hh
    · exact hh.symm
    · rw [D.below _ (by omega) hh] at h
      linarith)
  rw [hz,mul_zero,add_zero] at he
  exact (he ▸ D.digits i : D.b i = 0 ∨ D.b i = 1).resolve_left hp.ne'

theorem twice (ht : D.t < 2*D.r) :
    D.b (2*D.t) = 1-D.a+D.a^2 := by
  have hz : D.b (D.t-D.r) = 0 := by
    apply D.exhausted _ D.r_mem D.r_pos.ne'
    rw [D.middle,sub_self,D.start]
    ring
  have hc := D.cap (2*D.t)
  rw [show 2*D.t-D.t=D.t by omega,D.middle] at hc
  have he := D.clear_row (i:=2*D.t) (by
    intro u hu hn
    rcases (D.bounds (2*D.t-u)).1.eq_or_lt with h|h
    · exact h.symm
    have hl : D.b (2*D.t-u) = 1 := by
      by_cases hr : u = D.r
      · subst u
        exact D.integral_row (by omega) (by rwa [show 2*D.t-D.r-D.t=D.t-D.r by omega]) h
      have := D.next_two hu hn hr
      exact D.below _ (by omega) h
    linarith [D.term hu (2*D.t),mul_pos D.wt.1 (sub_pos.mpr D.wt.2)])
  have hl := D.lit (i:=D.t) (by rw [D.middle]; exact sub_pos.mpr D.wt.2)
  rw [← two_mul] at hl
  rw [← D.bit_val,hl,Int.cast_one,show 2*D.t-D.t=D.t by omega,D.middle] at he
  linarith

theorem half (ht : D.t < 2*D.r) : D.a < 1/2 := by
  have h := D.cap (2*D.t+D.r)
  have h' := D.term D.r_mem (2*D.t+D.r)
  rw [add_sub_cancel_right,D.twice ht] at h'
  rw [show 2*D.t+D.r-D.t=D.t+D.r by omega,D.first_light] at h
  by_contra! ha
  have hh : 1 < D.a+D.a := lt_of_le_of_ne (by linarith) (Letac.integral_not_half D.integral).symm
  linarith [mul_pos D.wt.1 (sub_pos.mpr hh)]

end Table
end LightLabel
