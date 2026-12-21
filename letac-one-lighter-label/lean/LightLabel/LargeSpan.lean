module

public import LightLabel.Falls

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem at_gap (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) :
    D.r ∉ D.falls h ∧ D.residual (h*D.t) = 1 := by
  have ht := (D.empty_gap hs).1
  have hd := (D.empty_gap hs).2.2
  have hh := hb.big
  have hp := D.r_pos
  have hy : h*D.t-D.delta < D.t+2*D.r := by
    have := D.split
    unfold delta
    linarith [D.wide hs hb,mul_lt_mul_of_pos_left hs (show (0:ℤ)<h-1 by omega)]
  have hsum : 0 ≤ ∑ u ∈ D.U.erase 0, D.Sg (h*D.t-u) := by
    refine sum_nonneg fun u hu ↦ ?_
    have := D.r_le (mem_erase.mp hu).2 (mem_erase.mp hu).1
    exact (D.sg_rev hs hb (by omega) (by omega)).1
  have hc := D.mult_bit h (show h < D.d by have := hb.bound;omega)
  have hj := D.neg_jump hs hb
  have he := D.residual_edge ht hb
  have hr := D.rev_pos hs hb (i:=h*D.t-D.delta) (by omega) hy
  have hx := D.Z_eq (h*D.t)
  have hz : D.Z (D.t+h*D.t) ≤ 0 := by
    rw [Z,show D.t+h*D.t=↑(h+1)*D.t by push_cast;ring,D.mult_bit _ hb.bound]
    have := D.J_binary (↑(h+1)*D.t)
    omega
  unfold residual at *
  refine ⟨?_,by omega⟩
  intro h'
  have hn := (mem_filter.mp h').2
  rw [change,index,add_sub_cancel_right] at hn
  omega

theorem large_fall (hs : D.t < D.r) {h : ℕ} (hb : D.Break h)
    {u : ℤ} (hu : u ∈ D.falls h) (hn : u ≠ 0) (hl : ((h:ℤ)-2)*D.r ≤ u) :
    1/2 < D.b (D.index h-u) := by
  have h₁ := (mem_filter.mp hu).1
  have h₂ : u ≠ D.r := fun he ↦ (D.at_gap hs hb).1 (he ▸ hu)
  have h₃ := D.next_two h₁ hn h₂
  have hr := D.r_pos
  have hh := hb.big
  have hi : D.index h-u < h*D.t := by unfold index;omega
  have hi' : D.index h-u < D.t+2*D.r := by
    unfold index
    linarith [mul_lt_mul_of_pos_left hs (show (0:ℤ)<h-1 by omega)]
  have := (D.empty_gap hs).2.2
  have hh' := (D.sg_rev hs hb hi (by omega)).2 (mem_filter.mp hu).2
  refine (D.filled hs hb hi.le hi' ?_).2
  rw [D.residual_eq (D.empty_gap hs).1 hb hi]
  omega

theorem more_than_three (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) : 4 ≤ (h:ℤ) := by
  by_contra! hh
  have hh' := hb.big
  have he : h=3 := by omega
  subst h
  have hr := D.r_pos
  have hfull := (D.filled hs hb (i:=↑(3:ℕ)*D.t) le_rfl (by norm_cast;omega)
    (by rw [(D.at_gap hs hb).2];omega)).2
  have hl : D.falls 3 ⊆ {0} := by
    intro u hu
    rw [mem_singleton]
    by_contra hn
    have hne : u ≠ D.r := fun he ↦ (D.at_gap hs hb).1 (he ▸ hu)
    have hm := (mem_filter.mp hu).1
    have := D.next_two hm hn hne
    have h₁ := D.large_fall hs hb hu hn (by norm_num;omega)
    exact hne (D.lone_heavy hm D.r_mem h₁ (by rw [index,add_sub_cancel_right];exact hfull))
  have := card_le_card hl
  rw [card_singleton] at this
  have := D.many_falls hs hb
  omega

end Table
end LightLabel
