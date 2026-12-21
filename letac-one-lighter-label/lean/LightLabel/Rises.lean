module

public import LightLabel.Packing

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem rise_data {h : ℕ} (hb : D.Break h) {u : ℤ} (hu : u ∈ D.rises h) :
    u ∈ D.U ∧ u ≠ 0 ∧ u ≠ D.r ∧ 2*D.r ≤ u ∧ u ≤ D.offset h ∧
      D.rev (D.offset h-u) = 1 := by
  obtain ⟨hm,hp⟩ := mem_filter.mp hu
  have he := D.positive_change hp
  rw [show D.index h-u-D.delta=D.offset h-u by unfold offset;omega] at he
  have hc : D.bit (D.t+(D.index h-u)) = 0 := by
    have := D.bit_cases (D.t+(D.index h-u))
    have := D.J_binary (D.t+(D.index h-u))
    unfold change Z at hp
    omega
  have hn : u ≠ 0 := by
    intro e
    rw [e,sub_zero,show D.t+D.index h=↑(h+1)*D.t+D.r by unfold index;push_cast;ring,
      D.ones hb.bound D.r_mem] at hc
    omega
  have hn' : u ≠ D.r := by
    intro e
    rw [e,show D.t+(D.index h-D.r)=↑(h+1)*D.t by unfold index;push_cast;ring,
      D.mult_bit _ hb.bound] at hc
    omega
  refine ⟨hm,hn,hn',D.next_two hm hn hn',?_,he⟩
  by_contra! h'
  rw [D.rev_zero _ (by omega)] at he
  omega

theorem rev_pair (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) {i : ℤ}
    (hi : i < h*D.t) (hr : i < D.t+2*D.r) {u v : ℤ} (hu : u ∈ D.U) (hv : v ∈ D.U)
    (hne : u ≠ v) : D.rev (i-u)+D.rev (i-v) ≤ 1 := by
  have he : D.rev (i-u)+D.rev (i-v) ≤ ∑ w ∈ D.U, D.rev (i-w) := by
    rw [← sum_pair (f:=fun w ↦ D.rev (i-w)) hne]
    exact sum_le_sum_of_subset_of_nonneg
      (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> assumption)
      (fun w hw _ ↦ by have := D.first _ hw;exact D.rev_pos hs hb (by omega) (by omega))
  rw [D.sum_rev (D.empty_gap hs).1 hb _ hi] at he
  have := D.J_binary i
  omega

theorem off_lt (hs : D.t < D.r) (h : ℕ) : D.offset h < h*D.t := by
  have := (D.empty_gap hs).2.2
  unfold offset index
  omega

theorem off_eq (h : ℕ) : D.offset h = (h+2:ℤ)*D.t + D.r - D.m := by
  have := D.split
  unfold offset index delta
  linarith

theorem small_rises (hs : D.t < D.r) {h : ℕ} (hb : D.Break h)
    (hx : D.offset h < D.t+2*D.r) :
    1-D.J.coeff (D.offset h)+((D.rises h).card:ℤ) ≤ 1 := by
  have hle : (∑ u ∈ D.rises h, D.rev (D.offset h-u)) ≤
      ∑ u ∈ D.U, D.rev (D.offset h-u) := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun u hu _ ↦ ?_
    have := D.first _ hu
    have := D.off_lt hs h
    exact D.rev_pos hs hb (by omega) (by omega)
  have he (u : ℤ) (hu : u ∈ D.rises h) : D.rev (D.offset h-u)=1 :=
    (D.rise_data hb hu).2.2.2.2.2
  rw [sum_congr rfl he,D.sum_rev (D.empty_gap hs).1 hb _ (D.off_lt hs h),sum_const,
    nsmul_eq_mul,mul_one] at hle
  omega

theorem four_rises (hs : D.t < D.r) {h : ℕ} (hb : D.Break h)
    (hm : D.m < 4*D.r) (hx : D.offset h < 4*D.r) :
    (D.rises h).card ≤ 1 := by
  have := D.tpos
  have h₃ := D.three_r
  have ht := D.off_lt hs h
  have hp := D.r_pos
  rw [Finset.card_le_one]
  intro u hu v hv
  obtain ⟨hu₁,hu₂,hu₃,_,_,hu₄⟩ := D.rise_data hb hu
  obtain ⟨hv₁,hv₂,hv₃,_,_,hv₄⟩ := D.rise_data hb hv
  have hu' := D.width_four hm hu₁ hu₂ hu₃
  have hv' := D.width_four hm hv₁ hv₂ hv₃
  have he := D.rev_pair hs hb (i:=D.offset h-D.m+D.r) (by omega) (by omega)
    D.zero D.r_mem hp.ne
  rw [sub_zero,add_sub_cancel_right] at he
  rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl <;> first | rfl |
    (simp only [show D.offset h-(D.m-D.r)=D.offset h-D.m+D.r by omega] at hu₄ hv₄;omega)

end Table
end LightLabel
