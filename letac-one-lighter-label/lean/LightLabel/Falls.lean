module

public import LightLabel.NoRise

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem many_falls (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) :
    (h:ℤ)-1 ≤ ((D.falls h).card:ℤ) := by
  have hh := hb.big
  have hj := D.neg_jump hs hb
  have hp := D.J_binary (D.r-↑(h+1)*D.delta)
  have hn := D.J_binary (D.offset h)
  have hl := mul_le_mul_of_nonneg_right (show D.jump (h-1) ≤ -1 by omega)
    (by omega : 0 ≤ D.J.coeff (D.r-↑(h+1)*D.delta)+(h:ℤ)-1)
  rw [D.change_sum (D.empty_gap hs).1 hb,neg_one_mul] at hl
  have := (D.count_range h).1
  omega

theorem two_sg (hs : D.t < D.r) {h : ℕ} (hb : D.Break h)
    {i : ℤ} (hi : i < h*D.t) (hr : i-D.delta < D.t+2*D.r) :
    D.Sg i+D.Sg (i-D.r) ≤ 1 := by
  have hle : (∑ u ∈ ({0,D.r}:Finset ℤ), D.Sg (i-u)) ≤ ∑ u ∈ D.U, D.Sg (i-u) := by
    refine sum_le_sum_of_subset_of_nonneg (by
      intro u hu
      simp at hu
      rcases hu with rfl|rfl
      · exact D.zero
      · exact D.r_mem) fun u hu _ ↦ ?_
    have := D.first _ hu
    exact (D.sg_rev hs hb (by omega) (by omega)).1
  rw [sum_pair D.r_pos.ne,sub_zero,D.sum_Sg (D.empty_gap hs).1 hb _ hi] at hle
  have := D.bit_cases i
  omega

theorem wide (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) :
    ((h:ℤ)-1)*D.r ≤ D.m := by
  by_contra! hn
  have hl := D.many_falls hs hb
  have hc : (D.falls h).card ≤ D.U.card := card_le_card (filter_subset ..)
  have hp := D.r_pos
  have hf : D.U.card ≤ (D.falls h).card := by
    by_contra! hh
    have he : (h:ℤ) ≤ D.U.card := by omega
    linarith [D.span,mul_le_mul_of_nonneg_right he hp.le]
  have heq : D.falls h = D.U := eq_of_subset_of_card_le (filter_subset ..) hf
  have hm : ((h:ℤ)-2)*D.r ≤ D.m := by
    linarith [D.span,mul_le_mul_of_nonneg_right
      (by omega : (h:ℤ)-1 ≤ D.U.card) hp.le]
  have h₃ := D.three_r
  have hh : 5 ≤ (h:ℤ) := by
    by_contra! h'
    linarith [mul_le_mul_of_nonneg_right (show (h:ℤ) ≤ 4 by omega) hp.le]
  let v := D.index h-(D.m-D.r)
  have hv : v < h*D.t := by unfold v index;omega
  have hd := D.split
  have hv' : v-D.delta < D.t+2*D.r := by
    unfold v index delta
    linarith [mul_lt_mul_of_pos_left hs (show (0:ℤ)<h+1 by omega),
      mul_le_mul_of_nonneg_right hh hp.le]
  have ha : D.Z (D.t+v) < 0 :=
    (mem_filter.mp (show D.m-D.r ∈ D.falls h by rw [heq];exact D.symmetry _ D.r_mem)).2
  have hb' : D.Z (D.t+(v-D.r)) < 0 := by
    rw [show v-D.r=D.index h-D.m by unfold v;omega]
    exact (mem_filter.mp (show D.m ∈ D.falls h by rw [heq];exact D.last)).2
  have := (D.sg_rev hs hb hv hv').2 ha
  have := (D.sg_rev hs hb (i:=v-D.r) (by omega) (by omega)).2 hb'
  have := D.two_sg hs hb hv hv'
  omega

end Table
end LightLabel
