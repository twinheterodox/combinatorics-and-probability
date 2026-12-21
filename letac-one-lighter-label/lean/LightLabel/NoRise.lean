module

public import LightLabel.Rises

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem neg_jump (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) :
    D.jump (h-1) < 0 := by
  by_contra! hj
  have hh : 3 ≤ (h:ℤ) := by exact_mod_cast hb.big
  have hj' : 1 ≤ D.jump (h-1) := by have := hb.ne;omega
  have hr := D.r_pos
  have he := D.change_sum (D.empty_gap hs).1 hb
  have hp := D.J_binary (D.r-↑(h+1)*D.delta)
  have hn := D.J_binary (D.offset h)
  have hc := (D.count_range h).2
  have hl := le_mul_of_one_le_left
    (by omega : 0 ≤ D.J.coeff (D.r-↑(h+1)*D.delta)+(h:ℤ)-1) hj'
  rw [he] at hl
  have hle : (h:ℤ)-2 ≤ ((D.rises h).card:ℤ) := by omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (D.rises h).card by omega)
  have hx := (D.rise_data hb hu).2.2.2
  have hm := D.three_r
  have hw := D.pack (D.rises h) (filter_subset ..) (lo:=2*D.r) (hi:=min D.m (D.offset h))
    (by omega) fun v hv ↦ by
      obtain ⟨hv',_,_,ha,hb',_⟩ := D.rise_data hb hv
      exact ⟨ha,le_min (D.upper v hv') hb'⟩
  have h₁ : ((h:ℤ)-1)*D.r ≤ min D.m (D.offset h) := by
    linarith [mul_le_mul_of_nonneg_right hle hr.le]
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₁
  have h₄ := D.off_eq h
  have hx' : D.offset h < 4*D.r := by
    linarith [mul_lt_mul_of_pos_left hs (show (0:ℤ)<h+2 by omega)]
  have hh' : (h:ℤ) < 5 := by
    by_contra! hh'
    linarith [mul_le_mul_of_nonneg_right hh' hr.le]
  by_cases hx'' : D.offset h < D.t+2*D.r
  · have := D.small_rises hs hb hx''
    omega
  have hf : (h:ℤ) = 4 := by
    by_contra! hne
    have ht := D.tpos
    linarith [mul_le_mul_of_nonneg_right (by omega : (h:ℤ) ≤ 3) ht.le]
  rw [hf] at h₃ h₄
  have := D.four_rises hs hb (by linarith) hx'
  omega

end Table
end LightLabel
