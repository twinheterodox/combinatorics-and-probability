module

public import LightLabel.Four

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

open Letac.Columns

theorem e4_range (ht : D.t < D.s) (hd : D.d = 5) (hq : D.U.card = 4) :
    -1 ≤ D.e 4 ∧ D.e 4 ≤ 2 := by
  obtain ⟨h,hb⟩ := D.departure ht
  have hh := hb.big
  have hb' := hb.bound
  have hh' : h=3 := by omega
  subst h
  have hj := D.change_sum ht hb
  have hp := D.J_binary (D.r-↑(3+1:ℕ)*D.delta)
  have hn := D.J_binary (D.offset 3)
  have hl := D.count_range 3
  have hw : (D.rises 3).card ≤ 2 := by
    have he : D.rises 3 ⊆ {D.m-D.r,D.m} := by
      intro u hu
      obtain ⟨hm,h₀,h₁,_⟩ := D.rise_data hb hu
      rw [D.of_four hq] at hm
      simp only [quartet,mem_insert,mem_singleton] at hm ⊢
      omega
    have := card_le_card he
    exact this.trans (card_le_two ..)
  have hf : (D.falls 3).card ≤ 4 := hq ▸ card_le_card (filter_subset ..)
  have he : D.jump (3-1)=D.e 4-1 := by simp [jump,hd,D.coeffs.2.2]
  rw [he] at hj
  rcases hp with hp|hp <;> rw [hp] at hj <;> norm_num at hj <;> omega

theorem q_nonzero {j : ℕ} (hj : j < D.d) : D.q j ≠ 0 := by
  intro h
  have he := D.q_column j 1
  rw [h,mul_zero] at he
  have hz := D.q_column j 0
  rw [Int.cast_zero,zero_mul] at hz
  have hn := Column.unique D.integral (by rwa [D.deg]) he hz
  simp at hn

theorem no_quartic : 1-D.a^2-D.a^4 ≠ 0 := by
  intro h
  have h₁ : Column D.a 0 1 1 := by simpa using Column.int (a:=D.a) 1
  have h₂ := (h₁.raise_degree (show 0<2 by decide)).sub h₁.shift.shift
  have h₄ := (h₂.raise_degree (show 2<4 by decide)).sub h₁.shift.shift.shift.shift
  rw [show 1-D.a*(D.a*1)-D.a*(D.a*(D.a*(D.a*1)))=0 by linarith] at h₄
  have hz := D.q_column 4 0
  rw [Int.cast_zero,zero_mul] at hz
  have := Column.unique D.integral (by rw [D.deg];have := D.deg_five;omega) h₄ hz
  norm_num at this

theorem e5_eq (hd : D.d = 5) :
    (D.e 5:ℝ) = D.a*((D.e 4:ℝ)-D.a*D.q 3) := by
  have h := D.q_end
  rw [hd,show 5=4+1 from rfl,q,show 4=3+1 from rfl,q] at h
  exact sub_eq_zero.mp h

theorem q_three : 0 < D.q 3 ∧ D.q 3 < 1 := by
  have ha := D.wt
  have hu : 0 < D.a*(1-D.a) := mul_pos ha.1 (by linarith)
  have hh : D.a*(1-D.a) < 1 := by nlinarith
  have hv : 0 < D.a*(1-D.a*(1-D.a)) := mul_pos ha.1 (by linarith)
  simp only [q,D.coeffs.1,D.coeffs.2.1,D.coeffs.2.2,Int.cast_one,mul_one]
  constructor <;> nlinarith

end Table
end LightLabel
