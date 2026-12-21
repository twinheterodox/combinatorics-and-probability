module

public import LightLabel.Scaled

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem small_prices (ht : D.t < D.s) {j : ℕ} (hj : 5 ≤ j) :
    (D.rate j (j-1) ≤ 1/4 ∧ D.rate j (j-2) ≤ 1/16) ∨
    (D.rate j (j-1) = 0 ∧ D.rate j (j-2) ≤ 1/8) := by
  have hp := D.count_pos
  have hm := D.count_min
  simp only [rate,show j-(j-1)=1 by omega,show j-(j-2)=2 by omega,pow_one,
    div_le_iff₀ hp,div_le_iff₀ (pow_pos hp 2)]
  rcases D.last_two ht hj with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    have he : |(D.toll j (j-1):ℝ)| ≤ 1 := by exact_mod_cast h₁
    have hf : |(D.toll j (j-2):ℝ)| ≤ 1 := by exact_mod_cast h₂
    constructor <;> nlinarith
  · right
    have hf : |(D.toll j (j-2):ℝ)| ≤ 2 := by exact_mod_cast h₂
    rw [h₁]
    exact ⟨by simp,by nlinarith⟩

theorem mid_prices (ht : D.t < D.s) {j : ℕ} (hj : 5 ≤ j) :
    D.rate j (j-3) ≤ 1/8 ∧ D.rate j (j-4) ≤ 3/64 := by
  have hp := D.count_pos
  have he : |(D.toll j (j-3):ℝ)| ≤ D.count+2*D.back.card := by
    unfold count
    exact_mod_cast D.third_cost ht j (j-3) (by omega)
  have hf : |(D.toll j (j-4):ℝ)| ≤ D.count^2-D.front.card*D.back.card := by
    unfold count
    exact_mod_cast D.fourth ht j (j-4) (by omega)
  simp only [rate,show j-(j-3)=3 by omega,show j-(j-4)=4 by omega,
    div_le_iff₀ (pow_pos hp 3),div_le_iff₀ (pow_pos hp 4)]
  have hs := D.card_split
  by_cases hq : D.U.card = 4
  · have := D.front_two
    have := D.front_bound ht
    have hq' : D.count = 4 := by norm_num [count,hq]
    norm_num [hq',show D.front.card=2 by omega,show D.back.card=2 by omega] at he hf ⊢
    constructor <;> linarith
  · have hn : 5 ≤ D.count := by
      have := D.size
      unfold count
      exact_mod_cast (show 5 ≤ D.U.card by omega)
    have hh : (D.back.card:ℝ) ≤ D.count := by
      unfold count
      exact_mod_cast (show D.back.card ≤ D.U.card by omega)
    have h₂ : 25 ≤ D.count^2 := by nlinarith
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h₂ hp.le]
    · nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg D.count),
        show (0:ℝ) ≤ D.front.card*D.back.card by positivity]

theorem long_price (ht : D.t < D.s) (j i : ℕ) (hi : i+5 ≤ j) :
    D.rate j i ≤ 1/(8*D.count^2) := by
  have hp := D.count_pos
  let n := j-i-5
  have hh : j-i=n+5 := by unfold n;omega
  have he : |(D.toll j i:ℝ)| ≤ D.count^n*D.front.card^3 := by
    unfold count
    exact_mod_cast D.long j i n hh
  have hf : (D.front.card:ℝ)*2 ≤ D.count := by
    have := D.card_split
    have := D.front_bound ht
    unfold count
    exact_mod_cast (show D.front.card*2 ≤ D.U.card by omega)
  rw [rate,hh,pow_add]
  refine (div_le_div_of_nonneg_right he (by positivity)).trans ?_
  have hg := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 2)) hf 3
  rw [mul_div_mul_left _ _ (pow_pos hp n).ne']
  field_simp
  linarith
end Table
end LightLabel
