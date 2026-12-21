module

public import LightLabel.Majorant

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

open Majorant

theorem zero_price (ht : D.t < D.s) {j : ℕ} (hj : 5 ≤ j) :
    D.z 0 * D.rate j 0 ≤ Majorant.R 0/128 := by
  have hp := D.base_pos
  have hc := D.count_pos
  have hn := D.long_price ht j 0 (by omega)
  refine (mul_le_mul_of_nonneg_left hn (D.z_pos 0)).trans ?_
  rw [D.z_zero,Majorant.start.1]
  by_cases hq : D.U.card=4
  · norm_num [base,count,hq]
  · have h : 5 ≤ D.count := by
      unfold count
      have := D.size
      exact_mod_cast (show 5 ≤ D.U.card by omega)
    have hh := mul_le_mul_of_nonneg_right D.base_ge (sq_nonneg D.count)
    field_simp
    nlinarith

theorem recent (ht : D.t < D.s) {n : ℕ} (hn : n ≤ 46)
    (ih : ∀ i, 0 < i → i < n+5 → D.z i ≤ Majorant.R i) :
    D.z (n+4)*D.rate (n+5) (n+4)+D.z (n+3)*D.rate (n+5) (n+3) ≤
      Majorant.R (n+4)/4 + Majorant.R (n+3)/16 := by
  have hs := D.small_prices ht (j:=n+5) (by omega)
  rw [show n+5-1=n+4 by omega,show n+5-2=n+3 by omega] at hs
  have ha := ih (n+4) (by omega) (by omega)
  have hb := ih (n+3) (by omega) (by omega)
  rcases hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have := mul_le_mul ha h₁ (D.rate_pos _ _) (nonneg _)
    have := mul_le_mul hb h₂ (D.rate_pos _ _) (nonneg _)
    linarith
  · rw [h₁,mul_zero]
    linarith [mul_le_mul hb h₂ (D.rate_pos _ _) (nonneg _),(recurrence n hn).2]

theorem older (ht : D.t < D.s) {n : ℕ}
    (ih : ∀ i, 0 < i → i < n+5 → D.z i ≤ Majorant.R i) :
    (∑ i ∈ range (n+1), D.z i * D.rate (n+5) i) ≤ (∑ i ∈ range (n+1), Majorant.R i)/128 := by
  rw [div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  rcases eq_or_ne i 0 with h|h
  · subst i;rw [← div_eq_mul_inv];exact D.zero_price ht (by omega)
  have hp := D.count_pos
  have he : D.rate (n+5) i ≤ (128:ℝ)⁻¹ := by
    refine (D.long_price ht _ _ (by omega)).trans ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [D.count_min])
  exact mul_le_mul (ih i (by omega) (by omega)) he (D.rate_pos _ _) (nonneg _)

theorem upper_z (ht : D.t < D.s) (j : ℕ) (hj : 0 < j) (hb : j ≤ D.d)
    (hu : j ≤ 51) : D.z j ≤ Majorant.R j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : j < 5
    · obtain ⟨_,h₁,h₂,h₃,h₄⟩ := Majorant.start
      obtain ⟨he,hf,hg⟩ := D.coeffs
      have ha := D.z_one
      have hh := D.z_next (i:=1) he hf
      have hk := D.z_next (i:=2) hf hg
      have hl := D.z_four ht
      interval_cases j <;> norm_num at * <;> linarith
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
    have hi : ∀ i, 0 < i → i < n+5 → D.z i ≤ Majorant.R i :=
      fun i hi hl => ih _ hl hi (by omega) (by omega)
    have hm := D.mid_prices ht (j:=n+5) (by omega)
    rw [show n+5-3=n+2 by omega,show n+5-4=n+1 by omega] at hm
    have ha := mul_le_mul (hi (n+2) (by omega) (by omega)) hm.1 (D.rate_pos _ _) (nonneg _)
    have hc := mul_le_mul (hi (n+1) (by omega) (by omega)) hm.2 (D.rate_pos _ _) (nonneg _)
    refine (D.z_bound ht hb (by omega)).trans ?_
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
      (recurrence n (by omega)).1]
    linarith only [D.older ht hi,D.recent ht (by omega) hi,ha,hc]
end Table
end LightLabel
