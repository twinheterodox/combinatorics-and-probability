module

public import LightLabel.Numbers

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Majorant

def R (j : ℕ) := (credit j:ℝ)/denominator

theorem nonneg (j : ℕ) : 0 ≤ R j := by unfold R; positivity

theorem den_pos : 0 < (denominator:ℝ) := by norm_num [denominator]

theorem partial_sum (j : ℕ) (hj : j ≤ 52) :
    (∑ i ∈ range j, R i) = (running j:ℝ)/denominator := by
  induction j with
  | zero => simp [running]
  | succ j ih =>
    rw [sum_range_succ,ih (by omega),running_step j (by omega),Nat.cast_add,add_div,R]

theorem start : R 0=64/85 ∧ R 1=16/85 ∧ R 2=4/85 ∧ R 3=1/85 ∧ R 4=1/68 := by
  norm_num [R,credit,denominator]

theorem recurrence (n : ℕ) (hn : n ≤ 46) :
    R (n+5) = R (n+4)/4 + R (n+3)/16 + R (n+2)/8 + 3*R (n+1)/64 +
      (∑ i ∈ range (n+1), R i)/128 ∧ R (n+3) ≤ 4*R (n+4) := by
  obtain ⟨he,hf⟩ := iterate n hn
  have hd := den_pos
  rw [partial_sum _ (by omega)]
  unfold R
  constructor
  · have ha : 128*(credit (n+5):ℝ) = 32*credit (n+4) + 8*credit (n+3) +
        16*credit (n+2) + 6*credit (n+1) + running (n+1) := by exact_mod_cast he
    field_simp
    linarith
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hf) hd.le

theorem remainder (d : ℕ) (hd : 5 ≤ d) (hu : d ≤ 51) :
    (∑ i ∈ Ico 4 (d+1), R i) ≤ 99/100 ∧
    (d ≤ 8 → (∑ i ∈ Ico 4 (d+1), R i) ≤ 1/5) := by
  have hm (k : ℕ) (hk : d+1 ≤ k) (hb : k ≤ 52) :
      (∑ i ∈ Ico 4 (d+1), R i) ≤ (running k:ℝ)/denominator-1 := by
    have hs : (∑ i ∈ range 4, R i) = 1 := by
      rw [partial_sum _ (by decide)]
      norm_num [running,denominator]
    rw [le_sub_iff_add_le',← hs, sum_range_add_sum_Ico _ (by omega),← partial_sum _ hb]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => nonneg i)
  constructor
  · refine (hm 52 (by omega) le_rfl).trans ?_
    norm_num [running,denominator]
  · intro hl
    refine (hm 9 (by omega) (by decide)).trans ?_
    norm_num [running,denominator]

end Majorant
end LightLabel
