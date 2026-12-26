module
public import ArrowTime.Slab
@[expose] public section

/-! The first lower bound of Theorem 1. Use the same number of cuts
and the same constant for all aspect ratios and all allowed ranges. -/

noncomputable section
open Real (log exp)
namespace ArrowTime

theorem slab_count {α : ℝ} (ha : 0 < α) {w L r : ℕ}
    (long : ⌈4 / α⌉₊ ≤ L) (hr : r ≤ L) :
    w * ⌊α * L⌋₊ ≤ ⌊α * w * L⌋₊ ∧ L + r ≤ ⌈4 / α⌉₊ * ⌊α * L⌋₊ := by
  constructor
  · apply Nat.le_floor
    push_cast
    have hd := Nat.floor_le (show 0 ≤ α * L by positivity)
    calc
      _ ≤ (w : ℝ) * (α * L) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by ring
  · have ht := (div_le_iff₀ ha).mp (Nat.le_ceil (4 / α))
    have hl : (⌈4 / α⌉₊ : ℝ) ≤ L := by exact_mod_cast long
    have he : 4 ≤ α * L := by nlinarith
    have hd : α * L / 2 ≤ (⌊α * L⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (α * L)]
    have hc : (L : ℝ) + r ≤ (⌈4 / α⌉₊ : ℝ) * (⌊α * L⌋₊ : ℝ) := by
      calc
        _ ≤ 2 * (L : ℝ) := by linarith [show (r : ℝ) ≤ L by exact_mod_cast hr]
        _ ≤ (⌈4 / α⌉₊ : ℝ) * (α * L / 2) := by
          nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) L)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
    exact_mod_cast hc

def lowerConstant (α : ℝ) : ℝ := 2 * ⌈4 / α⌉₊ * log 100 + log 4

theorem lowerConstant_pos (α : ℝ) : 0 < lowerConstant α := by
  have : 0 < log 4 := Real.log_pos (by norm_num)
  have : 0 < log 100 := Real.log_pos (by norm_num)
  unfold lowerConstant
  positivity

namespace SharedRule.Stationary

variable {w L r : ℕ} {S : Site w L → Type} [∀ i, Fintype (S i)]
    {a : SharedRule S r} {π : Frame w L → ℝ} (h : a.Stationary π)

include h in
theorem exponential_of_pair {α : ℝ} (ha : 0 < α)
    (long : ⌈4 / α⌉₊ ≤ L) (hw : 1 ≤ w) (hr : 1 ≤ r) (range : r ≤ L)
    (blind : PairBlind (a.joint π) ⌊α * w * L⌋₊) :
    exp (-lowerConstant α * r * w) ≤ error (a.joint π) := by
  obtain ⟨small,cover⟩ := slab_count (w := w) ha long range
  have b := h.slab_bound blind _ _ small cover
  apply le_trans _ (testing h.joint_pos h.mass b).2.1
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_sub, Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have rw1 : (1 : ℝ) ≤ (r : ℝ) * w := by exact_mod_cast Nat.mul_pos hr hw
  unfold lowerConstant
  linarith [mul_le_mul_of_nonneg_left rw1 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))]

end SharedRule.Stationary

/-- For each positive viewing fraction, constants independent of the screen,
seed alphabets, update and stationary law. -/
theorem exponential_lower_bound {α : ℝ} (ha : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ (w L r : ℕ), L₀ ≤ L → 1 ≤ w → w ≤ L →
      1 ≤ r → r ≤ L → ∀ (S : Site w L → Type) [∀ i, Fintype (S i)]
      (a : SharedRule S r) (π : Frame w L → ℝ), a.Stationary π →
      Blind π a.transition ⌊α * w * L⌋₊ → exp (-C * r * w) ≤ error (a.joint π) := by
  refine ⟨lowerConstant α, lowerConstant_pos α, ⌈4 / α⌉₊, ?_⟩
  intro w L r long hw _ hr range S inst a π h blind
  exact h.exponential_of_pair ha long hw hr range blind.fixedReads.pairBlind

end ArrowTime
