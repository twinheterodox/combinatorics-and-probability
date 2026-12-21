module

public import DiceCrossing.Letac.Cross

@[expose] public section
noncomputable section
namespace Letac
open Finset

theorem small_ordered (h₂₃ : excludes 2 3) {A B : Die} (h : uniform A B)
    (hle : A.light.card ≤ B.light.card) (hs : A.light.card + B.light.card ≤ 5) :
    A.fair := by
  have ne₁ : A.light.card ≠ 1 := fun e ↦ by
    have := h.five e
    omega
  have ne₂ : ¬(A.light.card = 2 ∧ B.light.card = 2) := fun e ↦ no_two_two A B h e.1 e.2
  have ne₃ : ¬(A.light.card = 2 ∧ B.light.card = 3) := fun e ↦ h₂₃ A B h e.1 e.2
  rw [Die.fair_iff]
  omega

theorem small (h₂₃ : excludes 2 3) (A B : Die) (h : uniform A B)
    (hs : A.light.card + B.light.card ≤ 5) : A.fair := by
  rcases le_total A.light.card B.light.card with hl|hl
  · exact small_ordered h₂₃ h hl hs
  · exact h.fair_iff.mpr (small_ordered h₂₃ h.swap hl (by omega))

theorem under_five (A B : Die) (h : uniform A B)
    (hs : A.light.card + B.light.card < 5) : A.fair ∧ B.fair := by
  have ha : A.light.card ≠ 1 := fun e ↦ by
    have := h.five e
    omega
  have hb : B.light.card ≠ 1 := fun e ↦ by
    have := h.swap.five e
    omega
  have he : ¬(A.light.card = 2 ∧ B.light.card = 2) := fun e ↦ no_two_two A B h e.1 e.2
  have hf : A.light.card = 0 ↔ B.light.card = 0 := by
    rw [← Die.fair_iff,← Die.fair_iff]
    exact h.fair_iff
  rw [Die.fair_iff,Die.fair_iff]
  omega

theorem reduction (h₂₃ : excludes 2 3) (h₁₅ : excludes 1 5)
    (h₂₄ : excludes 2 4) (h₃₃ : excludes 3 3)
    (h₁₆ : excludes 1 6) (h₂₅ : excludes 2 5) (h₃₄ : excludes 3 4) :
    seven := Cases.seven ⟨small h₂₃,h₁₅,h₂₄,h₃₃,h₂₅,h₃₄,h₁₆⟩

end Letac
