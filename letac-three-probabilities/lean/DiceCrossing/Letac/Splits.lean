module

public import DiceCrossing.Letac.Support

@[expose] public section
noncomputable section
namespace Letac
open Finset

def excludes (r s : ℕ) : Prop :=
  ∀ A B : Die, uniform A B → A.light.card = r → B.light.card = s → False

/-- Inputs to the last case split of the paper. No instances are assumed globally. -/
structure Cases : Prop where
  yu : ∀ A B : Die, uniform A B → A.light.card + B.light.card ≤ 5 → A.fair
  yu15 : excludes 1 5
  positions24 : excludes 2 4
  positions33 : excludes 3 3
  positions25 : excludes 2 5
  positions34 : excludes 3 4
  single16 : excludes 1 6

private theorem not_both {P Q : Prop} (h : P → Q → False) : ¬ (P ∧ Q) := fun e ↦ h e.1 e.2

theorem Cases.ordered (C : Cases) {A B : Die} (h : uniform A B)
    (hle : A.light.card ≤ B.light.card) (h₇ : A.light.card + B.light.card ≤ 7) : A.fair := by
  by_cases h₅ : A.light.card + B.light.card ≤ 5
  · exact C.yu A B h h₅
  have h₁ := not_both (C.yu15 A B h)
  have h₂ := not_both (C.positions24 A B h)
  have h₃ := not_both (C.positions33 A B h)
  have h₄ := not_both (C.single16 A B h)
  have h₅' := not_both (C.positions25 A B h)
  have h₆ := not_both (C.positions34 A B h)
  rw [Die.fair_iff]
  omega

theorem Cases.seven (C : Cases) : Letac.seven := by
  intro A B h h₇
  rcases le_total A.light.card B.light.card with hl | hl
  · have ha := C.ordered h hl h₇
    exact ⟨ha,h.fair_iff.mp ha⟩
  · have hb := C.ordered h.swap hl (by omega)
    exact ⟨h.fair_iff.mpr hb,hb⟩

theorem one_eight (h₇ : seven) (h₁₇ : excludes 1 7) {A B : Die}
    (h : uniform A B) (ha : A.light.card = 1) : 8 ≤ B.light.card := by
  by_contra! hb
  have hu : B.light.card ≠ 7 := h₁₇ A B h ha
  have := A.fair_iff.mp (h₇ A B h (by omega)).1
  omega

theorem twelve (h₇ : seven) (h₁₇ : excludes 1 7) {A B : Die}
    (h : uniform A B) (ha : ¬ A.fair) (hle : A.labels.card ≤ B.labels.card)
    (hs : A.labels.card + B.labels.card = 12) :
    A.light.card + 2 = A.labels.card ∧ B.light.card + 2 = B.labels.card ∧
    ((A.labels.card = 4 ∧ B.labels.card = 8) ∨ (A.labels.card = 5 ∧ B.labels.card = 7) ∨
     (A.labels.card = 6 ∧ B.labels.card = 6)) := by
  have hl := h.maximal (least A B)
  have hr := h.maximal (greatest A B)
  have hc := le_of_not_gt fun h' ↦ ha (A.small h')
  have := A.light_bound hc hl.1 hr.1
  have := B.light_bound (hc.trans hle) hl.2 hr.2
  have hsum : ¬ A.light.card + B.light.card ≤ 7 := fun h' ↦ ha (h₇ A B h h').1
  have hne : A.light.card ≠ 1 := fun h1 ↦ by
    have := one_eight h₇ h₁₇ h h1
    omega
  rw [Die.fair_iff] at ha
  omega

end Letac
