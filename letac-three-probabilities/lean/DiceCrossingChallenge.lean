module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset

def b (a : ℝ) := 1-a
def u (a : ℝ) := (1+a^2)/2
def v (a : ℝ) := (b a)^2/2

/-- A representation is an ordered pair of integer labels. -/
def reps (A B : Finset ℤ) (n : ℤ) := (A ×ˢ B).filter (fun p => p.1+p.2 = n)

def weight (x y : ℤ → ℝ) (p : ℤ × ℤ) := x p.1 * y p.2

/-- Support and weights, scaled on each die by its largest probability.
Only the unit and the u and v classes need explicit witnesses. -/
structure Table (a : ℝ) where
  A : Finset ℤ
  B : Finset ℤ
  x : ℤ → ℝ
  y : ℤ → ℝ
  left : ∀ i ∈ A, x i = 1 ∨ x i = a ∨ x i = u a
  right : ∀ j ∈ B, y j = 1 ∨ y j = b a ∨ y j = v a
  unitA : ∃ i ∈ A, x i = 1
  unitB : ∃ j ∈ B, y j = 1
  hasU : ∃ i ∈ A, x i = u a
  hasV : ∃ j ∈ B, y j = v a

def uniform {a : ℝ} (D : Table a) : Prop :=
  ∃ c : ℝ, ∀ n, (reps D.A D.B n).Nonempty →
    (∑ p ∈ reps D.A D.B n, weight D.x D.y p) = c

theorem local_identities (a : ℝ) (ha : a^3+a^2+3*a = 1) :
    a+b a = 1 ∧ u a+v a+a*b a = 1 ∧ u a+u a*b a+a*v a = 1 ∧
    u a+v a+a*v a+u a*v a = 1 := by
  sorry

theorem five_representations (a : ℝ) (ha : a^3+a^2+3*a = 1) (D : Table a) (hun : uniform D) :
    ∃ n : ℤ, 5 ≤ (reps D.A D.B n).card := by
  sorry

end DiceCrossing
