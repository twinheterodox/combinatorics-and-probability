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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.IntervalCases
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section
noncomputable section
namespace Letac
open Finset

/-- The support is explicit. Values of the weight function off the support are ignored. -/
structure Die where
  labels : Finset ℤ
  nonempty : labels.Nonempty
  p : ℤ → ℝ
  pos : ∀ x ∈ labels, 0 < p x
  total : ∑ x ∈ labels, p x = 1

def Die.fair (A : Die) : Prop := ∀ x ∈ A.labels, ∀ y ∈ A.labels, A.p x = A.p y

def Die.light (A : Die) := A.labels.filter fun x ↦ ∃ y ∈ A.labels, A.p x < A.p y

def pairs (A B : Die) (k : ℤ) :=
  (A.labels ×ˢ B.labels).filter (fun t ↦ t.1+t.2 = k)

def mass (A B : Die) (k : ℤ) :=
  ∑ t ∈ pairs A B k, A.p t.1 * B.p t.2

def uniform (A B : Die) : Prop :=
  ∀ k l, (pairs A B k).Nonempty → (pairs A B l).Nonempty → mass A B k = mass A B l

end Letac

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

namespace DiceCrossing
open Finset Letac Module Submodule
open scoped Classical
variable {A B : Die}

def three (A : Die) := (A.labels.image A.p).card ≤ 3

def probabilityBasis (K : IntermediateField ℚ ℝ) (A : Die) : Prop :=
  let S := A.labels.image A.p
  S.card = 3 ∧ LinearIndepOn ℚ id (S : Set ℝ) ∧
    span ℚ (S : Set ℝ) = K.toSubalgebra.toSubmodule

theorem field_of_probabilities (h : Letac.uniform A B) (ha : three A) (hb : three B)
    (hn : ¬ A.fair ∨ ¬ B.fair) :
    ∃ K : IntermediateField ℚ ℝ, finrank ℚ K = 3 ∧ probabilityBasis K A ∧
      probabilityBasis K B ∧ ∃! _τ : K →ₐ[ℚ] ℝ, True := by
  sorry

theorem five_for_unfair (h : Letac.uniform A B) (ha : three A) (hb : three B)
    (hn : ¬ A.fair ∨ ¬ B.fair) : ∃ k : ℤ, 5 ≤ (pairs A B k).card := by
  sorry

theorem fair_and_unique (h : Letac.uniform A B) (ha : three A) (hb : three B)
    (bound : ∀ k : ℤ, (pairs A B k).card ≤ 4) :
    A.fair ∧ B.fair ∧ ∀ k : ℤ, (pairs A B k).Nonempty → (pairs A B k).card = 1 := by
  sorry

end DiceCrossing
