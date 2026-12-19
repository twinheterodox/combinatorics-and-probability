module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace LightLabel
open Finset

def total (U : Finset ℤ) (t : ℤ) (a : ℝ) (b : ℤ → ℝ) (n : ℤ) :=
  (∑ u ∈ U, b (n-u)) + a * b (n-t)

/-- Normalized dice in the symmetric case. S is the positive support of the
second die. Missing labels have weight zero. -/
structure Dice where
  U : Finset ℤ
  m : ℤ
  t : ℤ
  a : ℝ
  S : Finset ℤ
  b : ℤ → ℝ
  zero : 0 ∈ U
  first : ∀ u ∈ U, 0 ≤ u
  symmetry : ∀ u ∈ U, m-u ∈ U
  light : 0 < t ∧ t < m ∧ t ∉ U
  wt : 0 < a ∧ a < 1
  bounds : ∀ i, 0 ≤ b i ∧ b i ≤ 1
  support : ∀ i, i ∈ S ↔ 0 < b i
  start : b 0 = 1
  neg : ∀ i, i < 0 → b i = 0
  binary : ∀ n, total U t a b n = 0 ∨ total U t a b n = 1

variable (D : Dice)

def nextUnit (x y : ℤ) : Prop :=
  x ∈ D.U ∧ y ∈ D.U ∧ x < y ∧ ∀ z ∈ D.U, x < z → y ≤ z

def helpers (i : ℤ) := D.U.filter fun u => 0 < D.b (i+D.t-u)

def lighter := D.S.filter fun j => D.b j < 1

theorem chain (x y : ℤ) (hx : x ∈ D.U) (hy : y ∈ D.U) (xy : x < y) :
    (nextUnit D x y → D.b (D.t+y-x) = D.a) ∧
    (¬nextUnit D x y → D.b (D.t+y-x) = 0) := by
  sorry

theorem gap_bounds (r l x y : ℤ) (hf : nextUnit D 0 r) (hl : nextUnit D l D.m)
    (h : nextUnit D x y) :
    r = D.m-l ∧ r ≤ y-x ∧
    ∀ i ∈ D.U, ∀ j ∈ D.U, i < j → ¬nextUnit D i j → y-x ≠ j-i := by
  sorry

theorem mass_bound :
    (∀ i ∈ D.S, (helpers D i).Nonempty) ∧
    (∑ i ∈ D.S, D.b i) ≤ (∑ i ∈ D.S, ((helpers D i).card : ℝ) * D.b i) ∧
    (∑ i ∈ D.S, ((helpers D i).card : ℝ) * D.b i) ≤ ((lighter D).card : ℝ) := by
  sorry

end LightLabel
