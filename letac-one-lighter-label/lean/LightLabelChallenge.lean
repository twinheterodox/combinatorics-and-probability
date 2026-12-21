module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

public import Mathlib.Data.Finset.Prod
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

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

def Die.units (A : Die) := A.labels \ A.light

def Die.weight (A : Die) (x : ℤ) := A.p x / A.p (A.labels.min' A.nonempty)

end Letac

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

namespace LightLabel
open Finset Letac
open scoped Classical

def arithmetic (S : Finset ℤ) : Prop :=
  ∃ a r : ℤ, 0 < r ∧ ∃ n : ℕ, S = (range n).image (fun k : ℕ => a+k*r)

theorem no_progression (A B : Die) (x : ℤ) (hx : A.light = {x})
    (h : arithmetic A.units) : ¬ uniform A B := by
  sorry

theorem reflection (A B : Die) (x : ℤ) (hx : A.light = {x}) (hu : uniform A B) :
    ∀ i ∈ A.units, A.labels.min' A.nonempty + A.labels.max' A.nonempty - i ∈ A.units := by
  sorry

theorem end_units (A B : Die) (x : ℤ) (hx : A.light = {x}) (hu : uniform A B) :
    2 ≤ (A.units.filter (· < x)).card ∧ 2 ≤ (A.units.filter (x < ·)).card := by
  sorry

def consecutive (S : Finset ℤ) (i j : ℤ) : Prop :=
  i ∈ S ∧ j ∈ S ∧ i < j ∧ ∀ k ∈ S, i < k → j ≤ k

theorem spacing (A B : Die) (x : ℤ) (hx : A.light = {x}) (hu : uniform A B) :
    ∃ g : ℤ, 0 < g ∧
      consecutive A.units (A.labels.min' A.nonempty) (A.labels.min' A.nonempty+g) ∧
      consecutive A.units (A.labels.max' A.nonempty-g) (A.labels.max' A.nonempty) ∧
      ∀ i j, consecutive A.units i j → g ≤ j-i ∧
        ∀ v ∈ A.units, ∀ w ∈ A.units, v < w → ¬ consecutive A.units v w → j-i ≠ w-v := by
  sorry

theorem weight_polynomial (A B : Die) (x : ℤ) (hx : A.light = {x}) (hu : uniform A B) :
    IsIntegral ℤ (A.weight x) ∧
    let p := minpoly ℤ (A.weight x)
    let d := p.natDegree
    5 ≤ d ∧ p.coeff (d-1) = -1 ∧ p.coeff (d-2) = 1 ∧ p.coeff (d-3) = -1 := by
  sorry

theorem partner (A B : Die) (x : ℤ) (hx : A.light = {x}) (hu : uniform A B) :
    303 ≤ B.labels.card ∧ 301 ≤ B.light.card ∧ 11 ≤ (B.light.image B.p).card := by
  sorry

end LightLabel
