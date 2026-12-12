module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial

/-- Column j of the ordinary Carlitz presentation in the signed basis of Section 3.
The sign of an entry is a product of a row sign and a column sign. -/
def column (a b c : ℕ) (j i : Fin a) : ℤ :=
  (((X-1)^(b+c) * X^i.val : ℤ[X])).coeff (b+j.val)

def relations (a b c : ℕ) : Submodule ℤ (Fin a → ℤ) :=
  Submodule.span ℤ (Set.range (column a b c))

abbrev Presented (a b c : ℕ) := (Fin a → ℤ) ⧸ relations a b c

/-- Choose a shortest side for the size of the presentation. -/
abbrev TilingGroup (a b c : ℕ) :=
  Presented (min a (min b c)) (max (min a b) (min (max a b) c)) (max a (max b c))

def Generated (G : Type*) [AddCommGroup G] (n : ℕ) :=
  ∃ s : Fin n → G, Submodule.span ℤ (Set.range s) = ⊤

/-- The cyclotomic multiplicity in the residue formula of Section 7. -/
def level (a b c d : ℕ) : ℕ :=
  let x := a%d
  let y := b%d
  let z := c%d
  let s := x+y+z
  min (min (min x y) (min z (d-x))) (min (min (d-y) (d-z)) (min (s-d) (2*d-s)))

open Module Finset

universe u

abbrev Tests (G : Type u) [AddCommGroup G] (p : ℕ) := G →ₗ[ℤ] ZMod p

/-- The hyperfactorial in the cleared MacMahon product. -/
def qB (n : ℕ) : ℤ[X] := ∏ i ∈ range n, ∏ j ∈ range i, (X^(j+1)-1)

/-- Candidate factorization of the box volume polynomial. -/
def volume (a b c : ℕ) : ℤ[X] :=
  ∏ d ∈ Icc 1 (a+b+c), cyclotomic d ℤ ^ level a b c d

theorem cyclic_classification (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsAddCyclic (TilingGroup a b c) ↔
    a = 1 ∨ b = 1 ∨ c = 1 ∨
    (a = 2 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 4 ∧ c = 2) ∨ (a = 4 ∧ b = 2 ∧ c = 2) := by
  sorry

theorem exceptional_iso : Nonempty (TilingGroup 2 2 4 ≃+ ZMod 105) := by
  sorry

theorem minimum_generators (a b c n : ℕ) : Generated (TilingGroup a b c) n ↔
    ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → level a b c (p^j) ≤ n := by
  sorry

theorem rank_iff (p a b c r : ℕ) [Fact p.Prime] (hr : 0 < r) :
    r ≤ finrank (ZMod p) (Tests (Presented a b c) p) ↔ ∃ j : ℕ, 0 < j ∧ r ≤ level a b c (p^j) := by
  sorry

theorem macmahon (a b c : ℕ) :
    volume a b c * (qB (a+b) * qB (a+c) * qB (b+c)) =
      qB (a+b+c) * qB a * qB b * qB c := by
  sorry

end TilingBoxes
