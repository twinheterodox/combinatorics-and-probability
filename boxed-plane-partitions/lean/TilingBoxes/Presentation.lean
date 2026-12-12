module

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

end TilingBoxes
