module

public import LightLabel.Coords
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section
noncomputable section
namespace LightLabel
open Finset LaurentPolynomial

abbrev Poly := LaurentPolynomial ℤ

end LightLabel
