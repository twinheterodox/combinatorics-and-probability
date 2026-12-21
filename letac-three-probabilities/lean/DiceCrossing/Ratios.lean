module

public import DiceCrossing.Series

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls PowerSeries
variable {A B : Die}
namespace Deal
variable (d : Deal A B) (t : Scale d.t) (s : Scale d.s)

theorem relative (g : Probe) (hg : g 1 = 0) :
    C (g d.t.a) * (X^d.t.f*t.G - X^d.t.f*s.G) +
    C (g d.t.u) * (X^d.t.p*t.H) +
    C (g d.s.u) * (X^d.s.p*s.H) +
    C (g (d.t.a*d.s.a)) * (X^(2*d.t.f)*(t.G*s.G)) +
    C (g (d.t.u*d.s.a)) * (X^(d.t.p+d.t.f)*(t.H*s.G)) +
    C (g (d.t.a*d.s.u)) * (X^(d.t.f+d.s.p)*(t.G*s.H)) +
    C (g (d.t.u*d.s.u)) * (X^(d.t.p+d.s.p)*(t.H*s.H)) = 0 := by
  have hn : ink A 1 * ink B 1 ≠ 0 := by
    intro z
    have x := congrArg constantCoeff z
    rw [map_mul,ink_one d.t,ink_one d.s,mul_one,map_zero] at x
    exact one_ne_zero x
  have h := congrArg (fun P : Polynomial ℚ => (P:Series)) (d.projection g hg)
  simp only [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_sub,
    Polynomial.coe_zero,Polynomial.coe_C,show ∀ (D : Die) x, (↑(stamp D x):Series) = ink D x from fun _ _ => rfl] at h
  rw [t.mid,t.bot,s.mid,s.bot,d.ef] at h
  apply mul_right_cancel₀ hn
  rw [two_mul,pow_add,pow_add,pow_add,pow_add]
  linear_combination h

theorem relative_coeff (g : Probe) (hg : g 1 = 0) (i : ℕ) :
    g d.t.a * (shifted i d.t.f t.G - shifted i d.t.f s.G) +
    g d.t.u * shifted i d.t.p t.H +
    g d.s.u * shifted i d.s.p s.H +
    g (d.t.a*d.s.a) * shifted i (2*d.t.f) (t.G*s.G) +
    g (d.t.u*d.s.a) * shifted i (d.t.p+d.t.f) (t.H*s.G) +
    g (d.t.a*d.s.u) * shifted i (d.t.f+d.s.p) (t.G*s.H) +
    g (d.t.u*d.s.u) * shifted i (d.t.p+d.s.p) (t.H*s.H) = 0 := by
  have h := congrArg (PowerSeries.coeff i) (d.relative t s g hg)
  simpa only [map_add,map_sub,coeff_C_mul,map_zero,shifted] using h

end Deal
end DiceCrossing
