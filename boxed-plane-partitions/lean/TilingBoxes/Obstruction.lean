module

public import TilingBoxes.Wronskian
public import TilingBoxes.Levels
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial

/-- The high and low parts of a supported multiple of the binomial. -/
structure Witness {K : Type*} [Field K] (a b c r : ℕ) (F G : K[X]) : Prop where
  high : X^(a+b) ∣ F
  mult : (X-1)^(b+c) ∣ F+G
  large : F.natDegree + r ≤ a+b+c
  small : G.natDegree + r ≤ b
  first : F ≠ 0
  second : G ≠ 0

variable {K : Type*} [Field K] {F G : K[X]} {a b c r p : ℕ}

theorem Witness.leading (h : Witness a b c r F G) : a+b ≤ F.natDegree := by
  simpa using natDegree_le_of_dvd h.high h.first

theorem Witness.sum_ne (h : Witness a b c r F G) (hr : 0 < r) : F+G ≠ 0 := by
  have hd : G.natDegree < F.natDegree := by have := h.leading;have := h.small;omega
  intro he
  have := natDegree_add_eq_left_of_natDegree_lt hd
  rw [he,natDegree_zero] at this
  omega

theorem Witness.obstruction [Fact p.Prime] {F G : (ZMod p)[X]}
    (h : Witness a b c r F G) (hr : 0 < r) :
    ∃ j : ℕ, 0 < j ∧ r ≤ level a b c (p^j) := by
  have hp : p.Prime := Fact.out
  have hl := h.large
  have hs := h.small
  have hn := h.first
  have hm := h.second
  have hadd := h.sum_ne hr
  have hd : G.natDegree < F.natDegree := by have := h.leading;omega
  have hA : a+b ≤ rootMultiplicity 0 F := (le_rootMultiplicity_iff hn).mpr (by simpa using h.high)
  have hC : b+c ≤ rootMultiplicity 1 (F+G) :=
    (le_rootMultiplicity_iff hadd).mpr (by simpa using h.mult)
  obtain ⟨f,g,hf,hg,hcop⟩ := extract_gcd F G
  let u := gcd F G
  change F = u*f at hf
  change G = u*g at hg
  have hu : u ≠ 0 := left_ne_zero_of_mul (hf ▸ hn : u*f ≠ 0)
  have huf : u*f ≠ 0 := by rwa [← hf]
  have hug : u*g ≠ 0 := by rwa [← hg]
  have hsum : F+G = u*(f+g) := by rw [mul_add,← hf,← hg]
  have hu' := orders_le hu
  have h₁ : F.natDegree = u.natDegree + f.natDegree := by
    exact (congrArg natDegree hf).trans (natDegree_mul hu (right_ne_zero_of_mul huf))
  have h₂ : G.natDegree = u.natDegree + g.natDegree := by
    exact (congrArg natDegree hg).trans (natDegree_mul hu (right_ne_zero_of_mul hug))
  rw [hf,rootMultiplicity_mul huf] at hA
  rw [hsum,rootMultiplicity_mul (show u*(f+g) ≠ 0 by rwa [← hsum])] at hC
  have hx : f.natDegree + g.natDegree < rootMultiplicity 0 f + rootMultiplicity 1 (f+g) := by omega
  obtain ⟨j,x,z,m,n,ha,hc,hf',hg',he⟩ :=
    excess f g ((gcd_isUnit_iff _ _).mp hcop) hx (by omega)
  have hmn : n ≤ m := by
    by_contra! hl'
    have := Nat.mul_le_mul_left (p^j) hl'.le
    omega
  have ht : Fits a b c (p^j) r x (m-n) z m := by
    unfold Fits
    rw [Nat.mul_sub]
    omega
  have hv := ht.le_level (pow_pos hp.pos j) hr
  refine ⟨j,?_,hv⟩
  by_contra! h0
  simp [show j = 0 by omega,level] at hv
  omega

end TilingBoxes
