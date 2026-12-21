module

public import DiceCrossing.Cells

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die}

namespace Deal
variable (d : Deal A B)
include d

/-- A coefficient equation with the two first weights combined.
    The constant term absorbs the number of pairs of units and the total. -/
theorem row (n : ℕ) : ∃ r : ℚ,
    (r:ℝ) + ((cell A B d.t.a 1 n - cell A B 1 d.s.a n : ℚ):ℝ)*d.t.a + cell A B d.t.u 1 n*d.t.u + cell A B 1 d.s.u n*d.s.u +
    cell A B d.t.a d.s.a n*(d.t.a*d.s.a) + cell A B d.t.u d.s.a n*(d.t.u*d.s.a) +
    cell A B d.t.a d.s.u n*(d.t.a*d.s.u) + cell A B d.t.u d.s.u n*(d.t.u*d.s.u) = 0 := by
  obtain ⟨z,hz⟩ : ∃ z : ℚ,
      ∑ j ∈ pile A B n, A.weight j.1 * B.weight j.2 = (z:ℝ) := by
    by_cases hn : (pile A B n).Nonempty
    · exact ⟨1,by rw [Rat.cast_one]; exact d.h.normalized hn⟩
    exact ⟨0,by simp [not_nonempty_iff_eq_empty.mp hn]⟩
  refine ⟨cell A B 1 1 n + cell A B 1 d.s.a n - z,?_⟩
  push_cast
  rw [←hz]
  simp only [cell_cast,sum_mul,←sum_add_distrib,←sum_sub_distrib]
  apply sum_eq_zero
  intro j hj
  obtain ⟨hi,hk,_⟩ := mem_pairs.mp (show (j.1,j.2) ∈ _ from hj)
  have qa := d.t.partition _ hi
  have qb := d.s.partition _ hk
  have e := d.sum
  generalize A.weight j.1 = a at qa ⊢
  generalize B.weight j.2 = b at qb ⊢
  linear_combination -b * qa -
    ((if a=1 then (1:ℝ) else 0) + (if a=d.t.a then 1 else 0)*d.t.a +
      (if a=d.t.u then 1 else 0)*d.t.u) * qb -
      ((if a=1 then (1:ℝ) else 0)*(if b=d.s.a then 1 else 0)) * e

theorem projection (g : Probe) (hg : g 1 = 0) :
    C (g d.t.a) * (stamp A d.t.a * stamp B 1 - stamp A 1 * stamp B d.s.a) +
    C (g d.t.u) * (stamp A d.t.u * stamp B 1) +
    C (g d.s.u) * (stamp A 1 * stamp B d.s.u) +
    C (g (d.t.a*d.s.a)) * (stamp A d.t.a * stamp B d.s.a) +
    C (g (d.t.u*d.s.a)) * (stamp A d.t.u * stamp B d.s.a) +
    C (g (d.t.a*d.s.u)) * (stamp A d.t.a * stamp B d.s.u) +
    C (g (d.t.u*d.s.u)) * (stamp A d.t.u * stamp B d.s.u) = 0 := by
  ext n
  obtain ⟨r,e⟩ := d.row n
  have eq := congrArg g e
  rw [←mul_one (r:ℝ)] at eq
  simp only [←Rat.smul_def,map_add,map_smul,smul_eq_mul,hg,mul_zero,zero_add,map_zero] at eq
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_zero]
  unfold cell at eq
  linear_combination eq
end Deal
end DiceCrossing
