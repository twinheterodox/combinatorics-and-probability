module

public import LightLabel.Symmetric
public import LightLabel.Trinomial.Trinomial

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open Letac.Encoding Trinomial Polynomial

namespace Table
variable (D : Table)

theorem in_range (i : ℤ) (hi : i ∈ D.S) : 0 ≤ i ∧ i ≤ D.n := by
  have hp := (D.support i).mp hi
  exact ⟨le_of_not_gt (fun h ↦ (D.neg i h).not_gt hp),
    le_of_not_gt (fun h ↦ (D.beyond i h).not_gt hp)⟩

theorem read_partner (i : ℤ) : coeffZ (encode D.S 0 D.b) i = D.b i := by
  by_cases hu : i ∈ D.S
  · rw [coeffZ,ite_eq_left (D.in_range i hu).1]
    simpa using Letac.Encoding.read (base:=0) (fun j hj ↦ (D.in_range j hj).1) hu D.b
  have hz : D.b i = 0 := le_antisymm (le_of_not_gt (mt (D.support i).mpr hu)) (D.bounds _).1
  rw [hz,coeffZ]
  split
  · rename_i hi
    rw [encode,finsetSum_coeff]
    refine sum_eq_zero fun j hj ↦ ?_
    have := (D.in_range _ hj).1
    have he : j ≠ i := fun h ↦ hu (h ▸ hj)
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (by omega)]
  · rfl

theorem interior (ht : D.t < D.m-D.t) : ∃ u ∈ D.U, 0 < u ∧ u < D.m := by
  by_contra! hn
  have h₁ := D.light.1
  have h₂ := D.light.2.1
  have hu : D.U = {0,D.m} := by
    ext u
    simp only [mem_insert,mem_singleton]
    constructor
    · intro h
      have := D.first u h
      have := D.upper u h
      have := hn u h
      omega
    · rintro (rfl|rfl)
      · exact D.zero
      · exact D.last
  have hm : D.n ∈ D.S := (D.support _).mpr (by rw [D.stop]; exact zero_lt_one)
  have hB := Letac.Encoding.monic (base:=0) hm D.in_range D.stop
  refine FractionalCase.impossible ⟨D.t.toNat,D.m.toNat,by omega,by omega,D.a,
    D.wt.1,D.wt.2,encode D.S 0 D.b,hB,?_,?_,?_⟩
  · intro i
    have he := D.read_partner i
    rw [coeffZ,ite_eq_left (Int.natCast_nonneg _),Int.toNat_natCast] at he
    exact he.symm ▸ (D.bounds i).1
  · simpa [coeffZ,D.start] using D.read_partner 0
  · intro i
    have e := Trinomial.recurrence D.t.toNat D.m.toNat D.a (encode D.S 0 D.b) i
    rw [D.read_partner,D.read_partner,D.read_partner,Int.toNat_of_nonneg h₁.le,
      Int.toNat_of_nonneg (by omega : 0 ≤ D.m),coeffZ,
      ite_eq_left (Int.natCast_nonneg _),Int.toNat_natCast] at e
    rw [e]
    have h := D.binary i
    rw [total,hu,sum_pair (show 0 ≠ D.m by omega),sub_zero] at h
    exact h

end Table

end LightLabel
