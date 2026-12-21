module

public import DiceCrossing.LeadRows

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls
variable {A B : Die}

namespace Deal
variable (d : Deal A B)

theorem complement : d.s.a = 1-d.t.a := by linarith [d.sum]
theorem ratCast_mem (K : IntermediateField ℚ ℝ) (q : ℚ) : (q:ℝ) ∈ K := by
  simp


theorem other_mem (K : IntermediateField ℚ ℝ) (ha : d.t.a ∈ K) : d.t.u ∈ K := by
  have hb : d.s.a ∈ K := d.complement.symm ▸ K.sub_mem K.one_mem ha
  obtain ⟨r,s,c,hc,hc',e⟩ := d.baseRow
  let R := (r:ℝ)+s*d.t.a+cell A B d.t.a d.s.a d.t.p*(d.t.a*d.s.a)
  have hr : R ∈ K :=
    K.add_mem (K.add_mem (ratCast_mem K r) (K.mul_mem (ratCast_mem K s) ha))
      (K.mul_mem (ratCast_mem K _) (K.mul_mem ha hb))
  rcases d.order.lt_or_eq with h|h
  · rw [hc h,Rat.cast_zero] at e
    rw [show d.t.u = -R by unfold R; linarith]
    exact K.neg_mem hr
  rw [hc' h,Rat.cast_one] at e
  obtain ⟨i,j,k,l,m,z,_,hz,eq⟩ := d.upperRow
  rw [hz h,Rat.cast_one] at eq
  have hn : (k:ℝ)-l+d.s.a-d.t.a ≠ 0 := by
    intro he
    exact d.t.irr d.h ⟨(k-l+1)/2, by push_cast; linarith [d.sum]⟩
  have hu : d.t.u =
      (((l:ℝ)+d.t.a)*R - ((i:ℝ)+j*d.t.a+m*(d.t.a*d.s.a))) /
        ((k:ℝ)-l+d.s.a-d.t.a) := by
    apply (eq_div_iff hn).mpr
    unfold R
    linear_combination eq - (l+d.t.a)*e
  rw [hu]
  exact K.div_mem (K.sub_mem (K.mul_mem (K.add_mem (ratCast_mem K l) ha) hr)
    (K.add_mem (K.add_mem (ratCast_mem K i) (K.mul_mem (ratCast_mem K j) ha))
      (K.mul_mem (ratCast_mem K m) (K.mul_mem ha hb))))
    (K.sub_mem (K.add_mem (K.sub_mem (ratCast_mem K k) (ratCast_mem K l)) hb) ha)

theorem weights (K : IntermediateField ℚ ℝ) (ha : d.t.a ∈ K) :
    (∀ i ∈ A.labels, A.weight i ∈ K) ∧ (∀ i ∈ B.labels, B.weight i ∈ K) := by
  have ht (i) (hi : i ∈ A.labels) : A.weight i ∈ K := by
    rcases d.t.all i hi with e|e|e <;> rw [e]
    · exact K.one_mem
    · exact ha
    exact d.other_mem K ha
  have le : weightField A ≤ K.toSubfield :=
    Subfield.closure_le.mpr (by rintro _ ⟨i,hi,rfl⟩; exact ht i hi)
  exact ⟨ht,fun i hi => le (included d.h
    (show B.weight i ∈ weightField B from Subfield.subset_closure ⟨i,hi,rfl⟩))⟩

def field := IntermediateField.adjoin ℚ ({d.t.a}:Set ℝ)

theorem gen : d.t.a ∈ d.field := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)

theorem finite : FiniteDimensional ℚ d.field := by
  apply IntermediateField.finiteDimensional_adjoin
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  exact (d.t.integ d.h).tower_top

end Deal
end DiceCrossing
