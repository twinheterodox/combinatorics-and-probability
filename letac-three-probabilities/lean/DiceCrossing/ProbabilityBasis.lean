module

public import DiceCrossing.Signature
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Module Submodule
variable {A B : Die}

def probabilityBasis (K : IntermediateField ℚ ℝ) (A : Die) : Prop :=
  let S := A.labels.image A.p
  S.card = 3 ∧ LinearIndepOn ℚ id (S : Set ℝ) ∧
    span ℚ (S : Set ℝ) = K.toSubalgebra.toSubmodule

theorem probabilities (K : IntermediateField ℚ ℝ)
    (ha : ∀ i ∈ A.labels, A.weight i ∈ K) :
    ∀ i ∈ A.labels, A.p i ∈ K := by
  let b := A.p (base A)
  have h0 : b ≠ 0 := (A.pos _ (show base A ∈ A.labels from min'_mem ..)).ne'
  have hb : b ∈ K := by
    have hs : (∑ i ∈ A.labels, A.weight i) ∈ K := K.sum_mem ha
    rw [show (∑ i ∈ A.labels, A.weight i) = b⁻¹ by
      unfold Die.weight; rw [←Finset.sum_div,A.total,one_div]; rfl] at hs
    exact inv_inv b ▸ K.inv_mem hs
  intro i hi
  exact (div_mul_cancel₀ (A.p i) h0) ▸ K.mul_mem (ha i hi) hb

theorem dimension_three (g : 3 ≤ dimension A) (ha : three A) :
    (A.labels.image A.p).card = 3 ∧
    LinearIndepOn ℚ id ((A.labels.image A.p) : Set ℝ) := by
  let S := A.labels.image A.p
  have e : (S:Set ℝ) = A.p '' (A.labels : Set ℤ) := coe_image
  have le : 3 ≤ finrank ℚ (span ℚ (S:Set ℝ)) := by rwa [e]
  have ll : S.card ≤ 3 := ha
  exact ⟨le_antisymm ll (le.trans (finrank_span_finset_le_card _)),by
    change LinearIndependent ℚ (fun i : ↥S => (i:ℝ))
    apply linearIndependent_iff_card_le_finrank_span.mpr
    have eq : Set.range (fun i : ↥S => (i:ℝ)) = (S : Set ℝ) := by ext; simp
    rw [Fintype.card_coe,eq]
    exact ll.trans le⟩

theorem basis_of_bound (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    (hr : finrank ℚ K ≤ 3) (g : 3 ≤ dimension A) (ha : three A)
    (h : ∀ i ∈ A.labels, A.weight i ∈ K) :
    finrank ℚ K = 3 ∧ probabilityBasis K A := by
  have le : span ℚ (A.p '' (A.labels:Set ℤ)) ≤ K.toSubalgebra.toSubmodule := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact probabilities K h i hi
  obtain ⟨hc,hl⟩ := dimension_three g ha
  refine ⟨le_antisymm hr (g.trans (Submodule.finrank_mono le)),hc,hl,?_⟩
  rw [coe_image]
  exact Submodule.eq_of_le_of_finrank_le le (hr.trans g)

theorem Deal.bases (d : Deal A B) (ha : three A) (hb : three B)
    (hr : finrank ℚ d.field ≤ 3) :
    finrank ℚ d.field = 3 ∧ probabilityBasis d.field A ∧ probabilityBasis d.field B ∧
      ∃! _τ : d.field →ₐ[ℚ] ℝ, True := by
  have := d.finite
  obtain ⟨ta,tb⟩ := d.weights _ d.gen
  obtain ⟨eq,ea⟩ := basis_of_bound _ hr d.ga ha ta
  exact ⟨eq,ea,(basis_of_bound _ hr d.gb hb tb).2,d.signature hr⟩
end DiceCrossing
