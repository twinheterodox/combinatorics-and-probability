module

public import DiceCrossing.LetacReal.Transfer

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die}

theorem in_one_field (S : Finset ℝ) (ht : ∀ x ∈ S, totallyReal x) :
    ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧ ∀ x ∈ S, RealIn K x := by
  let K := IntermediateField.adjoin ℚ (S:Set ℝ)
  exact ⟨K,IntermediateField.finiteDimensional_adjoin (fun x hx ↦ (ht x hx).1.isIntegral),
    fun x hx ↦ (ht x hx).lift (IntermediateField.subset_adjoin ℚ (S:Set ℝ) hx)⟩

theorem uniform.from_one (h : uniform A B) (ht : ∀ i ∈ A.labels, totallyReal (A.p i)) :
    A.fair ∧ B.fair := by
  classical
  have hs (x) (hx : x ∈ A.labels.image A.p) : totallyReal x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ht i hi
  obtain ⟨K,hK,hr⟩ := in_one_field _ hs
  have lift (i) (hi : i ∈ A.labels) := hr _ (mem_image_of_mem _ hi)
  exact h.field_fair (K:=K) (fun i hi ↦ (lift i hi).div (lift _ (min'_mem ..)))

theorem uniform.totally_real (h : uniform A B)
    (ht : (∀ i ∈ A.labels, totallyReal (A.p i)) ∨ (∀ j ∈ B.labels, totallyReal (B.p j))) :
    A.fair ∧ B.fair := ht.elim h.from_one (fun e ↦ (h.swap.from_one e).symm)

theorem uniform.real_differences (h : uniform A B)
    (ht : ∀ k ∈ diffs A B, totallyReal (diffMass A B k)) : A.fair ∧ B.fair := by
  classical
  have hs (x) (hx : x ∈ (diffs A B).image (diffMass A B)) : totallyReal x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ht i hi
  obtain ⟨K,hK,hr⟩ := in_one_field _ hs
  have le := h.compare (K:=K) (fun k hk ↦ hr _ (mem_image_of_mem _ hk))
  by_contra! hn
  exact le.not_gt (h.count (by tauto))

theorem uniform.algebraic (h : uniform A B) {x : ℤ} (hx : x ∈ A.labels) :
    IsAlgebraic ℚ (A.p x) := by
  have hi (i) (hm : i ∈ A.labels) : IsIntegral ℚ (A.weight i) := (h.integral hm).tower_top
  have hs : IsIntegral ℚ (∑ i ∈ A.labels, A.weight i) := IsIntegral.sum _ hi
  have eq : A.p x = A.weight x / (∑ i ∈ A.labels, A.weight i) := by
    simp only [Die.weight,← sum_div,A.total]
    have hp := (A.pos _ (min'_mem _ A.nonempty)).ne'
    field_simp
  rw [eq]
  rw [div_eq_mul_inv]
  exact ((hi x hx).mul hs.inv).isAlgebraic
end Letac
