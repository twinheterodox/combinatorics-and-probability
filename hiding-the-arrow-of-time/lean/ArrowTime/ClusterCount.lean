module
public import Mathlib
@[expose] public section

/-! Count possible unions of error clusters without choosing walks or
spanning trees. For fixed starting sites each union is determined by the
occupied sites and a vacant boundary. The compatible completions of two
different unions are disjoint. -/

noncomputable section
open Finset
namespace ArrowTime.Clusters

variable {P : Type} [DecidableEq P] (N : P → Finset P)

def halo (T : Finset P) : Finset P := T ∪ T.biUnion N

def Grows (A T : Finset P) : Prop :=
  A ⊆ T ∧ ∀ S : Finset P, A ⊆ S → (∀ i ∈ S, ∀ j ∈ N i, j ∈ T → j ∈ S) → T ⊆ S

theorem halo_size {D : ℕ} (degree : ∀ i, (N i).card ≤ D) (T : Finset P) :
    (halo N T).card ≤ (D+1)*T.card := by
  have bound : (T.biUnion N).card ≤ T.card * D :=
    card_biUnion_le.trans ((sum_le_sum fun i _ => degree i).trans_eq (by simp))
  unfold halo
  rw [add_mul,one_mul,mul_comm D]
  exact (card_union_le _ _).trans (by omega)

variable [Fintype P]

def completions (T : Finset P) : Finset (Finset P) :=
  (halo N T)ᶜ.powerset.image (fun W => T ∪ W)

theorem completions_size (T : Finset P) :
    (completions N T).card = 2^(Fintype.card P - (halo N T).card) := by
  have outside (W : Finset P) (h : W ∈ (halo N T)ᶜ.powerset) (i : P) (hi : i ∈ W) :
      i ∉ T := by
    have he := mem_compl.mp (mem_powerset.mp h hi)
    exact fun hT => he (mem_union_left _ hT)
  rw [completions,card_image_of_injOn,card_powerset,card_compl]
  intro U hU V hV eq
  ext i
  by_cases e : i ∈ T
  · exact iff_of_false (fun hu => outside U hU i hu e) (fun hv => outside V hV i hv e)
  change T ∪ U = T ∪ V at eq
  simpa [e] using (show i ∈ T ∪ U ↔ i ∈ T ∪ V by rw [eq])

theorem completions_sub {A T U X : Finset P} (h : Grows N A T) (a : A ⊆ U)
    (ht : X ∈ completions N T) (hu : X ∈ completions N U) : T ⊆ U := by
  obtain ⟨V,_,rfl⟩ := mem_image.mp ht
  obtain ⟨W,hW,eq⟩ := mem_image.mp hu
  apply h.2 U a
  intro i hi j hj ht
  have hj' : j ∈ U ∪ W := eq.symm ▸ mem_union_left V ht
  refine (mem_union.mp hj').resolve_right fun hw => ?_
  have e := mem_compl.mp (mem_powerset.mp hW hw)
  exact e (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hj⟩))

theorem count (A : Finset P) (F : Finset (Finset P)) (h : ∀ T ∈ F, Grows N A T) :
    ∑ T ∈ F, 2^(Fintype.card P - (halo N T).card) ≤ 2^Fintype.card P := by
  have dis : Set.PairwiseDisjoint (↑F) (completions N) := by
    intro T ht U hu ne
    apply disjoint_left.mpr
    intro X ht' hu'
    exact ne (Subset.antisymm (completions_sub N (h T ht) (h U hu).1 ht' hu')
      (completions_sub N (h U hu) (h T ht).1 hu' ht'))
  simp_rw [← completions_size N]
  rw [← card_biUnion dis]
  simpa using card_le_univ (F.biUnion (completions N))

theorem weighted_count {D : ℕ} (degree : ∀ i, (N i).card ≤ D)
    (A : Finset P) (F : Finset (Finset P)) (h : ∀ T ∈ F, Grows N A T) :
    ∑ T ∈ F, ((2:ℝ)^(D+1))⁻¹ ^ T.card ≤ 1 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^Fintype.card P by positivity)
  rw [one_mul,sum_mul]
  have bound := count N A F h
  apply le_trans _ (show (∑ T ∈ F, (2:ℝ)^(Fintype.card P - (halo N T).card)) ≤
    2^Fintype.card P by exact_mod_cast bound)
  apply sum_le_sum
  intro T _
  rw [inv_pow,← pow_mul,inv_mul_le_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := halo_size N degree T; omega)

end ArrowTime.Clusters
