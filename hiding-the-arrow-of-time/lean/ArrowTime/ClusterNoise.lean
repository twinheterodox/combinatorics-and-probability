module
public import ArrowTime.ClusterCount
public import ArrowTime.TileDecoder
@[expose] public section

/-! Fixed-set error bounds imply a tail estimate for a union of residual
components selected after observing the noise. Only the anchors and the
lower bound on size must be fixed in advance. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Clusters

variable {Y P I : Type} [Fintype Y] {μ : Y → ℝ}

def mass (μ : Y → ℝ) (p : Y → Prop) : ℝ := ∑ y, if p y then μ y else 0

theorem mass_cover (hμ : ∀ y, 0 ≤ μ y) {p : Y → Prop} (F : Finset I) (q : I → Y → Prop)
    (cover : ∀ y, p y → ∃ i ∈ F, q i y) :
    mass μ p ≤ ∑ i ∈ F, mass μ (q i) := by
  unfold mass
  rw [sum_comm (s := F)]
  refine sum_le_sum fun y _ => ?_
  have nn (i : I) (_ : i ∈ F) : 0 ≤ if q i y then μ y else 0 := by
    split <;> simp [hμ]
  split
  · rename_i hp
    obtain ⟨i,hi,h⟩ := cover y hp
    simpa [h] using single_le_sum nn hi
  · exact sum_nonneg nn

variable [DecidableEq P] [Fintype P] {s : ℝ} {g : Y → P → Bit} {u : P → Bit}

def errors (v u : P → Bit) : Finset P := univ.filter fun i => v i ≠ u i

theorem fixed_set (hμ : ∀ y, 0 ≤ μ y) (fail : Code.Failures μ g u (s^2))
    (hs : 0 ≤ s) (hs' : s ≤ 1) (T : Finset P) :
    mass μ (fun y => T.card ≤ 2 * (T ∩ errors (g y) u).card) ≤ (2*s)^T.card := by
  let F := T.powerset.filter fun W => T.card ≤ 2*W.card
  have cover (y : Y) (h : T.card ≤ 2 * (T ∩ errors (g y) u).card) :
      ∃ W ∈ F, ∀ i ∈ W, g y i ≠ u i := by
    refine ⟨_,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,h⟩,?_⟩
    exact fun i hi => (mem_filter.mp (mem_inter.mp hi).2).2
  apply le_trans (mass_cover hμ F (fun W y => ∀ i ∈ W, g y i ≠ u i) cover)
  calc
    _ ≤ ∑ _W ∈ F, s^T.card := by
      refine sum_le_sum fun W hW => le_trans ?_ ((fail W).trans ?_)
      · unfold mass
        exact le_of_eq (sum_congr rfl (fun y _ => by split_ifs <;> rfl))
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hs hs' (mem_filter.mp hW).2
    _ ≤ ∑ _W ∈ T.powerset, s^T.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by simp [mul_pow]

def Witness (N : P → Finset P) (A : Finset P) (v : ℕ) (E : Finset P) : Prop :=
  ∃ T, Grows N A T ∧ v ≤ T.card ∧ T.card ≤ 2 * (T ∩ E).card

theorem tail (N : P → Finset P) {D : ℕ} (degree : ∀ i, (N i).card ≤ D)
    (hμ : ∀ y, 0 ≤ μ y) (fail : Code.Failures μ g u (s^2))
    (hs : 0 ≤ s) (small : 2^(D+1)*(2*s) ≤ 1) (A : Finset P) (v : ℕ) :
    mass μ (fun y => Witness N A v (errors (g y) u)) ≤ (2^(D+1)*(2*s))^v := by
  let F := univ.filter fun T => Grows N A T ∧ v ≤ T.card
  let σ := 2^(D+1)*(2*s)
  have pos : 0 ≤ σ := by unfold σ; positivity
  have hs' : s ≤ 1 := by
    have := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := D+1)
    nlinarith
  apply le_trans (mass_cover hμ F
    (fun T y => T.card ≤ 2 * (T ∩ errors (g y) u).card) (by
      rintro y ⟨T,ht,hv,he⟩
      exact ⟨T,mem_filter.mpr ⟨mem_univ _,ht,hv⟩,he⟩))
  calc
    _ ≤ ∑ T ∈ F, ((2:ℝ)^(D+1))⁻¹ ^ T.card * σ^v := by
      refine sum_le_sum fun T hT => (fixed_set hμ fail hs hs' T).trans ?_
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one pos small (mem_filter.mp hT).2.2) (by positivity))
      rw [← mul_pow]
      unfold σ
      rw [inv_mul_cancel_left₀ (by positivity)]
    _ ≤ 1 * σ^v := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (weighted_count N degree A F fun T ht => (mem_filter.mp ht).2.1) (by positivity)
    _ = _ := one_mul _

end ArrowTime.Clusters
