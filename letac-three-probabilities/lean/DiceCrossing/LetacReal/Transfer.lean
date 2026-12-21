module

public import DiceCrossing.LetacReal.Field

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {K : IntermediateField ℚ ℝ}

theorem uniform.diff_integral (h : uniform A B) (k : ℤ) :
    IsIntegral ℤ (diffMass A B k) := by
  unfold diffMass
  apply IsIntegral.sum
  rintro ⟨i,j⟩ hp
  obtain ⟨hi,hj,_⟩ := mem_diagonal.mp hp
  exact (h.integral hi).mul (h.swap.integral hj)

theorem uniform.diff_positive (h : uniform A B) {k : ℤ} (hk : k ∈ diffs A B) :
    0 < diffMass A B k := by
  obtain ⟨p,hp,he⟩ := mem_image.mp hk
  apply sum_pos _ ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
  rintro ⟨i,j⟩ ht
  obtain ⟨hi,hj,_⟩ := mem_diagonal.mp ht
  exact mul_pos (h.weight_range hi).1 (h.swap.weight_range hj).1

theorem uniform.compare [FiniteDimensional ℚ K] (h : uniform A B)
    (hr : ∀ k ∈ diffs A B, RealIn K (diffMass A B k)) : (diffs A B).card ≤ (sums A B).card := by
  classical
  have lift (k : ℤ) : ∃ x : K, k ∈ diffs A B →
      (x:ℝ)=diffMass A B k ∧ ∀ σ : K →ₐ[ℚ] ℂ, (σ x).im=0 := by
    by_cases hk : k ∈ diffs A B
    · obtain ⟨x,hx⟩ := hr k hk
      exact ⟨x,fun _ ↦ hx⟩
    exact ⟨0,fun hm ↦ (hk hm).elim⟩
  choose d hd using lift
  have emb : Nonempty (K →ₐ[ℚ] ℂ) := ⟨{ Complex.ofRealHom.comp K.val.toRingHom with
    commutes' := fun r ↦ by simp }⟩
  refine trace_bound _ _ d emb ?_ ?_ (fun i hi ↦ (hd i hi).2) ?_
  · intro i hi
    let f : K →ₐ[ℤ] ℝ := IsScalarTower.toAlgHom ℤ K ℝ
    apply (isIntegral_algHom_iff f f.injective).mp
    change IsIntegral ℤ (d i:ℝ)
    rw [(hd i hi).1]
    exact h.diff_integral i
  · intro i hi h0
    have he := (hd i hi).1
    rw [h0] at he
    exact (h.diff_positive hi).ne he
  · apply K.val.injective
    rw [map_sum,map_natCast]
    refine (sum_congr rfl fun k hk ↦ ?_).trans h.energy.2
    rw [map_pow]
    exact congrArg (· ^ 2) (hd k hk).1

theorem uniform.field_fair [FiniteDimensional ℚ K] (h : uniform A B)
    (ha : ∀ i ∈ A.labels, RealIn K (A.weight i)) : A.fair ∧ B.fair := by
  have other := h.partner_real ha
  have le : (diffs A B).card ≤ (sums A B).card := by
    apply h.compare (K:=K)
    intro k _
    apply RealIn.finiteSum
    rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj,_⟩ := mem_diagonal.mp hp
    exact (ha i hi).mul (other j hj)
  exact ⟨Classical.byContradiction fun e ↦ le.not_gt (h.count (.inl e)),Classical.byContradiction fun e ↦ le.not_gt (h.count (.inr e))⟩

end Letac
