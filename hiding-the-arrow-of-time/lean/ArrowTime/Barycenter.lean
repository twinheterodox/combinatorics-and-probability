module
public import Mathlib
@[expose] public section

/-! Exact finite quadrature in finite dimension. Work in a minimal linear
subspace carrying the centered law. A separating linear functional at the
origin would have to vanish almost surely, contradicting minimality. -/

noncomputable section
open MeasureTheory Set
namespace ArrowTime.Quadrature

variable {X E : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : X → E} {s : Set E}

theorem full_span (hf : Integrable f μ) (avg : ∫ x, f x ∂μ = 0)
    (hs : Convex ℝ s) (mem : ∀ᵐ x ∂μ, f x ∈ s)
    (full : ∀ p : Submodule ℝ E, (∀ᵐ x ∂μ, f x ∈ p) → p = ⊤) : (0 : E) ∈ s := by
  let A := affineSpan ℝ s
  have ha : ∀ᵐ x ∂μ, f x ∈ A := mem.mono (fun _ hx => subset_affineSpan ℝ s hx)
  have zero : (0 : E) ∈ A := by
    rw [← avg]
    exact A.convex.integral_mem A.isClosed_of_finiteDimensional ha hf
  have top : A.direction = ⊤ := by
    apply full
    filter_upwards [ha] with x hx
    simpa using AffineSubspace.vsub_mem_direction hx zero
  have int : (interior s).Nonempty :=
    hs.interior_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0,zero⟩).mp top)
  by_contra bad
  obtain ⟨L,ne,sep⟩ := geometric_hahn_banach_of_nonempty_interior_point hs
    (fun h => bad (interior_subset h)) int
  have ez : ∫ x, -L (f x) ∂μ = 0 := by
    rw [integral_neg,L.integral_comp_comm hf,avg,map_zero,neg_zero]
  have nn : 0 ≤ᵐ[μ] (fun x => -L (f x)) := by
    filter_upwards [mem] with x hx
    simpa using sep _ hx
  have van := (integral_eq_zero_iff_of_nonneg_ae nn (L.integrable_comp hf).neg).mp ez
  have ker : LinearMap.ker L.toLinearMap = ⊤ := by
    apply full
    filter_upwards [van] with x hx
    exact LinearMap.mem_ker.mpr (neg_eq_zero.mp hx)
  apply ne
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun (LinearMap.ker_eq_top.mp ker) x

theorem centered (hf : Integrable f μ) (avg : ∫ x, f x ∂μ = 0)
    (hs : Convex ℝ s) (mem : ∀ᵐ x ∂μ, f x ∈ s) : (0 : E) ∈ s := by
  let supported : Set (Submodule ℝ E) := {p | ∀ᵐ x ∂μ, f x ∈ p}
  obtain ⟨p,hp,minimal⟩ := wellFounded_lt.has_min supported
    ⟨⊤,show ∀ᵐ x ∂μ, f x ∈ (⊤ : Submodule ℝ E) by simp⟩
  obtain ⟨q,hq⟩ := p.exists_isCompl
  let P : E →L[ℝ] p := LinearMap.toContinuousLinearMap (p.projectionOnto q hq)
  have eq : ∀ᵐ x ∂μ, (P (f x) : E) = f x := by
    filter_upwards [show ∀ᵐ x ∂μ, f x ∈ p from hp] with x hx
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hq ⟨f x,hx⟩)
  have full : ∀ t : Submodule ℝ p, (∀ᵐ x ∂μ, P (f x) ∈ t) → t = ⊤ := by
    intro t ht
    have good : t.map p.subtype ∈ supported := by
      filter_upwards [eq,ht] with x hx h
      exact ⟨_,h,hx⟩
    apply Submodule.map_injective_of_injective p.subtype_injective
    rw [p.map_subtype_top]
    exact (p.map_subtype_le t).eq_or_lt.resolve_right (minimal _ good)
  have avg' : ∫ x, P (f x) ∂μ = 0 := by rw [P.integral_comp_comm hf,avg,map_zero]
  have mem' : ∀ᵐ x ∂μ, P (f x) ∈ p.subtype ⁻¹' s := by
    filter_upwards [eq,mem] with x hx h
    exact show (P (f x) : E) ∈ s from hx.symm ▸ h
  exact full_span (E := ↥p) (s := p.subtype ⁻¹' s) (P.integrable_comp hf) avg' (hs.linear_preimage p.subtype) mem' full

theorem integral_mem (hf : Integrable f μ) (hs : Convex ℝ s)
    (mem : ∀ᵐ x ∂μ, f x ∈ s) : (∫ x, f x ∂μ) ∈ s := by
  let c := ∫ x, f x ∂μ
  have h : ∫ x, f x - c ∂μ = 0 := by
    rw [integral_sub hf (integrable_const _),integral_const]
    simp [c]
  have m : ∀ᵐ x ∂μ, (f x - c) ∈ (fun y => y + c) ⁻¹' s := by simpa
  have e := centered (hf.sub (integrable_const _)) h (hs.translate_preimage_left c) m
  simpa [c] using e

theorem exact_sum (hf : Integrable f μ) :
    ∃ (t : Finset X) (p : X → ℝ), (∀ x ∈ t, 0 ≤ p x) ∧ (∑ x ∈ t, p x) = 1 ∧
      (∑ x ∈ t, p x • f x) = ∫ x, f x ∂μ := by
  have h := integral_mem hf (convex_convexHull ℝ (range f))
    (Filter.Eventually.of_forall fun x => subset_convexHull ℝ _ (mem_range_self x))
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨t,p,hp,ht,e⟩ := h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ht] at e
  exact ⟨t,p,hp,ht,e⟩

end ArrowTime.Quadrature
