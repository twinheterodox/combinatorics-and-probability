module
public import ArrowTime.Atoms
@[expose] public section

/-! Replacing one coordinate in a finite independent product. -/

noncomputable section
open MeasureTheory Set Function
namespace ArrowTime.Quadrature

variable {I : Type} [Fintype I] [DecidableEq I] {S : I → Type} [∀ i, MeasurableSpace (S i)]
  (μ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (μ i)]
  (i : I) (ν : Measure (S i)) [IsProbabilityMeasure ν]

omit [Fintype I] in
theorem updated_prob : ∀ j, IsProbabilityMeasure (update μ i ν j) := by
  intro j
  by_cases h : j = i
  · subst j
    rw [update_self]
    infer_instance
  rw [update_of_ne h]
  infer_instance

def replace (p : S i × (∀ j, S j)) := update p.2 i p.1

omit [Fintype I] in
theorem replace_measurable : Measurable (replace (S := S) i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [replace,update_self]
    exact measurable_fst
  simp only [replace,update_of_ne h]
  exact (measurable_pi_apply j).comp measurable_snd

theorem replace_preserving : MeasurePreserving (replace i) (ν.prod (Measure.pi μ))
    (Measure.pi (update μ i ν)) := by
  have := updated_prob μ i ν
  refine ⟨replace_measurable i,Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  have eq : replace i ⁻¹' (univ.pi s) = s i ×ˢ univ.pi (update s i univ) := by
    ext ⟨x,z⟩
    simp only [mem_preimage,mem_prod,mem_univ_pi,replace]
    constructor
    · intro h
      refine ⟨by simpa using h i,?_⟩
      intro j
      by_cases e : j = i
      · subst j
        simp
      simpa only [update_of_ne e] using h j
    rintro ⟨h,hz⟩ j
    by_cases e : j = i
    · subst j
      simpa using h
    simpa only [update_of_ne e] using hz j
  rw [Measure.map_apply (replace_measurable i) (MeasurableSet.univ_pi hs),
    eq,Measure.prod_prod,Measure.pi_pi,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => update μ i ν j (s j)) (Finset.mem_univ i)]
  simp only [update_self, measure_univ, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [update_of_ne (Finset.mem_erase.mp hj).1,update_of_ne (Finset.mem_erase.mp hj).1]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : (∀ j, S j) → E} {C : ℝ}

theorem resample (hm : StronglyMeasurable f) (hb : ∀ z, ‖f z‖ ≤ C) :
    (∫ z, f z ∂Measure.pi (update μ i ν)) =
    ∫ x, ∫ z, f (update z i x) ∂Measure.pi μ ∂ν := by
  have h := replace_preserving μ i ν
  have hf := hm.comp_measurable h.measurable
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
  exact integral_prod (f ∘ replace i) (Integrable.of_bound hf.aestronglyMeasurable C
    (.of_forall fun _ => hb _))

end ArrowTime.Quadrature
