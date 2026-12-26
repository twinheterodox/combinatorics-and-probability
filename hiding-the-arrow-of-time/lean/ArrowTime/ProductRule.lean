module
public import ArrowTime.Resample
@[expose] public section

/-! Exact integration of a bounded vector of observations on independent
seeds by an independent product of finite laws. -/

noncomputable section
open MeasureTheory Function
namespace ArrowTime.Quadrature

variable {I : Type} [Fintype I] {S : I → Type} [∀ i, MeasurableSpace (S i)]
  (μ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (μ i)]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : (∀ j, S j) → E} {C : ℝ}

theorem finite_on (hm : StronglyMeasurable f) (hb : ∀ z, ‖f z‖ ≤ C) (t : Finset I) :
    ∃ ν : ∀ i, Measure (S i), (∀ i, IsProbabilityMeasure (ν i)) ∧
      (∀ i ∈ t, finiteLaw (ν i)) ∧ (∫ z, f z ∂Measure.pi ν) = ∫ z, f z ∂Measure.pi μ := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨μ,fun _ => inferInstance,by simp,rfl⟩
  | @insert i t _ ih =>
    obtain ⟨η,prob,fin,eq⟩ := ih
    have h := hm.comp_measurable (replace_measurable i)
    have hi : Integrable (f ∘ replace i) ((η i).prod (Measure.pi η)) :=
      Integrable.of_bound h.aestronglyMeasurable C (.of_forall fun _ => hb _)
    obtain ⟨ν,hν,hf,avg⟩ := compress hi.integral_prod_left h.integral_prod_right'
    refine ⟨update η i ν,updated_prob η i ν,?_,?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j
        rwa [update_self]
      rw [update_of_ne e]
      exact fin j ((Finset.mem_insert.mp hj).resolve_left e)
    have old := resample η i (η i) hm hb
    rw [update_eq_self] at old
    exact (resample η i ν hm hb).trans (avg.trans (old.symm.trans eq))

def Atoms.weight {X : Type} (d : Atoms X) (i : Fin d.n) := d.law.real {i}

theorem Atoms.total {X : Type} (d : Atoms X) : ∑ i, d.weight i = 1 := by
  simp [weight]

theorem product_sum [DecidableEq I] (hm : StronglyMeasurable f) (hb : ∀ z, ‖f z‖ ≤ C) :
    ∃ d : ∀ i, Atoms (S i),
    (∑ z : ∀ i, Fin (d i).n, (∏ i, (d i).weight (z i)) • f (fun i => (d i).point (z i))) =
      ∫ z, f z ∂Measure.pi μ := by
  classical
  obtain ⟨ν,hν,hf,he⟩ := finite_on μ hm hb Finset.univ
  choose d hd using (fun i => show ∃ a : Atoms (S i), MeasurePreserving a.point a.law (ν i)
    from hf i (Finset.mem_univ _))
  have h := measurePreserving_pi (fun i => (d i).law) ν hd
  refine ⟨d,?_⟩
  rw [← he,← h.map_eq,integral_map h.measurable.aemeasurable hm.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Measure.real_def,Measure.pi_singleton,ENNReal.toReal_prod,Atoms.weight]

end ArrowTime.Quadrature
