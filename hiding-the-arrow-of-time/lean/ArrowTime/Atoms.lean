module
public import ArrowTime.Barycenter
@[expose] public section

/-! Finite laws represented by maps from discrete probability spaces.
The seed space itself need not have measurable singletons. -/

noncomputable section
open MeasureTheory
namespace ArrowTime.Quadrature

structure Atoms (X : Type) where
  n : ℕ
  point : Fin n → X
  law : Measure (Fin n)
  [prob : IsProbabilityMeasure law]

attribute [instance] Atoms.prob

variable {X E : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def finiteLaw (ν : Measure X) : Prop :=
  ∃ d : Atoms X, MeasurePreserving d.point d.law ν

theorem atomic {f : X → E} (hf : Integrable f μ) :
    ∃ d : Atoms X, (∫ z, f (d.point z) ∂d.law) = ∫ x, f x ∂μ := by
  classical
  obtain ⟨t,p,hp,ht,he⟩ := exact_sum hf
  let e := (Fintype.equivFin ↥t).symm
  let w := fun i => p (e i)
  have hw (i) : 0 ≤ w i := hp _ (e i).property
  have tot : ∑ i, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]
    unfold w
    rw [e.sum_comp (fun x => p x.val)]
    exact congrArg ENNReal.ofReal ((Finset.sum_attach t p).trans ht) |>.trans ENNReal.ofReal_one
  let P := PMF.ofFintype _ tot
  let d : Atoms X := { n := Fintype.card ↥t, point := fun i => e i, law := P.toMeasure }
  refine ⟨d,?_⟩
  rw [integral_fintype Integrable.of_finite,← he]
  refine Eq.trans ?_ ((e.sum_comp (fun x => p x.val • f x.val)).trans
    (Finset.sum_attach t (fun x => p x • f x)))
  apply Finset.sum_congr rfl
  intro i _
  have eq : d.law.real {i} = w i := by
    rw [Measure.real_def,show d.law = P.toMeasure from rfl,
      P.toMeasure_apply_singleton _ (measurableSet_singleton _),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw i)]
  rw [eq]

theorem compress {f : X → E} (hf : Integrable f μ) (hm : StronglyMeasurable f) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ finiteLaw ν ∧
      (∫ x, f x ∂ν) = ∫ x, f x ∂μ := by
  obtain ⟨d,hd⟩ := atomic hf
  have h : Measurable d.point := measurable_of_finite _
  refine ⟨d.law.map d.point, (Measure.isProbabilityMeasure_map_iff
    h.aemeasurable).mpr inferInstance, ⟨d,h,rfl⟩, ?_⟩
  exact (integral_map h.aemeasurable hm.aestronglyMeasurable).trans hd

end ArrowTime.Quadrature
