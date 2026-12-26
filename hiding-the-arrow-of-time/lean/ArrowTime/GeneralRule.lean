module
public import ArrowTime.ProductRule
public import ArrowTime.Shared
@[expose] public section

/-! Independent seeds from arbitrary probability spaces. A finite product
rule matches every transition probability simultaneously. In particular
the same reduction applies for any initial distribution and any duration. -/

noncomputable section
open MeasureTheory ArrowTime.Quadrature
namespace ArrowTime

variable {w L r : ℕ} {S : Site w L → Type} [∀ i, MeasurableSpace (S i)]

structure GeneralRule (S : Site w L → Type) [∀ i, MeasurableSpace (S i)] (r : ℕ) where
  seed : ∀ i, Measure (S i)
  [prob : ∀ i, IsProbabilityMeasure (seed i)]
  update : Frame w L → (∀ i, S i) → Frame w L
  meas : ∀ x, Measurable (update x)
  nearby : ∀ i x x' z z', Agrees (neighborhood r i) x x' →
    (∀ j ∈ neighborhood r i, z j = z' j) → update x z i = update x' z' i

attribute [instance] GeneralRule.prob

namespace GeneralRule
variable (a : GeneralRule S r)

def transition (x y : Frame w L) : ℝ :=
  ∫ z, noiseLaw (a.update x z) y ∂Measure.pi a.seed

def table (z : ∀ i, S i) (xy : Frame w L × Frame w L) : ℝ :=
  noiseLaw (a.update xy.1 z) xy.2

theorem table_meas : StronglyMeasurable a.table := by
  apply Measurable.stronglyMeasurable
  apply measurable_pi_iff.mpr
  intro xy
  exact (measurable_of_finite (fun b : Frame w L => noiseLaw b xy.2)).comp (a.meas xy.1)

theorem table_bound (z) : ‖a.table z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro xy
  obtain ⟨lo,hi⟩ := noiseLaw_bounds (a.update xy.1 z) xy.2
  unfold table
  rw [Real.norm_eq_abs,abs_of_nonneg (le_trans (by positivity) lo)]
  exact hi.trans (pow_le_one₀ (by norm_num) (by norm_num))

def restrictSeeds (d : ∀ i, Atoms (S i)) : SharedRule (fun i => Fin (d i).n) r where
  weight i := (d i).weight
  nonneg _ _ := measureReal_nonneg
  total i := (d i).total
  update x z := a.update x (fun i => (d i).point (z i))
  nearby := by
    intro i x x' z z' hx hz
    exact a.nearby i x x' _ _ hx fun j hj => congrArg (d j).point (hz j hj)

theorem represent : ∃ d, (a.restrictSeeds d).transition = a.transition := by
  obtain ⟨d,hd⟩ := product_sum a.seed a.table_meas a.table_bound
  refine ⟨d,?_⟩
  funext x y
  have hi : Integrable a.table (Measure.pi a.seed) :=
    Integrable.of_bound a.table_meas.aestronglyMeasurable 1 (.of_forall a.table_bound)
  let P : ((Frame w L × Frame w L) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (x,y)
  have he := congrArg P hd
  rw [map_sum,← P.integral_comp_comm hi] at he
  simp only [map_smul,smul_eq_mul] at he
  exact he

def Private : Prop :=
  ∃ g : ∀ i, Frame w L → S i → Bool,
    (∀ i x x', Agrees (neighborhood r i) x x' → g i x = g i x') ∧
    ∀ i x z, a.update x z i = g i x (z i)

theorem represent_private (hp : a.Private) :
    ∃ (n : Site w L → ℕ) (q : PrivateRule (fun i => Fin (n i)) r),
      q.transition = a.transition := by
  obtain ⟨g,near,hg⟩ := hp
  obtain ⟨d,hd⟩ := a.represent
  let q : PrivateRule (fun i => Fin (d i).n) r :=
    { weight := (a.restrictSeeds d).weight
      nonneg := (a.restrictSeeds d).nonneg
      total := (a.restrictSeeds d).total
      update := fun i x z => g i x ((d i).point z)
      nearby := by
        intro i x x' hx
        rw [near i x x' hx] }
  refine ⟨_,q,Eq.trans ?_ hd⟩
  funext x y
  unfold PrivateRule.transition SharedRule.transition noisy noiseLaw
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg (fun b => channel b (y i)) (hg i x (fun j => (d j).point (z j))).symm

end GeneralRule
end ArrowTime
