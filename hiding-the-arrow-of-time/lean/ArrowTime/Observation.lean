module
public import ArrowTime.Private
@[expose] public section

/-! From the distributions of two fixed reads to every local statistic.
The complete-frame viewer can randomize, but a deterministic choice attains the optimum. -/

noncomputable section
open Finset
namespace ArrowTime

variable {Ω : Type} [Fintype Ω]

/-- d x y is the probability that the viewer answers "backward". -/
def risk (μ d : Ω → Ω → ℝ) : ℝ :=
  (∑ x, ∑ y, (μ x y * d x y + μ y x * (1 - d x y))) / 2

theorem error_optimal (μ : Ω → Ω → ℝ) :
    IsLeast {p | ∃ d : Ω → Ω → ℝ, (∀ x y, d x y ∈ Set.Icc (0 : ℝ) 1) ∧ risk μ d = p}
      (error μ) := by
  constructor
  · refine ⟨fun x y => if μ x y ≤ μ y x then 1 else 0, ?_, ?_⟩
    · intro x y
      by_cases h : μ x y ≤ μ y x <;> simp [h]
    · unfold risk error
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : μ x y ≤ μ y x
      · simp [h]
      · simp [h, min_eq_right (le_of_not_ge h)]
  · rintro _ ⟨d, hd, rfl⟩
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have h := (hd x y)
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left (μ x y) (μ y x)) h.1
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right (μ x y) (μ y x)) (sub_nonneg.mpr h.2)
    linarith

variable {w L k r : ℕ} {μ : Frame w L → Frame w L → ℝ}

/-- Padding unseen bits by false encodes a transcript with a known, fixed set of queries. -/
def view (S : Finset (Site w L)) (x : Frame w L) : Frame w L :=
  fun i => if i ∈ S then x i else false

def FixedReads (μ : Frame w L → Frame w L → ℝ) (k : ℕ) : Prop :=
  ∀ S : Finset (Site w L), S.card ≤ k → ∀ z : Frame w L × Frame w L,
    (∑ x, ∑ y, if (view S x, view S y) = z then μ x y else 0) =
    (∑ x, ∑ y, if (view S x, view S y) = z then μ y x else 0)

theorem FixedReads.pairBlind (reads : FixedReads μ k) : PairBlind μ k := by
  intro S hk f hf
  let term (z : Frame w L × Frame w L) (x y : Frame w L) :=
    if (view S x, view S y) = z then f z.1 z.2 else 0
  have agree (x : Frame w L) : Agrees S x (view S x) := by
    intro i hi
    simp [view, hi]
  have expansion : f = fun x y => ∑ z, term z x y := by
    funext x y
    simpa [term] using hf x y _ _ (agree x) (agree y)
  rw [expansion, gap_sum μ term]
  apply sum_eq_zero
  intro z _
  have h := sub_eq_zero.mpr (reads S hk z)
  have eq := congrArg (fun t => t * f z.1 z.2) h
  simp only [← sum_sub_distrib, sum_mul, zero_mul] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hxy : (view S x, view S y) = z <;> simp [term, hxy]

theorem private_advantage (a : PrivateLaw μ r) {α : ℝ}
    (reads : FixedReads μ ⌊α * w * L⌋₊) (d : Frame w L → Frame w L → ℝ)
    (hd : ∀ x y, d x y ∈ Set.Icc (0 : ℝ) 1) (advantage : risk μ d < 1/2) :
    α * L < 2 * (r : ℝ) + 1 :=
  private_seeds_lower_bound a reads.pairBlind
    (lt_of_le_of_lt ((error_optimal μ).2 ⟨d, hd, rfl⟩) advantage)

end ArrowTime
