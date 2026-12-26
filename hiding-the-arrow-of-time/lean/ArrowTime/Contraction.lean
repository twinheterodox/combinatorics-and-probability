module
public import Mathlib
@[expose] public section

/-! Contraction for a positive finite kernel. A pair of backward
likelihoods is kept between two scalar multiples, so the argument
does not divide by a possibly vanishing individual seed weight. -/

noncomputable section
open Finset
namespace ArrowTime.Strip

variable {X : Type} [Fintype X]

def mean (w f : X → ℝ) : ℝ := ∑ i, w i * f i

theorem mean_bound {w f g : X → ℝ} (hw : ∀ i, 0 ≤ w i) {b : ℝ}
    (h : ∀ i, b * f i ≤ g i) : b * mean w f ≤ mean w g := by
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i) (hw i)

theorem mean_upper {w f g : X → ℝ} (hw : ∀ i, 0 ≤ w i) {b : ℝ}
    (h : ∀ i, g i ≤ b * f i) : mean w g ≤ b * mean w f := by
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i) (hw i)

theorem mean_pos {w f : X → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hf : ∀ i, 0 < f i) : 0 < mean w f := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    have b := sum_nonpos (s := univ) (fun j _ => h j)
    rw [ht] at b
    norm_num at b
  exact sum_pos' (fun j _ => mul_nonneg (hw j) (hf j).le)
    ⟨i,mem_univ _,mul_pos hi (hf i)⟩

def Bracket (f g : X → ℝ) (b c : ℝ) : Prop :=
  ∀ i, b * f i ≤ g i ∧ g i ≤ c * f i

variable {ν f g : X → ℝ} {b c a : ℝ}

theorem Bracket.ratio (h : Bracket f g b c) (hn : ∀ i, 0 ≤ ν i)
    (hp : 0 < mean ν f) : b ≤ mean ν g / mean ν f ∧ mean ν g / mean ν f ≤ c :=
  ⟨(le_div_iff₀ hp).mpr (mean_bound hn fun i => (h i).1),
    (div_le_iff₀ hp).mpr (mean_upper hn fun i => (h i).2)⟩

def step (ν : X → ℝ) (K : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  mean (fun i => ν i * K x i) f

variable {K : X → X → ℝ}

theorem step_mono (hn : ∀ i, 0 ≤ ν i) (hf : ∀ i, 0 ≤ f i)
    (hu : ∀ x i, K x i ≤ 1) (x : X) : step ν K f x ≤ mean ν f := by
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (hn i) (hu x i)) (hf i)

theorem step_pos (hn : ∀ i, 0 ≤ ν i) (ht : ∑ i, ν i = 1)
    (hf : ∀ i, 0 < f i) (hk : ∀ x i, 0 < K x i) (x : X) : 0 < step ν K f x := by
  have h := mean_pos hn ht (fun i => mul_pos (hk x i) (hf i))
  simpa only [step, mean, mul_assoc] using h

theorem Bracket.step (h : Bracket f g b c) (hn : ∀ i, 0 ≤ ν i)
    (hk : ∀ x i, 0 ≤ K x i) :
    Bracket (Strip.step ν K f) (Strip.step ν K g) b c := by
  intro x
  have w (i) := mul_nonneg (hn i) (hk x i)
  exact ⟨mean_bound w (fun i => (h i).1),mean_upper w (fun i => (h i).2)⟩

private theorem residual (ν : X → ℝ) (K : X → X → ℝ) (a : ℝ) (x : X) (f : X → ℝ) :
    mean (fun i => ν i * (K x i - a)) f = step ν K f x - a * mean ν f := by
  unfold step mean
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- All new prediction ratios lie in an interval of width (1-a)(c-b).
The common center uses the original weights tilted by the future likelihood. -/
theorem Bracket.contract (h : Bracket f g b c) (hn : ∀ i, 0 ≤ ν i)
    (ht : ∑ i, ν i = 1) (hf : ∀ i, 0 < f i) (ha : 0 ≤ a)
    (hl : ∀ x i, a ≤ K x i) (hu : ∀ x i, K x i ≤ 1) :
    ∃ b' c', Bracket (Strip.step ν K f) (Strip.step ν K g) b' c' ∧
      c' - b' = (1-a) * (c-b) := by
  let m := mean ν g / mean ν f
  have hp := mean_pos hn ht hf
  obtain ⟨hbm,hmc⟩ := h.ratio hn hp
  have hm : m * mean ν f = mean ν g := div_mul_cancel₀ _ hp.ne'
  refine ⟨(1-a)*b + a*m, (1-a)*c + a*m, ?_, by ring⟩
  intro x
  have he := step_mono hn (fun i => (hf i).le) hu x
  have nn (i) := mul_nonneg (hn i) (sub_nonneg.mpr (hl x i))
  have lo := mean_bound nn (fun i => (h i).1)
  have up := mean_upper nn (fun i => (h i).2)
  rw [residual, residual, ← hm] at lo up
  constructor
  · have h' := mul_le_mul_of_nonneg_left he (mul_nonneg ha (sub_nonneg.mpr
      (show b ≤ m from hbm)))
    linarith
  · have h' := mul_le_mul_of_nonneg_left he (mul_nonneg ha (sub_nonneg.mpr
      (show m ≤ c from hmc)))
    linarith

end ArrowTime.Strip
