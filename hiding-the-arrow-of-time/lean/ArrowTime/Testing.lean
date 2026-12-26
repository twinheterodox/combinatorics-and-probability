module
public import ArrowTime.Stationary
@[expose] public section

/-! From the logarithmic test to optimal two-frame discrimination.
The square of the overlap is bounded by the product of the total
minimum and total maximum of the two laws. -/

noncomputable section
open Finset Real
namespace ArrowTime

variable {Ω : Type} [Fintype Ω] (μ : Ω → Ω → ℝ)

def info : ℝ := gap μ (fun x y => log (μ x y))

theorem gap_as_mean (f : Ω → Ω → ℝ) :
    gap μ f = ∑ x, ∑ y, μ x y * (f x y - f y x) := by
  simp only [gap, sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  rw [sum_comm]

theorem gap_sub (f g : Ω → Ω → ℝ) :
    gap μ (fun x y => f x y - g x y) = gap μ f - gap μ g := by
  simp only [gap, mul_sub, sum_sub_distrib]

def overlap : ℝ := ∑ x, ∑ y, √(μ x y * μ y x)

private theorem tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    exp c * (a * (1-c) - a * (log a - log b) / 2) ≤ √(a*b) := by
  let t := (log b - log a) / 2
  have e : a * exp t = √(a*b) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, sq (exp t), ← exp_add,
      show t + t = log b - log a by unfold t; ring, exp_sub, exp_log ha, exp_log hb]
    field_simp
  rw [← e]
  calc
    _ = a * exp c * (t - c + 1) := by unfold t; ring
    _ ≤ a * exp c * exp (t-c) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
    _ = _ := by rw [mul_assoc, ← exp_add, add_sub_cancel]

variable {μ}

theorem overlap_lower (hp : ∀ x y, 0 < μ x y) (ht : ∑ x, ∑ y, μ x y = 1) :
    exp (-(info μ)/2) ≤ overlap μ := by
  let c := -(info μ)/2
  have h := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ)
    (fun y _ => tangent (hp x y) (hp y x) c))
  simp only [← mul_sum, sum_sub_distrib, ← sum_mul, ← sum_div, ht] at h
  have e : (∑ x, ∑ y, μ x y * (log (μ x y) - log (μ y x))) = info μ :=
    (gap_as_mean μ _).symm
  rw [e] at h
  calc
    _ = exp c * (1 * (1 - c) - info μ / 2) := by unfold c; ring
    _ ≤ _ := h

theorem overlap_upper_sq (hp : ∀ x y, 0 < μ x y) (ht : ∑ x, ∑ y, μ x y = 1) :
    (overlap μ)^2 ≤ 4 * error μ * (1 - error μ) := by
  let lo (p : Ω × Ω) := min (μ p.1 p.2) (μ p.2 p.1)
  let hi (p : Ω × Ω) := max (μ p.1 p.2) (μ p.2 p.1)
  have nn (p : Ω × Ω) : 0 ≤ lo p := le_min (hp _ _).le (hp _ _).le
  have mm (p : Ω × Ω) : 0 ≤ hi p := le_max_of_le_left (hp _ _).le
  have hs : ∑ p, lo p = 2 * error μ := by
    rw [Fintype.sum_prod_type]
    unfold error lo
    ring
  have rev : ∑ x, ∑ y, μ y x = 1 := by rw [sum_comm]; exact ht
  have both : (∑ p, lo p) + (∑ p, hi p) = 2 := by
    rw [← sum_add_distrib, Fintype.sum_prod_type]
    simp only [lo, hi, min_add_max, sum_add_distrib, ht, rev]
    norm_num
  have big : ∑ p, hi p = 2 - 2 * error μ := by linarith
  have val (p : Ω × Ω) : √(lo p) * √(hi p) = √(μ p.1 p.2 * μ p.2 p.1) := by
    rw [← Real.sqrt_mul (nn p)]
    exact congrArg Real.sqrt (min_mul_max _ _)
  have h := sum_mul_sq_le_sq_mul_sq univ (fun p => √(lo p)) (fun p => √(hi p))
  simp only [val, Real.sq_sqrt (nn _), Real.sq_sqrt (mm _), hs, big, Fintype.sum_prod_type] at h
  unfold overlap
  linarith

theorem testing_sq (hp : ∀ x y, 0 < μ x y) (ht : ∑ x, ∑ y, μ x y = 1) :
    exp (-(info μ)) ≤ 4 * error μ * (1 - error μ) := by
  have hs := pow_le_pow_left₀ (exp_pos _).le (overlap_lower hp ht) 2
  rw [sq (exp _), ← exp_add, show -(info μ)/2 + -(info μ)/2 = -(info μ) by ring] at hs
  exact hs.trans (overlap_upper_sq hp ht)

theorem testing (hp : ∀ x y, 0 < μ x y) (ht : ∑ x, ∑ y, μ x y = 1)
    {d : ℝ} (hd : info μ ≤ d) :
    (1 - √(1 - exp (-d))) / 2 ≤ error μ ∧ exp (-d) / 4 ≤ error μ ∧ error μ ≤ 1/2 := by
  have h := (exp_le_exp.mpr (neg_le_neg hd)).trans (testing_sq hp ht)
  refine ⟨?_,?_,?_⟩
  · have v : (1 - 2 * error μ)^2 ≤ 1 - exp (-d) := by nlinarith
    linarith [Real.le_sqrt_of_sq_le v]
  · nlinarith [sq_nonneg (error μ)]
  · unfold error
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [← ht]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => min_le_left _ _

end ArrowTime
