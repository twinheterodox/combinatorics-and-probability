module
public import ArrowTime.Likelihood
public import ArrowTime.Testing
@[expose] public section

/-! The logarithmic cost of omitting a set of outputs. No conditional
probability with a zero denominator occurs, since every output is noisy. -/

noncomputable section
open Finset
open Real (log log_mul log_pow log_inv)
namespace ArrowTime

theorem gap_bound {Ω : Type} [Fintype Ω] {μ : Ω → Ω → ℝ}
    (hp : ∀ x y, 0 < μ x y) (ht : ∑ x, ∑ y, μ x y = 1)
    (f : Ω → Ω → ℝ) {d : ℝ} (hd : ∀ x y, f x y - f y x ≤ d) : gap μ f ≤ d := by
  rw [gap_as_mean]
  calc
    _ ≤ ∑ x, ∑ y, μ x y * d := sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hd x y) (hp x y).le
    _ = _ := by simp_rw [← sum_mul, ht, one_mul]

namespace SharedRule

variable {w L r : ℕ} {S : Site w L → Type} [∀ i, Fintype (S i)]
variable (a : SharedRule S r) (x y : Frame w L) {T U : Finset (Site w L)}

theorem likelihood_sandwich (sub : T ⊆ U) :
    a.likelihood x y T * (1/100 : ℝ)^(U \ T).card ≤ a.likelihood x y U ∧
      a.likelihood x y U ≤ a.likelihood x y T := by
  have split (z : ∀ i, S i) :
      a.emission x y U z = a.emission x y T z * a.emission x y (U \ T) z := by
    unfold emission
    have dis : Disjoint T (U \ T) := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
    have e : T ∪ (U \ T) = U := by ext i; simp only [mem_union, mem_sdiff]; exact ⟨fun h => h.elim (fun hi => sub hi) And.left,fun hi => or_iff_not_imp_left.mpr fun hn => ⟨hi,hn⟩⟩
    rw [← prod_union dis, e]
  unfold likelihood
  rw [sum_mul]
  constructor
  · refine sum_le_sum fun z _ => ?_
    rw [split, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (a.emission_bounds x y _ z).1 (a.emission_pos x y _ z).le) (a.mass_nonneg z)
  · refine sum_le_sum fun z _ => ?_
    rw [split]
    apply mul_le_mul_of_nonneg_left _ (a.mass_nonneg z)
    apply mul_le_of_le_one_right (a.emission_pos x y _ z).le
    exact (a.emission_bounds x y _ z).2.trans (pow_le_one₀ (by norm_num) (by norm_num))

def logPart (T : Finset (Site w L)) (x y : Frame w L) : ℝ := log (a.likelihood x y T)

theorem logPart_bounds (sub : T ⊆ U) :
    -((U \ T).card : ℝ) * log 100 ≤ a.logPart U x y - a.logPart T x y ∧
    a.logPart U x y - a.logPart T x y ≤ 0 := by
  obtain ⟨lower,upper⟩ := a.likelihood_sandwich x y sub
  have h := Real.log_le_log (mul_pos (a.likelihood_pos x y T) (by positivity)) lower
  rw [log_mul (a.likelihood_pos x y T).ne' (by positivity), log_pow, one_div, log_inv] at h
  unfold logPart
  exact ⟨by linarith, sub_nonpos.mpr (Real.log_le_log (a.likelihood_pos x y U) upper)⟩

theorem logPart_factor (J : Finset (Site w L)) (dis : Disjoint T U)
    (inside : ∀ i ∈ T, neighborhood r i ⊆ J)
    (outside : ∀ i ∈ U, ∀ j ∈ neighborhood r i, j ∉ J) :
    a.logPart (T ∪ U) = fun x y => a.logPart T x y + a.logPart U x y := by
  funext x y
  unfold logPart
  rw [a.likelihood_factor x y T U J dis inside outside,
    log_mul (a.likelihood_pos x y T).ne' (a.likelihood_pos x y U).ne']

variable {a} {π : Frame w L → ℝ}

theorem Stationary.info_eq (h : a.Stationary π) :
    info (a.joint π) = gap (a.joint π) (a.logPart univ) := by
  have e : (fun x y => log (a.joint π x y)) =
      fun x y => log (π x) + a.logPart univ x y := by
    funext x y
    exact log_mul (h.pos x).ne' (a.positive x y).ne'
  rw [info, e, gap_add, gap_first h.marginals, zero_add]

theorem Stationary.omission (h : a.Stationary π) (sub : T ⊆ U) :
    gap (a.joint π) (a.logPart U) ≤
      gap (a.joint π) (a.logPart T) + (U \ T).card * log 100 := by
  have b : gap (a.joint π) (fun x y => a.logPart U x y - a.logPart T x y) ≤
      (U \ T).card * log 100 := by
    apply gap_bound h.joint_pos h.mass
    intro x y
    linarith [(a.logPart_bounds x y sub).2, (a.logPart_bounds y x sub).1]
  rw [gap_sub] at b
  linarith

theorem logPart_gap_zero {k : ℕ} (blind : PairBlind (a.joint π) k)
    (J : Finset (Site w L)) (small : J.card ≤ k)
    (inside : ∀ i ∈ T, neighborhood r i ⊆ J) :
    gap (a.joint π) (a.logPart T) = 0 := by
  apply blind J small
  intro x y x' y' hx hy
  exact congrArg log (a.likelihood_local x y T J inside x' y' hx hy)

end SharedRule
end ArrowTime
