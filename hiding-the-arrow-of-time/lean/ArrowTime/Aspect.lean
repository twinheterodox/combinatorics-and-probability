module
public import ArrowTime.GeneralMovie
@[expose] public section

/-! Bounds for the logarithmic range scale and thin subsequences. -/
noncomputable section
open Filter Real
namespace ArrowTime

theorem eventually_log (A : ℝ) (h : 0 < A) :
    ∀ᶠ L : ℕ in atTop, A * log L ≤ L := by
  have large : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [large.eventually (isLittleO_log_id_atTop.bound (inv_pos.mpr h))] with L hL
  simp only [id_eq,norm_eq_abs,abs_of_nonneg (show 0 ≤ (L:ℝ) by positivity)] at hL
  rw [mul_comm,← le_div_iff₀ h,div_eq_inv_mul]
  exact (le_abs_self _).trans hL

theorem eventually_scale (A : ℝ) (h : 0 < A) :
    ∀ᶠ L : ℕ in atTop, ∀ w : ℕ, 1 ≤ w → A * rangeScale w L ≤ L := by
  filter_upwards [eventually_log A h,eventually_ge_atTop ⌈A⌉₊] with L hL ha
  intro w hw
  have a : A ≤ L := Nat.ceil_le.mp ha
  unfold rangeScale
  rw [mul_max_of_nonneg _ _ h.le,mul_one,← mul_div_assoc]
  apply max_le a
  rw [div_le_iff₀ (by positivity)]
  exact hL.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hw))

theorem thin_subsequence {α : ℝ} (ha : 0 < α) {R : ℕ} (hR : 1 ≤ R)
    (w L r : ℕ → ℕ) (m : ∀ n, GeneralMovie (w n) (L n) (r n))
    (long : Tendsto L atTop atTop)
    (valid : ∀ᶠ n in atTop, 1 ≤ w n ∧ 1 ≤ r n ∧ r n ≤ R ∧ (m n).hidden α)
    (small : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ * log (L n) ≤ w n) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (fun n => (m (f n)).bayes) atTop (nhds (1/2)) := by
  have lg : 0 < log 99 := log_pos (by norm_num)
  have cp : 0 < 4 * log 99 * R := by positivity
  have often : ∃ᶠ n in atTop, (w n:ℝ) < (4*log 99*R)⁻¹ * log (L n) := by
    exact fun h => small ⟨_,inv_pos.mpr cp,h.mono fun _ he => le_of_not_gt he⟩
  obtain ⟨f,hf,below⟩ := extraction_of_frequently_atTop often
  apply Exists.intro f
  refine ⟨hf,GeneralMovie.chance_limit ha (by norm_num : (1:ℝ)/2 < 1) (w ∘ f) (L ∘ f)
    (r ∘ f) (fun n => m (f n)) (long.comp hf.tendsto_atTop) ?_⟩
  filter_upwards [hf.tendsto_atTop.eventually valid] with n hn
  obtain ⟨hw,hr,le,hide⟩ := hn
  refine ⟨hw,hr,hide,?_⟩
  simp only [Function.comp_apply]
  have b := (lt_inv_mul_iff₀ cp).mp (below n)
  calc
    _ ≤ 2*(R:ℝ)*w (f n)*log 99 := by gcongr
    _ ≤ _ := by linarith

end ArrowTime
