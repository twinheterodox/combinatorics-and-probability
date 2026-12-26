module
public import ArrowTime.Fixed
@[expose] public section

/-! When w / log L tends to a small positive constant δ, the
necessary and sufficient fixed ranges have order 1 / δ. -/
noncomputable section
open Filter Real
namespace ArrowTime

def logCost : ℝ := max minimumRange (2*hurdle)

theorem logCost_pos : 0 < logCost := by
  have := hurdle_pos
  unfold logCost
  positivity

theorem logarithmic_width {w L : ℕ → ℕ} {δ : ℝ} (hd : 0 < δ) (small : δ ≤ 1)
    (long : Tendsto L atTop atTop) (shape : ∀ᶠ n in atTop, 1 ≤ w n ∧ w n ≤ L n)
    (equiv : Tendsto (fun n => (w n:ℝ) / log (L n)) atTop (nhds δ)) :
    (∀ α : ℝ, 0 < α → ∀ R, Works w L R α → (8 * log 99)⁻¹ / δ ≤ R) ∧
    (∃ R, Works w L R fraction ∧ (R:ℝ) ≤ (logCost + 1) / δ) := by
  have p : ∀ᶠ n in atTop, 0 < log (L n) := by
    filter_upwards [long.eventually (eventually_ge_atTop 2)] with n hn
    exact log_pos (by exact_mod_cast (show 1 < L n by omega))
  constructor
  · intro α ha R h
    have a := (h.necessary ha long (shape.mono fun _ h => h.1)).2
    obtain ⟨n,hn,hp,lim⟩ := (a.and (p.and ((tendsto_order.mp equiv).2 (2*δ) (by linarith)))).exists
    have lg : 0 < log 99 := log_pos (by norm_num)
    have b := (div_lt_iff₀ hp).mp lim
    have e := hn.trans_le (mul_le_mul_of_nonneg_left b.le
      (by positivity : 0 ≤ 4 * log 99 * R))
    rw [div_le_iff₀ hd,inv_le_iff_one_le_mul₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hp
    linarith only [e]
  · let R := ⌈logCost/δ⌉₊
    have a : logCost ≤ R*δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
    have r : minimumRange ≤ R := by
      have b := (le_max_left (minimumRange:ℝ) (2*hurdle)).trans a
      exact_mod_cast b.trans (mul_le_of_le_one_right (by positivity) small)
    have c : hurdle ≤ R*(δ/2) := by
      linarith only [(le_max_right (minimumRange:ℝ) (2*hurdle)).trans a]
    have d : ∀ᶠ n in atTop, δ/2 * log (L n) ≤ w n := by
      filter_upwards [p,(tendsto_order.mp equiv).1 (δ/2) (by linarith)] with n hp hn
      exact ((lt_div_iff₀ hp).mp hn).le
    refine ⟨R,(sufficient (by positivity) r c long shape d).1,?_⟩
    have u := Nat.ceil_lt_add_one (div_nonneg logCost_pos.le hd.le)
    apply u.le.trans
    rw [add_div]
    exact add_le_add_right (one_le_div hd |>.mpr small) _

end ArrowTime
