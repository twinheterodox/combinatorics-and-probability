module
public import ArrowTime.StripBound
@[expose] public section

/-! Choose enough history to absorb three powers of the length. The
required window fits the budget since a fixed positive power of L
eventually dominates the square of its logarithm. -/

noncomputable section
open Real (exp log)
namespace ArrowTime

variable {α θ : ℝ} {w L r : ℕ}

def logThreshold (α θ : ℝ) : ℝ := max 1 (6 / (α * ((1-θ)/3)^3))

theorem window_growth (ha : 0 < α) (ht : θ < 1) {t : ℝ} (hl : logThreshold α θ ≤ t) :
    6 * t^2 * exp (θ*t) ≤ α * exp t := by
  let c := (1-θ)/3
  have hc : 0 < c := by unfold c; linarith
  have tp : 0 ≤ t := le_trans (by norm_num) ((le_max_left _ _).trans hl)
  have b : 6 ≤ t * (α * c^3) :=
    (div_le_iff₀ (by positivity : 0 < α * c^3)).mp ((le_max_right _ _).trans hl)
  have v : c*t ≤ exp (c*t) := by linarith [Real.add_one_le_exp (c*t)]
  calc
    _ ≤ t * (α * c^3) * t^2 * exp (θ*t) := by gcongr
    _ = α * (c*t)^3 * exp (θ*t) := by ring
    _ ≤ α * (exp (c*t))^3 * exp (θ*t) := by gcongr
    _ = α * exp t := by
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      unfold c
      push_cast
      ring

theorem attenuation_inv (w r : ℕ) :
    (attenuation w r)⁻¹ = exp (2 * r * w * log 99) := by
  rw [attenuation, inv_pow, inv_inv]
  conv_rhs => rw [show (2 : ℝ) * r * w = ((2*r*w : ℕ) : ℝ) by push_cast; rfl,
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 99)]

def historyLength (w r L : ℕ) : ℕ := ⌈3 * log L * (attenuation w r)⁻¹⌉₊

theorem history_fits (ha : 0 < α) (ht : θ < 1) (hw : 1 ≤ w) (hl : 0 < L)
    (long : logThreshold α θ ≤ log L) (thin : 2 * (r : ℝ) * w * log 99 ≤ θ * log L) :
    2*r*w*(historyLength w r L + 2) ≤ ⌊α*w*L⌋₊ := by
  have big : 1 ≤ log L := (le_max_left _ _).trans long
  have logpos : 0 ≤ log L := by linarith
  have log99 : 1 ≤ log 99 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 99)]
    linarith [Real.exp_one_lt_three]
  have area : 2 * (r : ℝ) * w ≤ log L := by
    calc
      _ ≤ 2 * (r : ℝ) * w * log 99 := le_mul_of_one_le_right (by positivity) log99
      _ ≤ θ * log L := thin
      _ ≤ log L := mul_le_of_le_one_left logpos ht.le
  have v : (attenuation w r)⁻¹ ≤ exp (θ * log L) := by
    rw [attenuation_inv,Real.exp_le_exp]
    exact thin
  have ge : 1 ≤ (attenuation w r)⁻¹ := by
    rw [attenuation_inv, Real.one_le_exp_iff]
    exact mul_nonneg (by positivity) (by linarith)
  have len : (historyLength w r L : ℝ) + 2 ≤ 6 * log L * exp (θ * log L) := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 3 * log L * (attenuation w r)⁻¹ from
      mul_nonneg (by positivity) (by linarith))
    have h2 := mul_le_mul_of_nonneg_left v logpos
    have h3 := one_le_mul_of_one_le_of_one_le big ge
    unfold historyLength
    linarith
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ log L * (6 * log L * exp (θ * log L)) := by gcongr
    _ = 6 * (log L)^2 * exp (θ * log L) := by ring
    _ ≤ α * exp (log L) := window_growth ha ht long
    _ ≤ α * w * L := by
      rw [Real.exp_log (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right ha.le (by exact_mod_cast hw)) (by positivity)

theorem history_decay (ht : θ < 1) (hl : 0 < L)
    (thin : 2 * (r : ℝ) * w * log 99 ≤ θ * log L) :
    2 * (L : ℝ) * (attenuation w r)⁻¹ * (1-attenuation w r)^(historyLength w r L) ≤ 2 / L := by
  have lp : (0 : ℝ) < L := by positivity
  have logpos : 0 ≤ log L := Real.log_nonneg (by exact_mod_cast hl)
  have inv : (attenuation w r)⁻¹ ≤ L := by
    rw [attenuation_inv]
    apply le_trans _ (Real.exp_log lp).le
    exact Real.exp_le_exp.mpr (thin.trans (mul_le_of_le_one_left logpos ht.le))
  let a := attenuation w r
  let s := historyLength w r L
  have ap : 0 < a := attenuation_pos _ _
  have n : 3 * log L ≤ (s : ℝ)*a := by
    rw [← div_le_iff₀ ap, div_eq_mul_inv]
    exact Nat.le_ceil _
  have e : (1-a)^s ≤ exp (-(3 * log L)) := by
    calc
      _ ≤ exp (-a)^s := pow_le_pow_left₀ (sub_nonneg.mpr (attenuation_le w r))
        (by linarith [Real.add_one_le_exp (-a)]) _
      _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; linarith
  calc
    _ ≤ 2 * (L : ℝ) * L * exp (-(3 * log L)) := by
      apply mul_le_mul _ e (pow_nonneg (sub_nonneg.mpr (attenuation_le w r)) _) (by positivity)
      exact mul_le_mul_of_nonneg_left inv (by positivity)
    _ = 2 / L := by
      rw [Real.exp_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log lp]
      field_simp

namespace SharedRule.Stationary
variable {S : Site w L → Type} [∀ i, Fintype (S i)]
    {a : SharedRule S r} {π : Frame w L → ℝ} (h : a.Stationary π)

include h in
theorem thin_info (ha : 0 < α) (ht : θ < 1) (hw : 1 ≤ w) (hl : 0 < L) (hr : 1 ≤ r)
    (long : logThreshold α θ ≤ log L) (thin : 2 * (r : ℝ) * w * log 99 ≤ θ * log L)
    (blind : PairBlind (a.joint π) ⌊α*w*L⌋₊) : info (a.joint π) ≤ 2 / L := by
  have cover : L ≤ L * (2*r) := Nat.le_mul_of_pos_right L (by omega)
  exact (h.strip_bound blind (history_fits ha ht hw hl long thin) cover).trans
    (history_decay ht hl thin)

end SharedRule.Stationary
end ArrowTime
