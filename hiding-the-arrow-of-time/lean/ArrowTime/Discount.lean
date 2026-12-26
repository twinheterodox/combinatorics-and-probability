module
public import ArrowTime.ChargeRate
public import ArrowTime.Film
@[expose] public section

/-! One absolute tile threshold absorbs both counting factors. -/
noncomputable section
open Real
namespace ArrowTime.Ladder

def rate := tileRate / 8
def discount (t : ℕ) := exp (-(rate * (t*t)))
def noise (t : ℕ) := discount t ^ 4
def fan := (2:ℝ)^(Drawing.degreeBound 8 + 1)*2

theorem rate_pos : 0 < rate := div_pos tileRate_pos (by norm_num)

theorem small_discount (c : ℝ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → c * discount t ≤ 1 := by
  obtain ⟨T,h⟩ := exists_nat_gt (c/rate)
  refine ⟨T,fun t ht => ?_⟩
  unfold discount
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  have e : c ≤ (t:ℝ)*rate :=
    (div_le_iff₀ rate_pos).mp (h.le.trans (by exact_mod_cast ht))
  have v : (t:ℝ) ≤ (t:ℝ)*t := by exact_mod_cast Nat.le_mul_self t
  apply le_trans _ (add_one_le_exp _)
  linarith only [e,mul_le_mul_of_nonneg_left v rate_pos.le]

theorem noise_sq (t : ℕ) : noise t ^ 2 = exp (-(tileRate * (t*t))) := by
  unfold noise discount rate
  rw [← pow_mul,← exp_nat_mul]
  congr 1
  norm_num
  ring

theorem discount_pos (t : ℕ) : 0 < discount t := exp_pos _

theorem cheap :
    ∃ T : ℕ, 5 ≤ T ∧ ∀ t : ℕ, T ≤ t → Low (Drawing.factor 8 (noise t)) (discount t) := by
  obtain ⟨a,ha⟩ := small_discount (2*overhead)
  obtain ⟨b,hb⟩ := small_discount (2*choices)
  obtain ⟨d,hd⟩ := small_discount fan
  refine ⟨max 5 (max a (max b d)),by omega,fun t ht => ?_⟩
  have p := (discount_pos t).le
  have r := rate_pos
  have u : discount t ≤ 1 := exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  have e : Drawing.factor 8 (noise t) = fan * discount t^4 := by
    rw [Drawing.factor,noise,fan,mul_assoc]
  constructor
  · exact p
  · exact u
  · rw [e]; unfold fan; positivity
  · calc
      _ = (fan*discount t)*discount t^3 := by rw [e]; ring
      _ ≤ 1 * discount t^3 := mul_le_mul_of_nonneg_right (hd _ (by omega)) (by positivity)
      _ ≤ _ := by rw [one_mul]; exact pow_le_pow_of_le_one p u (by decide)
  · linarith only [ha t (by omega)]
  · linarith only [hb t (by omega)]

end ArrowTime.Ladder
