module
public import ArrowTime.Overhead
@[expose] public section

/-! Pay for a polynomial number of lattice positions and the choices
of failed children from one exponential factor at each level. -/
noncomputable section
namespace ArrowTime.Ladder
open Layout

def overhead := (multiplier : ℝ)^2 * 32 * 16
def choices := (2 : ℝ) ^ (2^66 : ℕ)

structure Low (σ v : ℝ) : Prop where
  pos : 0 ≤ v
  one : v ≤ 1
  noise : 0 ≤ σ
  sq : σ ≤ v^2
  area : overhead*v ≤ 1/2
  count : choices*v ≤ 1/2

theorem over_one : 1 ≤ overhead := by
  norm_num [overhead,multiplier,allowance]

theorem choices_one : 1 ≤ choices := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

variable {σ v w C : ℝ} {s t n : ℕ}

theorem pay (ht : 0 < t) (hv : 0 ≤ v) (hc : 1 ≤ C)
    (le : w ≤ C^t) (cost' : C*v ≤ 1/2) :
    w * v^(2*t) ≤ v^t/2 := by
  have cp : 0 ≤ C := by linarith
  have half : (C*v)^t ≤ 1/2 := by
    apply le_trans _ (show ((1:ℝ)/2)^t ≤ 1/2 from
      pow_le_of_le_one (by norm_num) (by norm_num) ht.ne')
    exact pow_le_pow_left₀ (by positivity) cost' _
  calc
    _ ≤ C^t * v^(2*t) := mul_le_mul_of_nonneg_right le (by positivity)
    _ = (C*v)^t*v^t := by rw [two_mul,pow_add,mul_pow]; ring
    _ ≤ _ := by rw [div_eq_mul_one_div,mul_comm (v^t)]; gcongr

theorem price_count (h : Low σ v) (ht : 0 < t) (cap : n*n ≤ 2^66*t) :
    (2:ℝ)^(n*n) * v^(2*t) ≤ v^t/2 := by
  apply pay ht h.pos choices_one _ h.count
  unfold choices
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) cap

theorem positions (ht : 0 < t) (le : s ≤ multiplier * t^2) :
    ((s*s*32 : ℕ) : ℝ) ≤ overhead^t := by
  have ht' : (t:ℝ) ≤ 2^t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  have a : (s:ℝ) ≤ multiplier * (2^t:ℝ)^2 :=
    (show (s:ℝ) ≤ multiplier * (t:ℝ)^2 by exact_mod_cast le).trans (by gcongr)
  have b : 1 ≤ (multiplier:ℝ)^2 * 32 := by norm_num [multiplier,allowance]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ ((multiplier:ℝ) * (2^t:ℝ)^2)* (multiplier * (2^t:ℝ)^2) * 32 := by gcongr
    _ = (multiplier:ℝ)^2 * 32 * (16:ℝ)^t := by
      rw [show (16:ℝ) = 2^4 by norm_num,← pow_mul (2:ℝ) 4 t,mul_comm 4,pow_mul (2:ℝ) t 4]
      ring
    _ ≤ _ := by
      unfold overhead
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ b ht.ne') (by positivity)

theorem local_cost (h : Low σ v) (ht : 0 < t) (le : s ≤ multiplier * t^2) :
    cost s t σ ≤ v^t/2 := by
  have hs := h.noise
  have hv := h.pos
  apply le_trans _ (pay ht hv over_one (positions ht le) h.area)
  unfold cost
  rw [pow_mul]
  gcongr
  exact h.sq

end ArrowTime.Ladder
