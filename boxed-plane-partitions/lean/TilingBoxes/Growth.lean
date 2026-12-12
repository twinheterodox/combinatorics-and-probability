module

public import TilingBoxes.Products

@[expose] public section
namespace TilingBoxes
open Finset
open scoped Nat
variable {i a b c : ℕ}

theorem row_pos (i b c : ℕ) : 0 < row i b c := by
  unfold row
  apply prod_pos
  intro j _;exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (Nat.cast_nonneg _) (by positivity))

theorem F_mono (a b : ℕ) {c d : ℕ} (h : c ≤ d) : F a b c ≤ F a b d := by
  rw [F_eq,F_eq]
  apply prod_le_prod₀ (fun i _ ↦ (row_pos _ _ _).le)
  intro i _
  unfold row
  apply prod_le_prod₀ (fun j _ ↦ add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (by positivity)))
  exact fun _ _ ↦ add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)) _

theorem row_double (hi : i ≤ 2) (hb : 6 ≤ b) :
    2*row i b (b+1) ≤ row i (b+1) (b+2) := by
  have hp (n : ℕ) : (0:ℚ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have he : 2*((i:ℚ)+b+1)*(i+b+2) ≤ (i+b+b+2)*(i+b+b+3) := by
    have hu : (i:ℚ) ≤ 2 := by exact_mod_cast hi
    have hv : (6:ℚ) ≤ b := by exact_mod_cast hb
    nlinarith [show (0:ℚ) ≤ i by positivity]
  rw [row_eq,row_eq,show i+(b+1)+(b+2) = i+b+(b+1)+1+1 by omega,
    show i+(b+1) = i+b+1 by omega,show i+(b+2) = i+b+1+1 by omega,
    Nat.factorial_succ (i+b+(b+1)+1),Nat.factorial_succ (i+b+(b+1)),
    Nat.factorial_succ (i+b+1),Nat.factorial_succ (i+b)]
  push_cast
  have h₁ := hp (i+b+(b+1))
  have h₂ := hp (i+b)
  have h₃ := hp i
  field_simp
  nlinarith

theorem row_four (hi : i ≤ b) (hb : 6 ≤ b) : 4 ≤ row i b (b+1) := by
  calc
    (4:ℚ) ≤ (3/2:ℚ)^6 := by norm_num
    _ ≤ (3/2:ℚ)^b := pow_le_pow_right₀ (by norm_num) hb
    _ = ∏ _ ∈ range b, (3/2:ℚ) := by rw [prod_const,card_range]
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ ↦ by norm_num)
      intro j hj
      have h : (i:ℚ)+j+1 ≤ 2*((b:ℚ)+1) := by exact_mod_cast
        (show i+j+1 ≤ 2*(b+1) by have := mem_range.mp hj; omega)
      push_cast
      field_simp
      linarith

theorem start_growth (hb : 6 ≤ b) : (4:ℚ)^(2+b) < F 2 b (b+1) := by
  induction b, hb using Nat.le_induction with
  | base => norm_num [F_eq,row,prod_range_succ]
  | succ b hb ih =>
    rw [F_eq,prod_range_succ,prod_range_succ,prod_range_zero,one_mul] at ih ⊢
    rw [← add_assoc,pow_succ]
    apply (mul_lt_mul_of_pos_right ih (show (0:ℚ) < 4 by norm_num)).trans_le
    have h := mul_le_mul (row_double (i := 1) (by decide) hb) (row_double (i := 2) (by decide) hb)
      (by have := row_pos 2 b (b+1);positivity) (row_pos _ _ _).le
    convert h using 1
    ring

theorem large_growth (ha : 2 ≤ a) (h : a ≤ b) (hb : 6 ≤ b) : (4:ℚ)^(a+b) < F a b (b+1) := by
  induction a, ha using Nat.le_induction with
  | base => exact start_growth hb
  | succ a ha ih =>
    rw [Fstep,show a+1+b = a+b+1 by omega,pow_succ]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (ih (by omega)) (row_four h hb) (by norm_num)
      (row_pos _ _ _)

end TilingBoxes
