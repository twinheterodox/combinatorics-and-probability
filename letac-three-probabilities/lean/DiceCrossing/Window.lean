module

public import DiceCrossing.LetacRolls.Degree

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

/- Coefficients extended by zero, so shifts can move past the origin. -/
open Polynomial
def zc (P : ℚ[X]) (i : ℤ) := if 0 ≤ i then P.coeff i.toNat else 0

@[simp] theorem zc_nat (P : ℚ[X]) (i : ℕ) : zc P i = P.coeff i := by simp [zc]
@[simp] theorem zc_zero (P : ℚ[X]) : zc P 0 = P.coeff 0 := by simp [zc]
@[simp] theorem zc_plus (P Q : ℚ[X]) (i : ℤ) :
    zc (P+Q) i = zc P i + zc Q i := by
  simp only [zc,coeff_add]; split <;> simp
@[simp] theorem zc_minus (P Q : ℚ[X]) (i : ℤ) :
    zc (P-Q) i = zc P i - zc Q i := by
  simp only [zc,coeff_sub]; split <;> simp
@[simp] theorem zc_scale (c : ℚ) (Q : ℚ[X]) (i : ℤ) :
    zc (C c * Q) i = c * zc Q i := by
  simp only [zc,coeff_C_mul]; split <;> simp
@[simp] theorem zc_move (f : ℕ) (Q : ℚ[X]) (i : ℤ) :
    zc (X^f * Q) i = zc Q (i-f) := by
  simp only [zc,coeff_X_pow_mul']
  split_ifs <;> first | omega | rfl | congr 1; omega
theorem shift_start {P : ℚ[X]} {n : ℕ} (lo : ∀ i : ℕ, i < n → P.coeff i = 0) :
    ∃ Q : ℚ[X], P = X^n*Q ∧ Q.coeff 0 = P.coeff n := by
  obtain ⟨Q,rfl⟩ := X_pow_dvd_iff.mpr lo
  exact ⟨Q,rfl,by simpa using (coeff_X_pow_mul Q n 0).symm⟩

/-- When E vanishes below n and H starts with one, the first possible
term of D in H D = E² is at 2n and has coefficient E(n)². -/
theorem square_window {D E H : ℚ[X]} (eq : H*D=E^2) (h : H.coeff 0 = 1)
    {n : ℕ} (lo : ∀ i : ℕ, i < n → E.coeff i = 0) :
    (∀ i : ℤ, i < 2*(n:ℤ) → zc D i = 0) ∧ zc D (2*n) = zc E n ^ 2 := by
  obtain ⟨Q,rfl,_⟩ := shift_start lo
  have e : H*D = X^(n+n) * Q^2 := by rw [eq,pow_add,mul_pow,sq (X^n)]
  have hx : ¬ X ∣ H := by rw [X_dvd_iff,h]; norm_num
  obtain ⟨L,rfl⟩ := prime_X.pow_dvd_of_dvd_mul_left (n+n) hx (show X^(n+n) ∣ H*D from ⟨_,e⟩)
  rw [mul_left_comm] at e
  have a := mul_left_cancel₀ (pow_ne_zero (n+n) (X_ne_zero (R := ℚ))) e
  have b := congrArg (fun p : ℚ[X] => p.coeff 0) a
  simp [sq,coeff_mul,h] at b
  constructor
  · intro i hi
    simp only [zc_move]
    unfold zc; split <;> first | omega | rfl
  · rw [zc_move,zc_move, show (2:ℤ)*n-↑(n+n) = 0 by omega,sub_self,zc_zero,zc_zero,sq]
    exact b
end DiceCrossing
