module

public import DiceCrossing.Probes

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {a : ℝ}

theorem different_leads {P Q : ℚ[X]} {n m : ℕ}
    (h : X^n * P = X^m * Q) (hp : P.coeff 0 ≠ 0) (hq : Q.coeff 0 ≠ 0) :
    n=m ∧ P=Q := by
  rcases lt_trichotomy n m with hn|rfl|hn
  · have z := congrArg (fun p : ℚ[X] => p.coeff n) h
    simp [coeff_X_pow_mul',hn.not_ge] at z
    exact (hp z).elim
  · exact ⟨rfl,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h⟩
  · have z := congrArg (fun p : ℚ[X] => p.coeff m) h
    simp [coeff_X_pow_mul',hn.not_ge] at z
    exact (hq z.symm).elim

theorem extraction {P Q R : ℚ[X]} {f p : ℕ} (hf : 0 < f) (hp : f < p)
    (l : P.coeff 0 = 1) (q : Q.coeff 0 = 1) (r : R.coeff 0 = 1)
    (x y z w : ℚ) (hx : x ≠ 0)
    (eq : C x * (X^f*Q)^2 =
      X^p*R * (C y*P + C z*(X^f*Q) + C w*(X^p*R))) :
    p = 2*f ∧ ∃ c d : ℚ, Q^2 = R*(P+C c*(X^f*Q)+C d*(X^(2*f)*R)) := by
  have h : X^(2*f) * (C x*Q^2) =
      X^p * (R * (C y*P + C z*(X^f*Q) + C w*(X^p*R))) := by
    rw [← mul_assoc (X^p),←eq,pow_mul',mul_pow,mul_left_comm]
  have a : (C x*Q^2).coeff 0 = x := by simp [sq,mul_coeff_zero,q]
  have e : ((X:ℚ[X])^f*Q).coeff 0 = 0 := by simp [hf.ne]
  have j : ((X:ℚ[X])^p*R).coeff 0 = 0 := by simp [(lt_trans hf hp).ne]
  have b : (R * (C y*P + C z*(X^f*Q) + C w*(X^p*R))).coeff 0 = y := by
    simp only [mul_coeff_zero,coeff_add,coeff_C_zero,l,r,e,j]; ring
  have hy : y ≠ 0 := by
    rintro rfl
    simp only [map_zero,zero_mul,zero_add] at eq
    have hl : X^(2*f+1) ∣ C x*(X^f*Q)^2 := by
      rw [eq]
      have t : X^f ∣ C z*(X^f*Q)+C w*(X^p*R) :=
        dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_left (pow_dvd_pow X hp.le) _) _)
      exact dvd_trans (pow_dvd_pow X (show 2*f+1 ≤ p+f by omega))
        (by rw [pow_add]; exact mul_dvd_mul (dvd_mul_right _ _) t)
    have z0 := X_pow_dvd_iff.mp hl (2*f) (by omega)
    rw [mul_pow,mul_left_comm,← pow_mul'] at z0
    exact hx (by simpa [coeff_X_pow_mul',a] using z0)
  obtain ⟨h₁,h₂⟩ := different_leads h (by rwa [a])
    (by rwa [b])
  have he : x=y := a.symm.trans ((congrArg (fun D : ℚ[X] => D.coeff 0) h₂).trans b)
  subst y p
  refine ⟨rfl,z/x,w/x,?_⟩
  apply mul_left_cancel₀ (show (C x:ℚ[X]) ≠ 0 by simpa)
  have hz : (C x:ℚ[X])* C (z/x) = C z := by rw [←map_mul,mul_div_cancel₀ _ hx]
  have hw : (C x:ℚ[X])* C (w/x) = C w := by rw [←map_mul,mul_div_cancel₀ _ hx]
  rw [h₂,mul_left_comm (C x) R,mul_add (C x),mul_add (C x),←mul_assoc (C x) (C (z/x)),←mul_assoc (C x) (C (w/x)),hz,hw]
end DiceCrossing
