module

public import DiceCrossing.Slope
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls PowerSeries
variable {A B : Die} {t : Hand A} {f i n : ℕ} {P D : Series}

def digit (x : ℚ) := x=0 ∨ x=1

theorem ink_digit (A : Die) (x : ℝ) (j : ℕ) : digit (coeff j (ink A x)) := by
  rw [ink_read,bit]
  split <;> simp [digit]

theorem ink_hit (A : Die) (x : ℝ) (j : ℕ) :
    coeff j (ink A x) = 1 ↔ base A+j ∈ A.labels ∧ A.weight (base A+j) = x := by
  rw [ink_read,←bit_one]
  norm_cast

theorem ink_other {x y : ℝ} (j : ℕ) (hx : coeff j (ink A x) = 1) (hy : x ≠ y) :
    coeff j (ink A y) = 0 :=
  (ink_digit ..).resolve_right fun hz =>
    hy (((ink_hit ..).mp hx).2.symm.trans ((ink_hit ..).mp hz).2)

theorem Scale.readG (s : Scale t) (i : ℕ) :
    coeff i (s.G * ink A 1) = coeff (t.f+i) (ink A t.a) := by
  rw [s.mid,mul_assoc]
  exact (shifted_self ..).symm

theorem Scale.readH (s : Scale t) (i : ℕ) :
    coeff i (s.H * ink A 1) = coeff (t.p+i) (ink A t.u) := by
  rw [s.bot,mul_assoc]
  exact (shifted_self ..).symm

theorem Scale.occupied (_s : Scale t) :
    coeff t.f (ink A 1) = 0 ∧ coeff t.p (ink A 1) = 0 :=
  ⟨ink_other (x:=t.a) _ (by rw [ink_read,t.first]; simp) t.small.2.ne,
   ink_other (x:=t.u) _ (by rw [ink_read,t.second]; simp) t.other.2.ne⟩

theorem isolate (h : regular f n P) (hi : i ≤ n) (hd : constantCoeff D = 1)
    (hz : ∀ j < i, f ∣ j → coeff (i-j) D = 0) : coeff i (P*D) = coeff i P := by
  rw [coeff_mul,sum_eq_single_of_mem (i,0) (by simp)]
  · simp [coeff_zero_eq_constantCoeff_apply,hd]
  rintro ⟨j,k⟩ hj hk
  have e : j+k=i := mem_antidiagonal.mp hj
  have lt : j < i := by
    by_contra! hh
    exact hk (Prod.ext (by change j=i; omega) (by change k=0; omega))
  change coeff j P * coeff k D = 0
  by_cases hd' : f ∣ j
  · rw [show k=i-j by omega,hz j lt hd',mul_zero]
  rw [h j (by omega) hd',zero_mul]

theorem short_divisors (hf : 0 < f) (hi : i < 3*f) (h : f ∣ i) :
    i=0 ∨ i=f ∨ i=2*f := by
  obtain ⟨a,rfl⟩ := h
  rw [mul_comm f] at hi
  have := (Nat.mul_lt_mul_right hf).mp hi
  interval_cases a <;> simp [mul_comm]

end DiceCrossing
