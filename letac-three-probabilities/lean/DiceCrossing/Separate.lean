module

public import DiceCrossing.Digits

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls PowerSeries
variable {A : Die} {t : Hand A} {n : ℕ}

theorem low_product {f i : ℕ} {P D : Series} (h : regular f n P) (hi : i < n)
    (hp : constantCoeff P = 1) (hf : i < f) :
    coeff i (P*D) = coeff i D := by
  rw [coeff_mul,sum_eq_single_of_mem (0,i) (by simp)]
  · simp [coeff_zero_eq_constantCoeff_apply,hp]
  rintro ⟨j,k⟩ hj hk
  have e : j+k=i := mem_antidiagonal.mp hj
  have lt : 0 < j := by
    by_contra! hh
    exact hk (Prod.ext (by change j=0; omega) (by change k=i; omega))
  change coeff j P * coeff k D = 0
  rw [h j (by omega) (fun hd => by have := Nat.le_of_dvd lt hd; omega),zero_mul]

namespace Scale
variable (s : Scale t)

theorem separate (g : regular t.f n s.G) (h : regular t.f n s.H)
    (p : t.p=2*t.f) (hn : n < 3*t.f) {i k : ℕ}
    (hi : i < k) (hk : k ≤ n) (he : t.f ∣ k-i)
    (di : coeff i (ink A 1) = 1) : coeff k (ink A 1) = 0 := by
  have hf := t.pos
  have early (j : ℕ) (hj : j < t.f) (hl : j < n) (hd : coeff j (ink A 1) = 1) :
      coeff (t.f+j) (ink A 1) = 0 := by
    have m := low_product (D:=ink A 1) g hl s.g hj
    rw [s.readG,hd] at m
    exact ink_other _ m t.small.2.ne
  rcases short_divisors hf (show k-i < 3*t.f by omega) he with z|z|z
  · omega
  · rw [show k=t.f+i by omega]
    by_cases a : i < t.f
    · exact early i a (by omega) di
    have e : coeff (i-t.f) (ink A 1) = 0 := by
      rcases ink_digit A 1 (i-t.f) with v|v
      · exact v
      have b := early (i-t.f) (by omega) (by omega) v
      rw [show t.f+(i-t.f)=i by omega,di] at b
      contradiction
    have m : coeff i (s.G * ink A 1) = coeff i (ink A 1) := by
      rw [coeff_mul,sum_eq_single_of_mem (0,i) (by simp)]
      · simp [coeff_zero_eq_constantCoeff_apply,s.g]
      rintro ⟨j,l⟩ hj hl
      have eq : j+l=i := mem_antidiagonal.mp hj
      have lt : 0 < j := by
        by_contra! hh
        exact hl (Prod.ext (by change j=0; omega) (by change l=i; omega))
      change coeff j s.G * coeff l (ink A 1) = 0
      by_cases hd : t.f ∣ j
      · have v := short_divisors hf (by omega) hd
        rw [show l=i-t.f by omega,e,mul_zero]
      rw [g j (by omega) hd,zero_mul]
    rw [s.readG,di] at m
    exact ink_other _ m t.small.2.ne
  · have m := low_product (D:=ink A 1) h (show i < n by omega) s.h (show i < t.f by omega)
    rw [s.readH,di,show t.p+i=k by omega] at m
    exact ink_other _ m t.other.2.ne

end Scale
end DiceCrossing
