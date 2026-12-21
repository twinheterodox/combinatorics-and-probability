module

public import LightLabel.Index

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open LaurentPolynomial

def Binary (f : Poly) := ∀ i, f.coeff i = 0 ∨ f.coeff i = 1

def ev : Poly →+* ℤ := eval₂ (algebraMap ℤ ℤ) (1 : ℤˣ)

theorem ev_T (m : ℤ) : ev (T m) = 1 := by
  simp [ev,eval₂_T]

theorem ev_flip (f : Poly) : ev (invert f) = ev f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | C_mul_T n a => simp only [map_mul,invert_C,invert_T,ev_T]

theorem sq (f : Poly) :
    (f*invert f).coeff 0 - ev f =
      ∑ i ∈ f.coeff.support, f.coeff i * (f.coeff i-1) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left,ev,eval₂_eq_smeval,smeval_eq_sum]
  simp [Finsupp.sum,mul_sub,sum_sub_distrib]

theorem criterion (f : Poly) : Binary f ↔ (f*invert f).coeff 0 = ev f := by
  rw [← sub_eq_zero,sq]
  have hp (i : ℤ) (_ : i ∈ f.coeff.support) : 0 ≤ f.coeff i * (f.coeff i-1) := by
    rcases le_or_gt (f.coeff i) 0 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  rw [sum_eq_zero_iff_of_nonneg hp]
  constructor
  · intro h i _
    rcases h i with h|h <;> simp [h]
  · intro h i
    by_cases he : f.coeff i = 0
    · exact .inl he
    · exact .inr (sub_eq_zero.mp ((mul_eq_zero.mp (h i
        (Finsupp.mem_support_iff.mpr he))).resolve_left he))

/-- Reverse an integral factor about any chosen exponent. -/
theorem reverse_factor (f g : Poly) (h : Binary (f*g)) (m : ℤ) :
    Binary (T m*invert f*g) := by
  rw [criterion] at h ⊢
  have e : T m*invert f*g*invert (T m*invert f*g) = f*g*invert (f*g) := by
    simp only [map_mul,invert_T,involutive_invert f]
    have hx : (T m : Poly)*T (-m) = 1 := by rw [← T_add,add_neg_cancel,T_zero]
    calc
      _ = T m*T (-m)*(f*g*(invert f*invert g)) := by ring
      _ = _ := by rw [hx,one_mul]
  rw [e,h,map_mul,map_mul,map_mul,ev_T,one_mul,ev_flip]

end LightLabel
