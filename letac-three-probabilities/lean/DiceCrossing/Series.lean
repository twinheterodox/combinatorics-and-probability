module

public import DiceCrossing.SecondOrder
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls PowerSeries
variable {A B : Die}

abbrev Series := PowerSeries ℚ
def ink (A : Die) (x : ℝ) : Series := ↑(stamp A x)

structure Scale (t : Hand A) where
  G : Series
  H : Series
  g : constantCoeff G = 1
  h : constantCoeff H = 1
  mid : ink A t.a = X^t.f * G * ink A 1
  bot : ink A t.u = X^t.p * H * ink A 1

theorem ink_one (t : Hand A) : constantCoeff (ink A 1) = 1 := stamp_base t

theorem divide_ink {x : ℝ} {n : ℕ} (t : Hand A) (e : starts (stamp A x) n) :
    ∃ G : Series, constantCoeff G = 1 ∧ ink A x = X^n * G * ink A 1 := by
  obtain ⟨Q,eq,q⟩ := e
  have h := ink_one t
  refine ⟨(Q:Series)*(ink A 1)⁻¹,?_,?_⟩
  · rw [map_mul,constantCoeff_inv,h,Polynomial.constantCoeff_coe,q,inv_one,mul_one]
  rw [mul_assoc,mul_assoc,PowerSeries.inv_mul_cancel _ (by rw [h]; exact one_ne_zero),mul_one]
  unfold ink
  rw [eq,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]

theorem scale (t : Hand A) : Nonempty (Scale t) := by
  obtain ⟨G,g,eg⟩ := divide_ink t t.mid
  obtain ⟨H,h,eh⟩ := divide_ink t t.bot
  exact ⟨⟨G,H,g,h,eg,eh⟩⟩

theorem ink_read (A : Die) (x : ℝ) (n : ℕ) :
    coeff n (ink A x) = bit A x n := by
  rw [ink,Polynomial.coeff_coe,stamp_at]

def shifted (n s : ℕ) (P : Series) := coeff n (X^s*P)

theorem shifted_self (i s : ℕ) (P : Series) :
    shifted (s+i) s P = coeff i P := by
  rw [shifted,coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left]

end DiceCrossing
