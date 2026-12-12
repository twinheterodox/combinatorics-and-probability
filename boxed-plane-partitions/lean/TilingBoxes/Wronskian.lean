module

public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial
variable {k : Type*} [Field k] {f g : k[X]}

theorem coprime01 : IsCoprime (X-C (0:k)) (X-C (1:k)) :=
  isCoprime_X_sub_C_of_isUnit_sub (by simp)

theorem orders_le (hf : f ≠ 0) :
    rootMultiplicity 0 f + rootMultiplicity 1 f ≤ f.natDegree := by
  have h := coprime01.pow.mul_dvd (f.pow_rootMultiplicity_dvd 0)
    (f.pow_rootMultiplicity_dvd 1)
  have hu := natDegree_le_of_dvd h hf
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,mul_one,mul_one] at hu
  exact hu

theorem wronskian_root (f g : k[X]) (x : k) :
    (X-C x)^(rootMultiplicity x f-1) ∣ wronskian f g := by
  have hd := f.pow_rootMultiplicity_dvd x
  exact dvd_sub (dvd_mul_of_dvd_left
    (dvd_trans (pow_dvd_pow _ (Nat.sub_le _ 1)) hd) _)
    (dvd_mul_of_dvd_left (pow_sub_one_dvd_derivative_of_pow_dvd hd) _)

theorem wronskian_bound (hw : wronskian f g ≠ 0) :
    rootMultiplicity 0 f + rootMultiplicity 1 (f+g) ≤ f.natDegree + g.natDegree + 1 := by
  have h := wronskian_root (f+g) g 1
  rw [wronskian_add_left,wronskian_self_eq_zero,add_zero] at h
  have hd := coprime01.pow.mul_dvd (wronskian_root f g 0) h
  have hu := (natDegree_le_of_dvd hd hw).trans_lt (natDegree_wronskian_lt_add hw)
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,mul_one,mul_one] at hu
  omega

variable {p : ℕ} [Fact p.Prime]

theorem expand_prime (f : (ZMod p)[X]) : expand (ZMod p) p f = f^p := by
  have he : frobenius (ZMod p) p = RingHom.id _ := by
    ext x
    exact ZMod.pow_card x
  simpa only [he,map_id] using map_frobenius_expand p f

/-- A positive excess of vanishing comes from a common Frobenius scale. -/
theorem excess (f g : (ZMod p)[X]) (hc : IsCoprime f g)
    (h : f.natDegree + g.natDegree < rootMultiplicity 0 f + rootMultiplicity 1 (f+g))
    (hf : 0 < f.natDegree) :
    ∃ j a c m n : ℕ, rootMultiplicity 0 f = p^j*a ∧ rootMultiplicity 1 (f+g) = p^j*c ∧
      f.natDegree = p^j*m ∧ g.natDegree = p^j*n ∧ a+c = m+n+1 := by
  have hp : p.Prime := Fact.out
  by_cases hw : wronskian f g = 0
  · obtain ⟨hu,hv⟩ := hc.wronskian_eq_zero_iff.mp hw
    let u := contract p f
    let v := contract p g
    have eu : expand (ZMod p) p u = f := expand_contract p hu hp.ne_zero
    have ev : expand (ZMod p) p v = g := expand_contract p hv hp.ne_zero
    have hcop : IsCoprime u v := by
      rw [expand_prime] at eu ev
      rw [← eu,← ev] at hc
      exact (hc.of_isCoprime_of_dvd_left (dvd_pow_self u hp.ne_zero)).of_isCoprime_of_dvd_right
        (dvd_pow_self v hp.ne_zero)
    have h₁ : f.natDegree = p*u.natDegree := by rw [← eu,natDegree_expand,mul_comm]
    have h₂ : g.natDegree = p*v.natDegree := by rw [← ev,natDegree_expand,mul_comm]
    have h₃ : rootMultiplicity 0 f = p*rootMultiplicity 0 u := by
      rw [← eu,rootMultiplicity_expand (p := p),zero_pow hp.ne_zero]
    have h₄ : rootMultiplicity 1 (f+g) = p*rootMultiplicity 1 (u+v) := by
      rw [← eu,← ev,← map_add,rootMultiplicity_expand (p := p),one_pow]
    rw [h₁,h₂,h₃,h₄,← mul_add,← mul_add] at h
    have hu' : 0 < u.natDegree := Nat.pos_of_ne_zero (by intro he;rw [he,mul_zero] at h₁;omega)
    have ht : u.natDegree < f.natDegree := by
      rw [h₁];exact lt_mul_of_one_lt_left hu' hp.one_lt
    obtain ⟨j,a,c,m,n,ha,hc',hm,hn,he⟩ := excess u v hcop (Nat.lt_of_mul_lt_mul_left h) hu'
    refine ⟨j+1,a,c,m,n,?_,?_,?_,?_,he⟩ <;> simp only [h₁,h₂,h₃,h₄,ha,hc',hm,hn,pow_succ',mul_assoc]
  · have ht := wronskian_bound hw
    exact ⟨0,_,_,_,_,by rw [pow_zero,one_mul],by rw [pow_zero,one_mul],
      by rw [pow_zero,one_mul],by rw [pow_zero,one_mul],by omega⟩
termination_by f.natDegree

end TilingBoxes
