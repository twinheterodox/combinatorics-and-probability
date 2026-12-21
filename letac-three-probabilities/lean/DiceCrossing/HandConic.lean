module

public import DiceCrossing.Conic

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {a : ℝ}

theorem stamp_at (B : Die) (b : ℝ) (n : ℕ) :
    (stamp B b).coeff n = bit B b n := by
  simpa [zc] using read_stamp B b n

theorem stamp_tail {b : ℝ} {n : ℕ} (hn : bit B b n = 1)
    (hl : ∀ i : ℤ, i < n → bit B b i = 0) :
    ∃ Q : ℚ[X], stamp B b = X^n*Q ∧ Q.coeff 0 = 1 ∧
      ∀ i : ℤ, zc Q i = bit B b (i+n) := by
  obtain ⟨Q,eq,h⟩ := shift_start (P:=stamp B b) (n:=n)
    (fun i hi => by rw [stamp_at,hl _ (by omega)]; simp)
  refine ⟨Q,eq,by rw [h,stamp_at,hn]; simp,?_⟩
  intro i
  simpa only [eq,zc_move,add_sub_cancel_right] using read_stamp B b (i+n)

namespace Hand
variable (t : Hand B)
include t

theorem equation (h : Letac.uniform A B) (c : Chart A a) (ha : a+t.a=1)
    (f g : Probe) (hf : f 1 = 0) (hg : g 1 = 0)
    (hf' : f a ≠ 0) (hg' : g a = 0) (hu : g (a*t.a) ≠ 0) :
    ∃ x y z w : ℚ, x ≠ 0 ∧ C x * (stamp B t.a)^2 =
      stamp B t.u * (C y*stamp B 1 + C z*stamp B t.a + C w*stamp B t.u) := by
  have e := c.symmetry h hf hg
  have fb : f t.a = -f a := by rw [show t.a=1-a by linarith,map_sub,hf,zero_sub]
  have gb : g t.a = 0 := by rw [show t.a=1-a by linarith,map_sub,hg,hg',sub_zero]
  rw [t.projection f,t.projection g,t.projection (shift a g),t.projection (shift a f)] at e
  simp only [shift_apply,mul_one,hf,hg,hg',fb,gb,map_zero,map_neg,zero_mul,zero_add] at e
  refine ⟨-f a*g (a*t.a),g t.u*f a,
    g t.u*f (a*t.a)+f a*g (a*t.u)-f t.u*g (a*t.a),
    g t.u*f (a*t.u)-f t.u*g (a*t.u),mul_ne_zero (neg_ne_zero.mpr hf') hu,?_⟩
  simp only [map_add,map_mul,map_sub,map_neg]
  linear_combination e

theorem disjoint_bits (i : ℤ) : bit B 1 i + bit B t.a i + bit B t.u i ≤ 1 := by
  have h := t.small.2.ne
  have j := t.other.2.ne
  have k := t.ne
  unfold bit
  split_ifs <;> first | omega | grind

end Hand
end DiceCrossing
