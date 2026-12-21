module

public import LightLabel.SmallCase

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open LaurentPolynomial

namespace Starts

variable {f g : Poly} {k m : ℤ}

theorem down (hf : Starts f k) (hm : m ≤ k) : Starts f m :=
  fun i hi => hf i (hi.trans_le hm)

theorem add (hf : Starts f k) (hg : Starts g k) : Starts (f+g) k := by
  intro i hi
  rw [add_coeff,hf _ hi,hg _ hi,zero_add]

theorem neg (hf : Starts f k) : Starts (-f) k := by
  intro i hi
  simp [hf _ hi]

theorem triple (hf : Starts f k) : Starts (3*f) k := by
  rw [show 3*f=f+f+f by ring]
  exact (hf.add hf).add hf

theorem prod (hf : Starts f k) (hg : Starts g m) : Starts (f*g) (k+m) := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]
  refine sum_eq_zero fun j hj => ?_
  have hn := Finsupp.mem_support_iff.mp hj
  have hj' : k ≤ j := le_of_not_gt (fun h => hn (hf j h))
  rw [hg _ (by omega),mul_zero]

theorem power (hf : Starts f k) (n : ℕ) : Starts (f^n) (n*k) := by
  induction n with
  | zero =>
    intro i hi
    rw [pow_zero,← T_zero,T_apply,ite_eq_right (by simp at hi;omega)]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.prod hf

theorem cancel (hl : Low g) (hg : g.coeff 0 = 1) (h : Starts (f*g) k) :
    Starts f k := by
  intro i hi
  by_contra hn
  let S := f.coeff.support.filter (· ≤ i)
  have he : S.Nonempty := ⟨i,mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hn,le_rfl⟩⟩
  have hj := mem_filter.mp (S.min'_mem he)
  have hs : Starts f (S.min' he) := by
    intro j hj'
    by_contra hz
    exact hj'.not_ge (S.min'_le j (mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr hz,(hj'.trans_le hj.2).le⟩))
  have hh := h _ (hj.2.trans_lt hi)
  rw [hs.entry hl,hg,mul_one] at hh
  exact Finsupp.mem_support_iff.mp hj.1 hh

end Starts
end LightLabel
