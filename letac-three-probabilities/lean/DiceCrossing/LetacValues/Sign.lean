module

public import DiceCrossing.LetacValues.Rows

@[expose] public section
noncomputable section
namespace Letac.Golden

theorem fst_nonneg {i : ℤ} (hi : 0 ≤ i) (B : Die) (S : Finset ℤ) (a c : ℝ) :
    0 ≤ fst B S a c i :=
  add_nonneg (nonneg ..) (mul_nonneg hi (nonneg ..))

namespace Table
open Finset
variable {A B : Die} {x y z : ℤ} {a b c : ℝ} {m n u v : ℤ}
  (h : Table A B x a b c m n u v)
include h

theorem nonzero : u ≠ 0 := by
  intro e
  have ht := h.aa
  rw [e,Int.cast_zero,zero_mul,zero_add] at ht
  have hv : (v:ℝ) = 1+a := by
    apply mul_right_cancel₀ h.hb.1.ne'
    linarith [h.total,congrArg (fun t : ℝ ↦ a*t) h.total]
  have h₁ : (1:ℝ) < v := by linarith [h.ha.1]
  have h₂ : (v:ℝ) < 2 := by linarith [h.ha.2]
  have : (1:ℤ) < v := by exact_mod_cast h₁
  have : v < (2:ℤ) := by exact_mod_cast h₂
  omega

theorem not_one : v ≠ 1 := by
  intro e
  have ht := h.aa
  rw [e,Int.cast_one,one_mul] at ht
  have hu : (u:ℝ) = b := by
    apply mul_right_cancel₀ h.ha.1.ne'
    linarith [h.total,congrArg (fun t : ℝ ↦ a*t) h.total]
  have h₁ : (0:ℝ) < u := hu.symm ▸ h.hb.1
  have h₂ : (u:ℝ) < 1 := hu.symm ▸ h.hb.2
  have : (0:ℤ) < u := by exact_mod_cast h₁
  have : u < (1:ℤ) := by exact_mod_cast h₂
  omega

theorem second_pos (hm : m ≤ 0) : 1 ≤ n ∧ 2 ≤ n-m := by
  have hm' : (m:ℝ) ≤ 0 := by exact_mod_cast hm
  have hn : 1 ≤ n := by
    by_contra! e
    have e' : (n:ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    linarith [h.coords,h.hc.1,mul_nonpos_of_nonpos_of_nonneg hm' h.ha.1.le,
      mul_nonpos_of_nonpos_of_nonneg e' h.hb.1.le]
  refine ⟨hn,?_⟩
  by_contra! e
  have e₀ : m = 0 := by omega
  have e₁ : n = 1 := by omega
  apply h.bc
  simpa [e₀,e₁] using h.coords.symm

theorem zero_v (hm : m ≤ 0) : v = 0 := by
  obtain ⟨hn,hd⟩ := h.second_pos hm
  have pos := fst_nonneg (show 0 ≤ n by omega) B
  obtain ⟨S,_,hs⟩ := h.has_a
  obtain ⟨T,_,ht⟩ := h.has_b
  have vv := hs ▸ pos S b c
  have ww := ht ▸ pos T b c
  have := h.not_one
  by_contra e
  have ve : v = 2 := by omega
  obtain ⟨z,hz,he⟩ := h.toData.present (d:=c) (Or.inr (Or.inr rfl))
  have hg := (h.at_c hz he).2
  rw [ve,show (2:ℤ)-1=1 by decide,one_mul] at hg
  have := pos (incoming A B x z) b c
  omega

end Table
end Letac.Golden
