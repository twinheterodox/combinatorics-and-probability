module

public import DiceCrossing.LetacValues.Positive

@[expose] public section
noncomputable section
namespace Letac.Golden.Table
open Finset
variable {A B : Die} {x y z : ℤ} {a b c : ℝ} {m n u v : ℤ}
  (h : Table A B x a b c m n u v)
include h

theorem large_fst (hz : 2 ≤ fst B (incoming A B x z) a c m) :
    z ∈ B.light ∧ B.weight z=c := by
  have hl : z ∈ B.light := by
    by_contra e
    have := (h.elsewhere e).1
    omega
  have := h.one_u
  refine ⟨hl,?_⟩
  rcases h.toData.cases hl with e|e|e
  · have := (h.at_a hl e).1;omega
  · have := (h.at_b hl e).1;omega
  · exact e

/-- If m≥2, every translate of a c-position by a step has to be a
c-position. The greatest such position rules this out. -/
theorem one_m : m=1 := by
  by_contra e
  have hm : 2 ≤ m := by have := h.positive_m;omega
  let C := B.light.filter fun y ↦ B.weight y=c
  obtain ⟨i,hi,he⟩ := h.toData.present (d:=c) (Or.inr (Or.inr rfl))
  have hc : C.Nonempty := ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  let y := C.max' hc
  have hy : y ∈ C := max'_mem ..
  let t := A.labels.max' A.nonempty
  have hu : t ∉ A.light := (h.eq.maximal (greatest A B)).1
  have hx : x ∈ A.light := by simp [h.one]
  have hx' : x < t := lt_of_le_of_ne (A.labels.le_max' x (mem_filter.mp hx).1)
    (fun he ↦ hu (he ▸ hx))
  let z := y+(t-x)
  have hi : y ∈ incoming A B x z := by
    apply mem_incoming.mpr
    refine ⟨(mem_filter.mp hy).1,mem_image.mpr ⟨t,mem_sdiff.mpr ⟨max'_mem ..,hu⟩,?_⟩⟩
    dsimp [z]
    omega
  have cm := counted hi (mem_filter.mp hy).2
  have hd : 2 ≤ fst B (incoming A B x z) a c m :=
    le_add_of_nonneg_of_le (nonneg ..) (hm.trans (le_mul_of_one_le_right (by omega) cm))
  have hz : z ∈ C := mem_filter.mpr (h.large_fst hd)
  have : z ≤ y := C.le_max' _ hz
  dsimp [z] at this
  omega

theorem negative_n : n ≤ -1 := by
  have hc := h.coords
  rw [h.one_m,Int.cast_one,one_mul] at hc
  by_contra! he
  have hn : 1 ≤ n := by
    have hz : n ≠ 0 := fun e ↦ h.ac (by simpa [e] using hc.symm)
    omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith [le_mul_of_one_le_left h.hb.1.le hn',h.total,h.hc.2]

theorem upper : 1-n ≤ 2-v := by
  have hc := h.coords
  rw [h.one_m,Int.cast_one,one_mul] at hc
  have sq : b*b=(3-(v:ℝ))*b-1 := by
    have ht := h.aa
    rw [h.one_u,Int.cast_one,one_mul] at ht
    rw [show a=1-b by linarith [h.total]] at ht
    linarith
  by_contra! he
  have hv' : (3-(v:ℝ)) ≤ 1-n := by exact_mod_cast (by omega : (3:ℤ)-v ≤ 1-n)
  linarith [mul_le_mul_of_nonneg_right hv' h.hb.1.le,h.hc.1,h.total,mul_pos h.hb.1 h.hb.1]

end Letac.Golden.Table
