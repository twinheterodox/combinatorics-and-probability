module

public import DiceCrossing.LetacRolls.Masks

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Submodule Module

def dimension (A : Die) := finrank ℚ (span ℚ (A.p '' (A.labels:Set ℤ)))

variable {A B : Die} {x : ℤ}

theorem coordinate (hd : dimension A ≤ 2) (hx : x ∈ A.labels) (hi : Irrational (A.weight x))
    (i : ℤ) (hm : i ∈ A.labels) : affine (A.weight x) (A.weight i) := by
  let b := A.p (base A)
  have h₀ : base A ∈ A.labels := min'_mem ..
  have hb : b ≠ 0 := (A.pos _ h₀).ne'
  let S := span ℚ ({b,A.p x}:Set ℝ)
  have gt : ℚ ∙ b < S := by
    refine lt_iff_le_not_ge.mpr ⟨span_mono (by simp),?_⟩
    intro hn
    have hm : A.p x ∈ S := subset_span (by simp)
    obtain ⟨q,hq⟩ := mem_span_singleton.mp (hn hm)
    exact hi ⟨q,(eq_div_iff hb).mpr (by simpa [Rat.smul_def] using hq)⟩
  have fS : FiniteDimensional ℚ S := FiniteDimensional.span_of_finite ℚ (by simp)
  have hs := Submodule.finrank_lt_finrank_of_lt gt
  rw [finrank_span_singleton hb] at hs
  have hf := FiniteDimensional.span_of_finite ℚ (A.labels.finite_toSet.image A.p)
  have eq : S = span ℚ (A.p '' (A.labels:Set ℤ)) := by
    apply Submodule.eq_of_le_of_finrank_le _ (hd.trans hs)
    apply span_mono
    rintro _ (rfl|hn)
    · exact Set.mem_image_of_mem _ h₀
    · rw [Set.mem_singleton_iff.mp hn]
      exact Set.mem_image_of_mem _ hx
  have hj : A.p i ∈ S := by rw [eq]; exact subset_span (Set.mem_image_of_mem _ hm)
  obtain ⟨u,v,he⟩ := mem_span_pair.mp hj
  refine ⟨u,v,?_⟩
  change A.p i/b = u+(v:ℝ)*(A.p x/b)
  simp only [Rat.smul_def] at he
  field_simp
  linarith

theorem light_irrational (h : uniform A B) (hx : x ∈ A.light) : Irrational (A.weight x) := by
  rintro ⟨q,hq⟩
  exact not_fraction (h.integral (mem_filter.mp hx).1) (h.fraction hx).1
    (h.fraction hx).2 q hq.symm

end Letac.Rolls
