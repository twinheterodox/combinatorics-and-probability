module

public import DiceCrossing.LetacReal
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace Letac.Rolls

abbrev Probe := ℝ →ₗ[ℚ] ℚ

def affine (a x : ℝ) := ∃ u v : ℚ, x = u + (v:ℝ)*a

def free (a : ℝ) := ∀ r s t : ℚ, (r:ℝ) + s*a + t*a^2 = 0 → r=0 ∧ s=0 ∧ t=0

def collinear (a x : ℝ) := ∀ f g : Probe, f 1 = 0 → g 1 = 0 →
  f x * g (a*x) = g x * f (a*x)

variable {x a y : ℝ}

theorem dual (h : ∀ f : Probe, f 1 = 0 → f a = 0 → f x = 0) : affine a x := by
  have hx : x ∈ Submodule.span ℚ ({1,a} : Set ℝ) := by
    by_contra hn
    obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
    exact hf (h f (hk (Submodule.subset_span (by simp : (1:ℝ) ∈ ({1,a} : Set ℝ))))
      (hk (Submodule.subset_span (by simp : a ∈ ({1,a} : Set ℝ)))))
  obtain ⟨u,v,he⟩ := Submodule.mem_span_pair.mp hx
  exact ⟨u,v,by simpa [Rat.smul_def] using he.symm⟩

theorem detects (hx : Irrational x) : ∃ f : Probe, f 1 = 0 ∧ f x ≠ 0 := by
  by_contra! h
  obtain ⟨u,v,he⟩ := dual (a:=1) (x:=x) (fun f hf _ => h f hf)
  exact hx ⟨u+v,by push_cast;simpa using he.symm⟩

theorem free.irrational (ha : free a) : Irrational a := by
  rintro ⟨q,hq⟩
  have := ha (-q) 1 0 (by push_cast;rw [hq];ring)
  exact one_ne_zero this.2.1

theorem collinear.inverse (ha : free a) (hx : x ≠ 0) (h : collinear a x) : affine a x⁻¹ := by
  by_cases hq : Irrational x
  · obtain ⟨g,hg,hg'⟩ := detects hq
    have hc : affine x (a*x) := by
      apply dual
      intro f hf hf'
      have hh := h g f hg hf
      rw [hf',zero_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left hg'
    obtain ⟨u,v,he⟩ := hc
    have hn : u ≠ 0 := by
      intro hu
      rw [hu,Rat.cast_zero,zero_add] at he
      exact ha.irrational ⟨v,mul_right_cancel₀ hx he.symm⟩
    refine ⟨-v/u,1/u,?_⟩
    push_cast
    field_simp
    linarith
  obtain ⟨q,rfl⟩ := of_not_not hq
  exact ⟨q⁻¹,0,by simp⟩

theorem free.inverse_pair (ha : free a) (hx : x ≠ 0) (h : affine a x) (h' : affine a x⁻¹) :
    ∃ q : ℚ, (q:ℝ) = x := by
  obtain ⟨u,v,hu⟩ := h
  obtain ⟨s,t,hs⟩ := h'
  have he := mul_inv_cancel₀ hx
  rw [hs,hu] at he
  obtain ⟨hc,hl,hq⟩ := ha (u*s-1) (v*s+u*t) (v*t) (by push_cast;linarith)
  have hv : v=0 := by
    rcases mul_eq_zero.mp hq with hv|ht
    · exact hv
    rw [ht,mul_zero,add_zero] at hl
    exact (mul_eq_zero.mp hl).resolve_right (by intro h;rw [h] at hc;norm_num at hc)
  exact ⟨u,by simpa [hv] using hu.symm⟩

end Letac.Rolls
