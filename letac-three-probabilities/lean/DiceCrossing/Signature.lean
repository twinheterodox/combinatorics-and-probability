module

public import DiceCrossing.NotReal

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Module
variable {A B : Die}

def extendReal (K : IntermediateField ℚ ℝ) (σ : K →ₐ[ℚ] ℝ) : K →ₐ[ℚ] ℂ :=
  (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp σ

theorem real_ne {K : IntermediateField ℚ ℝ} {w : K} {σ : K →ₐ[ℚ] ℂ}
    (h : (σ w).im ≠ 0) (τ : K →ₐ[ℚ] ℝ) : extendReal K τ ≠ σ := by
  rintro rfl
  exact h (Complex.ofReal_im _)

namespace Deal
variable (d : Deal A B)
include d

theorem signature (hr : finrank ℚ d.field ≤ 3) :
    ∃! _τ : d.field →ₐ[ℚ] ℝ, True := by
  refine ⟨d.field.val,trivial,?_⟩
  intro τ _
  by_contra hn
  obtain ⟨σ,hσ⟩ := d.nonreal
  let κ := mirror d.field σ
  let w : d.field := ⟨d.t.a,d.gen⟩
  have hκ : (κ w).im ≠ 0 := neg_ne_zero.mpr hσ
  have hne : κ ≠ σ := fun e => hσ (Complex.conj_eq_iff_im.mp (DFunLike.congr_fun e w))
  let u := extendReal d.field τ
  let v := extendReal d.field d.field.val
  have hu : u ≠ v := by
    intro e
    apply hn
    ext x
    exact Complex.ofReal_injective (DFunLike.congr_fun e x)
  have := d.finite
  let S : Finset (d.field →ₐ[ℚ] ℂ) := {u,v,κ,σ}
  have he : S.card = 4 := by
    have a : u ≠ κ := real_ne hκ τ
    have b : u ≠ σ := real_ne hσ τ
    have c : v ≠ κ := real_ne hκ _
    have e : v ≠ σ := real_ne hσ _
    simp [S,hu,a,b,c,e,hne]
  have h := card_algHom_le_finrank ℚ d.field ℂ
  rw [Nat.card_eq_fintype_card] at h
  have le := (card_le_univ S).trans (h.trans hr)
  omega

end Deal
end DiceCrossing
