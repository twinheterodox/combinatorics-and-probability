module

public import DiceCrossing.Generator

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls
variable {A B : Die}

def mirror (K : IntermediateField ℚ ℝ) (σ : K →ₐ[ℚ] ℂ) :=
  (Complex.conjAe.toAlgHom.restrictScalars ℚ).comp σ

namespace Deal
variable (d : Deal A B)

theorem nonreal : ∃ σ : d.field →ₐ[ℚ] ℂ, (σ ⟨d.t.a,d.gen⟩).im ≠ 0 := by
  by_contra! c
  have e (σ : d.field →ₐ[ℚ] ℂ) : mirror d.field σ = σ := by
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact Complex.conj_eq_iff_im.mpr (c σ)
  have ht (i) (hi : i ∈ A.labels) : RealIn d.field (A.weight i) := by
    let v : d.field := ⟨_,(d.weights _ d.gen).1 i hi⟩
    exact ⟨v,rfl,fun σ => Complex.conj_eq_iff_im.mp (DFunLike.congr_fun (e σ) v)⟩
  have := d.finite
  have hf := (d.h.field_fair ht).1
  have ⟨hi,he⟩ := bit_one.mp d.t.first
  exact d.t.irr d.h ⟨1,by
    rw [←he,Die.weight,hf _ hi _ (min'_mem _ A.nonempty),div_self (A.pos _ (min'_mem _ A.nonempty)).ne',Rat.cast_one]⟩

theorem three_powers : free d.t.a := by
  intro r s t he
  by_cases ht : t=0
  · simp [ht] at he
    have z := no_linear (d.t.irr d.h) he
    exact ⟨z.1,z.2,ht⟩
  obtain ⟨σ,hn⟩ := d.nonreal
  let w : d.field := ⟨d.t.a,d.gen⟩
  have eq : (r:d.field)+s*w+t*w^2=0 := by
    apply d.field.val.injective
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_ratCast,map_ratCast,map_ratCast,map_zero]
    exact he
  exact (hn (real_root ht he (by
    simpa only [map_add,map_mul,map_ratCast,map_pow,map_zero] using congrArg σ eq))).elim

end Deal
end DiceCrossing
