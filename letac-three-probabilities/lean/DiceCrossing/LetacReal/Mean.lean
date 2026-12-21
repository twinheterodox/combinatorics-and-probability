module

public import DiceCrossing.LetacValues.Half
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Letac
open Finset

theorem unit_mean {ι : Type} [Fintype ι] {f : ι → ℝ}
    (hp : ∀ i, 0 < f i) (hl : 1 ≤ ∏ i, f i) :
    (Fintype.card ι:ℝ) ≤ ∑ i, f i := by
  have he := Real.log_nonneg hl
  rw [Real.log_prod (fun i _ ↦ (hp i).ne')] at he
  have h := he.trans (sum_le_sum (fun i _ ↦ Real.log_le_sub_one_of_pos (hp i)))
  simpa [sum_sub_distrib,sub_nonneg] using h

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

theorem real_image {z : ℂ} (hz : z.im=0) : (z.re:ℂ) = z :=
  Complex.ext rfl hz.symm

theorem integer_mean (x : K) (hi : IsIntegral ℤ x) (hx : x ≠ 0)
    (hr : ∀ σ : K →ₐ[ℚ] ℂ, (σ x).im = 0) :
    (Fintype.card (K →ₐ[ℚ] ℂ):ℝ) ≤ ∑ σ : K →ₐ[ℚ] ℂ, (σ x).re^2 := by
  apply unit_mean
  · intro σ
    apply sq_pos_of_ne_zero
    intro zero
    have eq := real_image (hr σ)
    rw [zero,Complex.ofReal_zero] at eq
    exact hx (σ.injective (eq.symm.trans (map_zero σ).symm))
  rw [Finset.prod_pow]
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hi)
  rw [eq_intCast] at hz
  have hne : z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hz
    exact (Algebra.norm_ne_zero_iff.mpr hx) hz.symm
  have eq : (∏ σ : K →ₐ[ℚ] ℂ, (σ x).re) = (z:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod,prod_congr rfl (fun σ _ ↦ real_image (hr σ)),
      ← Algebra.norm_eq_prod_embeddings ℚ ℂ,← hz]
    simp
  have hz' : (1:ℤ) ≤ z^2 := by
    have := sq_pos_of_ne_zero hne
    omega
  rw [eq]
  exact_mod_cast hz'

theorem trace_bound (D : Finset ℤ) (n : ℕ) (w : ℤ → K)
    (hne : Nonempty (K →ₐ[ℚ] ℂ))
    (hi : ∀ i ∈ D, IsIntegral ℤ (w i)) (hp : ∀ i ∈ D, w i ≠ 0)
    (hr : ∀ i ∈ D, ∀ σ : K →ₐ[ℚ] ℂ, (σ (w i)).im=0)
    (he : ∑ i ∈ D, (w i)^2 = (n:K)) : D.card ≤ n := by
  have transport (σ : K →ₐ[ℚ] ℂ) : ∑ i ∈ D, (σ (w i)).re^2 = (n:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_natCast]
    have aux := congrArg σ he
    rw [map_sum,map_natCast] at aux
    refine Eq.trans (sum_congr rfl fun i hm ↦ ?_) aux
    rw [Complex.ofReal_pow,real_image (hr i hm σ),map_pow]
  have le := sum_le_sum (s:=D) (fun i hm ↦ integer_mean (w i) (hi i hm) (hp i hm) (hr i hm))
  rw [sum_comm (s:=D),sum_congr rfl (fun σ _ ↦ transport σ),
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,mul_comm] at le
  have pos : (0:ℝ) < Fintype.card (K →ₐ[ℚ] ℂ) := by exact_mod_cast Fintype.card_pos
  exact_mod_cast (le_of_mul_le_mul_left le pos)
end Letac
