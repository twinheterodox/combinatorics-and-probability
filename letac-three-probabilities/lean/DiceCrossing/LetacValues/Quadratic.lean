module

public import DiceCrossing.LetacValues.Offsets
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section
noncomputable section
namespace Letac
open Polynomial Finset
variable {A B : Die} {x : ℤ}

theorem uniform.quadratic (h : uniform A B) (hx : A.light = {x}) (hc : B.values.card = 3) :
    (minpoly ℤ (A.weight x)).natDegree = 2 := by
  have hm : x ∈ A.light := by simp [hx]
  have hi := h.integral (mem_filter.mp hm).1
  have hb := h.degree_bound hx
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
      (minpoly.monic hi).natDegree_map] at hb
  have hl : 2 ≤ (minpoly ℤ (A.weight x)).natDegree := by
    apply (minpoly.two_le_natDegree_iff hi).mpr
    rintro ⟨z,hz⟩
    have hf := h.fraction hm
    rw [eq_intCast] at hz
    exact not_fraction hi hf.1 hf.2 (z:ℚ) (by simpa using hz.symm)
  omega

theorem uniform.coordinates (h : uniform A B) (hx : A.light = {x}) (hc : B.values.card = 3)
    {c : ℝ} (hw : c ∈ B.values) :
    ∃ m n : ℤ, c = m * A.weight x + n * (1-A.weight x) := by
  have hm : x ∈ A.light := by simp [hx]
  have hi := h.integral (mem_filter.mp hm).1
  obtain ⟨t,r,D,H⟩ := h.recurrence hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  let j := B.labels.min' B.nonempty
  have ht : y-j < (((y-j).toNat+1:ℕ):ℤ)*t := by
    have h₁ : (1:ℤ) ≤ t := H.pos
    have := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (((y-j).toNat+1:ℕ):ℤ) by omega)
    omega
  obtain ⟨p,hp,_⟩ := H.below _ _ ht
  change aeval (A.weight x) p = B.coeff (j+(y-j)) at hp
  rw [show j+(y-j)=y by omega,Die.coeff_light hy] at hp
  have hn : minpoly ℤ (A.weight x) ≠ 1 := by
    intro he
    have := h.quadratic hx hc
    simp [he] at this
  let q := p %ₘ minpoly ℤ (A.weight x)
  have hq : q.natDegree ≤ 1 := by
    have hd := natDegree_modByMonic_lt p (minpoly.monic hi) hn
    rw [h.quadratic hx hc] at hd
    exact Nat.le_of_lt_succ hd
  have he : aeval (A.weight x) q = B.weight y :=
    (minpoly.aeval_modByMonic_minpoly p (A.weight x)).trans hp
  rw [eq_X_add_C_of_natDegree_le_one hq] at he
  refine ⟨q.coeff 1 + q.coeff 0,q.coeff 0,?_⟩
  rw [← he]
  simp
  ring

end Letac
