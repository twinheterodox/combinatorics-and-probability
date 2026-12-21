module

public import DiceCrossing.LetacReal.Mean
public import DiceCrossing.LetacReal.Count

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {K : IntermediateField ℚ ℝ} {a b : ℝ}

/-- The paper's definition using all complex roots of the minimal polynomial. -/
def totallyReal (a : ℝ) := IsAlgebraic ℚ a ∧
  ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ a) = 0 → z.im = 0

/-- A real number in a fixed field whose images under all complex embeddings are real. -/
def RealIn (K : IntermediateField ℚ ℝ) (a : ℝ) :=
  ∃ x : K, (x:ℝ)=a ∧ ∀ σ : K →ₐ[ℚ] ℂ, (σ x).im = 0

theorem totallyReal.lift (ha : totallyReal a) (hk : a ∈ K) : RealIn K a := by
  let x : K := ⟨a,hk⟩
  refine ⟨x,rfl,fun σ ↦ ha.2 _ ?_⟩
  have he : Polynomial.aeval x (minpoly ℚ a) = 0 := by
    apply (IsScalarTower.toAlgHom ℚ K ℝ).injective
    exact ((Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ K ℝ) x (minpoly ℚ a)).symm.trans
      (minpoly.aeval ℚ a)).trans (map_zero (IsScalarTower.toAlgHom ℚ K ℝ)).symm
  rw [Polynomial.aeval_algHom_apply,he,map_zero]

theorem RealIn.one : RealIn K 1 := ⟨1,rfl,fun σ ↦ by simp⟩

theorem RealIn.sub (ha : RealIn K a) (hb : RealIn K b) : RealIn K (a-b) := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨y,rfl,hy⟩ := hb
  exact ⟨x-y,rfl,fun σ ↦ by simp [hx,hy]⟩

theorem RealIn.mul (ha : RealIn K a) (hb : RealIn K b) : RealIn K (a*b) := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨y,rfl,hy⟩ := hb
  exact ⟨x*y,rfl,fun σ ↦ by simp [hx,hy]⟩

theorem RealIn.div (ha : RealIn K a) (hb : RealIn K b) : RealIn K (a/b) := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨y,rfl,hy⟩ := hb
  exact ⟨x/y,rfl,fun σ ↦ by simp [Complex.div_im,hx,hy]⟩

theorem RealIn.finiteSum {ι : Type} {F : Finset ι} {f : ι → ℝ}
    (hs : ∀ i ∈ F, RealIn K (f i)) : RealIn K (∑ i ∈ F, f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,by simp,fun σ ↦ by simp⟩
  | @insert i F hn ih =>
    rw [sum_insert hn]
    obtain ⟨x,hx,rx⟩ := hs i (mem_insert_self ..)
    obtain ⟨y,hy,ry⟩ := ih (fun j hj ↦ hs _ (mem_insert_of_mem hj))
    exact ⟨x+y,by rw [← hx,← hy];rfl,fun σ ↦ by simp [rx,ry]⟩

/-- Reading the equation for the sum of the least first label and j
determines the second weight from weights at strictly smaller labels. -/
theorem uniform.partner_real {A B : Die} (h : uniform A B) (ha : ∀ i ∈ A.labels, RealIn K (A.weight i)) :
    ∀ j ∈ B.labels, RealIn K (B.weight j) := by
  classical
  intro j hj
  induction n : (j-B.labels.min' B.nonempty).toNat using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    let i := A.labels.min' A.nonempty
    have hi : i ∈ A.labels := min'_mem ..
    have hp : (i,j) ∈ pairs A B (i+j) := mem_pairs.mpr ⟨hi,hj,rfl⟩
    have he := h.normalized ⟨_,hp⟩
    rw [← add_sum_erase _ _ hp] at he
    dsimp only at he
    rw [h.unit hi (h.maximal (least A B)).1,one_mul] at he
    rw [eq_sub_of_add_eq he]
    apply RealIn.one.sub
    apply RealIn.finiteSum
    rintro ⟨x,y⟩ hm
    obtain ⟨hne,hm⟩ := mem_erase.mp hm
    obtain ⟨hx,hy,hxy⟩ := mem_pairs.mp hm
    have : i ≤ x := A.labels.min'_le _ hx
    have : B.labels.min' B.nonempty ≤ y := B.labels.min'_le _ hy
    have : y ≠ j := fun e ↦ hne (Prod.ext (by dsimp;omega) e)
    exact (ha x hx).mul (ih _ (by omega) y hy rfl)
end Letac
