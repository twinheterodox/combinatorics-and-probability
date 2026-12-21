module

public import DiceCrossing.Letac.Shapes

@[expose] public section
noncomputable section
namespace Letac
open Finset Counts

def Die.units (A : Die) := A.labels \ A.light

namespace Counts
variable {A B : Die} {z : ℤ} {L R : Finset ℤ} {a b : ℝ}

theorem light_sub (A : Die) : A.light ⊆ A.labels := filter_subset _ _
theorem units_sub (A : Die) : A.units ⊆ A.labels := sdiff_subset

theorem split (A : Die) (f : ℤ → ℝ) :
    ∑ i ∈ A.labels, f i = ∑ i ∈ A.units, f i + ∑ i ∈ A.light, f i :=
  (sum_sdiff (light_sub A)).symm

def cost (A B : Die) (z i j : ℤ) : ℝ :=
  if i+j=z then A.weight i * B.weight j else 0

theorem bucket (ha : ∀ i ∈ L, A.weight i = a) (hb : ∀ j ∈ R, B.weight j = b) (z : ℤ) :
    ∑ i ∈ L, ∑ j ∈ R, cost A B z i j = a*b*tally L R 1 z := by
  simp only [tally,one_mul,mul_sum]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  simp [cost,ha i hi,hb j hj,mul_ite]

theorem mass_split (h : uniform A B) (ha : ∀ i ∈ A.light, A.weight i = a)
    (hb : ∀ j ∈ B.light, B.weight j = b) (z : ℤ) :
    tally A.units B.units 1 z + b*tally A.units B.light 1 z +
      (a*tally A.light B.units 1 z + a*b*tally A.light B.light 1 z) =
      ∑ p ∈ pairs A B z, A.weight p.1 * B.weight p.2 := by
  have hu : ∀ i ∈ A.units, A.weight i = 1 :=
    fun i hi ↦ h.unit (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  have hv : ∀ i ∈ B.units, B.weight i = 1 :=
    fun i hi ↦ h.swap.unit (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  rw [pairs,sum_filter,sum_product]
  change _ = ∑ i ∈ A.labels, ∑ j ∈ B.labels, cost A B z i j
  rw [split A]
  simp only [split B (cost A B z _),sum_add_distrib]
  rw [bucket hu hv,bucket hu hb,bucket ha hv,bucket ha hb]
  simp only [one_mul,mul_one]

theorem monochrome (h : uniform A B) (ua : A.light.Nonempty) (ub : B.light.Nonempty)
    (hA : ∀ i ∈ A.light, A.weight i = a) (hB : ∀ j ∈ B.light, B.weight j = b)
    (hd : distinctTotals A.light B.light)
    {l : ℕ} (hl : 2 ≤ l) (he : a*b+l*b=1) : False := by
  have ha : 0 < a ∧ a < 1 := hA _ (min'_mem _ ua) ▸ h.fraction (min'_mem _ ua)
  have hb : 0 < b ∧ b < 1 := hB _ (min'_mem _ ub) ▸ h.swap.fraction (min'_mem _ ub)
  have hab : a+b=1 := by
    have hh := h.endpoint ua ub true
    rwa [hA _ (extreme_mem ..),hB _ (extreme_mem ..)] at hh
  have hv : B.units.Nonempty :=
    ⟨_,mem_sdiff.mpr ⟨min'_mem _ B.nonempty,(h.maximal (least A B)).2⟩⟩
  have hl' : (1:ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  apply impossible hl' ua ub hv
    (covers_of_subset (units_sub A) (light_sub B) _)
    (covers_of_subset (units_sub A) (light_sub B) _)
    (covers_of_subset (units_sub A) (units_sub B) _)
    (covers_of_subset (units_sub A) (units_sub B) _)
    (covers_of_subset (light_sub A) (units_sub B) _)
    (covers_of_subset (light_sub A) (light_sub B) _)
    (covers_of_subset (light_sub A) (light_sub B) _)
  intro z hz
  obtain ⟨⟨x,y⟩,hxy,e⟩ := mem_image.mp hz
  have hn : (pairs A B z).Nonempty :=
    ⟨(x,y),mem_filter.mpr ⟨hxy,by simpa using e⟩⟩
  have hr := (mass_split h hA hB z).trans (h.normalized hn)
  rw [natural (L := A.units) (R := B.light),natural (L := A.light) (R := B.units),
      natural (L := A.units) (R := B.units)] at hr ⊢
  exact pattern ha hb hab hl he (thin hd z) _ _ _ hr

end Counts
end Letac
