module

public import DiceCrossing.Letac.Basic

@[expose] public section
noncomputable section
namespace Letac
open Finset

/-- The first labels representing a given difference form an arithmetic progression. -/
def regularFibers (S T : Finset ℤ) : Prop :=
  ∀ w : ℤ, ∃ a d : ℤ, 0 < d ∧ ∃ n : ℕ,
    (S.filter fun x ↦ x-w ∈ T) = (range n).image (fun i : ℕ ↦ a+(i:ℤ)*d)

namespace Adjacent
variable {S T : Finset ℤ} {x y z w : ℤ}

theorem between (h : regularFibers S T)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (tx : x-w ∈ T) (ty : y-w ∈ T) (tz : z-w ∈ T) (lt : x < y) (gt : y < z) :
    x+z-y ∈ S := by
  obtain ⟨a,d,hd,n,eq⟩ := h w
  have rep (u) (hu : u ∈ S) (tu : u-w ∈ T) :
      ∃ i ∈ range n, a+(i:ℤ)*d=u :=
    mem_image.mp (eq ▸ mem_filter.mpr ⟨hu,tu⟩)
  obtain ⟨i,hi,ei⟩ := rep x hx tx
  obtain ⟨j,hj,ej⟩ := rep y hy ty
  obtain ⟨k,hk,ek⟩ := rep z hz tz
  have ij : (i:ℤ) < j := lt_of_mul_lt_mul_right (by linarith : (i:ℤ)*d < j*d) hd.le
  have jk : (j:ℤ) < k := lt_of_mul_lt_mul_right (by linarith : (j:ℤ)*d < k*d) hd.le
  rw [mem_range] at hk
  have ht : x+z-y ∈ S.filter (fun t ↦ t-w ∈ T) := by
    rw [eq]
    refine mem_image.mpr ⟨i+k-j,mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_sub (by omega),Nat.cast_add]
    linarith
  exact (mem_filter.mp ht).1

def late (X : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (p : ℤ × ℤ) : Prop :=
  ∃ q ∈ X, f q=f p ∧ q.1 < p.1

open Classical in
theorem count (X : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ)
    (uniq : ∀ p q, f p = f q → p.1=q.1 → p=q) :
    (X.filter (late X f)).card + (X.image f).card = X.card := by
  classical
  let Y := X.filter fun p ↦ ¬ late X f p
  have e : Y.image f = X.image f := by
    refine Subset.antisymm (image_mono f (filter_subset ..)) ?_
    intro v hv
    obtain ⟨a,ha,ea⟩ := mem_image.mp hv
    obtain ⟨b,hb,least⟩ := (X.filter fun q ↦ f q=v).exists_min_image Prod.fst
      ⟨a,mem_filter.mpr ⟨ha,ea⟩⟩
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    refine mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,?_⟩,eb⟩
    rintro ⟨q,hq,he,hl⟩
    exact hl.not_ge (least q (mem_filter.mpr ⟨hq,he.trans eb⟩))
  have inj : Set.InjOn f Y := by
    intro a ha b hb h
    obtain ⟨ha,na⟩ := mem_filter.mp ha
    obtain ⟨hb,nb⟩ := mem_filter.mp hb
    apply uniq a b h
    exact le_antisymm (le_of_not_gt fun hl ↦ na ⟨b,hb,h.symm,hl⟩)
      (le_of_not_gt fun hl ↦ nb ⟨a,ha,h,hl⟩)
  rw [← e,card_image_of_injOn inj]
  exact card_filter_add_card_filter_not ..

end Adjacent
end Letac
