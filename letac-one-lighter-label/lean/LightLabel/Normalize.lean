module

public import LightLabel.Table

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open Letac
def low (A : Die) := A.labels.min' A.nonempty
def width (A : Die) := A.labels.max' A.nonempty - low A
def shift (A : Die) (E : Finset ℤ) := E.image fun i ↦ i - low A

variable {A B : Die} {x : ℤ}

theorem digits (h : uniform A B) (k : ℤ) :
    (∑ u ∈ A.labels, A.weight u * B.coeff (k-u)) = 0 ∨
    (∑ u ∈ A.labels, A.weight u * B.coeff (k-u)) = 1 := by
  have eq : ∑ t ∈ pairs A B k, A.weight t.1 * B.weight t.2 =
      ∑ u ∈ A.labels, A.weight u * B.coeff (k-u) := by
    simp only [Die.coeff,mul_ite,mul_zero,← sum_filter]
    refine sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · rintro ⟨u,v⟩ hm
      obtain ⟨hu,hv,he⟩ := mem_pairs.mp hm
      exact mem_filter.mpr ⟨hu,show k-u ∈ B.labels by rwa [show k-u=v by omega]⟩
    · rintro ⟨u,v⟩ hm ⟨w,z⟩ hn he
      have := (mem_pairs.mp hm).2.2
      have := (mem_pairs.mp hn).2.2
      change u=w at he
      rw [Prod.mk.injEq]
      omega
    · intro u hu
      obtain ⟨hi,hj⟩ := mem_filter.mp hu
      exact ⟨(u,k-u),mem_pairs.mpr ⟨hi,hj,by omega⟩,rfl⟩
    · rintro ⟨u,v⟩ hm
      have := (mem_pairs.mp hm).2.2
      change A.weight u * B.weight v = A.weight u * B.weight (k-u)
      rw [show k-u=v by omega]
  rw [← eq]
  by_cases hn : (pairs A B k).Nonempty
  · exact .inr (h.normalized hn)
  · exact .inl (by simp [not_nonempty_iff_eq_empty.mp hn])

theorem translated (h : uniform A B) (hx : A.light = {x}) (n : ℤ) :
    total (shift A A.units) (x-low A) (A.weight x) B.series n = 0 ∨
    total (shift A A.units) (x-low A) (A.weight x) B.series n = 1 := by
  let k := low A+low B+n
  have eq : total (shift A A.units) (x-low A) (A.weight x) B.series n =
      ∑ u ∈ A.labels, A.weight u * B.coeff (k-u) := by
    rw [total,Counts.split,hx,sum_singleton,shift,sum_image (by
      intro u _ v _ e; dsimp at e; omega)]
    congr 1
    · refine sum_congr rfl fun u hu ↦ ?_
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
      rw [h.unit hu hn,one_mul]
      change B.coeff (low B+(n-(u-low A)))=_
      rw [show low B+(n-(u-low A))=k-u by unfold k; omega]
    · change _ * B.coeff (low B+(n-(x-low A))) = _
      rw [show low B+(n-(x-low A))=k-x by unfold k; omega]
  rw [eq]
  exact digits h k

theorem supported (i : ℤ) :
    i ∈ shift B B.labels ↔ 0 < B.series i := by
  have pos (u : ℤ) (hu : u ∈ B.labels) : 0 < B.weight u :=
    div_pos (B.pos u hu) (B.pos _ (min'_mem ..))
  change _ ↔ 0 < B.coeff (low B+i)
  rw [Die.coeff]
  split
  · rename_i hi
    exact iff_of_true (mem_image.mpr ⟨_,hi,by omega⟩) (pos _ hi)
  · rename_i hi
    refine iff_of_false ?_ (lt_irrefl _)
    intro hc
    obtain ⟨u,hu,he⟩ := mem_image.mp hc
    exact hi (by rwa [show low B+i = u by omega])

def normalize (h : uniform A B) (hx : A.light = {x}) : Table := by
  have ht : x ∈ A.light := by simp [hx]
  have hl := (mem_filter.mp ht).1
  have lo := h.maximal (least A B)
  have hi := h.maximal (greatest A B)
  have minU : low A ∈ A.units := mem_sdiff.mpr ⟨min'_mem ..,lo.1⟩
  have maxU : A.labels.max' A.nonempty ∈ A.units := mem_sdiff.mpr ⟨max'_mem ..,hi.1⟩
  refine ⟨shift A A.units,width A,x-low A,A.weight x,shift B B.labels,B.series,
    mem_image.mpr ⟨_,minU,sub_self _⟩,?_,mem_image.mpr ⟨_,maxU,rfl⟩,?_,
    width B,?_,?_,h.integral hl,?_,h.fraction ht,?_,supported,?_,?_,translated h hx⟩
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact sub_nonneg.mpr (A.labels.min'_le _ (mem_sdiff.mp hv).1)
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    have := A.labels.le_max' _ (mem_sdiff.mp hv).1
    unfold width
    omega
  · change B.coeff (low B+(B.labels.max' B.nonempty-low B))=1
    rw [add_sub_cancel,Die.coeff,ite_eq_left (max'_mem ..)]
    exact h.swap.unit (max'_mem ..) hi.2
  · intro i hi
    change B.coeff (low B+i) = 0
    apply ite_eq_right
    intro hm
    have := B.labels.le_max' _ hm
    unfold width at hi
    omega
  · refine ⟨sub_pos.mpr (lt_of_le_of_ne (A.labels.min'_le _ hl) ?_),
      (sub_lt_sub_iff_right _).mpr (lt_of_le_of_ne (A.labels.le_max' _ hl) ?_),?_⟩
    · intro e
      apply lo.1
      change low A ∈ A.light
      rwa [e]
    · intro e
      exact hi.1 (e ▸ ht)
    · intro he
      obtain ⟨u,hu,he⟩ := mem_image.mp he
      exact (mem_sdiff.mp hu).2 (by rwa [show u=x by omega])
  · intro i
    change 0 ≤ B.coeff (low B+i) ∧ B.coeff (low B+i) ≤ 1
    rw [Die.coeff]
    split
    · rename_i hu
      by_cases he : low B+i ∈ B.light
      · exact ⟨(h.swap.fraction he).1.le,(h.swap.fraction he).2.le⟩
      · rw [h.swap.unit hu he]; simp
    · simp
  · change B.coeff (low B+0) = 1
    rw [add_zero,Die.coeff,ite_eq_left (show low B ∈ B.labels from min'_mem ..)]
    exact h.swap.unit (min'_mem ..) lo.2
  · intro i hi
    change B.coeff (low B+i) = 0
    apply ite_eq_right
    intro hm
    have : low B ≤ low B+i := B.labels.min'_le _ hm
    omega

end LightLabel
