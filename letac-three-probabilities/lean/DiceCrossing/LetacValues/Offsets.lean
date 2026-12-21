module

public import DiceCrossing.LetacValues.Count
public import DiceCrossing.LetacValues.Three

@[expose] public section
noncomputable section
namespace Letac
open Finset Columns
variable {A B : Die} {x : ℤ}

theorem uniform.binary (h : uniform A B) (k : ℤ) :
    ∃ m : ℤ, (m:ℝ) = ∑ u ∈ A.labels, A.weight u * B.coeff (k-u) := by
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
  · exact ⟨1,by rw [h.normalized hn,Int.cast_one]⟩
  · exact ⟨0,by simp [not_nonempty_iff_eq_empty.mp hn]⟩

def Die.series (A : Die) (n : ℤ) := A.coeff (A.labels.min' A.nonempty+n)

theorem uniform.recurrence (h : uniform A B) (hx : A.light = {x}) :
    ∃ t r D, Recurrence (A.weight x) t r D B.series := by
  let i := A.labels.min' A.nonempty
  let j := B.labels.min' B.nonempty
  let U := A.units.erase i
  let D := U.image (fun u ↦ u-i)
  have hm := h.maximal (least A B)
  have hm' := h.maximal (greatest A B)
  have hi : i ∈ A.units := mem_sdiff.mpr ⟨min'_mem ..,hm.1⟩
  have hl : x ∈ A.light := by simp [hx]
  have hxl := (mem_filter.mp hl).1
  have hit : i < x := lt_of_le_of_ne (A.labels.min'_le _ hxl)
    (fun eq ↦ hm.1 (show i ∈ A.light from eq.symm ▸ hl))
  have hU : U.Nonempty := by
    have ht : x ≤ A.labels.max' A.nonempty := A.labels.le_max' _ hxl
    exact ⟨A.labels.max' A.nonempty,mem_erase.mpr
      ⟨by omega,mem_sdiff.mpr ⟨max'_mem _ A.nonempty,hm'.1⟩⟩⟩
  have hD : D.Nonempty := hU.image _
  let r := D.min' hD
  have hr : r ∈ D := min'_mem ..
  refine ⟨x-i,r,D,sub_pos.mpr hit,?_,hr,fun _ hu ↦ D.min'_le _ hu,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    have : i ≤ u := A.labels.min'_le _ (mem_sdiff.mp hu).1
    omega
  · have hj : j ∈ B.labels := min'_mem ..
    change B.coeff (j+0)=1
    rw [add_zero,Die.coeff,ite_eq_left hj,h.swap.unit hj hm.2]
  · obtain ⟨u,hu,he⟩ := mem_image.mp hr
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    have missing : u+j-i ∉ B.labels := h.missing hu hn hne
    change B.coeff (j+r)=0
    rw [show j+r=u+j-i by omega,Die.coeff,ite_eq_right missing]
  · intro n hn
    have absent : j+n ∉ B.labels := by
      intro ht
      have : j ≤ j+n := B.labels.min'_le _ ht
      omega
    exact ite_eq_right absent
  · intro n
    obtain ⟨m,he⟩ := h.binary (i+j+n)
    rw [Counts.split,hx,sum_singleton,← add_sum_erase _ _ hi,
      h.unit (min'_mem _ A.nonempty) hm.1,one_mul] at he
    have hs : ∑ d ∈ D, B.series (n-d) =
        ∑ u ∈ U, A.weight u * B.coeff (i+j+n-u) := by
      unfold D
      rw [sum_image (by intro u _ v _ e;dsimp at e;omega)]
      refine sum_congr rfl fun u hu ↦ ?_
      obtain ⟨hl,hn⟩ := mem_sdiff.mp (mem_erase.mp hu).2
      rw [h.unit hl hn,one_mul]
      change B.coeff (j+(n-(u-i)))=_
      rw [show j+(n-(u-i))=i+j+n-u by omega]
    refine ⟨m,?_⟩
    rw [hs,he]
    change B.coeff (j+n) = _ - A.weight x * B.coeff (j+(n-(x-i))) - _
    rw [show j+(n-(x-i))=i+j+n-x by omega,show i+j+n-i=j+n by omega]
    ring

theorem uniform.degree_bound (h : uniform A B) (hx : A.light = {x}) :
    2 * (minpoly ℚ (A.weight x)).natDegree - 2 ≤ B.values.card := by
  obtain ⟨t,r,D,hr⟩ := h.recurrence hx
  have hl : x ∈ A.light := by simp [hx]
  apply hr.count (h.integral (mem_filter.mp hl).1)
  intro z hz hn
  let v := B.labels.min' B.nonempty+z
  change B.coeff v ≠ 0 at hz
  change B.coeff v ≠ 1 at hn
  change B.coeff v ∈ B.values
  have hv : v ∈ B.light := by
    by_contra he
    rw [h.swap.coeff _ he] at hz hn
    exact (B.indicator_cases v).elim hz hn
  rw [Die.coeff_light hv]
  exact mem_image_of_mem _ hv

end Letac
