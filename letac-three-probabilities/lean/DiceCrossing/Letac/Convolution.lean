module

public import DiceCrossing.Letac.Reduction

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {k x y : ℤ}

def Die.coeff (A : Die) (x : ℤ) := if x ∈ A.labels then A.weight x else 0
def Die.indicator (A : Die) (x : ℤ) :=
  if x ∈ A.labels ∧ x ∉ A.light then (1 : ℝ) else 0

theorem uniform.endpoint (h : uniform A B) (ha : A.light.Nonempty) (hb : B.light.Nonempty)
    (d : Bool) : A.weight (extreme d A.light ha) + B.weight (extreme d B.light hb) = 1 := by
  have he := h.complement ha hb d
  have hm := h.maximal (extreme_pairs d A B)
  have hu : A.p (extreme d A.labels A.nonempty) = A.p (A.labels.min' A.nonempty) :=
    le_antisymm (Die.le_maximal (min'_mem ..) (h.maximal (least A B)).1 (extreme_mem ..))
      (Die.le_maximal (extreme_mem ..) hm.1 (min'_mem ..))
  have hv : B.p (extreme d B.labels B.nonempty) = B.p (B.labels.min' B.nonempty) :=
    le_antisymm (Die.le_maximal (min'_mem ..) (h.maximal (least A B)).2 (extreme_mem ..))
      (Die.le_maximal (extreme_mem ..) hm.2 (min'_mem ..))
  rw [hu,hv] at he
  exact he

theorem Die.indicator_cases (A : Die) (x : ℤ) : A.indicator x = 0 ∨ A.indicator x = 1 := by
  unfold Die.indicator
  split <;> simp

theorem Die.indicator_light (hx : x ∈ A.light) : A.indicator x = 0 := by
  simp [Die.indicator,hx]

theorem Die.indicator_one (hx : A.indicator x = 1) : x ∈ A.labels ∧ x ∉ A.light := by
  simpa [Die.indicator] using hx

theorem uniform.coeff (h : uniform A B) (x : ℤ) (hx : x ∉ A.light) : A.coeff x = A.indicator x := by
  by_cases he : x ∈ A.labels
  · simp [Die.coeff,Die.indicator,hx,he,h.unit he hx]
  · simp [Die.coeff,Die.indicator,he]

theorem Die.coeff_light (hx : x ∈ A.light) : A.coeff x = A.weight x :=
  ite_eq_left (mem_filter.mp hx).1

theorem uniform.forbid (h : uniform A B) (ha : A.light.Nonempty) (hb : B.light.Nonempty)
    (hy : y ∈ B.light) (d : Bool) :
    A.indicator (extreme d A.light ha + y - extreme d B.light hb) = 0 := by
  rcases A.indicator_cases (extreme d A.light ha + y - extreme d B.light hb) with he|he
  · exact he
  have hu := Die.indicator_one he
  have ht := (h.edge ha hb d).1
  exact False.elim (h.forbidden hu.1 hu.2 hy d (by omega))

theorem uniform.expand (h : uniform A B) (k : ℤ) :
    row A B k =
      (∑ x ∈ A.light, A.weight x * B.coeff (k-x)) +
      (∑ y ∈ B.light, A.indicator (k-y) * B.weight y) := by
  let f := fun t : ℤ × ℤ ↦ A.weight t.1 * B.weight t.2
  let S := mixed A B k
  let p := fun t : ℤ × ℤ ↦ t.1 ∈ A.light
  change ∑ t ∈ S, f t = _
  rw [← sum_filter_add_sum_filter_not S p f]
  congr 1
  · simp only [Die.coeff,mul_ite,mul_zero,← sum_filter]
    refine sum_bij (fun t _ ↦ t.1) ?_ ?_ ?_ ?_
    · rintro ⟨u,v⟩ ht
      obtain ⟨hm,hp⟩ := mem_filter.mp ht
      obtain ⟨_,hv,he⟩ := mem_pairs.mp (mem_filter.mp hm).1
      exact mem_filter.mpr ⟨hp,show k-u ∈ B.labels by rwa [show k-u=v by omega]⟩
    · rintro ⟨u,v⟩ ht ⟨i,j⟩ hs e
      have := (mem_pairs.mp (mem_filter.mp (mem_filter.mp ht).1).1).2.2
      have := (mem_pairs.mp (mem_filter.mp (mem_filter.mp hs).1).1).2.2
      change u = i at e
      rw [Prod.mk.injEq]
      omega
    · intro i hi
      obtain ⟨hu,hv⟩ := mem_filter.mp hi
      exact ⟨(i,k-i),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_pairs.mpr ⟨(mem_filter.mp hu).1,hv,by omega⟩,Or.inl hu⟩,hu⟩,rfl⟩
    · rintro ⟨u,v⟩ ht
      have := (mem_pairs.mp (mem_filter.mp (mem_filter.mp ht).1).1).2.2
      change A.weight u * B.weight v = A.weight u * B.weight (k-u)
      rw [show k-u=v by omega]
  · simp only [Die.indicator,ite_mul,zero_mul,one_mul,← sum_filter]
    refine sum_bij (fun t _ ↦ t.2) ?_ ?_ ?_ ?_
    · rintro ⟨u,v⟩ ht
      obtain ⟨hm,hp⟩ := mem_filter.mp ht
      obtain ⟨hs,hq⟩ := mem_filter.mp hm
      obtain ⟨hu,_,he⟩ := mem_pairs.mp hs
      refine mem_filter.mpr ⟨hq.resolve_left hp,?_⟩
      change k-v ∈ A.labels ∧ k-v ∉ A.light
      rw [show k-v=u by omega]
      exact ⟨hu,hp⟩
    · rintro ⟨u,v⟩ ht ⟨i,j⟩ hs e
      have := (mem_pairs.mp (mem_filter.mp (mem_filter.mp ht).1).1).2.2
      have := (mem_pairs.mp (mem_filter.mp (mem_filter.mp hs).1).1).2.2
      change v = j at e
      rw [Prod.mk.injEq]
      omega
    · intro i hi
      obtain ⟨hv,hu,hp⟩ := mem_filter.mp hi
      exact ⟨(k-i,i),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_pairs.mpr ⟨hu,(mem_filter.mp hv).1,by omega⟩,Or.inr hv⟩,hp⟩,rfl⟩
    · rintro ⟨u,v⟩ ht
      obtain ⟨hm,hp⟩ := mem_filter.mp ht
      have hu := (mem_pairs.mp (mem_filter.mp hm).1).1
      change A.weight u * B.weight v = B.weight v
      rw [h.unit hu hp,one_mul]

end Letac
