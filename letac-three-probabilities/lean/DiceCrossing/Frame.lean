module

public import DiceCrossing.Classes

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial

/-- The lighter classes in order of their first appearances. -/
structure Hand (A : Die) where
  a : ℝ
  u : ℝ
  f : ℕ
  p : ℕ
  pos : 0 < f
  later : f < p
  small : 0 < a ∧ a < 1
  other : 0 < u ∧ u < 1
  ne : a ≠ u
  left : A.weight (base A) = 1
  right : A.weight (A.labels.max' A.nonempty) = 1
  first : bit A a f = 1
  second : bit A u p = 1
  firstLo : ∀ i : ℤ, i < f → bit A a i = 0
  secondLo : ∀ i : ℤ, i < p → bit A u i = 0
  all : ∀ j ∈ A.labels, A.weight j = 1 ∨ A.weight j = a ∨ A.weight j = u

variable {A B : Die}

theorem off_light (h : Letac.uniform A B) {x : ℝ} (hx : x < 1)
    {j : ℤ} (hj : j ∈ A.labels) (e : A.weight j = x) : j ∈ A.light := by
  by_contra hn
  exact hx.ne (e.symm.trans (h.unit hj hn))

theorem hand (h : Letac.uniform A B) (ha : three A) (hl : A.light.Nonempty)
    (more : ∃ j ∈ A.labels, A.weight j ≠ 1 ∧ A.weight j ≠ A.weight (A.light.min' hl)) :
    ∃ t : Hand A, t.a = A.weight (A.light.min' hl) ∧
      (t.f:ℤ) = A.light.min' hl - base A := by
  let y := A.light.min' hl
  let a := A.weight y
  have hy : y ∈ A.light := min'_mem ..
  have hym := (mem_filter.mp hy).1
  have l := (normalize h).1
  have sy : 0 < a ∧ a < 1 := h.fraction hy
  let U := A.labels.filter (fun j => A.weight j ≠ 1 ∧ A.weight j ≠ a)
  have hn : U.Nonempty := by
    obtain ⟨j,hj,hv⟩ := more
    exact ⟨_,mem_filter.mpr ⟨hj,hv⟩⟩
  let z := U.min' hn
  obtain ⟨hzm,hz1,hza⟩ := mem_filter.mp (show z ∈ U from min'_mem ..)
  have hz : z ∈ A.light := by
    by_contra nh
    exact hz1 (h.unit hzm nh)
  have bl : base A < y := lt_of_le_of_ne (A.labels.min'_le _ hym)
    (fun e => sy.2.ne (show A.weight y = 1 by rwa [←e]))
  have yz : y < z := lt_of_le_of_ne (A.light.min'_le _ hz) (fun e => hza (congrArg A.weight e.symm))
  let f := (y-base A).toNat
  let p := (z-base A).toNat
  have ef : base A+f = y := by unfold f; omega
  have ep : base A+p = z := by unfold p; omega
  have ho : (1:ℝ) ∈ A.labels.image A.weight := mem_image.mpr ⟨_,min'_mem ..,l⟩
  refine ⟨⟨a,A.weight z,f,p,by omega,by omega,sy,h.fraction hz,Ne.symm hza,
    l,(normalize h).2.1,bit_one.mpr ?_,bit_one.mpr ?_,?_,?_,ha.classify ho
      (mem_image_of_mem A.weight hym) (mem_image_of_mem A.weight hzm)
      sy.2.ne hz1 (Ne.symm hza)⟩,rfl,by change (f:ℤ) = y - base A; omega⟩
  · rw [ef]; exact ⟨hym,rfl⟩
  · rw [ep]; exact ⟨hzm,rfl⟩
  · intro i hi
    apply bit_off
    rintro ⟨hj,he⟩
    have : y ≤ base A+i := A.light.min'_le _ (off_light h sy.2 hj he)
    omega
  · intro i hi
    apply bit_off
    rintro ⟨hj,he⟩
    have : z ≤ base A+i := U.min'_le _ (mem_filter.mpr ⟨hj,he.symm ▸ And.intro hz1 hza⟩)
    omega
end DiceCrossing
