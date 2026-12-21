module

public import DiceCrossing.Letac.Gap

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x u : ℤ}

/-- Any maximal label beyond the minimum excludes the aligned position
on the opposite die, even if the latter would also have maximal weight. -/
theorem uniform.missing (h : uniform A B) (hu : u ∈ A.labels) (hm : u ∉ A.light)
    (hn : u ≠ A.labels.min' A.nonempty) :
    u + B.labels.min' B.nonempty - A.labels.min' A.nonempty ∉ B.labels := by
  intro he
  have hs := h.unique (mem_pairs.mpr ⟨hu,min'_mem _ B.nonempty,rfl⟩) hm
    (h.maximal (least A B)).2
  have ht := (mem_pairs (A := A) (B := B) (k := u + B.labels.min' B.nonempty) (x := A.labels.min' A.nonempty) (y := u + B.labels.min' B.nonempty - A.labels.min' A.nonempty)).mpr
    ⟨min'_mem _ A.nonempty,he,by omega⟩
  rw [hs,mem_singleton,Prod.mk.injEq] at ht
  exact hn ht.1.symm

theorem uniform.mate (h : uniform A B) (ha : A.light = {x}) (hb : B.light.Nonempty)
    (hu : u ∈ A.labels) (hm : u ∉ A.light) (hn : u ≠ A.labels.min' A.nonempty)
    {i j : ℤ} (hp : (i,j) ∈ pairs A B (u+B.light.min' hb)) :
    i ∉ A.light ∧ j ∈ B.light := by
  have hA : A.light.Nonempty := ha.symm ▸ singleton_nonempty _
  have ht := h.first_light hA hb
  have hx : A.light.min' hA = x := mem_singleton.mp (ha ▸ min'_mem _ hA)
  obtain ⟨hi,hj,he⟩ := mem_pairs.mp hp
  have hi' : i ∉ A.light := by
    rw [ha,mem_singleton]
    intro e
    exact h.missing hu hm hn (by rwa [show u+B.labels.min' B.nonempty -
      A.labels.min' A.nonempty = j by omega])
  refine ⟨hi',?_⟩
  by_contra h'
  have hs := h.unique hp hi' h'
  have hh := (mem_pairs (A := A) (B := B) (k := u + B.light.min' hb) (x := u) (y := B.light.min' hb)).mpr
    ⟨hu,(mem_filter.mp (min'_mem _ hb)).1,rfl⟩
  rw [hs,mem_singleton,Prod.mk.injEq] at hh
  exact h' (hh.2 ▸ min'_mem _ hb)

/-- The least non-initial unit forces the lone fractional weight onto the other die. -/
theorem uniform.forced (h : uniform A B) (ha : A.light = {x}) (hb : B.light.Nonempty) :
    ∃ j ∈ B.light, B.weight j = A.weight x := by
  let l := A.labels.min' A.nonempty
  let y := B.light.min' hb
  have hA : A.light.Nonempty := ha.symm ▸ singleton_nonempty _
  have hx : x ∈ A.light := by simp [ha]
  have hy : y ∈ B.light := min'_mem ..
  have hp := (h.maximal (least A B)).1
  have hq := (h.maximal (greatest A B)).1
  let U := A.labels.filter fun i ↦ i ∉ A.light ∧ i ≠ l
  have hu : U.Nonempty := by
    refine ⟨_,mem_filter.mpr ⟨max'_mem _ A.nonempty,hq,?_⟩⟩
    intro e
    have := A.labels.le_max' _ (mem_filter.mp hx).1
    have := A.labels.min'_le _ (mem_filter.mp hx).1
    have he : x = A.labels.min' A.nonempty := by omega
    exact hp (he ▸ hx)
  let u := U.min' hu
  obtain ⟨hul,hum,hun⟩ := mem_filter.mp (min'_mem U hu)
  let j := u+y-l
  have ht : (u,y) ∈ pairs A B (u+y) := mem_pairs.mpr ⟨hul,(mem_filter.mp hy).1,rfl⟩
  have key : ∀ i v, (i,v) ∈ pairs A B (u+y) → (i,v) ≠ (u,y) → (i,v) = (l,j) := by
    intro i v hm he
    obtain ⟨hi,hv⟩ := h.mate ha hb hul hum hun hm
    obtain ⟨hil,_,hs⟩ := mem_pairs.mp hm
    have := B.light.min'_le _ hv
    have hi' : i = l := by
      by_contra hn
      have := U.min'_le i (mem_filter.mpr ⟨hil,hi,hn⟩)
      exact he (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [Prod.mk.injEq]
    omega
  obtain ⟨v,i,hs,he⟩ := h.swap.competitor hy hul
  have hh := mem_swap hs
  rw [add_comm y] at hh
  have hij := key i v hh (fun eq ↦ he (congrArg Prod.swap eq))
  have hj : (l,j) ∈ pairs A B (u+y) := hij ▸ hh
  have hjl := (h.mate ha hb hul hum hun hj).2
  have hr : pairs A B (u+y) = {(u,y),(l,j)} := by
    ext ⟨c,d⟩
    rw [mem_insert,mem_singleton]
    constructor
    · intro e
      exact or_iff_not_imp_left.mpr (key c d e)
    · rintro (e|e)
      · exact e.symm ▸ ht
      · exact e.symm ▸ hj
  have hsum := h.normalized (show (pairs A B (u+y)).Nonempty from ⟨_,ht⟩)
  rw [hr,sum_pair (by simpa [Prod.mk.injEq] using
    (show ¬(u=l ∧ y=j) from fun e ↦ hun e.1))] at hsum
  change A.weight u * B.weight y + A.weight l * B.weight j = 1 at hsum
  rw [h.unit hul hum,h.unit (min'_mem _ A.nonempty) hp] at hsum
  have hc := h.endpoint hA hb true
  change A.weight (A.light.min' hA) + B.weight y = 1 at hc
  rw [show A.light.min' hA = x from mem_singleton.mp (ha ▸ min'_mem _ hA)] at hc
  exact ⟨j,hjl,by linarith⟩

end Letac
