module

public import DiceCrossing.LetacValues.Closed

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x : ℤ}

/-- For a single lighter label, the other die has at least three distinct
lighter weights. In the two-weight case the incoming steps between
complementary labels would force a collision with a maximal pair. -/
theorem uniform.three_values (h : uniform A B) (hx : A.light = {x}) :
    3 ≤ B.values.card := by
  have xmem : x ∈ A.light := by simp [hx]
  have hA : A.light.Nonempty := ⟨_,xmem⟩
  have hB : B.light.Nonempty := (h.partner hA).imp (fun _ he ↦ he.1)
  let a := A.weight x
  let y := B.light.min' hB
  let b := B.weight y
  have hy : y ∈ B.light := min'_mem ..
  have ha : 0 < a ∧ a < 1 := h.fraction xmem
  have hb : 0 < b ∧ b < 1 := h.swap.fraction hy
  have hi := h.integral (mem_filter.mp xmem).1
  have hj := h.swap.integral (mem_filter.mp hy).1
  have hab : a+b=1 := by
    have ht := h.endpoint hA hB true
    change A.weight (A.light.min' hA)+b=1 at ht
    rwa [show A.light.min' hA=x from mem_singleton.mp (hx ▸ min'_mem _ hA)] at ht
  have hne : a ≠ b := fun he ↦ integral_not_half hi (by rwa [← he] at hab)
  obtain ⟨j,hj',he⟩ := h.forced hx hB
  by_contra! hcard
  have eq : B.values = {a,b} := by
    symm
    have ma : a ∈ B.values := mem_image.mpr ⟨j,hj',he⟩
    have mb : b ∈ B.values := mem_image_of_mem _ hy
    apply eq_of_subset_of_card_le (insert_subset ma (singleton_subset_iff.mpr mb))
    rw [card_pair hne]
    omega
  have all (i) (hi : i ∈ B.light) : B.weight i = a ∨ B.weight i = b := by
    have hm : B.weight i ∈ B.values := mem_image_of_mem _ hi
    rwa [eq,mem_insert,mem_singleton] at hm
  have h₁ := h.incoming_one hx hj'
  rw [he] at h₁
  have pure := only_one_kind ha hb hab hne (S:=incoming A B x j)
    (fun _ h ↦ all _ (mem_incoming.mp h).1) h₁
  rw [sum_congr rfl pure,sum_const,nsmul_eq_mul] at h₁
  let Y := B.light.filter fun i ↦ B.weight i=b
  apply h.no_cycle hx hB (Y:=Y) (filter_subset ..) (mem_filter.mpr ⟨hy,rfl⟩)
    (h.closed_two hx ha hb hj hab hne all)
  intro z hz
  obtain ⟨hz,hzb⟩ := mem_filter.mp hz
  have h₂ := h.incoming_one hx hz
  rw [hzb] at h₂
  by_contra! no
  have hp (i) (hi : i ∈ incoming A B x z) : B.weight i=a := by
    have mem := (mem_incoming.mp hi).1
    exact (all i mem).resolve_right (fun e ↦ no i hi (mem_filter.mpr ⟨mem,e⟩))
  rw [sum_congr rfl hp,sum_const,nsmul_eq_mul] at h₂
  apply no_ratio ha hi ((incoming A B x j).card + (incoming A B x z).card + 1) 2 (by decide)
  push_cast
  change a*a + _ * a = 1 at h₁
  change a*b + _ * a = 1 at h₂
  nlinarith

end Letac
