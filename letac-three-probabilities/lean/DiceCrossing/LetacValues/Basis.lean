module

public import DiceCrossing.LetacValues.Quadratic

@[expose] public section
noncomputable section
namespace Letac.Golden
open Finset

/-- The lighter weights on the second die are a, b=1-a and c.
Use the rationally independent pair a,b as coordinates. -/
structure Data (A B : Die) (x : ℤ) (a b c : ℝ) (m n : ℤ) : Prop where
  eq : uniform A B
  one : A.light = {x}
  label : A.weight x = a
  ha : 0 < a ∧ a < 1
  hb : 0 < b ∧ b < 1
  hc : 0 < c ∧ c < 1
  total : a+b=1
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  vals : B.values = {a,b,c}
  first : ∃ h : B.light.Nonempty, B.weight (B.light.min' h) = b
  integral : IsIntegral ℤ a
  coords : c = m*a+n*b

variable {A B : Die} {x : ℤ} {a b c : ℝ} {m n : ℤ}

theorem setup (h : uniform A B) (hx : A.light = {x}) (hc : B.values.card = 3) :
    ∃ b c m n, Data A B x (A.weight x) b c m n := by
  have hm : x ∈ A.light := by simp [hx]
  have hA : A.light.Nonempty := ⟨_,hm⟩
  have hB : B.light.Nonempty := (h.partner hA).imp (fun _ he ↦ he.1)
  let a := A.weight x
  let y := B.light.min' hB
  let b := B.weight y
  have hy : y ∈ B.light := min'_mem ..
  have hi := h.integral (mem_filter.mp hm).1
  have hab : a+b=1 := by
    have ht := h.endpoint hA hB true
    change A.weight (A.light.min' hA)+b=1 at ht
    rwa [show A.light.min' hA=x from mem_singleton.mp (hx ▸ min'_mem _ hA)] at ht
  have hne : a ≠ b := fun he ↦ integral_not_half hi (by rwa [← he] at hab)
  obtain ⟨j,hj,he⟩ := h.forced hx hB
  have ma : a ∈ B.values := mem_image.mpr ⟨j,hj,he⟩
  have mb : b ∈ B.values := mem_image_of_mem _ hy
  have hn : ((B.values.erase a).erase b).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mb⟩),card_erase_of_mem ma,hc]
    decide
  obtain ⟨c,hm'⟩ := hn
  obtain ⟨hcb,he⟩ := mem_erase.mp hm'
  obtain ⟨hca,mc⟩ := mem_erase.mp he
  obtain ⟨m,n,hmn⟩ := h.coordinates hx hc mc
  refine ⟨b,c,m,n,h,hx,rfl,h.fraction hm,h.swap.fraction hy,h.swap.values_range mc,
    hab,hne,hca.symm,hcb.symm,?_,⟨hB,rfl⟩,hi,?_⟩
  · symm
    apply eq_of_subset_of_card_le (insert_subset ma (insert_subset mb (singleton_subset_iff.mpr mc)))
    rw [card_triple_eq_three_iff.mpr ⟨hne,hca.symm,hcb.symm⟩,hc]
  · rwa [show 1-A.weight x=b by change 1-a=b;linarith] at hmn

namespace Data
variable (h : Data A B x a b c m n)
include h

theorem unique {i j k l : ℤ} (e : (i:ℝ)*a+j*b=k*a+l*b) : i=k ∧ j=l := by
  have ht := h.total
  have eq : a*((i-j-k+l:ℤ):ℝ) = ((l-j:ℤ):ℝ) := by
    push_cast
    rw [show b=1-a by linarith] at e
    linarith
  have hz : i-j-k+l=0 := by
    by_contra ne
    apply not_fraction h.integral h.ha.1 h.ha.2 (((l-j:ℤ):ℚ)/((i-j-k+l:ℤ):ℚ))
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
    exact (eq_div_iff (by exact_mod_cast ne)).mpr eq
  rw [hz,Int.cast_zero,mul_zero] at eq
  have : (0:ℤ) = l-j := by exact_mod_cast eq
  omega

theorem cases {y : ℤ} (hy : y ∈ B.light) :
    B.weight y=a ∨ B.weight y=b ∨ B.weight y=c := by
  have hv : B.weight y ∈ B.values := mem_image_of_mem _ hy
  rwa [h.vals,mem_insert,mem_insert,mem_singleton] at hv

theorem present {d : ℝ} (e : d=a ∨ d=b ∨ d=c) :
    ∃ y ∈ B.light, B.weight y=d := by
  apply mem_image.mp
  change d ∈ B.values
  rwa [h.vals,mem_insert,mem_insert,mem_singleton]

end Data
end Letac.Golden
