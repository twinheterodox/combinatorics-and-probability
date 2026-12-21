module

public import DiceCrossing.Letac.Convolution

@[expose] public section
noncomputable section
namespace Letac
open Finset

structure TwoThree (A B : Die) (x X y Y r : ℤ) : Prop where
  unif : uniform A B
  xa : x < X
  yr : y < r
  ry : r < Y
  al : A.light = {x,X}
  bl : B.light = {y,r,Y}
  ne : X-x ≠ Y-y
  left : A.weight x + B.weight y = 1
  right : A.weight X + B.weight Y = 1
  a0 : ∀ v ∈ B.light, A.indicator (x+v-y) = 0
  a1 : ∀ v ∈ B.light, A.indicator (X+v-Y) = 0
  b0 : ∀ u ∈ A.light, B.indicator (y+u-x) = 0
  b1 : ∀ u ∈ A.light, B.indicator (Y+u-X) = 0

theorem setup23 {A B : Die} (h : uniform A B) (ha : A.light.card = 2) (hb : B.light.card = 3) :
    ∃ x X y Y r, TwoThree A B x X y Y r := by
  have hA := card_pos.mp (show 0 < A.light.card by omega)
  have hB := card_pos.mp (show 0 < B.light.card by omega)
  let x := A.light.min' hA
  let X := A.light.max' hA
  let y := B.light.min' hB
  let Y := B.light.max' hB
  have hx : x ∈ A.light := min'_mem ..
  have hX : X ∈ A.light := max'_mem ..
  have hy : y ∈ B.light := min'_mem ..
  have hY : Y ∈ B.light := max'_mem ..
  have hlt : x < X := by
    obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp (show 1 < A.light.card by omega)
    have := A.light.min'_le _ hi
    have := A.light.le_max' _ hi
    have := A.light.min'_le _ hj
    have := A.light.le_max' _ hj
    omega
  have := inside_size hB (by omega)
  obtain ⟨r,hr⟩ := card_eq_one.mp (show (inside B hB).card = 1 by omega)
  obtain ⟨hrY,hr'⟩ := mem_erase.mp (show r ∈ inside B hB by simp [hr])
  obtain ⟨hry,hrB⟩ := mem_erase.mp hr'
  have l : y < r := lt_of_le_of_ne (B.light.min'_le _ hrB) hry.symm
  have u : r < Y := lt_of_le_of_ne (B.light.le_max' _ hrB) hrY
  have he : A.light = {x,X} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hX))
      (by rw [card_pair hlt.ne,ha])
  have hf : B.light = {y,r,Y} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hy (insert_subset hrB (singleton_subset_iff.mpr hY)))
      (by rw [card_insert_of_notMem (by simp [l.ne,(l.trans u).ne]),card_pair u.ne,hb])
  exact ⟨x,X,y,Y,r,h,hlt,l,u,he,hf,h.different_light_widths hA hB,
    h.endpoint hA hB true,h.endpoint hA hB false,
    fun _ hv ↦ h.forbid hA hB hv true,fun _ hv ↦ h.forbid hA hB hv false,
    fun _ hu ↦ h.swap.forbid hB hA hu true,fun _ hu ↦ h.swap.forbid hB hA hu false⟩

namespace TwoThree
variable {A B : Die} {x X y Y r : ℤ} (s : TwoThree A B x X y Y r)
include s

theorem hx : x ∈ A.light := by simp [s.al]
theorem hX : X ∈ A.light := by simp [s.al]
theorem hy : y ∈ B.light := by simp [s.bl]
theorem hY : Y ∈ B.light := by simp [s.bl]
theorem hr : r ∈ B.light := by simp [s.bl]

theorem equation {u v : ℤ} (hu : u ∈ A.light) (hv : v ∈ B.light) :
    A.weight x * B.coeff (u+v-x) + A.weight X * B.coeff (u+v-X) +
    (A.indicator (u+v-y) * B.weight y + (A.indicator (u+v-r) * B.weight r +
      A.indicator (u+v-Y) * B.weight Y)) = 1 := by
  have he := s.unif.product_row hu hv
  rw [s.unif.expand,s.al,s.bl,sum_pair s.xa.ne,
    sum_insert (by simp [s.yr.ne,(s.yr.trans s.ry).ne]),sum_pair s.ry.ne] at he
  exact he

theorem top : A.indicator (x+Y-r) = 1 ∧
    A.weight x * B.weight Y + B.weight r = 1 := by
  have he := s.equation s.hx s.hY
  rw [show x+Y-x=Y by omega,show x+Y-Y=x by omega,Die.coeff_light s.hY,
    Die.indicator_light s.hx,s.a0 _ s.hY] at he
  have l := s.xa
  have u := s.yr
  have v := s.ry
  have hn := s.ne
  by_cases e : x+Y-X = r
  · rw [show x+Y-r=X by omega,Die.indicator_light s.hX,e,Die.coeff_light s.hr] at he
    have ha := s.unif.fraction s.hx
    have hb := s.unif.swap.fraction s.hY
    have hc := s.unif.swap.fraction s.hr
    have hd := s.unif.fraction s.hX
    exfalso
    linarith [s.right,mul_lt_of_lt_one_left hb.1 ha.2,mul_lt_of_lt_one_right hd.1 hc.2]
  · have hg : x+Y-X ∉ B.light := by rw [s.bl];simp only [mem_insert,mem_singleton];omega
    rw [s.unif.swap.coeff _ hg,show x+Y-X=Y+x-X by omega,s.b1 _ s.hx] at he
    rcases A.indicator_cases (x+Y-r) with ht|ht
    · have := s.unif.fraction s.hx
      have hb := s.unif.swap.fraction s.hY
      exfalso
      rw [ht] at he
      linarith [mul_lt_of_lt_one_left hb.1 this.2]
    · exact ⟨ht,by simpa [ht] using he⟩

theorem bottom : A.indicator (X+y-r) = 1 ∧
    A.weight X * B.weight y + B.weight r = 1 := by
  have he := s.equation s.hX s.hy
  rw [show X+y-X=y by omega,show X+y-y=X by omega,Die.coeff_light s.hy,
    Die.indicator_light s.hX,s.a1 _ s.hy] at he
  have l := s.xa
  have u := s.yr
  have v := s.ry
  have hn := s.ne
  by_cases e : X+y-x = r
  · rw [show X+y-r=x by omega,Die.indicator_light s.hx,e,Die.coeff_light s.hr] at he
    have ha := s.unif.fraction s.hX
    have hb := s.unif.swap.fraction s.hy
    have hc := s.unif.swap.fraction s.hr
    have hd := s.unif.fraction s.hx
    exfalso
    linarith [s.left,mul_lt_of_lt_one_left hb.1 ha.2,mul_lt_of_lt_one_right hd.1 hc.2]
  · have hg : X+y-x ∉ B.light := by rw [s.bl];simp only [mem_insert,mem_singleton];omega
    rw [s.unif.swap.coeff _ hg,show X+y-x=y+X-x by omega,s.b0 _ s.hX] at he
    rcases A.indicator_cases (X+y-r) with ht|ht
    · have := s.unif.fraction s.hX
      have hb := s.unif.swap.fraction s.hy
      exfalso
      rw [ht] at he
      linarith [mul_lt_of_lt_one_left hb.1 this.2]
    · exact ⟨ht,by simpa [ht] using he⟩

theorem equal_weights : A.weight X = A.weight x ∧ B.weight Y = B.weight y := by
  have := s.top.2
  have := s.bottom.2
  constructor <;> linarith [s.left,s.right,congrArg (A.weight x * ·) s.right,
    congrArg (A.weight X * ·) s.left]

end TwoThree
end Letac
