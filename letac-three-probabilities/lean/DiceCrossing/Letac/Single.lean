module

public import DiceCrossing.Letac.Rows

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x y u v : ℤ}

def inside (B : Die) (hb : B.light.Nonempty) :=
  (B.light.erase (B.light.min' hb)).erase (B.light.max' hb)

theorem inside_size (hb : B.light.Nonempty) (hs : 1 < B.light.card) :
    (inside B hb).card + 2 = B.light.card := by
  have hn : B.light.max' hb ≠ B.light.min' hb := by
    intro e
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hs
    have := B.light.min'_le _ hi
    have := B.light.min'_le _ hj
    have := B.light.le_max' _ hi
    have := B.light.le_max' _ hj
    omega
  have := card_erase_add_one (mem_erase.mpr ⟨hn,max'_mem ..⟩)
  have := card_erase_add_one (min'_mem _ hb)
  unfold inside
  omega

theorem inside_light {hb : B.light.Nonempty} (hy : y ∈ inside B hb) : y ∈ B.light :=
  (mem_erase.mp (mem_erase.mp hy).2).2

theorem uniform.other (h : uniform A B) (ha : A.light = {x}) (hb : B.light.Nonempty)
    (hy : y ∈ B.light) (hm : (u,v) ∈ pairs A B (x+y)) (hn : (u,v) ≠ (x,y)) :
    u ∉ A.light ∧ v ∈ inside B hb ∧ v ≠ y := by
  obtain ⟨hu,hv,he⟩ := mem_pairs.mp hm
  have hA : A.light.Nonempty := ha.symm ▸ singleton_nonempty _
  have hx : x ∈ A.light := by simp [ha]
  have hu' : u ∉ A.light := by
    rw [ha,mem_singleton]
    intro e
    exact hn (Prod.ext e (by dsimp; omega))
  have hv' : v ∈ B.light := by
    by_contra he'
    have hs := h.unique hm hu' he'
    have hh : (x,y) ∈ pairs A B (x+y) :=
      mem_pairs.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1,rfl⟩
    rw [hs,mem_singleton] at hh
    exact hn hh.symm
  have hedge (d : Bool) : v ≠ extreme d B.light hb := by
    intro e
    have h₁ := (h.edge hA hb d).1
    have h₂ : extreme d A.light hA = x := mem_singleton.mp (ha ▸ extreme_mem d A.light hA)
    apply h.forbidden hu hu' hy d
    omega
  exact ⟨hu',mem_erase.mpr ⟨hedge false,mem_erase.mpr ⟨hedge true,hv'⟩⟩,
    fun e ↦ hn (Prod.ext (by dsimp; omega) e)⟩

theorem uniform.four (h : uniform A B) (hc : A.light.card = 1) : 4 ≤ B.light.card := by
  have hb : B.light.Nonempty := by
    by_contra hn
    have := A.fair_iff.mp (h.fair_iff.mpr (B.fair_iff.mpr
      (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))))
    omega
  have hs : 1 < B.light.card := by
    have hpos := card_pos.mpr hb
    have hn : B.light.card ≠ 1 := no_singletons A B h hc
    omega
  obtain ⟨x,ha⟩ := card_eq_one.mp hc
  have hx : x ∈ A.light := by simp [ha]
  obtain ⟨y,hy⟩ := id hb
  obtain ⟨u,v,hm,hn⟩ := h.competitor hx (mem_filter.mp hy).1
  have hv := (h.other ha hb hy hm hn).2.1
  obtain ⟨a,b,hp,hq⟩ := h.competitor hx (mem_filter.mp (inside_light hv)).1
  obtain ⟨_,hf,hd⟩ := h.other ha hb (inside_light hv) hp hq
  have := one_lt_card.mpr ⟨b,hf,v,hv,hd⟩
  have := inside_size hb hs
  omega

end Letac
