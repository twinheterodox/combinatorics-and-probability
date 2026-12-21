module

public import DiceCrossing.LetacValues.Largest

@[expose] public section
noncomputable section
namespace Letac.Golden.Table
open Finset
variable {A B : Die} {x y z : ℤ} {a b c : ℝ} {m n u v : ℤ}
  (h : Table A B x a b c m n u v)
include h

theorem c_counts (hz : z ∈ B.light) (he : B.weight z=c) :
    copies B (incoming A B x z) a + copies B (incoming A B x z) c = 1-n ∧
    copies B (incoming A B x z) b + (-n)*copies B (incoming A B x z) a =
      1+(v-1-n)*(1-n) := by
  obtain ⟨e,f⟩ := h.at_c hz he
  unfold fst at e f
  rw [h.one_m,h.one_u,one_mul,one_mul,sub_self,zero_add] at e
  rw [h.one_m] at f
  exact ⟨e,by linear_combination f - n*e⟩

theorem link : n=v-1 := by
  obtain ⟨z,hz,he⟩ := h.toData.present (d:=c) (Or.inr (Or.inr rfl))
  have hn := h.negative_n
  have h₀ := h.upper
  have h₁ : 0 ≤ 1+(v-1-n)*(1-n) := by
    rw [← (h.c_counts hz he).2]
    exact add_nonneg (nonneg ..) (mul_nonneg (by omega) (nonneg ..))
  by_contra e
  have := mul_le_mul_of_nonneg_right (by omega : v-1-n ≤ -1) (by omega : 0 ≤ 1-n)
  linarith

theorem only_c (hv : v<0) (hz : z ∈ B.light) (he : B.weight z=c) :
    copies B (incoming A B x z) a = 0 ∧ 2 ≤ copies B (incoming A B x z) c := by
  obtain ⟨e,f⟩ := h.c_counts hz he
  rw [show v-1-n=0 by linarith [h.link],zero_mul,add_zero] at f
  have hn : 2 ≤ -n := by linarith [h.link]
  have ha := nonneg B (incoming A B x z) a
  have hb := nonneg B (incoming A B x z) b
  have := mul_le_mul_of_nonneg_right hn ha
  omega

theorem c_closed : Steps.closed (steps A x) (B.light.filter fun y ↦ B.weight y=c) := by
  intro z d e hd he hne hd' he'
  obtain ⟨pd,qd⟩ := mem_filter.mp hd'
  obtain ⟨pe,qe⟩ := mem_filter.mp he'
  have hi : z-d ∈ incoming A B x z :=
    mem_incoming.mpr ⟨pd,by rwa [show z-(z-d)=d by omega]⟩
  have hj : z-e ∈ incoming A B x z :=
    mem_incoming.mpr ⟨pe,by rwa [show z-(z-e)=e by omega]⟩
  apply mem_filter.mpr
  apply h.large_fst
  rw [fst,h.one_m,one_mul]
  exact le_add_of_nonneg_of_le (nonneg ..) (twice hi hj (by omega) qd qe)

theorem follows (hv : v<0) (hy : y ∈ B.light) (he : B.weight y=c) :
    ∃ d ∈ steps A x, y+d ∈ B.light ∧ B.weight (y+d)=c := by
  let Y := B.light.filter fun i ↦ B.weight i=c
  have pred (w) (hw : w ∈ Y) : ∃ d ∈ steps A x, w-d ∈ Y := by
    obtain ⟨hw,hc⟩ := mem_filter.mp hw
    have ht := (h.only_c hv hw hc).2
    obtain ⟨j,hj,he⟩ := exists_of_pos
      (show 0 < copies B (incoming A B x w) c by omega)
    obtain ⟨hl,hs⟩ := mem_incoming.mp hj
    exact ⟨w-j,hs,by rw [show w-(w-j)=j by omega];exact mem_filter.mpr ⟨hl,he⟩⟩
  obtain ⟨d,hd,ht⟩ := Steps.successor h.c_closed pred (p:=y) (mem_filter.mpr ⟨hy,he⟩)
  exact ⟨d,hd,mem_filter.mp ht⟩

end Letac.Golden.Table
