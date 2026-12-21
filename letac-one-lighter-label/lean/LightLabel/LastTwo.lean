module

public import LightLabel.Tail

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem last_two (ht : D.t < D.s) {j : ℕ} (hj : 5 ≤ j) :
    (|D.toll j (j-1)| ≤ 1 ∧ |D.toll j (j-2)| ≤ 1) ∨
    (D.toll j (j-1) = 0 ∧ |D.toll j (j-2)| ≤ 2) := by
  let w := (j:ℤ)*D.t-((j:ℤ)-2)*D.s
  have hw : w < 2*D.t := by
    unfold w
    nlinarith [mul_lt_mul_of_pos_left ht (show 0 < (j:ℤ)-2 by omega)]
  obtain ⟨hv,hb,hy⟩ := D.j_edge ht
  have he : D.toll j (j-1) = D.P 0 (w-D.s) := by
    rw [toll,show j-(j-1)=1 by omega,column,column,Nat.cast_sub (by omega : 1 ≤ j),
      Nat.cast_one,show j*D.t-((j:ℤ)-1)*D.t=D.t by ring,hv,
      show j*D.t-((j:ℤ)-1)*D.s=w-D.s by unfold w;ring,
      D.left_short (by omega),sub_zero]
  have hf : D.toll j (j-2) = D.bit w-3*D.yb w := by
    rw [toll,show j-(j-2)=2 by omega,column,column,Nat.cast_sub (by omega : 2 ≤ j),
      Nat.cast_ofNat,show j*D.t-((j:ℤ)-2)*D.t=2*D.t by ring]
    change (_:Poly).coeff w - _ = _
    simp only [show ∀ f : Poly, 3*f=f+f+f from fun f => by ring,add_coeff,
      AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,D.c_at,D.yb_left hw.le,hb,
      D.yb_right ht (w:=2*D.t) le_rfl,hy]
    omega
  have := D.early_digit (i:=w-D.s) (by omega)
  have := D.yb_le hw.le
  have := D.bit_cases w
  simp only [he,hf,abs_le]
  by_cases h : D.yb w = 1
  · have := D.yb_full ht hw h;omega
  · omega

theorem card_split : D.front.card + D.back.card = D.U.card := by
  have h := congrArg ev D.partition
  simp [Ux,X,Y,pattern,ev_T] at h
  omega

theorem front_two : 2 ≤ D.front.card := by
  exact one_lt_card.mpr ⟨0,mem_filter.mpr ⟨D.zero,D.tpos⟩,
    D.r,mem_filter.mpr ⟨D.r_mem,D.before⟩,D.r_pos.ne⟩

theorem front_bound (ht : D.t < D.s) : D.front.card ≤ D.back.card := by
  refine card_le_card_of_injOn (fun u => D.m-u) (fun u hu => ?_) ?_
  · obtain ⟨hu,hl⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨D.symmetry _ hu,by dsimp;have := D.split;omega⟩
  · intro a _ b _ h
    dsimp at h
    omega
end Table
end LightLabel
