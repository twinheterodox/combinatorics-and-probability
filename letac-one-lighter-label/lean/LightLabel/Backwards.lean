module

public import LightLabel.Translate

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem back_aux (ht : D.s < D.t) (he : D.e 1 = 1) (he' : D.e 2 = 1)
    (i : ℤ) (hi : i ≤ 2*D.s)
    (h₁ : D.P 1 i ≤ 1) (h₂ : D.P 1 (i+D.delta) ≤ 1) :
    D.K (D.s+i) ≤ D.P 0 i+1 := by
  have hδ : D.delta < 0 := sub_neg.mpr ht
  have ha := D.wt
  have hp : 0 ≤ D.P 0 i := by
    have h := (D.bounds i).1
    rw [D.early_pair he (by omega)] at h
    have h' : (D.P 1 i:ℝ) ≤ 1 := by exact_mod_cast h₁
    have : (-1:ℝ) < D.P 0 i := by
      linarith [mul_nonneg (sub_nonneg.mpr ha.2.le) (sub_nonneg.mpr h')]
    norm_cast at this
  have ht' : D.s+i=D.t+(i+D.delta) := by unfold delta;omega
  have hle : D.Sg (i+D.delta) ≤ D.bit (D.s+i) := by
    rcases (D.bounds (i+D.delta)).1.eq_or_lt with h|h
    · rw [D.sg_zero h.symm]
      have := D.bit_cases (D.s+i)
      omega
    have h' : (D.P 1 (i+D.delta):ℝ) ≤ 1 := by exact_mod_cast h₂
    have hs : (D.Sg (i+D.delta):ℝ) < 2 := by
      rw [D.pair_sigma he he' (by omega)]
      linarith [(D.bounds (i+D.delta)).2,mul_nonneg ha.1.le (sub_nonneg.mpr h')]
    norm_cast at hs
    rw [ht',D.lit h]
    omega
  rw [D.K_eq,show D.s+i-D.t=i+D.delta by omega]
  have := D.J_binary (D.s+i)
  omega

theorem back_one (ht : D.s < D.t) (he : D.e 1 = 1) (he' : D.e 2 = 1)
    (j : ℤ) (hj : j < D.m) : D.P 1 j ≤ 1 := by
  have hs := D.split
  have hd : D.delta = D.s-D.t := rfl
  have hp := D.tpos
  have hn := D.two_le
  induction j using (measure Int.toNat).wf.induction with
  | h j ih =>
    by_cases hz : j < D.t
    · rw [D.vanish (by omega) (by simpa using hz)]
      omega
    have h := D.back_aux ht he he' (j+D.delta) (by omega)
      (ih _ (show (j+D.delta).toNat < j.toNat from by omega) (by omega))
      (ih _ (show (j+D.delta+D.delta).toNat < j.toNat from by omega) (by omega))
    rw [D.K_second he (by omega),he',one_mul,add_sub_cancel_left,add_sub_cancel_right] at h
    omega

theorem back_three (ht : D.s < D.t) (he : D.e 1 = 1) (he' : D.e 2 = 1)
    (hd : 4 ≤ D.d) : D.e 3 ≤ 1 := by
  have hm := D.split
  have hδ : D.delta = D.s-D.t := rfl
  have hp := D.spos
  have hb : D.b D.m = 0 := by simpa using D.diff D.zero D.last (by omega)
  have h := D.back_aux ht he he' (2*D.s) le_rfl (D.back_one ht he he' _ (by omega))
    (D.back_one ht he he' _ (by omega))
  have hx : D.P 2 (2*D.t) = 1 := by simpa using D.multAt 2 (by omega)
  rw [D.K_third he he' (by omega) (by omega),add_sub_cancel_left,
    show 2*D.s-D.delta=D.m by omega,show 2*D.s-2*D.delta=2*D.t by omega,
    D.P_zero hb (by omega),hx,mul_one] at h
  omega

theorem third (ht : D.t < D.s) : D.e 3 = 1 := by
  have ht' : D.flip.s < D.flip.t := by
    change D.m-D.s < D.s
    have := D.split
    omega
  exact le_antisymm (D.flip.back_three ht' (D.trace ht) (D.second ht).1 (D.four_le ht))
    (D.third_bounds ht).1

theorem five_le (ht : D.t < D.s) : 5 ≤ D.d := by
  obtain ⟨k,hk,hn,_⟩ := D.differs 1 (.inr rfl)
  have := D.trace ht
  have := (D.second ht).1
  have := D.third ht
  rcases k with _|(_|(_|k)) <;> first | contradiction | omega

end Table
end LightLabel
