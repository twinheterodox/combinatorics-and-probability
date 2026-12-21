module

public import LightLabel.Second

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem lit {i : ℤ} (hi : 0 < D.b i) : D.bit (D.t+i) = 1 := by
  have h : 0 < D.c (D.t+i) := by
    change 0 < D.row (D.t+i) + D.a * D.b (D.t+i-D.t)
    rw [add_sub_cancel_left]
    exact add_pos_of_nonneg_of_pos ((D.bounds _).1.trans (D.term D.zero _)) (mul_pos D.wt.1 hi)
  simp [bit,(D.digits _).resolve_left h.ne']

theorem pair_sigma (he : D.e 1 = 1) (he' : D.e 2 = 1) {i : ℤ} (hi : i < 2*D.t) :
    (D.Sg i:ℝ) = D.b i+D.a*D.P 1 i := by
  rw [D.early_sg he hi,he',one_mul,D.early_pair he hi,Int.cast_add]
  ring

theorem K_pair (ht : D.t < D.s) {i : ℤ} (hi : i ≤ D.m) :
    D.K (D.t+i) = D.P 0 (i-D.delta)+D.P 1 (i-D.delta-D.delta) := by
  have := D.split
  have : D.delta = D.s-D.t := rfl
  rw [D.K_second (D.trace ht) (by omega),(D.second ht).1,one_mul,
    show D.t+i-D.s = i-D.delta by omega]

theorem pair_le (ht : D.t < D.s) {i : ℤ} (hi : i ≤ D.m) (hb : 0 < D.b i) :
    D.P 0 (i-D.delta)+D.P 1 (i-D.delta-D.delta) ≤ D.Sg i := by
  have h := D.K_eq (D.t+i)
  rw [D.K_pair ht hi,D.lit hb,add_sub_cancel_left] at h
  have := D.J_binary (D.t+i)
  omega

theorem descent (ht : D.t < D.s) (i : ℤ) (hi : i < 2*D.t)
    (hr : D.P 0 i+D.P 1 (i-D.delta) ≤ 0) : 0 ≤ D.P 1 i := by
  have hp : 0 < D.delta := sub_pos.mpr ht
  have hd := D.two_le
  have hm := D.split
  induction i using (measure Int.toNat).wf.induction with
  | h i ih =>
    by_contra! hl
    have hb : 0 < D.b i := lt_of_le_of_ne (D.bounds i).1 (fun h ↦
      hl.ne (D.P_zero h.symm (by omega)))
    have hi0 : D.t ≤ i := le_of_not_gt fun h ↦ hl.ne (D.vanish (by omega) (by simpa using h))
    have := D.tpos
    have hn : (D.P 1 i:ℝ) < 0 := by exact_mod_cast hl
    have hpo : 0 < (D.P 0 i:ℝ) := by
      rw [D.early_pair (D.trace ht) hi] at hb
      linarith [mul_neg_of_pos_of_neg (sub_pos.mpr D.wt.2) hn]
    norm_cast at hpo
    have hsg : (D.Sg i:ℝ) < 1 := by
      rw [D.pair_sigma (D.trace ht) (D.second ht).1 hi]
      linarith [(D.bounds i).2,mul_neg_of_pos_of_neg D.wt.1 hn]
    norm_cast at hsg
    have hle := D.pair_le ht (by omega : i ≤ D.m) hb
    have := ih (i-D.delta) (show (i-D.delta).toNat < i.toNat from by omega)
      (by omega) (by omega)
    omega

end Table
end LightLabel
