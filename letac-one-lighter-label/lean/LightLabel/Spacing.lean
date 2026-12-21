module

public import LightLabel.Difference

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def spaced := ∀ u ∈ D.U, u < D.m → u+D.r ∈ D.U

theorem cancel_row (ha : D.spaced) (f : ℤ → ℤ) (i : ℤ) :
    (∑ u ∈ D.U, f (i+D.r-u))-(∑ u ∈ D.U, f (i-u)) = f (i+D.r)-f (i-D.m) := by
  have hp := D.r_pos
  have he : (∑ u ∈ D.U.erase D.m, f (i-u)) =
      ∑ u ∈ D.U.erase 0, f (i+D.r-u) := by
    refine sum_bij' (fun u _ ↦ u+D.r) (fun u _ ↦ u-D.r) ?_ ?_
      (fun _ _ ↦ add_sub_cancel_right _ _) (fun _ _ ↦ sub_add_cancel _ _) ?_
    · intro u hu
      obtain ⟨hne,hm⟩ := mem_erase.mp hu
      have := D.first _ hm
      exact mem_erase.mpr ⟨by omega,ha u hm (lt_of_le_of_ne (D.upper _ hm) hne)⟩
    · intro u hu
      obtain ⟨hne,hm⟩ := mem_erase.mp hu
      have := D.first _ hm
      have := D.upper _ hm
      have h := D.symmetry _ (ha _ (D.symmetry u hm) (by omega))
      rw [show D.m-(D.m-u+D.r)=u-D.r by omega] at h
      exact mem_erase.mpr ⟨by omega,h⟩
    · intro u hu
      rw [show i+D.r-(u+D.r)=i-u by omega]
  rw [← add_sum_erase D.U (fun u ↦ f (i+D.r-u)) D.zero,
    ← add_sum_erase D.U (fun u ↦ f (i-u)) D.last,he,sub_zero]
  omega

theorem W_one (ht : D.t < D.s) (ha : D.spaced) {z : ℤ} (hz : z < D.t)
    (hb : D.P 0 z = 1) : D.P 1 (z+D.t) = 1 := by
  have hd := D.two_le
  have hp := D.r_pos
  have hm := D.split
  have := D.tpos
  have he := D.early hz
  rw [hb,Int.cast_one] at he
  have h := (D.two D.zero D.r_mem (by omega) z).trans (D.capRow z)
  rw [sub_zero,← he] at h
  have hx : D.b (z-D.r) = 0 := by linarith [(D.bounds (z-D.r)).1]
  have h' := D.cancel_row ha (D.P 1) (z+D.t-D.r)
  rw [sub_add_cancel,D.step _ 0 (by omega),D.step _ 0 (by omega),add_sub_cancel_right,
    show z+D.t-D.r-D.t=z-D.r by omega,hb,D.P_zero hx (by omega),
    D.vanish (j:=1) (i:=z+D.t-D.r-D.m) (by omega) (by norm_cast;omega)] at h'
  omega

theorem no_change (ht : D.t < D.s) (ha : D.spaced) :
    D.Z (4*D.t-D.m) ≤ 0 := by
  have hd := D.two_le
  have hp := D.tpos
  have hm := D.split
  have hδ : D.delta = D.s-D.t := rfl
  have he := D.K_eq (4*D.t-D.m)
  rw [D.K_first (D.trace ht) (by omega),show 4*D.t-D.m-D.s=D.t-2*D.delta by omega,
    D.sg_short _ 1 (by omega) (by norm_cast;omega)] at he
  simp only [sum_range_one,zero_add,D.trace ht,one_mul] at he
  change D.P 0 _ = _ - _ + D.P 0 _ at he
  have h₀ := D.early_digit (i:=4*D.t-D.m-D.t) (by omega)
  have h₁ := D.early_digit (i:=D.t-2*D.delta) (by omega)
  unfold Z
  by_contra! h
  have hx := D.W_one ht ha (z:=D.t-2*D.delta) (by omega) (by omega)
  rw [show D.t-2*D.delta+D.t=2*D.t-2*D.delta by omega] at hx
  exact (D.third_bounds ht).2.not_gt (by omega)

end Table
end LightLabel
