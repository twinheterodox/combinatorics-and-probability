module

public import LightLabel.Weigh

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem split_row {i : ℤ} (h : 0 < D.row i) :
    D.row i + D.a*D.b (i-D.t) = 1 := by
  have ht : D.row i + D.a*D.b (i-D.t) = 0 ∨
      D.row i + D.a*D.b (i-D.t) = 1 := D.digits i
  exact ht.resolve_left (add_pos_of_pos_of_nonneg h
    (mul_nonneg D.wt.1.le (D.bounds _).1)).ne'

theorem width (ha : 1/2 < D.a) : 2*D.r < D.t := by
  have := D.not_twice
  have h : ¬ D.t < 2*D.r := fun e => (D.half e).not_gt ha
  omega

theorem next_light (hq : D.U.card=4) (ha : 1/2 < D.a) :
    D.b (D.t+2*D.r) = 1-D.a := by
  let v := D.t+2*D.r
  have hw := D.width ha
  have hs : 2*D.r < D.s := by rw [← D.flip_gap];exact D.flip.width ha
  have hm := D.split
  have hr := D.r_pos
  have hx : D.b (v-D.r) = D.a := by rw [show v-D.r=D.t+D.r by unfold v;omega,D.first_light]
  have hy := D.term D.r_mem v
  have hv := D.split_row (by rw [hx] at hy;exact D.wt.1.trans_le hy)
  have hz : D.b (v-D.t) = 0 := by
    by_contra hz
    have hh := D.below _ (by unfold v;omega) (lt_of_le_of_ne (D.bounds _).1 (Ne.symm hz))
    rw [hh] at hv
    linarith
  have he : D.row v = D.b v + D.a := by
    unfold row
    rw [← sum_subset (s₁:={0,D.r}) (by
      intro i hi; simp at hi;rcases hi with rfl|rfl;exact D.zero;exact D.r_mem)
      (fun u hu hn => ?_), sum_pair hr.ne,sub_zero,hx]
    rw [D.of_four hq] at hu
    simp only [quartet,mem_insert,mem_singleton] at hu hn
    by_contra hnz
    have hh := D.below (v-u) (by unfold v;omega)
      (lt_of_le_of_ne (D.bounds _).1 (Ne.symm hnz))
    have ht := D.two D.r_mem (by rw [D.of_four hq];simpa [quartet] using hu : u ∈ D.U)
      (by omega) v
    linarith [D.capRow v,D.wt.1]
  change D.b v = _
  rw [hz,he] at hv
  linarith

theorem double_positive :
    0 < D.b (2*D.t) ∧ 0 < D.b (2*D.t+D.r) ∧ 0 < D.b (2*D.t+2*D.r) := by
  have hd : 2 < D.d := by have := D.deg_five;omega
  have aux (i : ℤ) (hi : D.P 2 i ≠ 0) : 0 < D.b i :=
    (D.mem_lights.mp (D.light_at (by decide) hd hi)).1
  have h₀ := D.multAt 2 hd
  have h₁ := (D.at_offset hd _).trans (D.R_gap hd)
  have h₂ := (D.at_offset hd (2*D.r)).symm ▸
    ((D.r_positive hd (by decide)).resolve_right (by decide))
  norm_num at h₀ h₁ h₂
  exact ⟨aux _ (by omega),aux _ (by omega),aux _ (by omega)⟩
end Table
end LightLabel
