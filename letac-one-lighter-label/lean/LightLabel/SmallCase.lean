module

public import LightLabel.Earnings

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem extra (hq : D.U.card = 4) (ha : 1/2 < D.a) :
    D.mass + 2*(2-D.a) ≤ D.lights.card := by
  let g (i : ℤ) := D.n-i
  let R := D.flip.trio.image g
  have hg : Function.Injective g := by intro a b h;unfold g at h;omega
  obtain ⟨hl,hl'⟩ := D.earns hq ha
  obtain ⟨hr,hr'⟩ := D.flip.earns (by rw [D.flip_units,hq]) ha
  have hrS : R ⊆ D.S := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (D.support _).mpr ((D.flip.support _).mp (hr hj))
  have hrG : 2-D.a ≤ ∑ i ∈ R, D.gain i := by
    unfold R
    rw [sum_image hg.injOn]
    simp_rw [D.flip_gain] at hr'
    exact hr'
  have hdis : Disjoint D.trio R := by
    rw [disjoint_left]
    intro i hi hir
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hir
    simp only [trio,mem_insert,mem_singleton,D.flip_gap,g] at hi hj
    change j=D.s ∨ j=D.s+D.r ∨ j=D.s+2*D.r at hj
    have hlb := D.length_bound
    have hp := D.r_pos
    have hm := D.three_r
    have hd := D.deg_five
    have := mul_nonneg (show 0 ≤ (D.d:ℤ)-5 by omega) (show 0 ≤ D.m by omega)
    have ht := D.split
    linarith only [show D.n ≤ D.m+4*D.r by omega,hlb,this,hm,hp]
  have hgS := sum_le_sum_of_subset_of_nonneg (union_subset hl hrS)
    (fun i hi _ => D.gain_pos i hi)
  rw [sum_union hdis] at hgS
  linarith [D.mass_gain]

theorem small_case (ht : D.t < D.s) (hd : D.d=5) (hq : D.U.card=4) :
    301 ≤ D.lights.card := by
  obtain ⟨h₁,h₂,h₃⟩ := D.coeffs
  obtain ⟨h₄,h₅⟩ := D.quintic_coeff ht hd hq
  obtain ⟨ha,ha'⟩ := D.quintic ht hd hq
  have hn : D.N = 1369 := by
    norm_num [N,count,hq,hd,sum_range_succ,h₁,h₂,h₃,h₄,h₅]
  have hq' : D.count = 4 := by norm_num [count,hq]
  have hm : 1369 < (4+3/5)*D.mass := by
    nlinarith [D.cost,D.mass_pos]
  exact_mod_cast (show (300:ℝ) < D.lights.card by linarith [D.extra hq ha])
end Table
end LightLabel
