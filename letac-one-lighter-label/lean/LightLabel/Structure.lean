module

public import LightLabel.Progressions

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open Letac

def consecutive (S : Finset ℤ) (i j : ℤ) : Prop :=
  i ∈ S ∧ j ∈ S ∧ i < j ∧ ∀ k ∈ S, i < k → j ≤ k

theorem shifted_pair {A B : Die} {x : ℤ} (hx : A.light = {x}) (hu : uniform A B)
    (i j : ℤ) : consecutive A.units i j ↔
      nextUnit ((normalize hu hx).dice (normalize hu hx).symmetry) (i-low A) (j-low A) := by
  have hm (u : ℤ) : u-low A ∈ shift A A.units ↔ u ∈ A.units := by
    refine ⟨fun h => ?_,mem_image_of_mem _⟩
    obtain ⟨v,hv,he⟩ := mem_image.mp h
    rwa [show u=v by omega]
  change _ ↔ i-low A ∈ shift A A.units ∧ j-low A ∈ shift A A.units ∧
    i-low A < j-low A ∧ ∀ k ∈ shift A A.units, i-low A < k → j-low A ≤ k
  rw [hm,hm,sub_lt_sub_iff_right,consecutive]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h k hk hl
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    have := h v hv (by omega)
    omega
  · intro h k hk hl
    have := h _ ((hm k).mpr hk) (by omega)
    omega

theorem spacing (A B : Die) (x : ℤ) (hx : A.light = {x}) (hu : uniform A B) :
    ∃ g : ℤ, 0 < g ∧
      consecutive A.units (A.labels.min' A.nonempty) (A.labels.min' A.nonempty+g) ∧
      consecutive A.units (A.labels.max' A.nonempty-g) (A.labels.max' A.nonempty) ∧
      ∀ i j, consecutive A.units i j → g ≤ j-i ∧
        ∀ v ∈ A.units, ∀ w ∈ A.units, v < w → ¬ consecutive A.units v w → j-i ≠ w-v := by
  let D := normalize hu hx
  refine ⟨D.r,D.r_pos,?_,?_,?_⟩
  · rw [shifted_pair hx hu]
    change nextUnit (D.dice D.symmetry) (low A-low A) (low A+D.r-low A)
    rw [sub_self,add_sub_cancel_left]
    exact D.adjacent_first
  · rw [shifted_pair hx hu]
    change nextUnit (D.dice D.symmetry) (A.labels.max' A.nonempty-D.r-low A) D.m
    rw [sub_right_comm]
    exact D.adjacent_last
  · intro i j hp
    have hh := gap_bounds (D.dice D.symmetry) _ _ _ _ D.adjacent_first D.adjacent_last
      ((shifted_pair hx hu i j).mp hp)
    refine ⟨by have := hh.2.1;omega,?_⟩
    intro v hv w hw h hw'
    have he := hh.2.2 _ (mem_image_of_mem (fun u => u-low A) hv) _
      (mem_image_of_mem (fun u => u-low A) hw) (by omega)
      (fun h => hw' ((shifted_pair hx hu v w).mpr h))
    omega

theorem weight_polynomial (A B : Die) (x : ℤ) (hx : A.light = {x}) (hu : uniform A B) :
    IsIntegral ℤ (A.weight x) ∧
    let p := minpoly ℤ (A.weight x)
    let d := p.natDegree
    5 ≤ d ∧ p.coeff (d-1) = -1 ∧ p.coeff (d-2) = 1 ∧ p.coeff (d-3) = -1 := by
  let D := normalize hu hx
  refine ⟨D.integral,D.deg_five,?_⟩
  change (minpoly ℤ D.a).coeff (D.d-1) = -1 ∧
    (minpoly ℤ D.a).coeff (D.d-2) = 1 ∧ (minpoly ℤ D.a).coeff (D.d-3) = -1
  have he := D.coeffs
  norm_num [Table.e] at he
  omega
end LightLabel
