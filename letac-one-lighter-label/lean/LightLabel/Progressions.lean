module

public import LightLabel.CountLabels

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open Letac

def arithmetic (S : Finset ℤ) : Prop :=
  ∃ a r : ℤ, 0 < r ∧ ∃ n : ℕ, S = (range n).image (fun k : ℕ => a+k*r)

theorem no_progression (A B : Die) (x : ℤ) (hx : A.light = {x})
    (h : arithmetic A.units) : ¬ uniform A B := by
  intro hu
  let D := normalize hu hx
  obtain ⟨a,r,hr,n,he⟩ := h
  have reps (u : ℤ) : u ∈ D.U ↔ ∃ k : ℕ, k < n ∧ a+k*r-low A = u := by
    change u ∈ shift A A.units ↔ _
    rw [shift,he,image_image,mem_image]
    simp only [Function.comp_apply,mem_range]
  obtain ⟨k,hk,h₀⟩ := (reps 0).mp D.zero
  have hp : a-low A ∈ D.U := (reps _).mpr ⟨0,by omega,by simp⟩
  have ha : a = low A := by
    have hh := D.first _ hp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℤ) k) hr.le]
  obtain ⟨l,hl,h₁⟩ := (reps _).mp D.r_mem
  have hpos := D.r_pos
  have hl' : l ≠ 0 := by intro hz;subst l;simp [ha] at h₁;omega
  have hr' : r ∈ D.U := (reps _).mpr ⟨1,by omega,by simp [ha]⟩
  have heq : D.r = r := by
    have := D.r_le hr' hr.ne'
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ l by omega) hr.le]
  apply D.irregular
  intro u hu' hm
  obtain ⟨i,hi,hi'⟩ := (reps u).mp hu'
  obtain ⟨j,hj,hj'⟩ := (reps _).mp D.last
  have hij : i < j := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ i by omega) hr.le
    omega
  apply (reps _).mpr
  refine ⟨i+1,by omega,?_⟩
  push_cast
  linarith

theorem reflection (A B : Die) (x : ℤ) (hx : A.light = {x}) (hu : uniform A B) :
    ∀ i ∈ A.units, A.labels.min' A.nonempty + A.labels.max' A.nonempty - i ∈ A.units := by
  intro i hi
  let D := normalize hu hx
  have hm : i-low A ∈ D.U := mem_image_of_mem (fun j => j-low A) hi
  have he : D.m-(i-low A) ∈ shift A A.units := D.symmetry _ hm
  obtain ⟨v,hv,hv'⟩ := mem_image.mp he
  change v-low A=width A-(i-low A) at hv'
  unfold width low at hv'
  rwa [show A.labels.min' A.nonempty + A.labels.max' A.nonempty-i=v by omega]

theorem end_units (A B : Die) (x : ℤ) (hx : A.light = {x}) (hu : uniform A B) :
    2 ≤ (A.units.filter (· < x)).card ∧ 2 ≤ (A.units.filter (x < ·)).card := by
  let D := normalize hu hx
  obtain ⟨u,hu',v,hv,hp,hl,hr,hw⟩ := D.others
  have mem (i : ℤ) (hi : i ∈ D.U) : i+low A ∈ A.units := by
    obtain ⟨j,hj,hj'⟩ := mem_image.mp (show i ∈ shift A A.units from hi)
    rwa [show i+low A=j by omega]
  change u < x-low A at hl
  change x-low A < v at hr
  constructor
  · exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨mem 0 D.zero,by omega⟩,_,
      mem_filter.mpr ⟨mem u hu',by omega⟩,by omega⟩
  · exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨mem v hv,by omega⟩,_,
      mem_filter.mpr ⟨mem D.m D.last,by omega⟩,by omega⟩
end LightLabel
