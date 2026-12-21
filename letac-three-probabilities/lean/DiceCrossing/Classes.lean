module

public import DiceCrossing.Last
public import DiceCrossing.LetacRolls.Normalization

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial

def bit (A : Die) (x : ℝ) (i : ℤ) : ℤ :=
  if base A+i ∈ A.labels ∧ A.weight (base A+i) = x then 1 else 0

def stamp (A : Die) (x : ℝ) : ℚ[X] :=
  mask A fun j => if A.weight j = x then 1 else 0

variable {A B : Die} {x : ℝ} {i : ℤ}

theorem bit_one : bit A x i = 1 ↔ base A+i ∈ A.labels ∧ A.weight (base A+i) = x := by
  simp [bit]

theorem bit_bound (A : Die) (x : ℝ) (i : ℤ) : 0 ≤ bit A x i ∧ bit A x i ≤ 1 := by
  unfold bit; split <;> omega

theorem bit_off (h : ¬(base A+i ∈ A.labels ∧ A.weight (base A+i) = x)) : bit A x i = 0 := by
  unfold bit; split <;> simp_all

theorem bit_negative (x : ℝ) (hi : i < 0) : bit A x i = 0 :=
  bit_off (fun h => by have : base A ≤ base A+i := min'_le _ _ h.1; omega)

theorem read_mask (A : Die) (g : ℤ → ℚ) (n : ℕ) :
    (mask A g).coeff n = if base A+n ∈ A.labels then g (base A+n) else 0 := by
  split
  next h =>
    simpa [mask] using Encoding.read (base:=base A) (fun _ hj => A.labels.min'_le _ hj) h g
  next h =>
    rw [mask,Encoding.encode,finsetSum_coeff]
    apply sum_eq_zero
    intro j hj
    have : base A ≤ j := A.labels.min'_le _ hj
    have hn : n ≠ (j-base A).toNat := by
      intro e
      exact h (by rwa [show base A+n=j by omega])
    simp [coeff_monomial,hn]

theorem read_stamp (A : Die) (x : ℝ) (i : ℤ) : zc (stamp A x) i = bit A x i := by
  by_cases hn : i < 0
  · rw [bit_negative x hn]; simp [zc,hn.not_ge]
  rw [zc,stamp,read_mask,Int.toNat_of_nonneg (not_lt.mp hn),bit]
  split_ifs <;> simp_all

def three (A : Die) := (A.labels.image A.p).card ≤ 3

theorem three.weigh (ha : three A) : (A.labels.image A.weight).card ≤ 3 := by
  have he : A.labels.image A.weight =
      (A.labels.image A.p).image (fun x => x / A.p (base A)) := by
    rw [image_image]; rfl
  rw [he]
  exact card_image_le.trans ha

theorem three.classify (ha : three A) {u v : ℝ}
    (ho : 1 ∈ A.labels.image A.weight) (hu : u ∈ A.labels.image A.weight)
    (hv : v ∈ A.labels.image A.weight) (huo : u ≠ 1) (hvo : v ≠ 1) (huv : u ≠ v)
    (i : ℤ) (hi : i ∈ A.labels) : A.weight i = 1 ∨ A.weight i = u ∨ A.weight i = v := by
  have hs : ({v,u,1} : Finset ℝ) = A.labels.image A.weight := by
    apply eq_of_subset_of_card_le (insert_subset hv (insert_subset hu (singleton_subset_iff.mpr ho)))
    simpa [huv.symm,hvo,huo] using ha.weigh
  have h := mem_image_of_mem A.weight hi
  rw [← hs] at h
  simp only [mem_insert,mem_singleton] at h
  tauto
end DiceCrossing
