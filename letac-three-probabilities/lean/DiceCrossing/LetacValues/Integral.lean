module

public import DiceCrossing.LetacValues.Two
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section
noncomputable section
namespace Letac
open Finset Polynomial
variable {A B : Die}

namespace Encoding

/-- Shift the labels so that the smallest one has exponent zero. -/
def encode {R : Type*} [Semiring R] (S : Finset ℤ) (base : ℤ) (f : ℤ → R) : R[X] :=
  ∑ i ∈ S, monomial (i-base).toNat (f i)

theorem read {R : Type*} [Semiring R] {S : Finset ℤ} {base i : ℤ} (low : ∀ j ∈ S, base ≤ j)
    (hi : i ∈ S) (f : ℤ → R) : (encode S base f).coeff (i-base).toNat = f i := by
  rw [encode,finsetSum_coeff,sum_eq_single_of_mem i hi]
  · simp [coeff_monomial]
  · intro j hj hn
    have := low i hi
    have := low j hj
    have ne : (j-base).toNat ≠ (i-base).toNat := by omega
    simp [coeff_monomial,Ne.symm ne]

theorem monic {R : Type*} [Semiring R] {S : Finset ℤ} {base top : ℤ} {f : ℤ → R}
    (ht : top ∈ S) (h : ∀ j ∈ S, base ≤ j ∧ j ≤ top) (hf : f top = 1) :
    (encode S base f).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one (top-base).toNat
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    have := h j hj
    exact (natDegree_monomial_le _).trans (by omega)
  · rw [read (fun j hj ↦ (h j hj).1) ht,hf]

def totals (A B : Die) := (A.labels ×ˢ B.labels).image (fun t ↦ t.1+t.2)

def die (A : Die) := encode A.labels (A.labels.min' A.nonempty) A.weight

def product (A B : Die) :=
  encode (totals A B) (A.labels.min' A.nonempty+B.labels.min' B.nonempty) (fun _ ↦ (1:ℤ))

theorem monic_product (A B : Die) : (product A B).Monic := by
  apply monic (top:=A.labels.max' A.nonempty+B.labels.max' B.nonempty)
  · exact mem_image.mpr ⟨(A.labels.max' A.nonempty,B.labels.max' B.nonempty),
      mem_product.mpr ⟨max'_mem _ A.nonempty,max'_mem _ B.nonempty⟩,rfl⟩
  · intro j hj
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hj
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    exact ⟨add_le_add (A.labels.min'_le _ hx) (B.labels.min'_le _ hy),
      add_le_add (A.labels.le_max' _ hx) (B.labels.le_max' _ hy)⟩
  · rfl

theorem monic_die (h : uniform A B) : (die A).Monic :=
  monic (top:=A.labels.max' A.nonempty) (max'_mem ..)
    (fun _ hi ↦ ⟨A.labels.min'_le _ hi,A.labels.le_max' _ hi⟩)
    (h.unit (max'_mem ..) (h.maximal (greatest A B)).1)

/-- Grouping the products by total gives a polynomial with coefficients zero or one. -/
theorem factor (h : uniform A B) :
    (product A B).map (algebraMap ℤ ℝ) = die A * die B := by
  let i := A.labels.min' A.nonempty
  let j := B.labels.min' B.nonempty
  let f (t : ℤ × ℤ) :=
    monomial (t.1-i).toNat (A.weight t.1) * monomial (t.2-j).toNat (B.weight t.2)
  have hp : die A * die B = ∑ t ∈ A.labels ×ˢ B.labels, f t := by
    simp only [die,encode,sum_mul,mul_sum,sum_product,f,i,j]
    rw [sum_comm]
  rw [hp,← sum_fiberwise_of_maps_to (g:=fun t : ℤ × ℤ ↦ t.1+t.2)
    (t:=totals A B) (fun _ ht ↦ mem_image_of_mem _ ht),product,encode,Polynomial.map_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨p,hp,he⟩ := mem_image.mp hk
  have hn : (pairs A B k).Nonempty := ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
  rw [map_monomial,map_one]
  change monomial (k-(i+j)).toNat (1:ℝ) = ∑ t ∈ pairs A B k, f t
  rw [← h.normalized hn,_root_.map_sum]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ ht
  obtain ⟨hx,hy,he⟩ := mem_pairs.mp ht
  have : i ≤ x := A.labels.min'_le _ hx
  have : j ≤ y := B.labels.min'_le _ hy
  simp only [f,monomial_mul_monomial,show (x-i).toNat+(y-j).toNat=(k-(i+j)).toNat by omega]

end Encoding

open Encoding in
theorem uniform.integral (h : uniform A B) {x : ℤ} (hx : x ∈ A.labels) :
    IsIntegral ℤ (A.weight x) := by
  have hm := isIntegral_coeff_of_dvd (product A B) (die A) (monic_product A B)
    (monic_die h) ⟨die B,factor h⟩ (x-A.labels.min' A.nonempty).toNat
  rwa [die,read (fun _ hi ↦ A.labels.min'_le _ hi) hx] at hm

end Letac
