module

public import DiceCrossing.Letac.Convolution
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Letac.Counts
open Finset

/-- Counts of sums and differences on the two supports. -/
def tally (L R : Finset ℤ) (sign k : ℤ) : ℝ :=
  ∑ i ∈ L, ∑ j ∈ R, if i + sign*j = k then (1 : ℝ) else 0

def domain (L R : Finset ℤ) (sign : ℤ) := (L ×ˢ R).image (fun p ↦ p.1+sign*p.2)
def covers (L R : Finset ℤ) (sign : ℤ) (K : Finset ℤ) :=
  ∀ i ∈ L, ∀ j ∈ R, i+sign*j ∈ K

variable {L R M T K W : Finset ℤ} {sign : ℤ}

theorem covers_of_subset (h : M ⊆ L) (g : T ⊆ R) (sign : ℤ) :
    covers M T sign (domain L R sign) :=
  fun i hi j hj ↦ mem_image.mpr ⟨(i,j),mem_product.mpr ⟨h hi,g hj⟩,rfl⟩

theorem total (h : covers L R sign K) (f : ℤ → ℝ) :
    ∑ k ∈ K, tally L R sign k * f k = ∑ i ∈ L, ∑ j ∈ R, f (i+sign*j) := by
  simp only [tally,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun j hj ↦ by simp [h i hi j hj]

theorem card_total (h : covers L R sign K) :
    ∑ k ∈ K, tally L R sign k = (L.card : ℝ)*R.card := by
  simpa [nsmul_eq_mul] using total h (fun _ ↦ 1)

theorem rearrange (h : covers L R 1 K) (g : covers L T (-1) W) (M : Finset ℤ) :
    ∑ k ∈ K, tally L R 1 k * tally M T 1 k =
      ∑ k ∈ W, tally L T (-1) k * tally M R (-1) k := by
  rw [total h,total g]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [tally,one_mul,neg_mul]
  rw [sum_comm (s := R),sum_comm (s := T)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun r _ ↦ ?_
  simp only [show j+t=i+r ↔ j+ -r=i+ -t by omega]

theorem same_square (h : covers L R 1 K) (g : covers L R (-1) W) :
    ∑ k ∈ K, (tally L R 1 k)^2 = ∑ k ∈ W, (tally L R (-1) k)^2 := by
  simpa only [sq] using rearrange h g L

/-- Cauchy–Schwarz for the mixed counts, using differences for the inner product. -/
theorem correlation_bound (h : covers L R 1 K) (h' : covers L R (-1) W)
    (g : covers L T 1 K) (g' : covers L T (-1) W)
    (m : covers M R 1 K) (m' : covers M R (-1) W) (l : ℝ) :
    (∑ k ∈ K, tally L R 1 k * (tally M T 1 k + l*tally M R 1 k))^2 ≤
      (∑ k ∈ K, (tally M R 1 k)^2) *
        ∑ k ∈ K, (tally L T 1 k + l*tally L R 1 k)^2 := by
  have lin : ∑ k ∈ K, tally L R 1 k * (tally M T 1 k + l*tally M R 1 k) =
      ∑ k ∈ W, (tally L T (-1) k + l*tally L R (-1) k) * tally M R (-1) k := by
    simp only [mul_add,add_mul,mul_left_comm (tally L R 1 _) l, mul_assoc l,
      sum_add_distrib,← mul_sum]
    rw [rearrange h g' M,rearrange h h' M]
  have quad : ∑ k ∈ K, (tally L T 1 k + l*tally L R 1 k)^2 =
      ∑ k ∈ W, (tally L T (-1) k + l*tally L R (-1) k)^2 := by
    have step (a b : ℝ) : (a + l*b)^2 = a^2 + 2*l*(a*b) + l^2*b^2 := by ring
    simp only [step,sum_add_distrib,← mul_sum]
    rw [same_square g g',same_square h h',rearrange g h' L]
    simp only [mul_comm (tally L R (-1) _) (tally L T (-1) _)]
  rw [lin,quad,same_square m m',mul_comm]
  exact sum_mul_sq_le_sq_mul_sq W _ _

end Letac.Counts
