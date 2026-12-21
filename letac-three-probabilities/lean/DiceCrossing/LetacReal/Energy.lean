module

public import DiceCrossing.LetacValues.Spread

@[expose] public section
noncomputable section
namespace Letac
open Finset Counts

def sums (A B : Die) := (A.labels ×ˢ B.labels).image (fun p ↦ p.1+p.2)
def diffs (A B : Die) := (A.labels ×ˢ B.labels).image (fun p ↦ p.1-p.2)

def diffMass (A B : Die) (k : ℤ) :=
  ∑ p ∈ diagonal A B k, A.weight p.1 * B.weight p.2

variable {A B : Die}

def weighted (A B : Die) (s k : ℤ) :=
  ∑ i ∈ A.labels, ∑ j ∈ B.labels, if i+s*j=k then A.weight i * B.weight j else 0

theorem by_fibers (A B : Die) (s : ℤ) (f : ℤ → ℝ) :
    ∑ k ∈ domain A.labels B.labels s, weighted A B s k * f k =
    ∑ i ∈ A.labels, ∑ j ∈ B.labels, A.weight i * B.weight j * f (i+s*j) := by
  simp only [weighted,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun j hj ↦ by
    simp [covers_of_subset (Subset.refl A.labels) (Subset.refl B.labels) s i hi j hj]

theorem crossing (A B : Die) :
    ∑ k ∈ domain A.labels B.labels 1, (weighted A B 1 k)^2 =
    ∑ k ∈ domain A.labels B.labels (-1), (weighted A B (-1) k)^2 := by
  simp only [sq]
  rw [by_fibers,by_fibers]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [weighted,mul_sum,one_mul,neg_one_mul]
  rw [sum_comm (s:=B.labels),sum_comm (s:=B.labels)]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [show u+v=i+j ↔ u + -j=i + -v by omega]
  split <;> ring

theorem uniform.energy (h : uniform A B) :
    (∑ k ∈ diffs A B, diffMass A B k) = (sums A B).card ∧
    (∑ k ∈ diffs A B, (diffMass A B k)^2) = (sums A B).card := by
  have plus : domain A.labels B.labels 1 = sums A B := by simp [domain,sums]
  have minus : domain A.labels B.labels (-1) = diffs A B := by simp [domain,diffs,sub_eq_add_neg]
  have diff : weighted A B (-1) = diffMass A B := by
    funext k
    simp [weighted,diffMass,diagonal,sum_filter,sum_product,sub_eq_add_neg]
  have sum (k) (hk : k ∈ sums A B) : weighted A B 1 k = 1 := by
    obtain ⟨p,hp,he⟩ := mem_image.mp hk
    have hn : (pairs A B k).Nonempty := ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
    simpa [weighted,pairs,sum_filter,sum_product] using h.normalized hn
  constructor
  · have eq : ∑ k ∈ domain A.labels B.labels (-1), weighted A B (-1) k =
        ∑ k ∈ domain A.labels B.labels 1, weighted A B 1 k := by
      simpa only [mul_one] using (by_fibers A B (-1) (fun _ ↦ 1)).trans
        (by_fibers A B 1 (fun _ ↦ 1)).symm
    rw [plus,minus,diff,sum_congr rfl sum] at eq
    simpa using eq
  · have eq := crossing A B
    rw [plus,minus,diff,sum_congr rfl (fun i hi ↦ congrArg (· ^ 2) (sum i hi))] at eq
    simpa using eq.symm
end Letac
