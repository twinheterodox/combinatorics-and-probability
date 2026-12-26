module
public import ArrowTime.Observation
@[expose] public section

/-! Private seeds with arbitrary finite site-specific laws, independent across sites
and of the old frame. The rectangle has no wraparound. -/

noncomputable section
open Finset
namespace ArrowTime

variable {w L r : ℕ}

def neighborhood (r : ℕ) (i : Site w L) : Finset (Site w L) :=
  (band r i).filter fun j => j.1.val ≤ i.1.val + r ∧ i.1.val ≤ j.1.val + r

def channel (b c : Bool) : ℝ := if b = c then 99/100 else 1/100

variable {S : Site w L → Type} [∀ i, Fintype (S i)]

structure PrivateRule (S : Site w L → Type) [∀ i, Fintype (S i)] (r : ℕ) where
  weight : ∀ i, S i → ℝ
  nonneg : ∀ i z, 0 ≤ weight i z
  total : ∀ i, ∑ z, weight i z = 1
  update : ∀ i, Frame w L → S i → Bool
  nearby : ∀ i x x', Agrees (neighborhood r i) x x' → update i x = update i x'

namespace PrivateRule

variable (a : PrivateRule S r)

/-- First sample all seeds, then apply the independent noise channel. -/
def transition (x y : Frame w L) : ℝ :=
  ∑ z : (i : Site w L) → S i,
    (∏ i, a.weight i (z i)) * ∏ i, channel (a.update i x (z i)) (y i)

def prob (i : Site w L) (x : Frame w L) : ℝ :=
  ∑ z, if a.update i x z then a.weight i z else 0

theorem prob_bounds (i : Site w L) (x : Frame w L) : a.prob i x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · apply sum_nonneg
    intro z _
    split <;> first | exact a.nonneg i z | exact le_rfl
  · rw [← a.total i]
    apply sum_le_sum
    intro z _
    split <;> first | exact a.nonneg i z | exact le_rfl

theorem average (i : Site w L) (x : Frame w L) (b : Bool) :
    ∑ z, a.weight i z * channel (a.update i x z) b = bitWeight (a.prob i x) b := by
  have eq (z : S i) :
      a.weight i z * channel (a.update i x z) b =
        (if b then 1/100 else 99/100) * a.weight i z +
        (if b then 98/100 else -98/100) * (if a.update i x z then a.weight i z else 0) := by
    cases b <;> cases h : a.update i x z <;> simp [channel] <;> ring
  simp_rw [eq, sum_add_distrib, ← mul_sum, a.total]
  change _ + _ * a.prob i x = _
  cases b <;> simp [bitWeight] <;> ring

theorem transition_factor (x y : Frame w L) :
    a.transition x y = ∏ i, bitWeight (a.prob i x) (y i) := by
  unfold transition
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (z : S i) => a.weight i z * channel (a.update i x z) (y i))]
  exact prod_congr rfl fun i _ => a.average i x (y i)

theorem transition_total (x : Frame w L) : ∑ y, a.transition x y = 1 := by
  simp_rw [a.transition_factor]
  rw [← Fintype.prod_sum (κ := fun _ : Site w L => Bool)
    (fun i b => bitWeight (a.prob i x) b)]
  apply prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  simp [bitWeight]
  ring

def joint (π : Frame w L → ℝ) (x y : Frame w L) : ℝ := π x * a.transition x y

def law (π : Frame w L → ℝ) (hp : ∀ x, 0 ≤ π x) (ht : ∑ x, π x = 1)
    (hs : ∀ y, ∑ x, π x * a.transition x y = π y) : PrivateLaw (a.joint π) r where
  π := π
  q := a.prob
  bounds := a.prob_bounds
  radius := by
    intro i x x' h
    have e := a.nearby i x x' (fun j hj => h j (mem_filter.mp hj).1)
    simp only [prob, e]
  mass := ht
  nonneg := hp
  forward := by
    intro x
    simp only [joint, ← mul_sum, a.transition_total, mul_one]
  back := hs
  factor := by
    intro x y
    rw [joint, a.transition_factor]

theorem necessary_range (π : Frame w L → ℝ) (hp : ∀ x, 0 ≤ π x) (ht : ∑ x, π x = 1)
    (hs : ∀ y, ∑ x, π x * a.transition x y = π y) {α : ℝ}
    (reads : FixedReads (a.joint π) ⌊α * w * L⌋₊)
    (advantage : error (a.joint π) < 1/2) : α * L < 2 * (r : ℝ) + 1 :=
  private_seeds_lower_bound (a.law π hp ht hs) reads.pairBlind advantage

end PrivateRule
end ArrowTime
