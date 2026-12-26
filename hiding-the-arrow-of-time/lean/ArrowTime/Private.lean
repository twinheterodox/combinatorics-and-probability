module
public import ArrowTime.Stationary
@[expose] public section

/-! The private-seed obstruction of Proposition 10, at the level of transition
laws. Allowing access to the entire width of a band only weakens locality. -/

noncomputable section
open Finset
namespace ArrowTime

abbrev Site (w L : ℕ) := Fin w × Fin L
abbrev Frame (w L : ℕ) := Site w L → Bool

variable {w L : ℕ}

def band (r : ℕ) (i : Site w L) : Finset (Site w L) :=
  univ.filter fun j => j.2.val ≤ i.2.val + r ∧ i.2.val ≤ j.2.val + r

theorem band_self (r : ℕ) (i : Site w L) : i ∈ band r i := by
  simp [band]

theorem band_card (r : ℕ) (i : Site w L) : (band r i).card ≤ w * (2*r+1) := by
  let encode : ↥(band r i) → Fin w × Fin (2*r+1) := fun j =>
    (j.val.1, ⟨j.val.2.val + r - i.2.val, by
      have h := (mem_filter.mp j.property).2
      omega⟩)
  have inj : Function.Injective encode := by
    intro j k e
    apply Subtype.ext
    refine Prod.ext (congrArg (fun t : Fin w × Fin (2*r+1) => t.1) e) ?_
    apply Fin.ext
    have hj := (mem_filter.mp j.property).2
    have hk := (mem_filter.mp k.property).2
    have eq : j.val.2.val + r - i.2.val = k.val.2.val + r - i.2.val :=
      congrArg (fun t => t.2.val) e
    omega
  simpa using Fintype.card_le_of_injective encode inj

def Agrees (S : Finset (Site w L)) (x y : Frame w L) : Prop := ∀ i ∈ S, x i = y i

/-- The special case of reading the same fixed sites in both frames. -/
def PairBlind (μ : Frame w L → Frame w L → ℝ) (k : ℕ) : Prop :=
  ∀ S : Finset (Site w L), S.card ≤ k → ∀ f : Frame w L → Frame w L → ℝ,
    (∀ x y x' y', Agrees S x x' → Agrees S y y' → f x y = f x' y') → gap μ f = 0

/-- A bit has probability q of being true before an independent flip with probability 1/100. -/
def bitWeight (q : ℝ) (b : Bool) : ℝ :=
  if b then (1 + 98*q)/100 else (99 - 98*q)/100

theorem bitWeight_pos {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 < bitWeight q b := by
  rcases hq with ⟨hl, hu⟩
  cases b <;> simp only [bitWeight, Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- A stationary two-frame law with conditionally independent site updates.
The old bits can be arbitrarily dependent. -/
structure PrivateLaw (μ : Frame w L → Frame w L → ℝ) (r : ℕ) where
  π : Frame w L → ℝ
  q : Site w L → Frame w L → ℝ
  bounds : ∀ i x, q i x ∈ Set.Icc (0 : ℝ) 1
  radius : ∀ i x x', Agrees (band r i) x x' → q i x = q i x'
  mass : ∑ x, π x = 1
  nonneg : ∀ x, 0 ≤ π x
  forward : ∀ x, ∑ y, μ x y = π x
  back : ∀ x, ∑ y, μ y x = π x
  factor : ∀ x y, μ x y = π x * ∏ i, bitWeight (q i x) (y i)

variable {μ : Frame w L → Frame w L → ℝ} {r k : ℕ}

theorem PrivateLaw.positive (a : PrivateLaw μ r) (x : Frame w L) : 0 < a.π x := by
  obtain ⟨z,hz⟩ : ∃ z, 0 < a.π z := by
    by_contra! h
    have hz := sum_nonpos (s := univ) (fun z _ => h z)
    rw [a.mass] at hz
    norm_num at hz
  rw [← a.back x]
  simp_rw [a.factor]
  apply sum_pos'
  · exact fun j _ => mul_nonneg (a.nonneg j)
      (prod_nonneg fun i _ => (bitWeight_pos (a.bounds i j) (x i)).le)
  · exact ⟨z, mem_univ _, mul_pos hz (prod_pos fun i _ => bitWeight_pos (a.bounds i z) (x i))⟩

theorem private_symmetric (a : PrivateLaw μ r) (blind : PairBlind μ k)
    (hk : w*(2*r+1) ≤ k) : ∀ x y, μ x y = μ y x := by
  have pos (x y : Frame w L) : 0 < μ x y := by
    rw [a.factor]
    exact mul_pos (a.positive x) (prod_pos fun i _ => bitWeight_pos (a.bounds i x) (y i))
  let term (i : Site w L) (x y : Frame w L) := Real.log (bitWeight (a.q i x) (y i))
  have form : (fun x y => Real.log (μ x y)) =
      fun x y => Real.log (a.π x) + ∑ i, term i x y := by
    funext x y
    have pp (i : Site w L) (_ : i ∈ univ) := bitWeight_pos (a.bounds i x) (y i)
    rw [a.factor, Real.log_mul (a.positive x).ne' (prod_pos pp).ne',
      Real.log_prod (fun i hi => (pp i hi).ne')]
  apply symmetric_of_log_gap pos
  rw [form, gap_add, gap_first (μ := μ) (fun x => (a.forward x).trans (a.back x).symm),
    zero_add, gap_sum μ term]
  apply sum_eq_zero
  intro i _
  apply blind (band r i) ((band_card r i).trans hk)
  intro x y x' y' hx hy
  unfold term
  rw [a.radius i x x' hx, hy i (band_self r i)]

theorem private_seeds_lower_bound (a : PrivateLaw μ r) {α : ℝ}
    (blind : PairBlind μ ⌊α * w * L⌋₊) (advantage : error μ < 1/2) :
    α * L < 2 * (r : ℝ) + 1 := by
  by_contra! h
  have hk : w*(2*r+1) ≤ ⌊α * w * L⌋₊ := by
    apply Nat.le_floor
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) w)]
  have ht : (∑ x, ∑ y, μ x y) = 1 := by
    simp_rw [a.forward]
    exact a.mass
  exact advantage.ne (error_half ht (private_symmetric a blind hk))

end ArrowTime
