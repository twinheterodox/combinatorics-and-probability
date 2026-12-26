module
public import Mathlib
@[expose] public section

/-! How much space does it take to hide the arrow of time?

Independent statements for the width and range theorem, its shape
consequences and the private-seed proposition. Parameters w and L are
side lengths, r is the maximum interaction distance, and k is a per-frame
query budget. A choice of private tape fixes a deterministic viewer. -/

noncomputable section
open Finset Filter
open Real (exp log)
namespace ArrowTime

/- The equal-prior optimal error and the two-frame relative entropy. -/
section

variable {Ω : Type} [Fintype Ω]

def gap (μ f : Ω → Ω → ℝ) : ℝ :=
  ∑ x, ∑ y, (μ x y - μ y x) * f x y

def error (μ : Ω → Ω → ℝ) : ℝ := (∑ x, ∑ y, min (μ x y) (μ y x)) / 2

def info (μ : Ω → Ω → ℝ) : ℝ := gap μ (fun x y => log (μ x y))
end

def uniformMass (X : Type) [Fintype X] : ℝ := (Fintype.card X : ℝ)⁻¹

abbrev Site (w L : ℕ) := Fin w × Fin L
abbrev Frame (w L : ℕ) := Site w L → Bool

variable {w L : ℕ}

def band (r : ℕ) (i : Site w L) : Finset (Site w L) :=
  univ.filter fun j => j.2.val ≤ i.2.val + r ∧ i.2.val ≤ j.2.val + r

theorem band_self (r : ℕ) (i : Site w L) : i ∈ band r i := by
  simp [band]

def Agrees (S : Finset (Site w L)) (x y : Frame w L) : Prop := ∀ i ∈ S, x i = y i

/-- Padding unseen bits by false encodes a transcript with a known, fixed set of queries. -/
def view (S : Finset (Site w L)) (x : Frame w L) : Frame w L :=
  fun i => if i ∈ S then x i else false

def FixedReads (μ : Frame w L → Frame w L → ℝ) (k : ℕ) : Prop :=
  ∀ S : Finset (Site w L), S.card ≤ k → ∀ z : Frame w L × Frame w L,
    (∑ x, ∑ y, if (view S x, view S y) = z then μ x y else 0) =
    (∑ x, ∑ y, if (view S x, view S y) = z then μ y x else 0)

def neighborhood (r : ℕ) (i : Site w L) : Finset (Site w L) :=
  (band r i).filter fun j => j.1.val ≤ i.1.val + r ∧ i.1.val ≤ j.1.val + r

def channel (b c : Bool) : ℝ := if b = c then 99/100 else 1/100

/- Each observation includes both the chosen site and its answer.
The viewing rule sees the entire transcript to date. -/

inductive Query (I : Type) where
  | stop
  | ask (site : I) (next : Bool → Query I)

namespace Query
variable {I : Type}

def depth : Query I → ℕ
  | .stop => 0
  | .ask _ next => 1 + max (next true).depth (next false).depth

def run : Query I → (I → Bool) → List (I × Bool)
  | .stop, _ => []
  | .ask i next, x => (i, x i) :: (next (x i)).run x

end Query

abbrev History (w L : ℕ) := List (List (Site w L × Bool))
abbrev Viewer (w L : ℕ) := History w L → Query (Site w L)

variable {w L k : ℕ}

def transcript (v : Viewer w L) : List (Frame w L) → History w L → History w L
  | [], _ => []
  | x :: xs, h =>
    let answers := (v h).run x
    answers :: transcript v xs (h ++ [answers])

def pathWeight (π : Frame w L → ℝ) (P : Frame w L → Frame w L → ℝ) :
    List (Frame w L) → ℝ
  | [] => 1
  | x :: xs => π x * pathWeight (P x) P xs

/-- Equality for all events in the complete adaptive transcript, at every finite duration. -/
def Blind (π : Frame w L → ℝ) (P : Frame w L → Frame w L → ℝ) (k : ℕ) : Prop :=
  ∀ (t : ℕ) (v : Viewer w L), (∀ h, (v h).depth ≤ k) → ∀ event : History w L → Bool,
    (∑ f : Fin t → Frame w L, if event (transcript v (List.ofFn f) []) then
      pathWeight π P (List.ofFn f) else 0) =
    (∑ f : Fin t → Frame w L, if event (transcript v (List.ofFn f) []) then
      pathWeight π P (List.ofFn f).reverse else 0)

section
variable {I Ω : Type} [Fintype I] [Fintype Ω]

def noiseLaw (x y : I → Bool) : ℝ := ∏ i, channel (x i) (y i)

def noisy (ν : Ω → ℝ) (clean : Ω → I → Bool) (y : I → Bool) : ℝ :=
  ∑ a, ν a * noiseLaw (clean a) y

end

/- Finite distributions for explicit witnesses. -/
section

variable {w L r : ℕ}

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

def joint (π : Frame w L → ℝ) (x y : Frame w L) : ℝ := π x * a.transition x y

end PrivateRule

structure SeedLaw (S : Site w L → Type) [∀ i, Fintype (S i)] where
  weight : ∀ i, S i → ℝ
  nonneg : ∀ i z, 0 ≤ weight i z
  total : ∀ i, ∑ z, weight i z = 1

namespace SeedLaw
variable (ν : SeedLaw S)

def mass (z : ∀ i, S i) : ℝ := ∏ i, ν.weight i (z i)

end SeedLaw

structure SharedRule (S : Site w L → Type) [∀ i, Fintype (S i)] (r : ℕ)
    extends SeedLaw S where
  update : Frame w L → (∀ i, S i) → Frame w L
  nearby : ∀ i x x' z z', Agrees (neighborhood r i) x x' →
    (∀ j ∈ neighborhood r i, z j = z' j) → update x z i = update x' z' i

namespace SharedRule

variable (a : SharedRule S r)

def transition (x : Frame w L) : Frame w L → ℝ := noisy a.mass (a.update x)

def joint (π : Frame w L → ℝ) (x y : Frame w L) : ℝ := π x * a.transition x y

structure Stationary (π : Frame w L → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ π x
  total : ∑ x, π x = 1
  stationary : ∀ y, ∑ x, π x * a.transition x y = π y

end SharedRule

theorem neighborhood_self (r : ℕ) (i : Site w L) : i ∈ neighborhood r i :=
  mem_filter.mpr ⟨band_self r i, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

def PrivateRule.shared (a : PrivateRule S r) : SharedRule S r where
  weight := a.weight
  nonneg := a.nonneg
  total := a.total
  update x z i := a.update i x (z i)
  nearby := by
    intro i x x' z z' hx hz
    rw [a.nearby i x x' hx, hz i (neighborhood_self r i)]

end

/- Measurable seed spaces for the universal bounds. -/
section
open MeasureTheory

variable {w L r : ℕ} {S : Site w L → Type} [∀ i, MeasurableSpace (S i)]

structure GeneralRule (S : Site w L → Type) [∀ i, MeasurableSpace (S i)] (r : ℕ) where
  seed : ∀ i, Measure (S i)
  [prob : ∀ i, IsProbabilityMeasure (seed i)]
  update : Frame w L → (∀ i, S i) → Frame w L
  meas : ∀ x, Measurable (update x)
  nearby : ∀ i x x' z z', Agrees (neighborhood r i) x x' →
    (∀ j ∈ neighborhood r i, z j = z' j) → update x z i = update x' z' i

attribute [instance] GeneralRule.prob

namespace GeneralRule
variable (a : GeneralRule S r)

def transition (x y : Frame w L) : ℝ :=
  ∫ z, noiseLaw (a.update x z) y ∂Measure.pi a.seed

def Private : Prop :=
  ∃ g : ∀ i, Frame w L → S i → Bool,
    (∀ i x x', Agrees (neighborhood r i) x x' → g i x = g i x') ∧
    ∀ i x z, a.update x z i = g i x (z i)

end GeneralRule
end

structure GeneralMovie (w L r : ℕ) where
  S : Site w L → Type
  [spaces : ∀ i, MeasurableSpace (S i)]
  rule : GeneralRule S r
  initial : Frame w L → ℝ
  nonneg : ∀ x, 0 ≤ initial x
  total : ∑ x, initial x = 1
  stationary : ∀ y, ∑ x, initial x * rule.transition x y = initial y

attribute [instance] GeneralMovie.spaces

variable {w L r k : ℕ} {α θ : ℝ}
namespace GeneralMovie
variable (m : GeneralMovie w L r)

def bayes := error (fun x y => m.initial x * m.rule.transition x y)
def hidden (α : ℝ) := Blind m.initial m.rule.transition ⌊α*w*L⌋₊

end GeneralMovie

structure Movie (w L r : ℕ) where
  S : Site w L → Type
  [finite : ∀ i, Fintype (S i)]
  rule : SharedRule S r
  initial : Frame w L → ℝ
  law : rule.Stationary initial

attribute [instance] Movie.finite

namespace Movie
variable (m : Movie w L r)

def bayes : ℝ := error (m.rule.joint m.initial)
def hidden (α : ℝ) : Prop := Blind m.initial m.rule.transition ⌊α*w*L⌋₊
def uniform : Prop := m.initial = fun _ => uniformMass (Frame w L)

end Movie

structure PrivateMovie (w L r : ℕ) where
  S : Site w L → Type
  [finite : ∀ i, Fintype (S i)]
  rule : PrivateRule S r
  initial : Frame w L → ℝ
  stationary : rule.shared.Stationary initial

attribute [instance] PrivateMovie.finite

variable {w L r : ℕ} {α : ℝ}
namespace PrivateMovie
variable (m : PrivateMovie w L r)

def bayes := error (m.rule.joint m.initial)
def hidden (α : ℝ) := Blind m.initial m.rule.transition ⌊α*w*L⌋₊

end PrivateMovie

/- Absolute budget, least ranges and asymptotic regimes. -/
namespace Ladder

def allowance : ℕ := 2^160
def multiplier : ℕ := 5*allowance

def pitch := multiplier * 64

def span := 2^33 * pitch
def areaFactor := span * (2*pitch) * 2

end Ladder
open Ladder

def fraction := min (1/128 : ℝ) (1/(32*areaFactor))

def rangeScale (w L : ℕ) : ℝ := max 1 (log L / w)

def ranges (w L : ℕ) : Set ℕ :=
  {r | 1 ≤ r ∧ r ≤ L ∧ ∃ m : Movie w L r, m.hidden fraction ∧ m.bayes ≤ 1/4}

def privateRanges (w L : ℕ) (α : ℝ) : Set ℕ :=
  {r | 1 ≤ r ∧ r ≤ L ∧ ∃ m : PrivateMovie w L r, m.hidden α ∧ m.bayes ≤ 1 / (↑(4 : ℕ) : ℝ)}

def Works (w L : ℕ → ℕ) (R : ℕ) (α : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧
    ∀ᶠ n in atTop, ∃ r, 1 ≤ r ∧ r ≤ R ∧ r ≤ L n ∧
      ∃ m : Movie (w n) (L n) r, m.hidden α ∧ m.bayes ≤ e n

def Thick (w L : ℕ → ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ * log (L n) ≤ w n

/- Public statements. -/

/-- A strip estimate under just the fixed two-frame tests. Any number
of blocks covering the length works, including the least such number. -/
theorem strip_estimate {w L r k s m : ℕ} (a : GeneralMovie w L r)
    (read : FixedReads (fun x y => a.initial x * a.rule.transition x y) k)
    (small : 2*r*w*(s+2) ≤ k) (cover : L ≤ m*(2*r)) :
    let u := (99⁻¹ : ℝ)^(2*r*w)
    info (fun x y => a.initial x * a.rule.transition x y) ≤ 2*m*u⁻¹*(1-u)^s := by
  sorry

/-- Theorem 1(1). The length threshold is uniform in width and range. -/
theorem lower_bound {α : ℝ} (ha : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ w r : ℕ, 1 ≤ w → w ≤ L → 1 ≤ r → r ≤ L →
      ∀ m : GeneralMovie w L r, m.hidden α → exp (-(C*r*w)) ≤ m.bayes := by
  sorry

theorem chance {α θ : ℝ} (ha : 0 < α) (ht : θ < 1) (w L r : ℕ → ℕ)
    (a : ∀ n, GeneralMovie (w n) (L n) (r n)) (long : Tendsto L atTop atTop)
    (conditions : ∀ᶠ n in atTop, 1 ≤ w n ∧ 1 ≤ r n ∧ (a n).hidden α ∧
      2 * (r n : ℝ) * w n * log 99 ≤ θ * log (L n)) :
    Tendsto (fun n => (a n).bayes) atTop (nhds (1/2)) := by
  sorry

/-- Theorem 1(2). The same viewing fraction is used throughout. -/
theorem construction_bound :
    0 < fraction ∧ fraction < 1 ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ R : ℕ, 1 ≤ R ∧ ∀ w L r : ℕ, 1 ≤ w → w ≤ L → R ≤ r → r ≤ L →
        C * log L ≤ r*w → ∃ m : Movie w L r, m.uniform ∧ m.hidden fraction ∧
          m.bayes ≤ exp (-(c*r*w)) := by
  sorry

theorem optimal_exponent :
    ∃ c C A : ℝ, 0 < c ∧ 0 < C ∧ 0 < A ∧ ∀ᶠ L : ℕ in atTop,
      ∀ w r : ℕ, 1 ≤ w → w ≤ L → r ≤ L → A * rangeScale w L ≤ r →
        (∀ a : GeneralMovie w L r, a.hidden fraction → -log a.bayes ≤ C*r*w) ∧
        (∃ m : Movie w L r, m.uniform ∧ m.hidden fraction ∧
          c*r*w ≤ -log m.bayes ∧ m.bayes ≤ 1/4) := by
  sorry

theorem least_shared_range :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ w : ℕ, 1 ≤ w → w ≤ L →
      ∃ r, IsLeast (ranges w L) r ∧ c * rangeScale w L ≤ r ∧ (r:ℝ) ≤ C * rangeScale w L := by
  sorry

theorem bounded_range {w L : ℕ → ℕ} (long : Tendsto L atTop atTop)
    (shape : ∀ᶠ n in atTop, 1 ≤ w n ∧ w n ≤ L n) :
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ R, Works w L R α) ↔ Thick w L := by
  sorry

theorem thin_family {α : ℝ} (ha : 0 < α) {R : ℕ} (hR : 1 ≤ R)
    (w L r : ℕ → ℕ) (m : ∀ n, GeneralMovie (w n) (L n) (r n))
    (long : Tendsto L atTop atTop)
    (valid : ∀ᶠ n in atTop, 1 ≤ w n ∧ 1 ≤ r n ∧ r n ≤ R ∧ (m n).hidden α)
    (small : ¬ Thick w L) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (fun n => (m (f n)).bayes) atTop (nhds (1/2)) := by
  sorry

def ExponentAt (w L R : ℕ) (c C x : ℝ) : Prop :=
  (∀ r : ℕ, 1 ≤ r → r ≤ R → ∀ m : GeneralMovie w L r, m.hidden fraction →
    -log m.bayes ≤ C * x) ∧
  ∃ m : Movie w L R, m.uniform ∧ m.hidden fraction ∧ c*x ≤ -log m.bayes

theorem width_exponent {w L : ℕ → ℕ} (long : Tendsto L atTop atTop)
    (shape : ∀ᶠ n in atTop, 1 ≤ w n ∧ w n ≤ L n) (wide : Thick w L) :
    ∃ R, 1 ≤ R ∧ Works w L R fraction ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n in atTop, R ≤ L n ∧ ExponentAt (w n) (L n) R c C (w n) := by
  sorry

theorem square_order :
    ∃ R, 1 ≤ R ∧ Works id id R fraction ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ L : ℕ in atTop, R ≤ L ∧ ExponentAt L L R c C (√((L:ℝ)*L)) := by
  sorry

theorem logarithmic_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w L : ℕ → ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Tendsto L atTop atTop → (∀ᶠ n in atTop, 1 ≤ w n ∧ w n ≤ L n) →
      Tendsto (fun n => (w n:ℝ) / log (L n)) atTop (nhds δ) →
        (∀ α : ℝ, 0 < α → ∀ R, Works w L R α → c / δ ≤ R) ∧
        (∃ R, Works w L R fraction ∧ (R:ℝ) ≤ C / δ) := by
  sorry

/-- Proposition 10. Arbitrary old neighborhoods remain available. -/
theorem private_seeds :
    (∀ w L r : ℕ, ∀ m : GeneralMovie w L r, m.rule.Private → m.hidden fraction →
      m.bayes < 1/2 → fraction * L < 2*(r:ℝ)+1) ∧
    (∀ w L : ℕ, w ≤ L → 34 ≤ w*L → ∃ m : PrivateMovie w L L,
      m.initial = (fun _ => uniformMass (Frame w L)) ∧ m.hidden fraction ∧
      m.bayes ≤ exp (-((w:ℝ) * L) / 128)) ∧
    (∃ N : ℕ, ∀ w L : ℕ, N ≤ L → 1 ≤ w → w ≤ L →
      ∃ r, IsLeast (privateRanges w L fraction) r ∧ fraction / 4 * L ≤ r ∧ r ≤ L) := by
  sorry

end ArrowTime
