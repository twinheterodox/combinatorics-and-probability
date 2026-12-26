module
public import ArrowTime.Shared
@[expose] public section

/-! Likelihood of a partial output for a fixed old frame. To factor
two observations on disjoint seed sets, exchange the outside seeds
between two independent copies of the product law. -/

noncomputable section
open Finset
namespace ArrowTime

variable {w L r : ℕ} {S : Site w L → Type} [∀ i, Fintype (S i)]

namespace SeedLaw
variable (ν : SeedLaw S)

def splice (J : Finset (Site w L)) (z t : ∀ i, S i) : ∀ i, S i :=
  fun i => if i ∈ J then z i else t i

def exchange (J : Finset (Site w L)) : Equiv.Perm ((∀ i, S i) × (∀ i, S i)) :=
  Function.Involutive.toPerm
    (fun p => (splice J p.1 p.2, splice J p.2 p.1)) (by
      rintro ⟨z,t⟩
      apply Prod.ext <;> funext i <;> by_cases hi : i ∈ J <;> simp [splice,hi])

theorem splice_mass (J : Finset (Site w L)) (z t : ∀ i, S i) :
    ν.mass (splice J z t) * ν.mass (splice J t z) = ν.mass z * ν.mass t := by
  unfold mass
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ J <;> simp [splice, hi, mul_comm]

theorem factor (J : Finset (Site w L)) (f g : (∀ i, S i) → ℝ)
    (hf : ∀ z t, f (splice J z t) = f z)
    (hg : ∀ z t, g (splice J t z) = g z) :
    (∑ z, ν.mass z * (f z * g z)) =
      (∑ z, ν.mass z * f z) * ∑ z, ν.mass z * g z := by
  let lhs (p : (∀ i, S i) × (∀ i, S i)) := (ν.mass p.1 * (f p.1 * g p.1)) * ν.mass p.2
  let rhs (p : (∀ i, S i) × (∀ i, S i)) := (ν.mass p.1 * f p.1) * (ν.mass p.2 * g p.2)
  have e : ∑ p, lhs p = ∑ p, rhs p := by
    refine Fintype.sum_equiv (exchange J) lhs rhs ?_
    rintro ⟨z,t⟩
    change (ν.mass z * (f z * g z)) * ν.mass t =
      (ν.mass (splice J z t) * f (splice J z t)) * (ν.mass (splice J t z) * g (splice J t z))
    rw [hf, hg, mul_mul_mul_comm, ν.splice_mass]
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [lhs, rhs, ← mul_sum, ν.mass_total, mul_one, ← sum_mul] at e
  exact e

end SeedLaw

namespace SharedRule
variable (a : SharedRule S r) (x y : Frame w L)

def emission (T : Finset (Site w L)) (z : ∀ i, S i) : ℝ :=
  ∏ i ∈ T, channel (a.update x z i) (y i)

def likelihood (T : Finset (Site w L)) : ℝ := ∑ z, a.mass z * a.emission x y T z

theorem likelihood_univ : a.likelihood x y univ = a.transition x y := rfl

theorem likelihood_empty : a.likelihood x y ∅ = 1 := by
  simp only [likelihood, emission, prod_empty, mul_one, a.mass_total]

theorem emission_bounds (T : Finset (Site w L)) (z : ∀ i, S i) :
    (1/100 : ℝ)^T.card ≤ a.emission x y T z ∧
      a.emission x y T z ≤ (99/100 : ℝ)^T.card := by
  unfold emission
  constructor
  · rw [← prod_const]
    exact prod_le_prod₀ (by intros; norm_num) fun i _ => (channel_bounds _ _).1
  · rw [← prod_const]
    exact prod_le_prod₀ (fun i _ => le_trans (by norm_num) (channel_bounds _ _).1)
      fun i _ => (channel_bounds _ _).2

theorem emission_pos (T : Finset (Site w L)) (z : ∀ i, S i) :
    0 < a.emission x y T z := lt_of_lt_of_le (by positivity) (a.emission_bounds x y T z).1

theorem likelihood_pos (T : Finset (Site w L)) : 0 < a.likelihood x y T := by
  calc
    0 < (1/100 : ℝ)^T.card := by positivity
    _ = ∑ z, a.mass z * (1/100 : ℝ)^T.card := by rw [← sum_mul, a.mass_total, one_mul]
    _ ≤ _ := sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (a.emission_bounds x y T z).1 (a.mass_nonneg z)

theorem likelihood_local (T J : Finset (Site w L))
    (hj : ∀ i ∈ T, neighborhood r i ⊆ J)
    (x' y' : Frame w L) (hx : Agrees J x x') (hy : Agrees J y y') :
    a.likelihood x y T = a.likelihood x' y' T := by
  refine sum_congr rfl fun z _ => congrArg (a.mass z * ·) (prod_congr rfl ?_)
  intro i hi
  rw [hy i (hj i hi (neighborhood_self r i)),
    a.nearby i x x' z z (fun j h => hx j (hj i hi h)) (fun _ _ => rfl)]

theorem likelihood_factor (T U J : Finset (Site w L)) (dis : Disjoint T U)
    (inside : ∀ i ∈ T, neighborhood r i ⊆ J)
    (outside : ∀ i ∈ U, ∀ j ∈ neighborhood r i, j ∉ J) :
    a.likelihood x y (T ∪ U) = a.likelihood x y T * a.likelihood x y U := by
  have eq (z : ∀ i, S i) :
      a.emission x y (T ∪ U) z = a.emission x y T z * a.emission x y U z :=
    prod_union dis
  unfold likelihood
  simp_rw [eq]
  apply a.toSeedLaw.factor J
  · intro z t
    refine prod_congr rfl fun i hi => ?_
    rw [a.nearby i x x (SeedLaw.splice J z t) z (fun _ _ => rfl)
      (fun j hj => ite_eq_left (inside i hi hj))]
  · intro z t
    refine prod_congr rfl fun i hi => ?_
    rw [a.nearby i x x (SeedLaw.splice J t z) z (fun _ _ => rfl)
      (fun j hj => ite_eq_right (outside i hi j hj))]

end SharedRule
end ArrowTime
