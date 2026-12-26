module
public import ArrowTime.Blocks
@[expose] public section

/-! Backward messages and the actual noisy screen have the same scaled
likelihood. Use fresh full arrays at each step and splice at a shifted
boundary. This retains the shared seeds between adjacent output blocks. -/

noncomputable section
open Finset
namespace ArrowTime
open Strip

variable {w L r : ℕ} {S : Site w L → Type} [∀ i, Fintype (S i)]

theorem Strip.move_step {X : Type} [Fintype X] (ν : X → ℝ) (K : X → X → ℝ) (f g : X → ℝ) :
    mean ν (fun z => f z * step ν K g z) =
      mean ν (fun t => mean ν (fun z => f z * K z t) * g t) := by
  simp only [mean, step, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun z _ => by ring

namespace SeedLaw
theorem mean_splice (ν : SeedLaw S) (J : Finset (Site w L)) (h : (∀ i, S i) → ℝ) :
    mean ν.mass h = mean ν.mass (fun t => mean ν.mass (fun z => h (splice J z t))) := by
  let lhs (p : (∀ i, S i) × (∀ i, S i)) := ν.mass p.1 * (ν.mass p.2 * h (splice J p.1 p.2))
  let rhs (p : (∀ i, S i) × (∀ i, S i)) := (ν.mass p.1 * h p.1) * ν.mass p.2
  have e : ∑ p, lhs p = ∑ p, rhs p := by
    refine Fintype.sum_equiv (exchange J) lhs rhs ?_
    rintro ⟨z,t⟩
    change ν.mass z * (ν.mass t * h (splice J z t)) =
      (ν.mass (splice J z t) * h (splice J z t)) * ν.mass (splice J t z)
    rw [mul_right_comm (ν.mass (splice J z t)), ν.splice_mass, mul_assoc]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [lhs,rhs, ← mul_sum, ν.mass_total, mul_one] at e
  rw [← show mean ν.mass h = ∑ z, ν.mass z * h z from rfl] at e
  rw [← e]
  unfold mean
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun z _ => by ring

end SeedLaw

namespace SharedRule
variable (a : SharedRule S r) (x y : Frame w L)

theorem strip_weighted (i s : ℕ) (f : (∀ i, S i) → ℝ)
    (past : ∀ z t, (∀ u ∈ edge r i, z u = t u) → f z = f t) :
    mean a.mass (fun z => f z * (a.strip x y).msg i s z) =
      mean a.mass (fun z => f z * a.scaled x y (blocks r i s) z) := by
  induction s generalizing i f with
  | zero => simp [Chain.msg, blocks_empty, scaled]
  | succ s ih =>
    let K := (a.strip x y).K i
    let g := fun t => mean a.mass (fun z => f z * K z t)
    have gpast : ∀ t v, (∀ u ∈ edge r (i+1), t u = v u) → g t = g v := by
      intro t v ht
      refine sum_congr rfl fun z _ => ?_
      have same : K z t = K z v := by
        apply a.scaled_seed
        intro j hj u hu
        by_cases e : u ∈ edge r i
        · simp [SeedLaw.splice, e]
        · simp [SeedLaw.splice, e, ht u (block_left hj hu)]
      simp only [same]
    change mean a.mass (fun z => f z * step a.mass K ((a.strip x y).msg (i+1) s) z) = _
    rw [move_step, ih (i+1) g gpast]
    conv_rhs => rw [a.toSeedLaw.mean_splice (edge r i)]
    refine sum_congr rfl fun t _ => congrArg (a.mass t * ·) ?_
    dsimp only [g, mean]
    rw [sum_mul]
    refine sum_congr rfl fun z _ => ?_
    have pf : f (SeedLaw.splice (edge r i) z t) = f z :=
      past _ _ (fun _ hu => ite_eq_left hu)
    have pt : a.scaled x y (blocks r (i+1) s) (SeedLaw.splice (edge r i) z t) =
        a.scaled x y (blocks r (i+1) s) t := by
      apply a.scaled_seed
      exact fun _ hj u hu => ite_eq_right (tail_right hj u hu)
    rw [pf, a.scaled_append, pt]
    change (a.mass z * (f z * K z t)) * _ = a.mass z * (f z * (K z t * _))
    ring

theorem strip_mass (i s : ℕ) :
    (a.strip x y).mass i s =
      a.likelihood x y (blocks r i s) / (99/100)^(blocks r i s : Finset (Site w L)).card := by
  have eq := a.strip_weighted x y i s (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul, mean, a.scaled_eq, ← mul_div_assoc, ← sum_div] at eq
  exact eq

end SharedRule
end ArrowTime
