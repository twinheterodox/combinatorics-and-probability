module
public import ArrowTime.Splicing
@[expose] public section

/-! Strip forgetting for the shared-seed screen. Subtract a sum of
local predictions. Each summand has zero directional difference by
the fixed two-frame test, even though different windows may overlap. -/

noncomputable section
open Finset
open Real (log)
namespace ArrowTime

variable {w L r k : ℕ}

def window (r i s : ℕ) : Finset (Site w L) :=
  univ.filter fun u => i * (2*r) ≤ u.2.val + r ∧ u.2.val < (i+s+1) * (2*r) + r

theorem window_card (r i s : ℕ) :
    (window r i s : Finset (Site w L)).card ≤ 2*r*w*(s+2) := by
  rw [show 2*r*w*(s+2) = w * ((s+2)*(2*r)) by ring]
  apply columns_card _ (i*(2*r)-r)
  intro j hj
  obtain ⟨hl,hu⟩ := (mem_filter.mp hj).2
  simp only [Nat.add_mul, one_mul] at hu ⊢
  omega

theorem window_contains {i s t : ℕ} (ht : t ≤ s+1) (j : Site w L)
    (hj : j ∈ blocks r i t) : neighborhood r j ⊆ window r i s := by
  intro u hu
  rw [mem_blocks] at hj
  have := nearby_col j u hu
  have le : (i+t)*(2*r) ≤ (i+s+1)*(2*r) := Nat.mul_le_mul_right _ (by omega)
  exact mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩

namespace SharedRule

variable {S : Site w L → Type} [∀ i, Fintype (S i)]
variable (a : SharedRule S r) {π : Frame w L → ℝ}

def localPred (s i : ℕ) (x y : Frame w L) : ℝ :=
  log ((a.strip x y).pred (i-s) (min i s))

def approximation (s m : ℕ) (x y : Frame w L) : ℝ :=
  ∑ i ∈ range m, a.localPred s i x y

theorem approx_error (s m : ℕ) (x y : Frame w L) :
    |log ((a.strip x y).mass 0 m) - a.approximation s m x y| ≤
      m * ((attenuation w r)⁻¹ * (1-attenuation w r)^s) := by
  rw [← (a.strip x y).telescope m, approximation, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range m, (attenuation w r)⁻¹ * (1-attenuation w r)^s :=
      sum_le_sum fun i _ => (a.strip x y).truncated i s
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

variable {a} {s m : ℕ}

theorem localPred_gap (blind : PairBlind (a.joint π) k) (small : 2*r*w*(s+2) ≤ k) (i : ℕ) :
    gap (a.joint π) (a.localPred s i) = 0 := by
  apply blind (window r (i-s) s) ((window_card _ _ _).trans small)
  intro x y x' y' hx hy
  have e (t : ℕ) (le : t ≤ s+1) :
      (a.strip x y).mass (i-s) t = (a.strip x' y').mass (i-s) t := by
    rw [a.strip_mass, a.strip_mass, a.likelihood_local x y _
      (window r (i-s) s) (window_contains le) x' y' hx hy]
  unfold localPred Strip.Chain.pred
  rw [e _ (by omega), e (min i s) (by omega)]

theorem approximation_gap (blind : PairBlind (a.joint π) k)
    (small : 2*r*w*(s+2) ≤ k) (m : ℕ) :
    gap (a.joint π) (a.approximation s m) = 0 := by
  induction m with
  | zero => simp [approximation, gap]
  | succ m ih =>
    have e : a.approximation s (m+1) = fun x y =>
        a.approximation s m x y + a.localPred s m x y := by
      funext x y
      exact sum_range_succ _ _
    rw [e, gap_add, ih, localPred_gap blind small, add_zero]

namespace Stationary
variable (h : a.Stationary π)
include h

theorem strip_info (cover : L ≤ m * (2*r)) :
    info (a.joint π) = gap (a.joint π) (fun x y => log ((a.strip x y).mass 0 m)) := by
  let c : ℝ := (99/100)^(univ : Finset (Site w L)).card
  have e : (fun x y => log ((a.strip x y).mass 0 m)) =
      fun x y => a.logPart univ x y - log c := by
    funext x y
    rw [a.strip_mass, blocks_cover cover, Real.log_div (a.likelihood_pos x y _).ne'
      (by positivity)]
    rfl
  rw [h.info_eq, e, gap_sub, gap_first h.marginals (fun _ => log c), sub_zero]

theorem strip_bound (blind : PairBlind (a.joint π) k)
    (small : 2*r*w*(s+2) ≤ k) (cover : L ≤ m * (2*r)) :
    info (a.joint π) ≤ 2 * m * (attenuation w r)⁻¹ * (1-attenuation w r)^s := by
  let f := fun x y => log ((a.strip x y).mass 0 m) - a.approximation s m x y
  have e : info (a.joint π) = gap (a.joint π) f := by
    unfold f
    rw [h.strip_info cover, gap_sub, approximation_gap blind small m, sub_zero]
  rw [e]
  apply gap_bound h.joint_pos h.mass
  intro x y
  unfold f
  linarith [(abs_le.mp (a.approx_error s m x y)).2, (abs_le.mp (a.approx_error s m y x)).1]

end Stationary
end SharedRule
end ArrowTime
