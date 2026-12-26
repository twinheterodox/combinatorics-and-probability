module
public import ArrowTime.Thin
public import ArrowTime.Exponential
@[expose] public section

/-! Uniform approach to chance and its consequence for arbitrary sequences
of screens, update rules and stationary laws satisfying the thin-strip
hypothesis. All shapes use the same threshold for each tolerance. -/

noncomputable section
open Filter
open Real (exp log)
namespace ArrowTime

variable {α θ : ℝ} {w L r : ℕ}

theorem chance_of_info {X : Type} [Fintype X] {μ : X → X → ℝ}
    (hp : ∀ x y, 0 < μ x y) (ht : ∑ x, ∑ y, μ x y = 1) {d : ℝ} (hd : info μ ≤ d) :
    |error μ - 1/2| ≤ Real.sqrt d / 2 := by
  obtain ⟨lo,_,hi⟩ := testing hp ht hd
  have e : 1 - exp (-d) ≤ d := by linarith [Real.add_one_le_exp (-d)]
  rw [abs_of_nonpos (sub_nonpos.mpr hi)]
  linarith [Real.sqrt_le_sqrt e]

theorem thin_chance_uniform (ha : 0 < α) (ht : θ < 1) (ε : ℝ) (he : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (w L r : ℕ), L₀ ≤ L → 1 ≤ w → 1 ≤ r →
      2 * (r : ℝ) * w * log 99 ≤ θ * log L →
      ∀ (S : Site w L → Type) [∀ i, Fintype (S i)]
      (a : SharedRule S r) (π : Frame w L → ℝ), a.Stationary π →
      PairBlind (a.joint π) ⌊α*w*L⌋₊ → |error (a.joint π) - 1/2| < ε := by
  refine ⟨max ⌈exp (logThreshold α θ)⌉₊ ⌈2/ε^2⌉₊, ?_⟩
  intro w L r long hw hr thin S inst a π h blind
  obtain ⟨hl,hb⟩ := max_le_iff.mp long
  have big := Nat.ceil_le.mp hl
  have lp := (Real.exp_pos _).trans_le big
  have pos : 0 < L := by exact_mod_cast lp
  have lim : logThreshold α θ ≤ log L := by
    rw [← Real.exp_le_exp, Real.exp_log lp]
    exact big
  have info := h.thin_info ha ht hw pos hr lim thin blind
  apply lt_of_le_of_lt (chance_of_info h.joint_pos h.mass info)
  have small : 2 / (L : ℝ) ≤ ε^2 := by
    rw [div_le_iff₀ lp, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Nat.ceil_le.mp hb)
  have sq := Real.sqrt_le_iff.mpr (And.intro he.le small)
  linarith

/-- Bundle the finite local rule and the stationary law at a given shape. -/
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

theorem lower (ha : 0 < α) (long : ⌈4 / α⌉₊ ≤ L) (hw : 1 ≤ w) (hr : 1 ≤ r)
    (range : r ≤ L) (h : m.hidden α) : exp (-lowerConstant α * r * w) ≤ m.bayes :=
  m.law.exponential_of_pair ha long hw hr range h.fixedReads.pairBlind

end Movie

/-- The chance limit in Theorem 1(1). The conditions need hold only
eventually, and the seed alphabet may vary arbitrarily with the screen. -/
theorem thin_chance (ha : 0 < α) (ht : θ < 1) (w L r : ℕ → ℕ)
    (m : ∀ n, Movie (w n) (L n) (r n)) (long : Tendsto L atTop atTop)
    (conditions : ∀ᶠ n in atTop, 1 ≤ w n ∧ 1 ≤ r n ∧ (m n).hidden α ∧
      2 * (r n : ℝ) * w n * log 99 ≤ θ * log (L n)) :
    Tendsto (fun n => (m n).bayes) atTop (nhds (1/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := thin_chance_uniform ha ht ε he
  filter_upwards [long.eventually (eventually_ge_atTop N), conditions] with n hn h
  rw [Real.dist_eq]
  exact hN _ _ _ hn h.1 h.2.1 h.2.2.2 _ (m n).rule (m n).initial (m n).law
    h.2.2.1.fixedReads.pairBlind

end ArrowTime
