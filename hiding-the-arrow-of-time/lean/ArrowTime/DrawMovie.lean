module
public import ArrowTime.DrawLocal
@[expose] public section

/-! A general sufficient condition for a drawing to give a blind movie.
For decoding, compare any two explanations of the corrected observations.
A difference with label one would require a covered failure in at least
one explanation. -/
noncomputable section
open Finset Real
open scoped Classical
namespace ArrowTime.Drawing
open Canvas Clusters
variable {E V : Type} {n w L r t k m : ℕ} [Fintype E] [Nonempty E] (a : Drawing E V n)
    (offset : Bool → E → Bit) (bad : Finset a.Pos → Prop)

def spoiled := a.system.Broken a.canvas.neighbors

def Apart : Prop :=
  ∀ R S, ¬ bad R → ¬ bad S → ∀ x : V → Bit,
    (∀ e, ¬ a.spoiled R e → ¬ a.spoiled S e → a.system.row (bump offset) x e = 0) →
    False

def decideLabel (y : E → Bit) : Bool :=
  decide (∃ R, ¬ bad R ∧ ∃ x, ∀ e, ¬ a.spoiled R e → y e = a.system.row (offset true) x e)

theorem covered (h : a.Apart offset bad) (R : Finset a.Pos)
    (fail : a.system.Fails offset (a.decideLabel offset bad) a.canvas.neighbors R) : bad R := by
  obtain ⟨c,x,z,wrong,g⟩ := fail
  by_contra hr
  have hx (e : E) (he : ¬ a.spoiled R e) : z e = a.system.row (offset c) x e :=
    by_contra fun ne => he (g e ne)
  cases c with
  | true =>
    exact wrong (decide_eq_true ⟨R,hr,x,hx⟩)
  | false =>
    have tr : a.decideLabel offset bad z = true := Bool.eq_true_of_not_eq_false wrong
    obtain ⟨S,hs,y,hy⟩ := of_decide_eq_true tr
    apply h R S hr hs (y+x)
    intro e h₁ h₂
    have eq := (hy e h₂).symm.trans (hx e h₁)
    simp only [Parallel.row,bump,Pi.add_apply,sum_add_distrib]
    rw [add_add_add_comm]
    exact (congrArg (fun v => v + a.system.row (offset false) x e) eq).trans (bit_dbl _)

def degreeBound (n : ℕ) := 9*9*(n*4)
def factor (n : ℕ) (s : ℝ) := 2^(degreeBound n+1)*(2*s)

theorem movie {η s : ℝ} (fit : a.canvas.Fits t w L) (size : 3*(2*(n*4)*t) ≤ r)
    (big : 16 < t*t) (hide : a.Hidden offset m) (cost : 16*k < t*t*m)
    (hs : 0 ≤ s) (sq : s^2 = exp (-(tileRate * (t*t))))
    (low : factor n s ≤ 1) (sep : a.Apart offset bad)
    (bound : Bound a.canvas.neighbors (factor n s) Set.univ η bad) :
    ∃ b : Movie w L r, b.uniform ∧ Blind b.initial b.rule.transition k ∧ b.bayes ≤ η := by
  have ht : 0 < t := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt big)
  let anchor := a.center fit ht
  let test := a.decideLabel offset bad
  have count : Fintype.card (Tile t) = t*t := by simp [Tile]
  have cover := bound.mono (Set.Subset.refl _) le_rfl (a.covered offset bad sep)
  have robust : Code.Robust (a.outer anchor offset) (test ∘ a.system.estimate) (s^2) η :=
    a.system.robust offset test (a.seeds anchor) a.canvas.symmetric a.local_checks
      a.canvas.degree hs low cover
  rw [sq] at robust
  refine Code.build _ (test ∘ a.system.estimate) anchor _ (fit.reach size)
    (a.local_seeds fit ht size offset) (by rwa [count]) (a.shield anchor offset hide ?_) ?_
  · rwa [count]
  · rwa [count,Nat.cast_mul]

end ArrowTime.Drawing
