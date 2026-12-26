module
public import ArrowTime.TwoLayers
public import ArrowTime.Chance
@[expose] public section

/-! A decoder acts on one layer of the increment. The conditional
single-layer error bound passes to the Bayes error of the full movie. -/

noncomputable section
open Finset
namespace ArrowTime

theorem noisy_event {P Z : Type} [Fintype P] [Fintype Z] [DecidableEq P]
    (ν : Z → ℝ) (x : Z → P → Bool) (total : ∑ z, ν z = 1) (pos : ∀ z, 0 ≤ ν z)
    (g : (P → Bool) → ℝ) {η : ℝ}
    (bound : ∀ z, ∑ y, noiseLaw (x z) y * g y ≤ η) :
    ∑ y, noisy ν x y * g y ≤ η := by
  simp only [noisy,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  calc
    _ ≤ ∑ z, ν z * η := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (bound z) (pos z)
    _ = η := by rw [← sum_mul,total,one_mul]

namespace Placement
variable {w L r k : ℕ} {B U : Type} [Fintype B] [DecidableEq B]
  (p : Placement w L B) (f : Bool → (Site w L → U) → B → Bool)
  (test : (B → Bool) → Bool) {η : ℝ}

def Reliable (η : ℝ) : Prop := ∀ c z,
  (∑ y, if test y = c then 0 else noiseLaw (f c z) y) ≤ η

variable [Fintype U] [AddCommGroup U]

theorem noisy_error (h : Reliable f test η) (c : Bool) :
    (∑ y, if test (y ∘ p.layer c) = c then 0 else
      noisy (draws w L U).mass (p.paint f) y) ≤ η := by
  let g := fun y : B → Bool => if test y = c then (0:ℝ) else 1
  have eq (z : Draw w L U) :
      ∑ y, noiseLaw (p.paint f z) y * g (y ∘ p.layer c) ≤ η := by
    rw [noise_projection,paint_layer]
    simpa only [g,mul_ite,mul_zero,mul_one] using h c (fun i => z i c)
  simpa only [g,mul_ite,mul_zero,mul_one] using
    noisy_event _ (p.paint f) (draws w L U).mass_total (draws w L U).mass_nonneg
      (fun y => g (y ∘ p.layer c)) eq

theorem realize (reach : p.Reach r) (near : p.Reads f r)
    (hide : Hides f k) (bound : Reliable f test η) :
    ∃ a : Movie w L r, a.uniform ∧ Blind a.initial a.rule.transition k ∧ a.bayes ≤ η := by
  let ν := draws w L U
  have loc := p.local_paint f reach near
  let a : Movie w L r :=
    { S := fun _ => Bool → U
      rule := p.exchange.rule ν (p.paint f) loc
      initial := fun _ => uniformMass (Frame w L)
      law := p.exchange.rule_stationary ν (p.paint f) loc }
  refine ⟨a,rfl,p.exchange.rule_blind ν _ loc (p.masks f hide),?_⟩
  change error (fun x y => uniformMass (Frame w L) *
    (p.exchange.rule ν (p.paint f) loc).transition x y) ≤ η
  rw [LayerSwap.rule_kernel]
  apply p.exchange.error_le_of_decoder _ (fun y => test (y ∘ p.layer false))
  · have e (b : Bool) (q : ℝ) : (if b then q else 0) = if b = false then 0 else q := by cases b <;> rfl
    simp_rw [e]
    exact p.noisy_error f test bound false
  · simp only [exchange_layer,Bool.not_false]
    exact p.noisy_error f test bound true

end Placement
end ArrowTime
