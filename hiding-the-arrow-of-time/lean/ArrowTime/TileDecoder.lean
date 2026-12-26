module
public import ArrowTime.TileLayer
public import ArrowTime.ManyTiles
@[expose] public section

/-! Decode every tile separately. An outer decoder can use any proof
that only needs a bound on simultaneous errors on each fixed subset. -/

noncomputable section
open Finset Real
namespace ArrowTime.Code

variable {w L r k : ℕ} {B U I J : Type} {ρ η : ℝ}

open scoped Classical in
def Failures {Y : Type} [Fintype Y] (μ : Y → ℝ) (g : Y → B → Bit)
    (v : B → Bit) (ρ : ℝ) : Prop :=
  ∀ T : Finset B, (∑ y, if ∀ b ∈ T, g y b ≠ v b then μ y else 0) ≤ ρ ^ T.card

variable (f : Bool → (Site w L → U) → B → Bit) (test : (B → Bit) → Bool)

def Robust (ρ η : ℝ) : Prop :=
  ∀ c z (Y : Type) [Fintype Y] (μ : Y → ℝ) (g : Y → B → Bit),
    (∀ y, 0 ≤ μ y) → Failures μ g (f c z) ρ →
    (∑ y, if test (g y) = c then 0 else μ y) ≤ η

variable [Fintype I] [Fintype J] [Fintype B] [DecidableEq I] [DecidableEq B] [DecidableEq J]
  (A : I → Option J → Bit) (anchor : B → Site w L)

def estimates (y : B × I → Bool) (b : B) : Bit :=
  decode A (fun i => y (b,i)) none

theorem failure_bound (good : Good A) (c : Bool) (z : Site w L → Bundle U B J) :
    Failures (noiseLaw (tiled A anchor f c z)) (estimates A) (f c (fun i => (z i).1))
      (exp (-(tileRate * Fintype.card I))) := by
  classical
  intro T
  let e : (↥T × I) ↪ (B × I) :=
    ⟨fun p => (p.1.val,p.2),fun _ _ eq =>
      Prod.ext (Subtype.ext (Prod.mk.inj eq).1) (Prod.mk.inj eq).2⟩
  let u := fun b : ↥T => inputs anchor f c z b
  have h := simultaneous A good e u (tiled A anchor f c z) (fun _ _ => rfl)
  rw [Fintype.card_coe] at h
  apply le_trans _ h
  refine sum_le_sum fun y _ => ?_
  have eq : allWrong A u (y ∘ e) ↔ ∀ b ∈ T, estimates A y b ≠ f c (fun i => (z i).1) b :=
    ⟨fun hn b hb => hn ⟨b,hb⟩, fun hn b => hn b b.property⟩
  by_cases h : allWrong A u (y ∘ e)
  · rw [ite_eq_left h,ite_eq_left (eq.mp h)]
  · rw [ite_eq_right h,ite_eq_right (mt eq.mpr h)]

theorem layer_reliable (good : Good A)
    (h : Robust f test (exp (-(tileRate * Fintype.card I))) η) :
    Placement.Reliable (tiled A anchor f) (test ∘ estimates A) η := by
  intro c z
  exact h c (fun i => (z i).1) _ _ _ (fun y =>
    le_trans (by positivity) (noiseLaw_bounds _ y).1) (failure_bound f A anchor good c z)

omit [Fintype J] [DecidableEq J] in
theorem build [Fintype U] [AddCommGroup U] (p : Placement w L (B × I)) (reach : p.Reach r)
    (near : LocalInputs anchor f p r) (big : 16 < Fintype.card I)
    (hide : Shield f (Fintype.card I) k)
    (bound : Robust f test (exp (-(tileRate * Fintype.card I))) η) :
    ∃ a : Movie w L r, a.uniform ∧ Blind a.initial a.rule.transition k ∧ a.bayes ≤ η := by
  obtain ⟨D,hd⟩ := good_matrix (I := I) (J := Fin (Fintype.card I / 2)) (by simp) big
  exact p.realize (tiled D anchor f) (test ∘ estimates D) reach (reads D anchor f near)
    (tile_masks D anchor f hd hide) (layer_reliable f test D anchor hd bound)

end ArrowTime.Code
