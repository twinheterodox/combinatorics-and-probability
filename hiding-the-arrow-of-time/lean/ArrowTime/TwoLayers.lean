module
public import ArrowTime.Placement
@[expose] public section

/-! A common shift on the fresh seeds hides the change of label at each
observed position. Both layers may be read on the same tick. -/

noncomputable section
open Finset
namespace ArrowTime.Placement

variable {w L r k : ℕ} {B U : Type} (p : Placement w L B)
  (f : Bool → (Site w L → U) → B → Bool)

abbrev Draw (w L : ℕ) (U : Type) := Site w L → Bool → U

def paint (z : Draw w L U) : Frame w L :=
  p.extend (fun c => f c (fun i => z i c)) (fun _ => false)

theorem paint_layer (z : Draw w L U) (c : Bool) :
    p.paint f z ∘ p.layer c = f c (fun i => z i c) :=
  by funext b; rw [Function.comp_apply,paint,extend_hit]

def Reads (r : ℕ) : Prop :=
  ∀ c b x y, (∀ i ∈ neighborhood r (p.layer c b), x i = y i) → f c x b = f c y b

theorem local_paint (h : p.Reach r) (near : p.Reads f r) :
    p.exchange.Local (p.paint f) r := by
  refine ⟨p.close h,?_⟩
  intro i x y
  refine p.cases_site (P := fun j =>
    (∀ l ∈ neighborhood r j, x l = y l) → p.paint f x j = p.paint f y j) ?_ ?_ i
  · intro c b e
    rw [paint,paint,extend_hit,extend_hit]
    exact near c b _ _ (fun j hj => congrFun (e j hj) c)
  intro j _
  rw [paint,paint,extend_miss,extend_miss]

variable [AddCommGroup U]

def flipDraw (z : Draw w L U) : Draw w L U := fun i c => z i (!c)

omit [AddCommGroup U] in
theorem flipDraw_twice : Function.Involutive (flipDraw (w := w) (L := L) (U := U)) := by
  intro z
  funext i c
  simp [flipDraw]

def couple (t : Site w L → U) : Equiv.Perm (Draw w L U) :=
  flipDraw_twice.toPerm.trans (Equiv.addRight (fun i _ => t i))

def Hides (k : ℕ) : Prop :=
  ∀ T : Finset B, T.card ≤ k → ∃ (t : Site w L → U) (m : B → Bool),
    (∀ b ∈ T, m b = false) ∧ ∀ c x b, f c (x + t) b = (m b ^^ f (!c) x b)

variable [Fintype U]

def draws (w L : ℕ) (U : Type) [AddCommGroup U] [Fintype U] :
    SeedLaw (fun _ : Site w L => Bool → U) where
  weight _ _ := uniformMass (Bool → U)
  nonneg _ _ := (uniformMass_pos _).le
  total _ := uniformMass_sum _

theorem masks [Fintype B] [DecidableEq B] (hide : Hides f k) :
    p.exchange.CleanMasks (draws w L U).mass (p.paint f) k := by
  intro S hs
  obtain ⟨t,m,hm,hf⟩ := hide (p.covered S) ((p.covered_card S).trans hs)
  let M := p.extend (fun _ => m) (fun _ => false)
  refine ⟨M,couple t,?_,fun _ => rfl,?_⟩
  · exact p.cases_site (P := fun i => i ∈ S → M i = false)
      (fun c b hb => (p.extend_hit _ _ c b).trans (hm b (p.covered_mem S c b hb)))
      (fun j _ => p.extend_miss _ _ j)
  intro z
  funext i
  change p.paint f (couple t z) i = (M i ^^ p.paint f z (p.other i))
  refine p.cases_site (P := fun j =>
    p.paint f (couple t z) j = (M j ^^ p.paint f z (p.other j))) ?_ ?_ i
  · intro c b
    simp only [paint,M,other_hit,extend_hit]
    exact hf c (fun i => z i (!c)) b
  · intro j
    simp only [paint,M,other_miss,extend_miss,Bool.false_xor]

end ArrowTime.Placement
