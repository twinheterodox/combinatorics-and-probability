module
public import ArrowTime.Split
public import ArrowTime.Shared
@[expose] public section

/-! Two disjoint copies of a layout on the physical rectangle.
The exchange fixes every unused light. -/

noncomputable section
open Finset
namespace ArrowTime

structure Placement (w L : ℕ) (B : Type) where
  site : Bool × B ↪ Site w L

namespace Placement
variable {w L r : ℕ} {B : Type} (p : Placement w L B)

def layer (c : Bool) : B ↪ Site w L :=
  ⟨fun b => p.site (c,b), fun _ _ h => (Prod.mk.inj (p.site.injective h)).2⟩

def extend {X : Type} (f : Bool → B → X) (d : Site w L → X) (i : Site w L) : X :=
  Sum.elim (Function.uncurry f) (fun j => d j.val) ((splitAlong p.site).symm i)

theorem extend_hit {X : Type} (f : Bool → B → X) (d : Site w L → X) (c : Bool) (b : B) :
    p.extend f d (p.layer c b) = f c b := by
  change p.extend f d (splitAlong p.site (.inl (c,b))) = _
  rw [extend,Equiv.symm_apply_apply]
  rfl

theorem extend_miss {X : Type} (f : Bool → B → X) (d : Site w L → X) (j : rest p.site) :
    p.extend f d j.val = d j.val := by
  change p.extend f d (splitAlong p.site (.inr j)) = _
  rw [extend,Equiv.symm_apply_apply]
  rfl

theorem cases_site {P : Site w L → Prop} (hit : ∀ c b, P (p.layer c b))
    (miss : ∀ j : rest p.site, P j.val) (i : Site w L) : P i := by
  obtain ⟨z,rfl⟩ := (splitAlong p.site).surjective i
  rcases z with ⟨c,b⟩ | j
  · exact hit c b
  · exact miss j

def other := p.extend (fun c b => p.layer (!c) b) id

theorem other_hit (c : Bool) (b : B) : p.other (p.layer c b) = p.layer (!c) b :=
  p.extend_hit _ _ c b

theorem other_miss (j : rest p.site) : p.other j.val = j.val := p.extend_miss _ _ j

theorem twice : Function.Involutive p.other := by
  exact p.cases_site (P := fun i => p.other (p.other i) = i) (by intro c b; rw [other_hit,other_hit,Bool.not_not]) (by intro j; rw [other_miss,other_miss])

def exchange : LayerSwap w L := ⟨p.twice.toPerm,p.twice⟩

def Reach (r : ℕ) : Prop := ∀ c b, p.layer (!c) b ∈ neighborhood r (p.layer c b)

theorem close (h : p.Reach r) (i : Site w L) : p.exchange.site i ∈ neighborhood r i := by
  change p.other i ∈ neighborhood r i
  refine p.cases_site (P := fun i => p.other i ∈ neighborhood r i) ?_ ?_ i
  · intro c b
    rw [other_hit]
    exact h c b
  · intro j
    rw [other_miss]
    exact neighborhood_self _ _

theorem exchange_layer (x : Frame w L) (c : Bool) :
    p.exchange.act x ∘ p.layer c = x ∘ p.layer (!c) := by
  funext b
  exact congrArg x (p.other_hit c b)

variable [Fintype B] [DecidableEq B]

def covered (S : Finset (Site w L)) : Finset B :=
  (univ.filter fun u => p.site u ∈ S).image Prod.snd

theorem covered_card (S : Finset (Site w L)) : (p.covered S).card ≤ S.card := by
  apply card_image_le.trans
  rw [← card_map (f := p.site)]
  apply card_le_card
  intro i hi
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hi
  exact (mem_filter.mp hu).2

omit [Fintype B] [DecidableEq B] in
theorem layer_apply (c : Bool) (b : B) : p.layer c b = p.site (c,b) := rfl

theorem covered_mem (S : Finset (Site w L)) (c : Bool) (b : B)
    (h : p.layer c b ∈ S) : b ∈ p.covered S :=
  mem_image.mpr ⟨(c,b),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

end Placement
end ArrowTime
