module
public import ArrowTime.LayerMovie
public import ArrowTime.TileMasks
@[expose] public section

/-! Tiling a layer of abstract equations. A site carries one field for the
outer rule and a separate field per tile. Only the chosen center's field
for a given tile is used, so centers may coincide. -/

noncomputable section
namespace ArrowTime.Code

variable {w L r k : ℕ} {B U I J : Type} [Fintype J]
  (A : I → Option J → Bit) (anchor : B → Site w L)
  (f : Bool → (Site w L → U) → B → Bit)

abbrev Bundle (U B J : Type) := U × (B → J → Bit)

def inputs (c : Bool) (z : Site w L → Bundle U B J) (b : B) :=
  pack (f c (fun j => (z j).1) b) ((z (anchor b)).2 b)

def tiled (c : Bool) (z : Site w L → Bundle U B J) (p : B × I) : Bool :=
  word A (inputs anchor f c z p.1) p.2

def LocalInputs (p : Placement w L (B × I)) (r : ℕ) : Prop :=
  ∀ c b i, anchor b ∈ neighborhood r (p.layer c (b,i)) ∧
    ∀ x y, (∀ j ∈ neighborhood r (p.layer c (b,i)), x j = y j) → f c x b = f c y b

theorem reads {p : Placement w L (B × I)} (h : LocalInputs anchor f p r) :
    p.Reads (tiled A anchor f) r := by
  rintro c ⟨b,i⟩ x y e
  obtain ⟨ha,hf⟩ := h c b i
  simp only [tiled,inputs,e _ ha,hf (fun j => (x j).1) (fun j => (y j).1)
    (fun j hj => congrArg Prod.fst (e j hj))]

variable [AddCommGroup U]

def Shield (M k : ℕ) : Prop :=
  ∀ T : Finset B, M * T.card ≤ 16 * k → ∃ (t : Site w L → U) (m : B → Bit),
    (∀ b ∈ T, m b = 0) ∧ ∀ c z b, f c (z+t) b = m b + f (!c) z b

variable [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B] [DecidableEq J]

theorem tile_masks (good : Good A) (shield : Shield f (Fintype.card I) k) :
    Placement.Hides (tiled A anchor f) k := by
  intro T small
  obtain ⟨t,m,hz,hf⟩ := shield (heavy T)
    ((heavy_cost T).trans (Nat.mul_le_mul_left _ small))
  obtain ⟨v,hv⟩ := offset_family A good T m hz
  let s : Site w L → Bundle U B J := fun j => (t j,v)
  refine ⟨s,fun p => word A (pack (m p.1) (v p.1)) p.2,hv,?_⟩
  rintro c z ⟨b,i⟩
  have eq : inputs anchor f c (z+s) b = pack (m b) (v b) + inputs anchor f (!c) z b := by
    change pack (f c ((fun j => (z j).1) + t) b) ((z (anchor b)).2 b + v b) =
      pack (m b) (v b) + pack (f (!c) (fun j => (z j).1) b) ((z (anchor b)).2 b)
    rw [hf,add_comm ((z (anchor b)).2 b),pack_add]
  simp only [tiled,eq,word,map_add,Pi.add_apply,toBool_add]

end ArrowTime.Code
