module
public import ArrowTime.Drawing
@[expose] public section

/-! The actual parallel rows of a drawing. Every member of a short
check is within two lattice units of its first reading. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Drawing
open Clusters
variable {E V : Type} {n : ℕ} [Fintype E] [Nonempty E] (a : Drawing E V n)

def canvas : Canvas a.Pos (n*4) where
  pix p := (a.pix (a.line p)).move (a.level p)
  lane p := finProdFinEquiv (a.lane (a.line p),a.track p.val.1)
  unique := by
    intro p q hp ht
    obtain ⟨hl,ht⟩ := Prod.mk.inj (finProdFinEquiv.injective ht)
    obtain ⟨he,hj⟩ := a.free _ _ _ _ (a.below p) (a.below q) hp hl
    exact a.pos_ext p q he hj ht

def base : a.Pos :=
  ⟨(.inl (Classical.arbitrary E),0),a.pos _⟩

def reading (e : E) (j : ℕ) : a.Pos :=
  if h : j < a.width e then ⟨(.inl e,j),h⟩ else a.base

def comparison (v : V) (j : ℕ) : a.Pos :=
  if h : j < a.height v - 1 then ⟨(.inr v,j),h⟩ else a.base

def system : Parallel E V a.Pos where
  vars := a.vars
  width := a.width
  height := a.height
  pos := a.pos
  tall := a.tall
  slot := Subtype.val
  read := a.reading
  diff := a.comparison
  row_at := by intro e j h; simp [reading,h]
  cmp_at := by intro v j h; simp [comparison,show j < a.height v - 1 by omega]

theorem at_read (e : E) (j : ℕ) (h : j < a.width e) :
    a.canvas.pix (a.system.read e j) = (a.pix e).move j := by
  change a.canvas.pix (a.reading e j) = _
  rw [reading,dite_eq_left h]
  rfl

theorem at_diff (v : V) (j : ℕ) (h : j+1 < a.height v) :
    a.canvas.pix (a.system.diff v j) = (a.pix (a.owner v)).move j := by
  change a.canvas.pix (a.comparison v j) = _
  rw [comparison,dite_eq_left (show j < a.height v - 1 by omega)]
  rfl

theorem nearby (e : E) (v : V) (hv : v ∈ a.vars e) :
    (a.pix e).Near (a.pix (a.owner v)) 2 :=
  a.local_vars _ _ v hv (a.in_owner v ⟨e,hv⟩)

theorem short (e : E) (j : ℕ) (h : j+1 < a.width e) (p : a.Pos)
    (hp : p ∈ a.system.check e j) :
    ((a.pix e).move j).Near (a.canvas.pix p) 2 := by
  rcases mem_insert.mp hp with rfl|hp
  · rw [a.at_read _ _ (Nat.lt_of_succ_lt h)]
    exact Pixel.near_self _ _
  rcases mem_insert.mp hp with rfl|hp
  · rw [a.at_read _ _ h]
    exact (Pixel.near_self (a.pix e) 0).move (by omega) (by omega) (n := 2)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  rw [a.at_diff _ _ (h.trans_le (a.tall e v hv))]
  exact (a.nearby e v hv).move (by omega) (by omega) (n := 0)

theorem local_checks : Local a.canvas.neighbors a.system.checks := by
  rintro B ⟨e,j,h,rfl⟩ i hi k hk
  rw [a.canvas.neighbor_iff]
  exact (a.short e j h i hi).symm.trans (a.short e j h k hk)

theorem touch_near (e : E) (p : a.Pos) (h : a.system.Touch e p) :
    (a.pix e).Near (a.pix (a.line p)) 2 := by
  change p.val.1 = .inl e ∨ ∃ v ∈ a.vars e, p.val.1 = .inr v at h
  unfold line
  rcases h with h|⟨v,hv,h⟩
  · rw [h]
    exact Pixel.near_self _ _
  · rw [h]
    exact a.nearby e v hv

end ArrowTime.Drawing
