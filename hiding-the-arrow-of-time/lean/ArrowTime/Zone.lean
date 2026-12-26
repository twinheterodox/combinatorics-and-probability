module
public import ArrowTime.Lines
@[expose] public section

/-! Charge all rows owned by one node to a single region, regardless
of the number of rows. The region can include the tips of incoming wires. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout
open Clusters
variable {S : Net} [Nonempty ↥S] (h : Good S) {t : ℕ}

def Padded (B : Box) (t : ℕ) (e : Line) : Prop :=
  t ≤ e.width ∧ ∀ j, (j < e.width ∨ ∃ p ∈ e.pins, j < p.cap) →
    ∀ q, (e.pix.move j).Near q (2+4*t) → B.In q

theorem broken_iff {E V : Type} {n : ℕ} [Fintype E] [Nonempty E]
    (a : Drawing E V n) (R : Finset a.Pos) (e : E) :
    ∀ [_d : DecidableEq a.Pos], a.spoiled R e ↔ a.system.Broken a.canvas.neighbors R e := by
  let canonical : DecidableEq a.Pos := inferInstance
  intro d
  rw [Subsingleton.elim d canonical]
  rfl

namespace Good

theorem touch_height (e : ↥S) (p : h.draw.Pos) (he : h.draw.system.Touch e p) :
    h.draw.level p < e.val.width ∨ ∃ v ∈ e.val.pins, h.draw.level p < v.cap := by
  have lt := h.draw.below p
  unfold Drawing.line at lt
  change p.val.1 = .inl e ∨ ∃ v ∈ parity e.val.pins, p.val.1 = .inr v at he
  rcases he with he|⟨v,hv,he⟩
  · rw [he] at lt
    exact Or.inl lt
  · rw [he] at lt
    have used : h.draw.Used v := ⟨e,hv⟩
    have hp := parity_sub (show v ∈ parity (h.draw.owner v).val.pins from h.draw.in_owner v used)
    have le := ((h.valid _ (h.draw.owner v).property).2.2 v hp).2
    exact Or.inr ⟨v,parity_sub hv,lt.trans_le le⟩

abbrev area (B : Box) := h.draw.canvas.region B

theorem ball_inside {B : Box} (e : ↥S) (pad : Padded B t e.val)
    (p : h.draw.Pos) (he : h.draw.system.Touch e p) :
    ball h.draw.canvas.neighbors p t ⊆ h.area B := by
  intro q hq
  have near : (e.val.pix.move (h.draw.level p)).Near (h.draw.canvas.pix p) 2 :=
    (h.draw.touch_near e p he).move (n := 0) (i := h.draw.level p) (j := h.draw.level p)
      le_rfl le_rfl
  exact mem_filter.mpr ⟨mem_univ _,pad.2 _ (h.touch_height e p he) _
    (near.trans (h.draw.canvas.radius p t q hq))⟩

def alarm (B : Box) (t : ℕ) (R : Finset h.draw.Pos) : Prop :=
  ∃ p ∈ R, ball h.draw.canvas.neighbors p t ⊆ h.area B ∧
    t ≤ (reach h.draw.canvas.neighbors R {p}).card

theorem alert {B : Box} (e : ↥S) (pad : Padded B t e.val) {R : Finset h.draw.Pos}
    (bad : h.draw.spoiled R e) : h.alarm B t R := by
  obtain ⟨p,hp,he,le⟩ := (broken_iff _ _ _).mp bad
  exact ⟨p,hp,h.ball_inside e pad p he,pad.1.trans le⟩

theorem bound {σ : ℝ} (hs : 0 ≤ σ) (B : Box) (t : ℕ) :
    Bound h.draw.canvas.neighbors σ (↑(h.area B))
      ((B.width * B.height * 32 : ℕ) * σ^t) (h.alarm B t) := by
  let A := (h.area B).filter fun p => ball h.draw.canvas.neighbors p t ⊆ h.area B
  have sub (p : h.draw.Pos) (hp : p ∈ A) :
      ↑(ball h.draw.canvas.neighbors p t) ⊆ (↑(h.area B) : Set h.draw.Pos) :=
    coe_subset.mpr (mem_filter.mp hp).2
  apply (stops hs A t sub).mono (Set.Subset.refl _)
  · have le : A.card ≤ B.width * B.height * 32 :=
      (card_le_card (filter_subset _ _)).trans (h.draw.canvas.capacity B)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  · rintro R ⟨p,hp,loc,cost⟩
    exact ⟨p,mem_filter.mpr ⟨loc (ball_base _ _ _),loc⟩,hp,cost⟩

def compatible (R T : Finset h.draw.Pos) (x : State) : Prop :=
  ∀ e : ↥S, ¬ h.draw.spoiled R e → ¬ h.draw.spoiled T e → e.val.eval x = 0

theorem secure {B : Box} {R T : Finset h.draw.Pos} {x : State} (ok : h.compatible R T x)
    (hr : ¬ h.alarm B t R) (ht : ¬ h.alarm B t T)
    (e : Line) (he : e ∈ S) (pad : Padded B t e) : e.eval x = 0 :=
  ok ⟨e,he⟩ (mt (h.alert _ pad) hr) (mt (h.alert _ pad) ht)

end Good
end ArrowTime.Layout
