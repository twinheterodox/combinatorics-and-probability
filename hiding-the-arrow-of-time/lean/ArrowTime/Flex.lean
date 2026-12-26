module
public import ArrowTime.Resolve
@[expose] public section

/-! Assemble small-view assignments inside disjoint squares. A parent
writes only fresh variables, leaving the child port values in place. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout
variable {I J : Type} [Fintype I] {k l h m d : ℕ}

def Pin.rank (p : Pin) := p.name.unpair.1

structure Inside (P : Panel k) (h : ℕ) : Prop where
  site : ∀ e ∈ P.net, P.box.In e.pix
  pins : ∀ e ∈ P.net, ∀ p ∈ e.pins, P.box.In p.pix ∧ p.rank ≤ h
  tip : ∀ j, P.box.In (P.port j).pix ∧ (P.port j).rank = h

def Flex (P : Panel k) (m : ℕ) : Prop :=
  ∀ T ⊆ P.net, ∀ u, T.card < m ∨ u = 0 → ∃ x, readPort P x = u ∧ Solves T x

theorem Line.agree {e : Line} {x y : State} (h : ∀ p ∈ e.pins, x p = y p) :
    e.eval x = e.eval y := by
  unfold eval
  rw [List.map_congr_left h]

variable {C : I → Panel l} {B : Box}

def glue (C : I → Panel l) (x : I → State) : State :=
  fun p => if a : ∃ i, (C i).box.In p.pix then x a.choose p else 0

theorem glue_at (x : I → State) (dis : Nest B C) (i : I) (p : Pin)
    (hp : (C i).box.In p.pix) : glue C x p = x i p := by
  have a : ∃ j, (C j).box.In p.pix := ⟨i,hp⟩
  rw [glue,dite_eq_left a,dis.2 _ i p.pix a.choose_spec hp]

def load (C : I → Panel l) (T : Net) (i : I) := (T ∩ (C i).net).card

theorem load_le (T : Net) (dis : Nest B C) (ins : ∀ i, Inside (C i) h) :
    ∑ i, load C T i ≤ T.card := by
  let W : I → Net := fun i => T ∩ (C i).net
  have sep : Set.PairwiseDisjoint (↑(univ : Finset I)) W := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun e hi hj => ne (dis.2 i j e.pix
      ((ins i).site _ (mem_inter.mp hi).2) ((ins j).site _ (mem_inter.mp hj).2))
  change ∑ i, (W i).card ≤ _
  rw [← card_biUnion sep]
  apply card_le_card
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  exact (mem_inter.mp hi).1

theorem assemble (T : Net) (v : I × Fin l → Bit)
    (dis : Nest B C) (ins : ∀ i, Inside (C i) h)
    (child : ∀ i, Flex (C i) m) (zero : ∀ i, m ≤ load C T i → ∀ j, v (i,j) = 0) :
    ∃ x, readArray C x = v ∧ ∀ y : State, (∀ p : Pin, p.rank ≤ h → y p = x p) →
      ∀ i, Solves (T ∩ (C i).net) y := by
  have useChild (i : I) := child i (T ∩ (C i).net) inter_subset_right (fun j => v (i,j))
    (or_iff_not_imp_left.mpr fun hi => funext (zero i (Nat.le_of_not_gt hi)))
  choose x ports ok using useChild
  refine ⟨glue C x,?_,?_⟩
  · funext ⟨i,j⟩
    exact (glue_at x dis i _ ((ins i).tip j).1).trans (congrFun (ports i) j)
  · intro y low i e he
    refine Eq.trans (Line.agree ?_) (ok i e he)
    intro p hp
    have pin := (ins i).pins e (mem_inter.mp he).2 p hp
    exact (low p pin.2).trans (glue_at x dis i p pin.1)

theorem flex_step (P : Panel k) (C : I → Panel l) (N : Net)
    {A : Matrix J (I × Fin l) Bit} {f : Fin k ↪ J} (bank : Bank.Good A f d)
    (dis : Nest P.box C) (ins : ∀ i, Inside (C i) h)
    (cover : P.net ⊆ N ∪ univ.biUnion fun i => (C i).net)
    (extend : ∀ x u, A.mulVec (readArray C x) = Bank.pad f u →
      ∃ y, readPort P y = u ∧ Solves N y ∧ ∀ p : Pin, p.rank ≤ h → y p = x p)
    (child : ∀ i, Flex (C i) m) : Flex P ((Fintype.card I + 1 - (d+2))*m) := by
  intro T sub u small
  have arr : ∃ v : I × Fin l → Bit, (∀ i, m ≤ load C T i → ∀ j, v (i,j) = 0) ∧
      A.mulVec v = Bank.pad f u := by
    rcases small with lt|rfl
    · exact bank.hide _ _ ((load_le T dis ins).trans_lt lt) u
    · refine ⟨0,fun _ _ _ => rfl,?_⟩
      rw [Matrix.mulVec_zero]
      funext j
      by_cases a : ∃ i, f i = j
      · obtain ⟨i,rfl⟩ := a
        rw [Bank.pad_read]; rfl
      · simp [Bank.pad,Function.extend_apply' _ _ _ a]
  obtain ⟨v,hv,eq⟩ := arr
  obtain ⟨x,read,agree⟩ := assemble T v dis ins child hv
  obtain ⟨y,tip,own,low⟩ := extend x u (by rwa [read])
  refine ⟨y,tip,?_⟩
  intro e he
  rcases mem_union.mp (cover (sub he)) with e₁|e₂
  · exact own _ e₁
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp e₂
  exact agree y low i e (mem_inter.mpr ⟨he,hi⟩)

end ArrowTime.Layout
