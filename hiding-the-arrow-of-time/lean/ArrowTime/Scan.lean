module
public import ArrowTime.Rays
@[expose] public section

/-! A sequence of local parity equations computes a running sum.
Only the two neighboring carries and a single inlet can occur in a row. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout

def valList (x : State) (l : List Pin) := (l.map x).sum

structure Scan where
  ray : Ray
  lane : Layer
  width : ℕ
  last : ℕ
  inlet : ℕ → List Pin
  carryPin : ℕ → Pin
  label : Bit := 0

namespace Scan
variable (s : Scan)

def edge (i : ℕ) := if 0 < i ∧ i ≤ s.last then [s.carryPin i] else []
def row (i : ℕ) : Line :=
  ⟨s.ray.atPos i,s.lane,s.width,s.edge i ++ s.inlet i ++ s.edge (i+1),
    if i = 0 then s.label else 0⟩
def net := (range (s.last+1)).image s.row
def signal (x : State) (i : ℕ) := valList x (s.inlet i)
def flow (x : State) (i : ℕ) := valList x (s.edge i)
def partialSum (x : State) (i : ℕ) := ∑ j ∈ range i, s.signal x j

theorem strip : Strip s.ray (s.last+1) s.width s.row := fun _ _ => ⟨rfl,rfl⟩

theorem parity_eq (x : State) (i : ℕ) :
    (s.row i).eval x = 0 ↔
      s.flow x (i+1) = ((if i = 0 then s.label else 0) + s.flow x i) + s.signal x i := by
  simp only [Line.eval,row,List.map_append,List.sum_append,flow,signal,valList,← add_assoc]
  generalize (if i = 0 then s.label else 0) + _ + _ = b
  constructor
  · intro h
    exact add_left_cancel (h.trans (bit_dbl b).symm)
  · intro h
    rw [h,bit_dbl]

theorem partial_succ (x : State) (i : ℕ) :
    s.partialSum x (i+1) = s.partialSum x i + s.signal x i := sum_range_succ _ _

theorem induction_rule (x : State) :
    Solves s.net x ↔ ∀ i, 0 < i → i ≤ s.last+1 →
      s.flow x i = s.label + s.partialSum x i := by
  have step (i : ℕ)
      (prev : 0 < i → s.flow x i = s.label + s.partialSum x i) :
      (s.row i).eval x = 0 ↔ s.flow x (i+1) = s.label + s.partialSum x (i+1) := by
    rw [s.parity_eq,s.partial_succ,← add_assoc]
    by_cases e : i = 0
    · subst i
      simp [flow,valList,edge,partialSum]
    · rw [ite_eq_right e,zero_add,prev (Nat.pos_of_ne_zero e)]
  constructor
  · intro ok i
    induction i with
    | zero => omega
    | succ i ih =>
      intro _ hi
      exact (step i (fun hp => ih hp (by omega))).mp
        (ok _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))
  · intro eq e he
    obtain ⟨i,h,rfl⟩ := mem_image.mp he
    have le := mem_range.mp h
    exact (step i (fun hp => eq i hp le.le)).mpr (eq _ (by omega) le)

theorem force {x : State} (ok : Solves s.net x) :
    s.partialSum x (s.last+1) = s.label := by
  have eq := (s.induction_rule x).mp ok _ (Nat.succ_pos _) le_rfl
  have out : s.flow x (s.last+1) = 0 := by simp [flow,valList,edge]
  exact add_left_cancel (eq.symm.trans (out.trans (bit_dbl _).symm))

theorem extend {x : State} (balance : s.partialSum x (s.last+1) = s.label)
    (carry : ∀ i, 0 < i → i ≤ s.last →
      x (s.carryPin i) = s.label + s.partialSum x i) :
    Solves s.net x := by
  apply (s.induction_rule x).mpr
  intro i hi le
  by_cases h : i ≤ s.last
  · simp [flow,edge,valList,hi,h,carry i hi h]
  · rw [show i = s.last+1 by omega,balance,bit_dbl]
    simp [flow,valList,edge]

theorem legal_rows {B : Box} {h t u : ℕ} (ht : 0 < t) (le : t ≤ u)
    (eq : s.width = t) (room : ∀ i ≤ s.last, Room B t u (s.ray.atPos i))
    (length : ∀ i ≤ s.last, (s.inlet i).length ≤ 1)
    (pins : ∀ i ≤ s.last, ∀ p ∈ s.inlet i, p.pix = s.ray.atPos i ∧
      t ≤ p.cap ∧ p.cap ≤ u ∧ p.rank ≤ h)
    (acc : ∀ i, 0 < i → i ≤ s.last → (s.carryPin i).pix = s.ray.atPos i ∧
      (s.carryPin i).cap = t ∧ (s.carryPin i).rank = h) :
    ∀ e ∈ s.net, Legal B h t e := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have li := Nat.le_of_lt_succ (mem_range.mp hi)
  have len (j : ℕ) : (s.edge j).length ≤ 1 := by unfold edge; split <;> simp
  apply legal ht le eq (room i li)
  · simp only [row,List.length_append]
    have := length i li
    have := len i
    have := len (i+1)
    omega
  intro p hp
  simp only [row,List.mem_append] at hp
  rcases hp with (hp|hp)|hp
  · unfold edge at hp
    split at hp
    · rename_i a
      rw [List.mem_singleton.mp hp]
      obtain ⟨e₁,e₂,e₃⟩ := acc i a.1 a.2
      exact ⟨e₁.symm ▸ Pixel.near_self _ _,e₂.ge,e₂.trans_le le,e₃.le⟩
    · contradiction
  · obtain ⟨e₁,hp⟩ := pins i li p hp
    exact ⟨by rw [e₁]; exact Pixel.near_self _ _,hp⟩
  · unfold edge at hp
    split at hp
    · rename_i a
      rw [List.mem_singleton.mp hp]
      obtain ⟨e₁,e₂,e₃⟩ := acc (i+1) a.1 a.2
      exact ⟨by rw [e₁]; exact s.ray.near i,e₂.ge,e₂.trans_le le,e₃.le⟩
    · contradiction

end Scan
end ArrowTime.Layout
