module
public import ArrowTime.Zone
public import ArrowTime.Branch
@[expose] public section

/-! A block keeps its decoding guarantee when placed inside a larger drawing.
Its local alarm and sufficiently many child failures are the only charges. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout
open Clusters
variable {I J : Type} [Fintype I] {k l t a m : ℕ} {σ b c : ℝ}

structure Panel (k : ℕ) where
  box : Box
  net : Net
  port : Fin k → Pin

def Solves (S : Net) (x : State) : Prop := ∀ e ∈ S, e.eval x = 0

def readPort (P : Panel k) (x : State) : Bank.Word k := fun i => x (P.port i)

def readArray (C : I → Panel l) (x : State) (j : I × Fin l) := readPort (C j.1) x j.2

def Resolves (P : Panel k) (σ b : ℝ) : Prop :=
  ∀ {S : Net} [Nonempty ↥S] (h : Good S), P.net ⊆ S →
    ∃ bad, Bound h.draw.canvas.neighbors σ ↑(h.area P.box) b bad ∧
      ∀ R T x, h.compatible R T x → ¬ bad R → ¬ bad T → readPort P x = 0

def Nest (B : Box) (C : I → Panel l) : Prop :=
  (∀ i p, (C i).box.In p → B.In p) ∧
  ∀ i j p, (C i).box.In p → (C j).box.In p → i = j

def levy (B : Box) (σ : ℝ) (t : ℕ) := ((B.width * B.height * 32 : ℕ) : ℝ) * σ^t

theorem resolve_base (P : Panel k) (hs : 0 ≤ σ) (pay : levy P.box σ t ≤ b)
    (pad : ∀ e ∈ P.net, Padded P.box t e)
    (force : ∀ x, Solves P.net x → readPort P x = 0) : Resolves P σ b := by
  intro S _ h sub
  refine ⟨_,(h.bound hs P.box t).mono (Set.Subset.refl _) pay (fun _ => id),?_⟩
  intro R T x ok hr ht
  exact force x fun e he => h.secure ok hr ht _ (sub he) (pad e he)

theorem resolve_step (P : Panel k) (C : I → Panel l) (N : Net)
    {A : Matrix J (I × Fin l) Bit} {f : Fin k ↪ J} (bank : Bank.Good A f (2*a))
    (hs : 0 ≤ σ) (hb : 0 ≤ b)
    (pay : levy P.box σ t + 2^Fintype.card I * b^a ≤ c)
    (nest : Nest P.box C) (own : N ⊆ P.net) (sub : ∀ i, (C i).net ⊆ P.net)
    (pad : ∀ e ∈ N, Padded P.box t e)
    (force : ∀ x, Solves N x → A.mulVec (readArray C x) = Bank.pad f (readPort P x))
    (child : ∀ i, Resolves (C i) σ b) : Resolves P σ c := by
  intro S _ h incl
  choose bad charge dec using fun i => child i h ((sub i).trans incl)
  let V (i : I) : Set h.draw.Pos := ↑(h.area (C i).box)
  have dis : Set.PairwiseDisjoint (↑(univ : Finset I)) V := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun p hp hq =>
      ne (nest.2 i j (h.draw.canvas.pix p) (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  have inc (i : I) (_hi : i ∈ univ) : V i ⊆ (↑(h.area P.box) : Set h.draw.Pos) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,nest.1 i _ (mem_filter.mp hp).2⟩
  have count := threshold V bad hs hb univ a dis inc (fun i _ => charge i)
  rw [card_univ] at count
  have both := (h.bound hs P.box t).or count hs
  refine ⟨_,both.mono (Set.Subset.refl _) pay (fun _ => id),?_⟩
  intro R T x ok hr ht
  obtain ⟨r,u⟩ := not_or.mp hr
  obtain ⟨s,v⟩ := not_or.mp ht
  have eq := force x fun e he => h.secure ok r s _ (incl (own he)) (pad e he)
  let D (Y : Finset h.draw.Pos) := univ.filter fun i => bad i Y
  have small : (D R ∪ D T).card ≤ 2*a := by
    apply (card_union_le _ _).trans
    exact (Nat.add_le_add (not_le.mp u).le (not_le.mp v).le).trans_eq (two_mul _).symm
  apply bank.detect _ small _ _ _ eq
  intro i hi j
  have no : ¬ bad i R ∧ ¬ bad i T := by simpa [D] using hi
  exact congrFun (dec i R T x ok no.1 no.2) j

end ArrowTime.Layout
