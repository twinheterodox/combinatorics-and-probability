module
public import ArrowTime.Placed
@[expose] public section

/-! Tile a square by equal child cells. Each cell leaves a corridor
above and to the left. An outer border absorbs the padding. -/
noncomputable section
open Finset
namespace ArrowTime.Layout

abbrev Grid (n : ℕ) := Fin n × Fin n
abbrev Leads (n l : ℕ) := Grid n × Fin l

def square (p : Pixel) (s : ℕ) : Box := ⟨p,s,s⟩

def spread {I : Type} [Fintype I] (u : ℕ) (i : I) :=
  (Fintype.equivFin I i).val * u

theorem scaled {i j s : ℕ} (h : i < j) : i*s + s ≤ j*s := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right s h

theorem separate {i j s : ℕ} (a : i*s < j*s+s) (b : j*s < i*s+s) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (b.not_ge (scaled h)).elim
  · exact h
  · exact (a.not_ge (scaled h)).elim

theorem spread_sep {I : Type} [Fintype I] (u : ℕ) : ApartAt u (spread (I := I) u) := by
  intro i j a b
  exact (Fintype.equivFin I).injective (Fin.ext (separate a b))

theorem spread_lt {I : Type} [Fintype I] (u : ℕ) (i : I) :
    spread u i + u ≤ Fintype.card I * u := scaled (Fintype.equivFin I i).isLt

def spaced {I : Type} [Fintype I] {u : ℕ} (p : 0 < u) : I ↪ ℕ :=
  ⟨spread u,fun i j eq => spread_sep u i j (by omega) (by omega)⟩

structure Cells (n : ℕ) where
  origin : Pixel
  s : ℕ
  gap : ℕ

namespace Cells
variable {n l h t : ℕ} (a : Cells n)

def pitch := a.gap + a.s
def size := n*a.pitch + a.gap
def box := square a.origin a.size
def start (c : ℕ) (i : Fin n) := c + i.val*a.pitch
def cell (i : Grid n) : Pixel := ⟨a.start a.origin.x i.1,a.start a.origin.y i.2⟩
def base (i : Grid n) := (a.cell i).move a.gap
def child (i : Grid n) := square (a.base i) a.s

def Band (c : ℕ) (i : Fin n) (z : ℕ) := a.start c i ≤ z ∧ z < a.start c i + a.pitch

theorem limits (c : ℕ) (i : Fin n) :
    c ≤ a.start c i ∧ a.start c i+a.pitch ≤ c+n*a.pitch :=
  ⟨Nat.le_add_right _ _,by rw [start,add_assoc]; exact Nat.add_le_add_left (scaled i.isLt) _⟩

theorem unique {c z : ℕ} {i j : Fin n} (u : a.Band c i z) (v : a.Band c j z) :
    i = j := by
  unfold Band start at u v
  exact Fin.ext (separate (s := a.pitch) (by omega) (by omega))

theorem bands {i : Grid n} {p : Pixel} (b : (a.child i).In p) :
    a.Band a.origin.x i.1 p.x ∧ a.Band a.origin.y i.2 p.y := by
  simp only [child,square,Box.In,base,cell,Pixel.move,Band,pitch] at *
  omega

theorem sub {i : Grid n} {p : Pixel} (b : (a.child i).In p) : a.box.In p := by
  obtain ⟨x,y⟩ := a.bands b
  have hx := a.limits a.origin.x i.1
  have hy := a.limits a.origin.y i.2
  simp only [box,square,Box.In,Band,size] at *
  omega

theorem nest {C : Grid n → Panel l} (bc : ∀ i, (C i).box = a.child i) :
    Nest a.box C := by
  constructor
  · intro i p hp
    rw [bc] at hp
    exact a.sub hp
  · intro i j p u v
    rw [bc] at u v
    exact Prod.ext (a.unique (a.bands u).1 (a.bands v).1)
      (a.unique (a.bands u).2 (a.bands v).2)

end Cells
end ArrowTime.Layout
