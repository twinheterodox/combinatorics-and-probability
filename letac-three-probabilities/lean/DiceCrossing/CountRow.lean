module

public import DiceCrossing.MeasureRow

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls PowerSeries
variable {A B : Die}

namespace Deal
variable (d : Deal A B)

theorem tally (s : List ℕ) (i : ℕ) :
    (s.count i : ℝ) = (s.map fun j => if j=i then (1:ℝ) else 0).sum := by
  induction s with
  | nil => simp
  | cons j s ih =>
    by_cases e : j = i <;> simp [e,ih,add_comm]

theorem read_num (n x y : ℕ) (hx : x<3) (hy : y<3) :
    ((d.tags (n+(base A+base B))).count (3*x+y) : ℚ) =
      cell A B (d.t.val x) (d.s.val y) n := by
  apply Rat.cast_injective (α:=ℝ)
  rw [Rat.cast_natCast,tally,tags,Cross.sum_types,cell_cast]
  apply sum_congr rfl
  rintro ⟨i,j⟩ m
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp m
  have ha := d.s.kind_lt j
  have e : d.colors.tag (i,j) = 3*x+y ↔ d.t.kind i = x ∧ d.s.kind j = y := by
    simp only [colors]
    omega
  simp only [e,d.t.kind_eq hi x hx,d.s.kind_eq hj y hy]
  split_ifs <;> simp_all

def units (n : ℕ) := (d.tags (n+(base A+base B))).count 0

theorem read_units (n : ℕ) : (d.units n : ℚ) = cell A B 1 1 n :=
  d.read_num n 0 0 (by decide) (by decide)

theorem read_i (n : ℕ) : ((d.lineAt n).i : ℚ) =
    cell A B d.t.a 1 n :=
  d.read_num n 1 0 (by decide) (by decide)

theorem read_j (n : ℕ) : ((d.lineAt n).j : ℚ) =
    cell A B 1 d.s.a n :=
  d.read_num n 0 1 (by decide) (by decide)

theorem read_r (n : ℕ) : ((d.lineAt n).r : ℚ) =
    cell A B d.t.u 1 n :=
  d.read_num n 2 0 (by decide) (by decide)

theorem read_y (n : ℕ) : ((d.lineAt n).y : ℚ) =
    cell A B 1 d.s.u n :=
  d.read_num n 0 2 (by decide) (by decide)

theorem read_k (n : ℕ) : ((d.lineAt n).k : ℚ) =
    cell A B d.t.a d.s.a n :=
  d.read_num n 1 1 (by decide) (by decide)

theorem read_l (n : ℕ) : ((d.lineAt n).l : ℚ) =
    cell A B d.t.u d.s.a n :=
  d.read_num n 2 1 (by decide) (by decide)

theorem read_g (n : ℕ) : ((d.lineAt n).g : ℚ) =
    cell A B d.t.a d.s.u n :=
  d.read_num n 1 2 (by decide) (by decide)

theorem read_z (n : ℕ) : ((d.lineAt n).z : ℚ) =
    cell A B d.t.u d.s.u n :=
  d.read_num n 2 2 (by decide) (by decide)

def blank : Row := ⟨0,0,0,0,0,0,0,0⟩

theorem live {n : ℕ} (hn : d.lineAt n ≠ blank) :
    (pile A B n).Nonempty ∧ 0 ∉ d.tags (n+(base A+base B)) := by
  constructor
  · by_contra h
    have e := not_nonempty_iff_eq_empty.mp h
    apply hn
    change record (Cross.types d.colors.tag (pile A B n)) = blank
    rw [e]
    simp [Cross.types,record,blank]
  intro h
  apply hn
  rw [lineAt,d.unit_tags h]
  rfl

theorem belongs {rs : List Row} (h : Cross.Listed d.colors (codes rs)) {n : ℕ}
    (hn : d.lineAt n ≠ blank) : d.lineAt n ∈ rs := by
  have e := h (d.live hn).1
  change d.tags (n+(base A+base B)) ∈ _ at e
  rcases List.mem_cons.mp e with he | he
  · exact ((d.live hn).2 (by rw [he]; simp)).elim
  obtain ⟨w,m,hw⟩ := List.mem_map.mp he
  rwa [lineAt,←hw,w.record_code]

theorem validAt (four : few A B) {n : ℕ} (hn : d.lineAt n ≠ blank) :
    (d.lineAt n).Valid d.t.a d.t.u d.s.u :=
  d.actual four (d.live hn).1 (d.live hn).2

theorem binary (n : ℕ) : d.units n ≤ 1 := by
  unfold units
  by_cases h : 0 ∈ d.tags (n+(base A+base B))
  · rw [d.unit_tags h]; decide
  rw [List.count_eq_zero_of_not_mem h]; decide

theorem no_unit {n : ℕ} (h : d.lineAt n ≠ blank) : d.units n = 0 :=
  List.count_eq_zero_of_not_mem (d.live h).2

end Deal
end DiceCrossing
