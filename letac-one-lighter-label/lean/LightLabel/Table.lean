module

public import LightLabel.Basic
public import LightLabel.LetacValues.Offsets

@[expose] public section
noncomputable section
namespace LightLabel
open Finset

/-- A normalized uniform sum, without a symmetry condition. -/
structure Table where
  U : Finset ℤ
  m : ℤ
  t : ℤ
  a : ℝ
  S : Finset ℤ
  b : ℤ → ℝ
  zero : 0 ∈ U
  first : ∀ u ∈ U, 0 ≤ u
  last : m ∈ U
  upper : ∀ u ∈ U, u ≤ m
  n : ℤ
  stop : b n = 1
  beyond : ∀ i, n < i → b i = 0
  integral : IsIntegral ℤ a
  light : 0 < t ∧ t < m ∧ t ∉ U
  wt : 0 < a ∧ a < 1
  bounds : ∀ i, 0 ≤ b i ∧ b i ≤ 1
  support : ∀ i, i ∈ S ↔ 0 < b i
  start : b 0 = 1
  neg : ∀ i, i < 0 → b i = 0
  binary : ∀ n, total U t a b n = 0 ∨ total U t a b n = 1

namespace Table
variable (D : Table)

def symmetric : Prop := ∀ u ∈ D.U, D.m-u ∈ D.U

def dice (hs : D.symmetric) : Dice :=
  ⟨D.U,D.m,D.t,D.a,D.S,D.b,D.zero,D.first,hs,D.light,D.wt,D.bounds,
    D.support,D.start,D.neg,D.binary⟩

def c := total D.U D.t D.a D.b

theorem digits (i : ℤ) : D.c i = 0 ∨ D.c i = 1 := D.binary i

def row (n : ℤ) := ∑ u ∈ D.U, D.b (n-u)

theorem cap (n : ℤ) : row D n + D.a * D.b (n-D.t) ≤ 1 := by
  change total D.U D.t D.a D.b n ≤ 1
  rcases D.binary n with h | h <;> rw [h]; norm_num

theorem capRow (n : ℤ) : row D n ≤ 1 :=
  (le_add_of_nonneg_right (mul_nonneg D.wt.1.le (D.bounds _).1)).trans (cap D n)

theorem term {x : ℤ} (h : x ∈ D.U) (n : ℤ) : D.b (n-x) ≤ row D n :=
  single_le_sum (f := fun u => D.b (n-u)) (fun _ _ => (D.bounds _).1) h

theorem two {x y : ℤ} (hx : x ∈ D.U) (hy : y ∈ D.U) (e : x ≠ y) (n : ℤ) :
    D.b (n-x) + D.b (n-y) ≤ row D n := by
  rw [← sum_pair (f := fun u => D.b (n-u)) e]
  exact sum_le_sum_of_subset_of_nonneg (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption) (fun _ _ _ => (D.bounds _).1)

theorem diff {x y : ℤ} (hx : x ∈ D.U) (hy : y ∈ D.U) (e : x ≠ y) :
    D.b (y-x) = 0 := by
  have h := (two D hx hy e y).trans (capRow D y)
  rw [sub_self, D.start] at h
  linarith [(D.bounds (y-x)).1]

theorem below (i : ℤ) (hi : i < D.t) (hp : 0 < D.b i) : D.b i = 1 := by
  induction i using (measure Int.toNat).wf.induction with
  | h i ih =>
    have h0 : 0 ≤ i := le_of_not_gt fun e => (D.neg i e).not_gt hp
    have hrow : row D i = D.b i := by
      unfold row
      rw [sum_eq_single_of_mem 0 D.zero, sub_zero]
      intro u hu ne
      by_contra e
      have hpos := lt_of_le_of_ne (D.bounds (i-u)).1 (Ne.symm e)
      have hn : 0 ≤ i-u := le_of_not_gt fun f => (D.neg _ f).not_gt hpos
      have hu0 := D.first u hu
      have he := ih (i-u) (show (i-u).toNat < i.toNat by omega) (by omega) hpos
      have bad := (two D hu D.zero ne i).trans (capRow D i)
      rw [he,sub_zero] at bad
      linarith
    have h := D.binary i
    unfold total at h
    rw [show (∑ u ∈ D.U, D.b (i-u)) = D.b i from hrow, D.neg (i-D.t) (by omega),mul_zero,add_zero] at h
    exact h.resolve_left hp.ne'

theorem middle : D.b D.t = 1-D.a := by
  have e : row D D.t = D.b D.t := by
    unfold row
    rw [sum_eq_single_of_mem 0 D.zero, sub_zero]
    intro u hu ne
    by_contra h
    have hu0 := D.first u hu
    have eq := below D (D.t-u) (by omega) (lt_of_le_of_ne (D.bounds _).1 (Ne.symm h))
    have a := term D hu D.t
    have c := cap D D.t
    rw [sub_self,D.start] at c
    linarith [D.wt.1]
  have h := D.binary D.t
  change row D D.t + _ = 0 ∨ row D D.t + _ = 1 at h
  rw [e,sub_self,D.start] at h
  rcases h with h | h <;> linarith [(D.bounds D.t).1,D.wt.1]

theorem rowAt {y : ℤ} (hy : y ∈ D.U) (ny : 0 < y) : row D (D.t+y) = 1 := by
  have zy := diff D D.zero hy ny.ne
  rw [sub_zero] at zy
  have b := term D hy (D.t+y)
  rw [add_sub_cancel_right,middle] at b
  have h := D.binary (D.t+y)
  unfold total at h
  rw [add_sub_cancel_left,zy,mul_zero,add_zero] at h
  exact h.resolve_left (by change row D _ ≠ 0; linarith [D.wt.2])


theorem missing {u : ℤ} (hu : u ∈ D.U) : D.b (u-D.t) = 0 := by
  have h := D.term hu u
  rw [sub_self,D.start] at h
  have hh := D.cap u
  have : D.a * D.b (u-D.t) ≤ 0 := by linarith
  exact le_antisymm (nonpos_of_mul_nonpos_right this D.wt.1) (D.bounds _).1

theorem offCenter : D.t ≠ D.m-D.t := by
  intro e
  have h := D.missing D.last
  rw [← e,D.middle] at h
  linarith [D.wt.2]

theorem startNonnegative : 0 ≤ D.n := by
  by_contra! h
  have z := D.neg _ h
  rw [D.stop] at z
  exact one_ne_zero z

end Table
end LightLabel
