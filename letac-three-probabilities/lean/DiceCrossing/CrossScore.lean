module

public import DiceCrossing.Rows

@[expose] public section
namespace DiceCrossing.Cross
open Letac Letac.Rolls Finset

abbrev Row := List ℕ
abbrev Roll := ℤ × ℤ

noncomputable def types (f : Roll → ℕ) (S : Finset Roll) : Row :=
  (S.toList.map f).mergeSort (fun x y ↦ decide (x ≤ y))

theorem types_perm (f : Roll → ℕ) (S : Finset Roll) :
    List.Perm (types f S) (S.toList.map f) := List.mergeSort_perm _ _

theorem mem_types {f : Roll → ℕ} {S : Finset Roll} {i : ℕ} :
    i ∈ types f S ↔ ∃ p ∈ S, f p=i := by
  rw [(types_perm f S).mem_iff]
  simp only [List.mem_map,mem_toList]

theorem sum_types {M : Type} [AddCommMonoid M] (g : ℕ → M) (f : Roll → ℕ) (S : Finset Roll) :
    ((types f S).map g).sum = ∑ p ∈ S, g (f p) := by
  rw [((types_perm f S).map _).sum_eq,List.map_map,sum_map_toList]
  rfl

open List

structure Score where
  single : ℕ → ℤ
  pair : ℕ → ℕ → ℤ
  symm : ∀ i j, pair i j = pair j i

namespace Score
variable (w : Score) {r s : Row}

def margin (i : ℕ) (r : Row) := w.single i + (r.map (w.pair i)).sum

def total : Row → ℤ
  | [] => 0
  | i::r => w.margin i r + total r

theorem margin_cons (i j : ℕ) (r : Row) :
    w.margin i (j::r) = w.margin i r + w.pair i j := by
  simp only [margin,List.map_cons,List.sum_cons]
  omega

theorem margin_perm (i : ℕ) (h : r.Perm s) : w.margin i r = w.margin i s := by
  rw [margin,margin,(h.map _).sum_eq]

theorem total_perm (h : r.Perm s) : w.total r = w.total s := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [total,total,w.margin_perm _ h,ih]
  | swap i j r =>
    simp only [total,margin_cons,w.symm i j]
    omega
  | trans _ _ h h' => exact h.trans h'

def bound (r : Row) : Prop := w.total r ≤ 0 ∧
  ∀ i, 2 ≤ r.count i → w.margin i r ≤ 0 ∧ ∀ j, 2 ≤ r.count j → w.pair i j ≤ 0

def check (r : Row) : Bool :=
  decide (w.total r ≤ 0) && r.all (fun i ↦ decide (r.count i < 2) ||
    (decide (w.margin i r ≤ 0) && r.all (fun j ↦ decide (r.count j < 2) || decide (w.pair i j ≤ 0))))

theorem of_check (h : w.check r = true) : w.bound r := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,all_eq_true,Bool.or_eq_true] at h
  refine ⟨h.1,fun i hi ↦ ?_⟩
  have hm := (h.2 i (count_pos_iff.mp (by omega))).resolve_left (by omega)
  exact ⟨hm.1,fun j hj ↦ (hm.2 j (count_pos_iff.mp (by omega))).resolve_left (by omega)⟩

theorem of_perm (h : r.Perm s) (hs : w.bound s) : w.bound r := by
  simp only [bound,w.total_perm h,fun i ↦ w.margin_perm i h,h.count_eq]
  exact hs

theorem extra {i : ℕ} (hi : 2 ≤ r.count i) (h : w.bound r) : w.bound (i::r) := by
  refine ⟨?_,fun j hj ↦ ?_⟩
  · rw [total]
    exact add_nonpos (h.2 _ hi).1 h.1
  have keep (x : ℕ) (hx : 2 ≤ (i::r).count x) : 2 ≤ r.count x := by
    by_cases he : i=x
    · rwa [← he]
    simpa [count_cons,he] using hx
  have hm := h.2 j (keep j hj)
  rw [margin_cons]
  exact ⟨add_nonpos hm.1 (hm.2 i hi),fun k hk ↦ hm.2 k (keep k hk)⟩

end Score

end DiceCrossing.Cross
