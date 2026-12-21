module

public import DiceCrossing.Down

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls PowerSeries
variable {A B : Die} {i j f n : ℕ}

def entry (A : Die) (n : ℕ) :=
  if base A+n ∈ A.labels then A.weight (base A+n) else 0

def hits (A B : Die) (n : ℕ) :=
  (mixed A B ((n:ℤ)+(base A+base B))).Nonempty

theorem entry_hit {x : ℝ} (hx : x ≠ 0) :
    entry A i = x ↔ base A+i ∈ A.labels ∧ A.weight (base A+i) = x := by
  unfold entry; split <;> simp_all [Ne.symm hx]

theorem entry_member (h : entry A i ≠ 0) : base A+i ∈ A.labels :=
  ((entry_hit h).mp rfl).1

theorem entry_first (t : Hand A) : entry A t.f = t.a :=
  (entry_hit t.small.1.ne').mpr (bit_one.mp t.first)

theorem entry_second (t : Hand A) : entry A t.p = t.u :=
  (entry_hit t.other.1.ne').mpr (bit_one.mp t.second)

theorem entry_base (t : Hand A) : entry A 0 = 1 :=
  (entry_hit one_ne_zero).mpr (by rw [Nat.cast_zero,add_zero]; exact ⟨min'_mem ..,t.left⟩)

theorem found (h : Letac.uniform A B) (hi : entry A i ≠ 0) (hj : entry B j ≠ 0)
    (hl : entry A i ≠ 1 ∨ entry B j ≠ 1) (e : i+j=n) : hits A B n := by
  obtain ⟨hx,ex⟩ := (entry_hit hi).mp rfl
  obtain ⟨hy,ey⟩ := (entry_hit hj).mp rfl
  refine ⟨(base A+i,base B+j),mem_filter.mpr ⟨mem_pairs.mpr ⟨hx,hy,by omega⟩,?_⟩⟩
  rcases hl with hl|hl
  · left; by_contra hn; exact hl (ex.symm.trans (h.unit hx hn))
  right; by_contra hn; exact hl (ey.symm.trans (h.swap.unit hy hn))

theorem hits.nonempty (hh : hits A B i) : (pile A B i).Nonempty := by
  obtain ⟨v,hv⟩ := hh
  exact ⟨v,(mem_filter.mp hv).1⟩

theorem hits.no_pair (hh : hits A B n) (h : Letac.uniform A B) (hi : entry A i = 1)
    (hj : entry B j = 1) (e : i+j=n) : False := by
  obtain ⟨hx,ex⟩ := (entry_hit one_ne_zero).mp hi
  obtain ⟨hy,ey⟩ := (entry_hit one_ne_zero).mp hj
  have hm : (base A+i,base B+j) ∈ pairs A B ((n:ℤ)+(base A+base B)) :=
    mem_pairs.mpr ⟨hx,hy,by omega⟩
  rw [← h.all_mixed hh] at hm
  exact (mem_filter.mp hm).2.elim (fun hl => (h.fraction hl).2.ne ex)
    (fun hl => (h.swap.fraction hl).2.ne ey)

def full (A B : Die) (f n : ℕ) := ∀ j : ℕ, 0 < j → j ≤ n → hits A B (j*f)

theorem full.options (hg : full A B f n) (h : Letac.uniform A B)
    (t : Hand A) (s : Hand B) (hj : 0 < j) (hn : j ≤ n) :
    (entry A (j*f) = 0 ∨ entry A (j*f) = t.a ∨ entry A (j*f) = t.u) ∧
    (entry B (j*f) = 0 ∨ entry B (j*f) = s.a ∨ entry B (j*f) = s.u) := by
  have r := hg j hj hn
  constructor
  · by_cases e : entry A (j*f) = 0
    · exact .inl e
    obtain ⟨hx,ex⟩ := (entry_hit e).mp rfl
    have ne := fun eq => r.no_pair h eq (entry_base s) (Nat.add_zero _)
    exact .inr ((t.all _ hx).resolve_left (fun he => ne (ex.symm.trans he)) |>.imp
      (ex.symm.trans ·) (ex.symm.trans ·))
  by_cases e : entry B (j*f) = 0
  · exact .inl e
  obtain ⟨hx,ex⟩ := (entry_hit e).mp rfl
  have ne := fun eq => r.no_pair h (entry_base t) eq (Nat.zero_add _)
  exact .inr ((s.all _ hx).resolve_left (fun he => ne (ex.symm.trans he)) |>.imp
    (ex.symm.trans ·) (ex.symm.trans ·))

end DiceCrossing
