module

public import DiceCrossing.LetacValues.Basis

@[expose] public section
noncomputable section
namespace Letac.Golden
open Finset
variable {A B : Die} {x y z : ℤ} {a b c : ℝ} {m n : ℤ} {S : Finset ℤ}

/-- Number of incoming labels with the specified weight. -/
def copies (B : Die) (S : Finset ℤ) (a : ℝ) : ℤ :=
  (S.filter fun y ↦ B.weight y=a).card

theorem nonneg (B : Die) (S : Finset ℤ) (a : ℝ) : 0 ≤ copies B S a :=
  Int.natCast_nonneg _

theorem counted (hy : y ∈ S) (he : B.weight y=a) : 1 ≤ copies B S a := by
  have := card_pos.mpr (show (S.filter fun i ↦ B.weight i=a).Nonempty from
    ⟨y,mem_filter.mpr ⟨hy,he⟩⟩)
  unfold copies
  omega

theorem twice (hy : y ∈ S) (hz : z ∈ S) (hn : y ≠ z) (he : B.weight y=a)
    (hf : B.weight z=a) : 2 ≤ copies B S a := by
  have ht : 1 < (S.filter fun i ↦ B.weight i=a).card :=
    one_lt_card_iff.mpr ⟨y,z,mem_filter.mpr ⟨hy,he⟩,mem_filter.mpr ⟨hz,hf⟩,hn⟩
  unfold copies
  omega

theorem exists_of_pos (h : 0 < copies B S a) : ∃ y ∈ S, B.weight y=a := by
  unfold copies at h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (S.filter fun y ↦ B.weight y=a).card by omega)
  exact ⟨i,mem_filter.mp hi⟩

def fst (B : Die) (S : Finset ℤ) (a c : ℝ) (m : ℤ) :=
  copies B S a + m * copies B S c

theorem Data.measure (h : Data A B x a b c m n) (hs : S ⊆ B.light) :
    ∑ y ∈ S, B.weight y = (fst B S a c m : ℝ)*a + (fst B S b c n : ℝ)*b := by
  have f (d : ℝ) : ∑ y ∈ S, (if B.weight y=d then d else 0) = (copies B S d : ℝ)*d := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,copies]
    push_cast
    rfl
  have e : ∑ y ∈ S, B.weight y = (∑ y ∈ S, if B.weight y=a then a else 0) +
      (∑ y ∈ S, if B.weight y=b then b else 0) + (∑ y ∈ S, if B.weight y=c then c else 0) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro y hy
    rcases h.cases (hs hy) with he|he|he
    · simp [he,h.ab,h.ac]
    · simp [he,h.ab.symm,h.bc]
    · simp [he,h.ac.symm,h.bc.symm]
  rw [e,f,f,f]
  unfold fst
  push_cast
  conv_lhs => rhs;rhs;rw [h.coords]
  ring

/-- Coordinates u and v are read directly from one row of weight a. -/
structure Table (A B : Die) (x : ℤ) (a b c : ℝ) (m n u v : ℤ) : Prop
    extends Data A B x a b c m n where
  aa : 1-a*a = u*a+v*b

theorem Data.table (h : Data A B x a b c m n) : ∃ u v, Table A B x a b c m n u v := by
  obtain ⟨z,hz,he⟩ := h.present (d:=a) (Or.inl rfl)
  have e := h.eq.incoming_one h.one hz
  rw [h.label,he,h.measure (S:=incoming A B x z) (filter_subset ..)] at e
  exact ⟨fst B (incoming A B x z) a c m,fst B (incoming A B x z) b c n,h,by linarith⟩

end Letac.Golden
