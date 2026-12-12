module

public import TilingBoxes.Upper
public import TilingBoxes.Growth

@[expose] public section
namespace TilingBoxes
variable {a b c : ℕ}

-- The finite rectangle comparisons normalize products and least common multiples.
set_option maxHeartbeats 800000 in
theorem small_growth (ha : 2 ≤ a) (h : a ≤ b) (hb : b ≤ 5) (hc : b+1 ≤ c)
    (hh : b = 2 → 6 ≤ c) : (L (a+b+1) : ℚ) < F a b c := by
  let d := if b = 2 then 6 else b+1
  apply lt_of_lt_of_le _ (F_mono a b (show d ≤ c by unfold d;split <;> omega))
  have hl : 2 ≤ b := by omega
  clear hh hc
  unfold d
  interval_cases b <;> interval_cases a <;> decide +kernel

theorem not_thin (ha : 2 ≤ a) (h : a ≤ b) (hc : b+1 ≤ c) : ¬Thin (a+1) (b+1) c := by
  intro ht
  have hu := upper ht
  by_cases hb : 6 ≤ b
  · have he := (large_growth ha h hb).trans_le (F_mono a b hc)
    have hl : L (a+b+1) ≤ 4^(a+b) := Lbound _ (by omega)
    exact (he.trans_le hu).not_ge (by exact_mod_cast hl)
  apply (small_growth ha h (by omega) hc _).not_ge hu
  intro he
  have he' : a = 2 := by omega
  subst a b
  by_contra! hk
  have hm := ht 7 (by decide) 1 (by decide)
  interval_cases c <;> revert hm <;> decide

theorem thin_sorted (ha : 0 < a) (h : a ≤ b) (hc : b ≤ c) (ht : Thin a b c) :
    a = 1 ∨ a = 2 ∧ b = 2 ∧ c = 4 := by
  by_cases he : a = 1
  · exact Or.inl he
  by_cases hf : a = 2
  · subst a;exact Or.inr ⟨rfl,thin_two h hc ht⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  exact False.elim (not_thin (by omega) (by omega) hc ht)

end TilingBoxes
