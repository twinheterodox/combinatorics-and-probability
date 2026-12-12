module

public import TilingBoxes.Dual

@[expose] public section
noncomputable section
namespace TilingBoxes
open Module
variable {a b c p n d : ℕ}

theorem rank_bound [Fact p.Prime] :
    finrank (ZMod p) (Tests (Presented a b c) p) ≤ n ↔
      ∀ j : ℕ, 0 < j → level a b c (p^j) ≤ n := by
  rw [← Nat.not_lt, Nat.lt_iff_add_one_le,rank_iff _ _ _ _ _ (Nat.succ_pos n)]
  simp only [not_exists,not_and, not_le,Nat.lt_succ_iff]

theorem presented_iff (a b c n : ℕ) : Generated (Presented a b c) n ↔
    ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → level a b c (p^j) ≤ n := by
  constructor
  · intro h p hp
    have : Fact p.Prime := ⟨hp⟩
    exact rank_bound.mp (generated_bound h p)
  intro h
  apply assemble (a+b+c)
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have : FiniteDimensional (ZMod p) (Tests (Presented a b c) p) :=
      Module.Finite.equiv (dualEquiv p a b c).symm
    obtain ⟨s,hs⟩ := sample (G := Presented a b c) (p := p) (n := n) ⊤
      (by rw [finrank_top];exact rank_bound.mpr (h p hp))
    exact ⟨s,fun f ↦ hs f (Submodule.mem_top)⟩
  intro p hp hlt
  have : Fact p.Prime := ⟨hp⟩
  have : FiniteDimensional (ZMod p) (Tests (Presented a b c) p) :=
    Module.Finite.equiv (dualEquiv p a b c).symm
  apply (finrank_zero_iff_forall_zero (K := ZMod p)).mp
  apply Nat.eq_zero_of_le_zero
  apply rank_bound.mpr
  intro j hj
  have hpow : p ≤ p^j := le_self_pow₀ hp.one_lt.le hj.ne'
  have h₁ := Nat.mod_le a (p^j)
  have h₂ := Nat.mod_le b (p^j)
  have h₃ := Nat.mod_le c (p^j)
  simp only [level,min_le_iff]
  exact Or.inr (Or.inr (Or.inl (by omega)))

theorem level_sort (a b c d : ℕ) :
    level (min a (min b c)) (max (min a b) (min (max a b) c)) (max a (max b c)) d =
      level a b c d := by
  by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c
  all_goals
    try have hba : b ≤ a := by omega
    first
    | exfalso; omega
    | simp [min_def,max_def,hab,hbc,hac] <;> (try split_ifs <;> try (exfalso;omega)) <;>
        simp only [level,add_assoc,add_left_comm,add_comm,min_assoc,min_left_comm,min_comm]

theorem minimum_generators (a b c n : ℕ) : Generated (TilingGroup a b c) n ↔
    ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → level a b c (p^j) ≤ n := by
  rw [presented_iff]
  simp only [level_sort]

end TilingBoxes
