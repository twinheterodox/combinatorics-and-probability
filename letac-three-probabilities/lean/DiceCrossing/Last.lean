module
public import DiceCrossing.Overlap

@[expose] public section
noncomputable section
namespace DiceCrossing.Indicators
variable (s : Indicators)

theorem continuation (d : s.d = ((2-s.lam^2 : ℤ):ℚ)) (h : s.err s.lam 1 (2*s.f) = 0)
    (i : ℤ) : s.err s.lam 1 i = 0 := by
  have start (k : ℤ) (hk : k ≤ 2*s.f) : s.err s.lam 1 k = 0 := by
    rcases hk.eq_or_lt with e|e
    · rwa [e]
    have a := s.firstBlock k e
    simp [err,(s.neg (k-2*s.f) (by omega)).2.2] at a ⊢
    exact a
  suffices ∀ j : ℕ, s.err s.lam 1 j = 0 by
    by_cases h : i < 0
    · exact start i (by omega)
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ i)] using this i.toNat
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hz : (j:ℤ) ≤ 2*s.f
    · exact start _ hz
    have ss (k : ℤ) (hk : k < j) : s.err s.lam 1 k = 0 := by
      by_cases hn : k < 0
      · exact start k (by omega)
      simpa [Int.toNat_of_nonneg (by omega : 0 ≤ k)] using ih k.toNat (by omega)
    have w := (s.window _ _ j ss).1
    have p := s.pos
    exact s.advance d _ (w _ (by omega)) (w _ (by omega)) (w _ (by omega))
      (ss _ (by omega)) (ss _ (by omega))

/-- A relation forces a label of the second class one first gap below
the very last unit. Only the first two shifts past a deviation are needed. -/
theorem last (m : ℤ) (fm : s.F m = 1) (gm : ∀ i, m ≤ i+s.f → s.G i = 0)
    (hm : ∀ i, m ≤ i+2*s.f → s.H i = 0) : s.G (m-2*s.f) = 1 := by
  have p := s.pos
  have g0 := gm m (by omega)
  have g1 := gm (m-s.f) (by omega)
  have h0 := hm m (by omega)
  have h1 := hm (m-s.f) (by omega)
  have h2 := hm (m-2*s.f) (by omega)
  rcases s.options with d|⟨d,e⟩
  · have a := (s.window s.lam 0 (m.toNat+1) (fun t _ => s.rigid d t)).1 m (by omega)
    simp [cost,fm,g0,g1,h0,h1,h2] at a
  have k := s.continuation d e
  have a := s.recurrence d ((s.window s.lam 1 (m.toNat+1) (fun t _ => k t)).1 m (by omega))
  have b := k (m-s.f)
  have c := k (m-2*s.f)
  rw [err,show m-s.f-s.f = m-2*s.f by omega,show m-s.f-2*s.f = m-3*s.f by omega] at b
  rw [err,show m-2*s.f-s.f = m-3*s.f by omega,show m-2*s.f-2*s.f = m-4*s.f by omega] at c
  rcases s.choice with l|l <;> rw [l] at a b c <;> omega
end DiceCrossing.Indicators
