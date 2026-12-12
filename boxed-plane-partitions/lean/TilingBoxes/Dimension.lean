module

public import TilingBoxes.Space

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Module
variable {K : Type*} [Field K] {a b c r : ℕ}

/-- Kill the last r-1 coefficients on one side of a supported multiple. -/
theorem short {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : V →ₗ[K] K[X]) {n : ℕ} (hf : ∀ u, u ≠ 0 → (f u).natDegree < n) (hi : ∀ u, u ≠ 0 → f u ≠ 0)
    (hr : 0 < r) (hd : r ≤ finrank K V) :
    ∃ u : V, u ≠ 0 ∧ (f u).natDegree+r ≤ n := by
  let L : V →ₗ[K] (Fin (r-1) → K) := LinearMap.pi
    (fun j ↦ (lcoeff K (n-1-j.val)).comp f)
  have hn : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_pi,Fintype.card_fin];omega)
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨u,hne,?_⟩
  have ht := hf u hne
  have hz : ∀ j : Fin (r-1), (f u).coeff (n-1-j.val) = 0 :=
    fun j ↦ congrFun (LinearMap.mem_ker.mp hu) j
  by_contra! h
  have he := hz ⟨n-1-(f u).natDegree,by omega⟩
  simp only [show n-1-(n-1-(f u).natDegree) = (f u).natDegree by omega,coeff_natDegree] at he
  have hu0 := leadingCoeff_eq_zero.mp he
  exact hi u hne hu0

theorem dim_witness (hr : 0 < r) (hd : r ≤ finrank K (space K a b c)) :
    ∃ F G : K[X], Witness a b c r F G := by
  obtain ⟨u,hu,du⟩ := short (left K a b c) (n := a+b+c) (fun v h ↦ (nonzero h).large) (fun v h ↦ (nonzero h).first) hr hd
  obtain ⟨v,hv,dv⟩ := short (right K a b c) (n := b) (fun v h ↦ (nonzero h).small) (fun v h ↦ (nonzero h).second) hr hd
  have h := nonzero hu
  have g := nonzero hv
  change u.val.1.natDegree+r ≤ a+b+c at du
  change v.val.2.natDegree+r ≤ b at dv
  have he := congrArg natDegree (proportional u v)
  rw [natDegree_mul h.first g.second,natDegree_mul g.first h.second] at he
  by_cases hm : u.val.2.natDegree+r ≤ b
  · exact ⟨_,_,h.high,h.mult,du,hm,h.first,h.second⟩
  exact ⟨_,_,g.high,g.mult,by omega,dv,g.first,g.second⟩

theorem witness_dim {F G : K[X]} (h : Witness a b c r F G) :
    r ≤ finrank K (space K a b c) := by
  have hmul {P Q : K[X]} {d : ℕ} (hd : Q.natDegree+r ≤ d)
      (hp : P ∈ degreeLT K r) : P*Q ∈ degreeLT K d := by
    by_cases hn : P = 0
    · simp [hn]
    apply mem_lt
    have := deg_lt hp hn
    exact natDegree_mul_le.trans_lt (by omega)
  let L : degreeLT K r →ₗ[K] space K a b c :=
    { toFun := fun P ↦ ⟨((P:K[X])*F,(P:K[X])*G),
        hmul h.large P.property,hmul h.small P.property,dvd_mul_of_dvd_right h.high _,
        by rw [← mul_add];exact dvd_mul_of_dvd_right h.mult _⟩
      map_add' := by intros;apply Subtype.ext; simp [add_mul]
      map_smul' := by intros;apply Subtype.ext; simp [smul_mul_assoc] }
  have hi : Function.Injective L := by
    intro P Q he
    exact Subtype.ext (mul_right_cancel₀ h.first (congrArg (fun t ↦ t.val.1) he))
  exact (dim K r).symm.le.trans (LinearMap.finrank_le_finrank_of_injective hi)

theorem dim_iff (p a b c r : ℕ) [Fact p.Prime] (hr : 0 < r) :
    r ≤ finrank (ZMod p) (space (ZMod p) a b c) ↔ ∃ j : ℕ, 0 < j ∧ r ≤ level a b c (p^j) := by
  constructor
  · intro h
    obtain ⟨_,_,hw⟩ := dim_witness hr h
    exact hw.obstruction hr
  · rintro ⟨j,_,h⟩
    obtain ⟨_,_,hw⟩ := lift_level hr h
    exact witness_dim hw

end TilingBoxes
