module

public import Mathlib.Algebra.Field.ZMod
public import TilingBoxes.Presentation
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace TilingBoxes
open Module
variable {G : Type*} [AddCommGroup G] {n p : ℕ}

universe u

abbrev Tests (G : Type u) [AddCommGroup G] (p : ℕ) := G →ₗ[ℤ] ZMod p

theorem separation [Module.Finite ℤ G] (S : Submodule ℤ G) (h : S ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ ∃ f : Tests G p, f ≠ 0 ∧ S ≤ f.ker := by
  obtain ⟨M,hm,hs⟩ := (eq_top_or_exists_le_coatom S).resolve_left h
  let Q := G ⧸ M
  have : IsSimpleModule ℤ Q := isSimpleModule_iff_isCoatom.mpr hm
  have := IsSimpleModule.nontrivial ℤ Q
  have hq : IsSimpleAddGroup Q := by
    constructor
    intro H _
    rcases eq_bot_or_eq_top (AddSubgroup.toIntSubmodule H) with he|he
    · left;exact AddSubgroup.toIntSubmodule.injective (by rw [he,map_bot])
    · right;exact AddSubgroup.toIntSubmodule.injective (by rw [he,map_top])
  have hp : Fact (Nat.card Q).Prime := ⟨AddCommGroup.is_simple_iff_prime_card.mp hq⟩
  let e : Q ≃ₗ[ℤ] ZMod (Nat.card Q) := (zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card (α := Q) rfl)).symm.toIntLinearEquiv
  let f := e.toLinearMap.comp M.mkQ
  refine ⟨Nat.card Q,hp.out,f,?_,?_⟩
  · obtain ⟨x,hx⟩ := (e.surjective.comp M.mkQ_surjective) 1
    intro he
    change f x = 1 at hx
    rw [he,LinearMap.zero_apply] at hx
    exact zero_ne_one hx
  intro x hx
  change e (Submodule.Quotient.mk x) = 0
  exact (map_eq_zero_iff e e.injective).mpr (Submodule.Quotient.mk_eq_zero _ |>.mpr (hs hx))

theorem generated_bound (h : Generated G n) (p : ℕ) [Fact p.Prime] :
    finrank (ZMod p) (Tests G p) ≤ n := by
  obtain ⟨s,hs⟩ := h
  let L : Tests G p →ₗ[ZMod p] (Fin n → ZMod p) :=
    { toFun := fun f i ↦ f (s i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro f he
    apply LinearMap.ker_eq_top.mp
    rw [eq_top_iff,← hs,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact congrFun he i
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem sample [Fact p.Prime] [FiniteDimensional (ZMod p) (Tests G p)]
    (U : Submodule (ZMod p) (Tests G p)) (hn : finrank (ZMod p) U ≤ n) :
    ∃ s : Fin n → G, ∀ f ∈ U, (∀ i, f (s i) = 0) → f = 0 := by
  induction n generalizing U with
  | zero =>
    have he : U = ⊥ := by
      by_contra hb
      have := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hb)
      omega
    exact ⟨0,fun _ hf _ ↦ by simpa [he] using hf⟩
  | succ n ih =>
    by_cases hb : U = ⊥
    · exact ⟨0,fun _ hf _ ↦ by simpa [hb] using hf⟩
    obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! h;exact hne (LinearMap.ext h)
    let V : Submodule (ZMod p) (Tests G p) :=
      { carrier := {g | g ∈ U ∧ g x = 0}
        zero_mem' := ⟨U.zero_mem,rfl⟩
        add_mem' := fun hg hh ↦ ⟨U.add_mem hg.1 hh.1,by simp [hg.2,hh.2]⟩
        smul_mem' := fun r _ hg ↦ ⟨U.smul_mem r hg.1,by simp [hg.2]⟩ }
    have hv : V < U := lt_of_le_not_ge (fun _ h ↦ h.1) (fun h ↦ hx (h hf).2)
    have := Submodule.finrank_lt_finrank_of_lt hv
    obtain ⟨s,hs⟩ := ih V (by omega)
    refine ⟨Fin.cons x s,fun g hg h ↦ hs g ⟨hg,?_⟩ ?_⟩
    · simpa using h 0
    · intro i;simpa using h i.succ

theorem cyclic_iff : IsAddCyclic G ↔ Generated G 1 := by
  rw [isAddCyclic_iff_exists_zmultiples_eq_top]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun _ ↦ x,eq_top_iff.mpr fun y _ ↦ ?_⟩
    have hy : y ∈ AddSubgroup.zmultiples x := by rw [hx];trivial
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact Submodule.smul_mem _ n (Submodule.subset_span (Set.mem_range_self (f := fun _ : Fin 1 ↦ x) 0))
  rintro ⟨s,hs⟩
  refine ⟨s 0,eq_top_iff.mpr fun y _ ↦ ?_⟩
  have ht : Submodule.span ℤ (Set.range s) ≤ AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples (s 0)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [Subsingleton.elim i 0]
    exact AddSubgroup.mem_zmultiples _
  exact ht (by rw [hs];exact Submodule.mem_top)


/-- Combine simultaneous prime-by-prime choices by separating their supports. -/
theorem assemble [Module.Finite ℤ G] (N : ℕ)
    (h : ∀ p : ℕ, p.Prime → ∃ s : Fin n → G, ∀ f : Tests G p, (∀ i, f (s i) = 0) → f = 0)
    (hout : ∀ p : ℕ, p.Prime → N < p → ∀ f : Tests G p, f = 0) : Generated G n := by
  classical
  let P := (Finset.range (N+1)).filter Nat.Prime
  let s : ℕ → Fin n → G := fun p ↦ if hp : p.Prime then (h p hp).choose else 0
  let m := fun q ↦ ∏ p ∈ P.erase q, p
  let g := fun i ↦ ∑ q ∈ P, m q • s q i
  refine ⟨g,?_⟩
  by_contra he
  obtain ⟨p,hp,f,hne,hf⟩ := separation _ he
  have : Fact p.Prime := ⟨hp⟩
  have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (by by_contra! hh; exact hne (hout p hp (by omega) f)),hp⟩
  have hm : (m p : ZMod p) ≠ 0 := by
    unfold m
    rw [Nat.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    obtain ⟨hn,hq⟩ := Finset.mem_erase.mp hq
    have hq' : q.Prime := (Finset.mem_filter.mp hq).2
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ hn ((Nat.dvd_prime hq').mp hd |>.resolve_left hp.ne_one).symm
  apply hne
  apply (h p hp).choose_spec f
  intro i
  have hz : f (g i) = 0 := hf (Submodule.subset_span (Set.mem_range_self i))
  unfold g at hz
  rw [map_sum,Finset.sum_eq_single_of_mem p hpP] at hz
  · rw [map_nsmul,nsmul_eq_mul] at hz
    simpa [s,hp] using (mul_eq_zero.mp hz).resolve_left hm
  intro q _ hn
  have hd : p ∣ m q := Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨Ne.symm hn,hpP⟩)
  rw [map_nsmul,nsmul_eq_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul]

end TilingBoxes
