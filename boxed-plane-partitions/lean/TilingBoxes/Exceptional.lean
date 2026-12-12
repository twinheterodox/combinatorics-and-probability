module

public import TilingBoxes.Minimum
public import TilingBoxes.Classification

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial

theorem entries : column 2 2 4 0 = ![15,-6] ∧ column 2 2 4 1 = ![-20,15] := by
  have h : (X-1:ℤ[X])^6 =
      X^6 + C (-6)*X^5 + C 15*X^4 + C (-20)*X^3 + C 15*X^2 + C (-6)*X^1 + C 1*X^0 := by
    norm_num; ring
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [column,h,add_mul,mul_assoc,← pow_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]

def residue : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 105 where
  toFun w := ((9*w 0 + 5*w 1 : ℤ) : ZMod 105)
  map_add' v w := by simp;ring
  map_smul' r w := by simp [zsmul_eq_mul];ring

theorem residue_kernel : relations 2 2 4 = residue.ker := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases j <;> simp [entries.1,entries.2,residue] <;> decide
  intro w hw
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (9*w 0+5*w 1) 105).mp
    (LinearMap.mem_ker.mp hw)
  let u := 25*t-2*w 0-w 1
  let v := 24*t-2*w 0-w 1
  have he : w = u • column 2 2 4 0 + v • column 2 2 4 1 := by
    rw [entries.1,entries.2]
    ext i
    fin_cases i <;> simp [u,v] <;> omega
  rw [he]
  exact add_mem (Submodule.smul_mem _ u (Submodule.subset_span (Set.mem_range_self _)))
    (Submodule.smul_mem _ v (Submodule.subset_span (Set.mem_range_self _)))

theorem exceptional_iso : Nonempty (TilingGroup 2 2 4 ≃+ ZMod 105) := by
  have h : Function.Surjective residue := by
    intro x
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
    refine ⟨![-n,2*n],?_⟩
    change ((9*(-n)+5*(2*n):ℤ) : ZMod 105) = _
    ring_nf
  change Nonempty (((Fin 2 → ℤ) ⧸ relations 2 2 4) ≃+ ZMod 105)
  rw [residue_kernel]
  exact ⟨(residue.quotKerEquivOfSurjective h).toAddEquiv⟩

-- The case split sorts three sides and expands all permutations of the exception.
set_option maxHeartbeats 600000 in
theorem cyclic_classification (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsAddCyclic (TilingGroup a b c) ↔
    a = 1 ∨ b = 1 ∨ c = 1 ∨
    (a = 2 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 4 ∧ c = 2) ∨ (a = 4 ∧ b = 2 ∧ c = 2) := by
  let x := min a (min b c)
  let y := max (min a b) (min (max a b) c)
  let z := max a (max b c)
  have he : a+b+c = x+y+z := by unfold x y z; omega
  have hx : 0 < x := by unfold x; omega
  have hy : x ≤ y := by unfold x y; omega
  have hz : y ≤ z := by unfold y z; omega
  have hs : (x = 1 ∨ x = 2 ∧ y = 2 ∧ z = 4) ↔
      (a = 1 ∨ b = 1 ∨ c = 1 ∨ (a = 2 ∧ b = 2 ∧ c = 4) ∨
        (a = 2 ∧ b = 4 ∧ c = 2) ∨ (a = 4 ∧ b = 2 ∧ c = 2)) := by
    constructor
    · rintro (h|⟨h,h₁,h₂⟩)
      · unfold x at h; omega
      rw [h,h₁,h₂] at he
      unfold x at h
      unfold z at h₂
      clear h₁ hx hy hz
      omega
    rintro (h|h|h|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · left;unfold x;omega
    · left;unfold x;omega
    · left;unfold x;omega
    all_goals decide
  rw [← hs]
  change IsAddCyclic (Presented x y z) ↔ _
  constructor
  · rw [cyclic_iff,presented_iff]
    exact thin_sorted hx hy hz
  rintro (h|⟨h,h',h''⟩)
  · rw [cyclic_iff,presented_iff,h]
    intro p _ j _
    simp only [level,min_le_iff]
    exact Or.inl (Or.inl (Or.inl (Nat.mod_le _ _)))
  rw [h,h',h'']
  obtain ⟨e⟩ := exceptional_iso
  exact isAddCyclic_of_surjective e.symm e.symm.surjective

end TilingBoxes
