module

public import TilingBoxes.Lift

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Module
variable {K : Type*} [Field K] {a b c r : ℕ}

/-- Supported multiples, recorded as their two disjoint pieces. -/
def space (K : Type*) [Field K] (a b c : ℕ) : Submodule K (K[X] × K[X]) where
  carrier := {v | v.1 ∈ degreeLT K (a+b+c) ∧ v.2 ∈ degreeLT K b ∧
    X^(a+b) ∣ v.1 ∧ (X-1)^(b+c) ∣ v.1+v.2}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨hv,hu,hh,hm⟩ ⟨hw,ht,hh',hm'⟩
    exact ⟨add_mem hv hw,add_mem hu ht,dvd_add hh hh',by
      rw [Prod.fst_add,Prod.snd_add,add_add_add_comm];exact dvd_add hm hm'⟩
  smul_mem' := by
    rintro x v ⟨hv,hu,hh,hm⟩
    exact ⟨Submodule.smul_mem _ x hv,Submodule.smul_mem _ x hu,
      by rw [Prod.smul_fst,smul_eq_C_mul];exact dvd_mul_of_dvd_right hh _,
      by rw [Prod.smul_fst,Prod.smul_snd,← smul_add,smul_eq_C_mul];exact dvd_mul_of_dvd_right hm _⟩

def left (K : Type*) [Field K] (a b c : ℕ) : space K a b c →ₗ[K] K[X] :=
  (LinearMap.fst K K[X] K[X]).comp (space K a b c).subtype
def right (K : Type*) [Field K] (a b c : ℕ) : space K a b c →ₗ[K] K[X] :=
  (LinearMap.snd K K[X] K[X]).comp (space K a b c).subtype

theorem deg_lt {f : K[X]} {n : ℕ} (hf : f ∈ degreeLT K n) (h : f ≠ 0) : f.natDegree < n :=
  (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp hf)

theorem mem_lt {f : K[X]} {n : ℕ} (h : f.natDegree < n) : f ∈ degreeLT K n :=
  mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast h))

theorem coprime_powers (K : Type*) [Field K] (i j : ℕ) :
    IsCoprime ((X : K[X])^i) ((X-1)^j) := by
  have h : IsCoprime (X:K[X]) (X-1) := by simpa using (coprime01 (k := K))
  exact h.pow

theorem degree_powers (K : Type*) [Field K] (i j : ℕ) :
    ((X:K[X])^i*(X-1)^j).natDegree = i+j := by
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1:K))),natDegree_pow,
    natDegree_X,natDegree_pow,natDegree_X_sub_one,mul_one,mul_one]

theorem nonzero {u : space K a b c} (h : u ≠ 0) : Witness a b c 1 u.val.1 u.val.2 := by
  obtain ⟨hf,hg,hA,hC⟩ := u.property
  have hn : u.val.1 ≠ 0 := by
    intro he
    rw [he,zero_add] at hC
    have hne : u.val.2 ≠ 0 := fun e ↦ h (Subtype.ext (Prod.ext he e))
    have := (natDegree_le_of_dvd hC hne).trans_lt (deg_lt hg hne)
    rw [natDegree_pow,natDegree_X_sub_one,mul_one] at this
    omega
  have hm : u.val.2 ≠ 0 := by
    intro he
    rw [he,add_zero] at hC
    have := (natDegree_le_of_dvd ((coprime_powers K _ _).mul_dvd hA hC) hn).trans_lt (deg_lt hf hn)
    rw [degree_powers] at this
    omega
  exact ⟨hA,hC,deg_lt hf hn,deg_lt hg hm,hn,hm⟩

instance finiteSpace (K : Type*) [Field K] (a b c : ℕ) :
    FiniteDimensional K (space K a b c) := by
  let L := (left K a b c).codRestrict (degreeLT K (a+b+c)) (fun u ↦ u.property.1)
  letI : FiniteDimensional K (degreeLT K (a+b+c)) :=
    Module.Finite.equiv (degreeLTEquiv K _).symm
  apply Module.Finite.of_injective L
  apply (injective_iff_map_eq_zero L).mpr
  intro u he
  by_contra hn
  exact (nonzero hn).first (congrArg Subtype.val he)

theorem proportional (u v : space K a b c) :
    u.val.1*v.val.2 = v.val.1*u.val.2 := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have h := nonzero hu
  have k := nonzero hv
  apply sub_eq_zero.mp
  by_contra he
  have hd := (coprime_powers K (a+b) (b+c)).mul_dvd
    (dvd_sub (dvd_mul_of_dvd_left h.high v.val.2) (dvd_mul_of_dvd_left k.high u.val.2))
    (by
      rw [show u.val.1*v.val.2-v.val.1*u.val.2 =
        (u.val.1+u.val.2)*v.val.2-(v.val.1+v.val.2)*u.val.2 by ring]
      exact dvd_sub (dvd_mul_of_dvd_left h.mult _) (dvd_mul_of_dvd_left k.mult _))
  have ht := (natDegree_le_of_dvd hd he).trans (natDegree_sub_le ..)
  rw [degree_powers,natDegree_mul h.first k.second,natDegree_mul k.first h.second] at ht
  have := h.large
  have := h.small
  have := k.large
  have := k.small
  omega

end TilingBoxes
