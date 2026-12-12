module

public import TilingBoxes.Obstruction
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Module
variable {K : Type*} [Field K] {k x y z : ℕ}

theorem natDegree_X_sub_one : (X - 1 : K[X]).natDegree = 1 := by
  simpa using natDegree_X_sub_C (1:K)

theorem dim (K : Type*) [Field K] (n : ℕ) : finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq,finrank_pi,Fintype.card_fin]

theorem bound {n : ℕ} (f : degreeLT K (n+1)) : (f : K[X]).natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (by rw [← degreeLT_succ_eq_degreeLE];exact f.property))

theorem shiftBound (hx : x ≤ k) (f : degreeLT K (k-x+1)) (u : K[X]) (hu : u.natDegree = 1) :
    (u^x * (f : K[X])).natDegree ≤ k := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow,hu,mul_one];have := bound f;omega

def centerMap (K : Type*) [Field K] (hx : x ≤ k) (hy : y ≤ k) (hz : z ≤ k) :
    (degreeLT K (k-x+1) × degreeLT K (k-y+1) × degreeLT K (k-z+1)) →ₗ[K] degreeLT K (k+1) where
  toFun v := ⟨X^x * (v.1 : K[X]) + (v.2.1 : K[X]) - (X-1)^z * (v.2.2 : K[X]),by
    rw [degreeLT_succ_eq_degreeLE,mem_degreeLE,← natDegree_le_iff_degree_le]
    exact (natDegree_sub_le ..).trans (max_le (natDegree_add_le .. |>.trans
      (max_le (shiftBound hx _ _ natDegree_X) ((bound _).trans (Nat.sub_le _ _))))
      (shiftBound hz _ _ (by simpa using natDegree_X_sub_C (1:K))))⟩
  map_add' u v := by apply Subtype.ext; simp only [Submodule.coe_add,Prod.fst_add,Prod.snd_add,mul_add];ring
  map_smul' r v := by
    apply Subtype.ext
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,Prod.smul_fst,Prod.smul_snd,
      smul_sub,smul_add,mul_smul_comm]

theorem center (K : Type*) [Field K] (hx : x ≤ k) (hy : y ≤ k) (hz : z ≤ k)
    (he : x+y+z = 2*k+1) :
    ∃ F G : K[X], F ≠ 0 ∧ G ≠ 0 ∧ X^x ∣ F ∧ (X-1)^z ∣ F+G ∧
      F.natDegree ≤ k ∧ G.natDegree + y ≤ k := by
  let fd (n : ℕ) : FiniteDimensional K (degreeLT K n) :=
    Module.Finite.equiv (degreeLTEquiv K n).symm
  have hn : (centerMap K hx hy hz).ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [finrank_prod,finrank_prod,dim,dim,dim,dim];omega
  obtain ⟨⟨u,v,w⟩,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let F := X^x * (u : K[X])
  let G := (v : K[X])
  have eq : F+G = (X-1)^z * (w : K[X]) := by
    exact sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hv))
  have hf : X^x ∣ F := dvd_mul_right ..
  have hg : (X-1)^z ∣ F+G := ⟨_,eq⟩
  have df : F.natDegree ≤ k := shiftBound hx _ _ natDegree_X
  have dg : G.natDegree ≤ k-y := bound v
  have ht : F = 0 → G = 0 → False := by
    intro hf0 hg0
    rw [hf0,hg0,add_zero] at eq
    have hw : w = 0 := Subtype.ext ((mul_eq_zero.mp eq.symm).resolve_left
      (pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1:K))))
    have hu : u = 0 := Subtype.ext ((mul_eq_zero.mp hf0).resolve_left (pow_ne_zero _ X_ne_zero))
    exact hne (Prod.ext hu (Prod.ext (Subtype.ext hg0) hw))
  refine ⟨F,G,?_,?_,hf,hg,df,by omega⟩
  · intro h0
    rw [h0,zero_add] at hg
    by_cases hn : G = 0
    · exact ht h0 hn
    have : z ≤ G.natDegree := by
      simpa [natDegree_pow,natDegree_X_sub_one] using natDegree_le_of_dvd hg hn
    omega
  · intro h0
    rw [h0,add_zero] at hg
    have hcop : IsCoprime (X:K[X]) (X-1) := by simpa using (coprime01 (k := K))
    have hd := natDegree_le_of_dvd (hcop.pow.mul_dvd hf hg) (fun hf0 ↦ ht hf0 h0)
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1:K))),natDegree_pow,
      natDegree_X,natDegree_pow,natDegree_X_sub_one,mul_one,mul_one] at hd
    omega

end TilingBoxes
