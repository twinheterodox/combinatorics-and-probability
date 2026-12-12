module

public import TilingBoxes.Dimension
public import TilingBoxes.Presentation

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Module
variable (K : Type*) [Field K] (a b c : ℕ)

def poly : (Fin a → K) →ₗ[K] K[X] :=
  (degreeLT K a).subtype.comp (degreeLTEquiv K a).symm.toLinearMap

def low : K[X] →ₗ[K] K[X] :=
  (poly K b).comp (LinearMap.pi fun i : Fin b ↦ lcoeff K i.val)

def full : (Fin a → K) →ₗ[K] K[X] :=
  (LinearMap.mul K K[X] ((X-1 : K[X])^(b+c))).comp (poly K a)

def vanish := LinearMap.ker (LinearMap.pi fun j : Fin a ↦ (lcoeff K (b+j.val)).comp (full K a b c))

variable {K a b c}

theorem mem_vanish (v : Fin a → K) :
    v ∈ vanish K a b c ↔ ∀ j : Fin a, (full K a b c v).coeff (b+j.val) = 0 :=
  LinearMap.mem_ker.trans ⟨fun h j ↦ congrFun h j,fun h ↦ funext h⟩

theorem low_lt (P : K[X]) (b : ℕ) : low K b P ∈ degreeLT K b :=
  ((degreeLTEquiv K b).symm (fun i ↦ P.coeff i.val)).property

theorem low_coeff (P : K[X]) {i : ℕ} (hi : i < b) :
    (low K b P).coeff i = P.coeff i :=
  congrFun ((degreeLTEquiv K b).apply_symm_apply (fun i ↦ P.coeff i.val)) ⟨i,hi⟩

theorem full_mem (v : Fin a → K) : full K a b c v ∈ degreeLT K (a+b+c) := by
  change (X-1)^(b+c)*poly K a v ∈ _
  by_cases h : poly K a v = 0
  · simp [h]
  have := deg_lt (show poly K a v ∈ degreeLT K a from ((degreeLTEquiv K a).symm v).property) h
  apply mem_lt
  apply natDegree_mul_le.trans_lt
  rw [natDegree_pow,natDegree_X_sub_one];omega

theorem low_unique {P F G : K[X]} (h : P = F+G) (hg : G ∈ degreeLT K b)
    (hf : X^(a+b) ∣ F) : low K b P = G := by
  suffices h : (⟨_,low_lt P b⟩ : degreeLT K b) = ⟨_,hg⟩ from congrArg Subtype.val h
  apply (degreeLTEquiv K b).injective
  ext i
  change (low K b P).coeff i.val = G.coeff i.val
  rw [low_coeff P i.isLt,h,coeff_add,X_pow_dvd_iff.mp hf _ (by omega),zero_add]

theorem split_mem (v : vanish K a b c) :
    (full K a b c v - low K b (full K a b c v), low K b (full K a b c v)) ∈ space K a b c := by
  let P := full K a b c v
  have hl := low_lt P b
  have hm : low K b P ∈ degreeLT K (a+b+c) :=
    mem_degreeLT.mpr ((mem_degreeLT.mp hl).trans_le (by exact_mod_cast (show b ≤ a+b+c by omega)))
  refine ⟨sub_mem (full_mem v.val) hm,hl,X_pow_dvd_iff.mpr ?_,?_⟩
  · intro i hi
    change (P-low K b P).coeff i = 0
    rw [coeff_sub,sub_eq_zero]
    by_cases h : i < b
    · exact (low_coeff P h).symm
    have hz := (mem_vanish v.val).mp v.property ⟨i-b,by omega⟩
    change P.coeff (b+(i-b)) = 0 at hz
    rw [show b+(i-b) = i by omega] at hz
    exact hz.trans (((degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hl)) i (by omega)).symm
  change (X-1)^(b+c) ∣ P-low K b P+low K b P
  rw [sub_add_cancel]
  exact dvd_mul_right _ _

def splitMap (K : Type*) [Field K] (a b c : ℕ) : vanish K a b c →ₗ[K] space K a b c where
  toFun v := ⟨_,split_mem v⟩
  map_add' := by intros;apply Subtype.ext; simp [add_sub_add_comm]
  map_smul' := by intros;apply Subtype.ext; simp [smul_sub]

theorem split_bijective : Function.Bijective (splitMap K a b c) := by
  have hpow : (X-1:K[X])^(b+c) ≠ 0 := pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1:K))
  constructor
  · intro v w he
    have ht := congrArg (fun u ↦ u.val.1+u.val.2) he
    simp only [splitMap,LinearMap.coe_mk,AddHom.coe_mk,sub_add_cancel] at ht
    exact Subtype.ext ((degreeLTEquiv K a).symm.injective (Subtype.ext (mul_left_cancel₀ hpow ht)))
  rintro ⟨⟨F,G⟩,hf,hg,hd,hm⟩
  change F ∈ degreeLT K (a+b+c) at hf
  change G ∈ degreeLT K b at hg
  change X^(a+b) ∣ F at hd
  obtain ⟨Q,hq⟩ := hm
  change F+G = (X-1)^(b+c)*Q at hq
  have hQ : Q ∈ degreeLT K a := by
    by_cases he : Q = 0
    · simp [he]
    have hG : G ∈ degreeLT K (a+b+c) :=
      mem_degreeLT.mpr ((mem_degreeLT.mp hg).trans_le (by exact_mod_cast (show b ≤ a+b+c by omega)))
    have hh := add_mem hf hG
    rw [hq] at hh
    have h := deg_lt hh (mul_ne_zero hpow he)
    rw [natDegree_mul hpow he,natDegree_pow,natDegree_X_sub_one] at h
    exact mem_lt (by omega)
  let v := degreeLTEquiv K a ⟨Q,hQ⟩
  have hv : full K a b c v = F+G := by
    rw [hq]
    change (X-1)^(b+c)*(((degreeLTEquiv K a).symm (degreeLTEquiv K a ⟨Q,hQ⟩)).val) = _
    rw [LinearEquiv.symm_apply_apply]
  have hz : v ∈ vanish K a b c := by
    apply (mem_vanish v).mpr
    intro j
    rw [hv,coeff_add,X_pow_dvd_iff.mp hd _ (by omega),zero_add]
    exact (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hg) _ (by omega)
  refine ⟨⟨v,hz⟩,Subtype.ext ?_⟩
  change (full K a b c v - low K b (full K a b c v),low K b (full K a b c v)) = (F,G)
  rw [low_unique hv hg hd,hv,add_sub_cancel_right]

end TilingBoxes
