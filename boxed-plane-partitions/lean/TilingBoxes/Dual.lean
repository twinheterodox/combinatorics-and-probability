module

public import TilingBoxes.Split
public import TilingBoxes.Generators

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Module
variable {a b c p : ℕ}

def dot (v : Fin a → ZMod p) : (Fin a → ℤ) →ₗ[ℤ] ZMod p where
  toFun w := ∑ i, (w i : ZMod p)*v i
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' x y := by simp [zsmul_eq_mul,Finset.mul_sum,mul_assoc]

theorem dot_column [Fact p.Prime] (v : Fin a → ZMod p) (j : Fin a) :
    dot v (column a b c j) = (full (ZMod p) a b c v).coeff (b+j.val) := by
  change ∑ i, (column a b c j i : ZMod p)*v i =
    (((X-1)^(b+c) : (ZMod p)[X]) * ∑ i : Fin a, monomial i.val (v i)).coeff (b+j.val)
  rw [Finset.mul_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  have h := coeff_map (p := ((X-1)^(b+c)*X^i.val : ℤ[X])) (Int.castRingHom (ZMod p)) (b+j.val)
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,
    Int.coe_castRingHom] at h
  rw [column,← h,← C_mul_X_pow_eq_monomial,mul_left_comm,coeff_C_mul,mul_comm]

def evalGen (f : Tests (Presented a b c) p) : Fin a → ZMod p :=
  fun i ↦ f ((relations a b c).mkQ (Pi.single i 1))

theorem dot_eval (f : Tests (Presented a b c) p) (w : Fin a → ℤ) :
    dot (evalGen f) w = f ((relations a b c).mkQ w) := by
  have he : w = ∑ i : Fin a, w i • (Pi.single i 1 : Fin a → ℤ) := by
    ext i; simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs;rw [he,map_sum,map_sum]
  change ∑ i, (w i : ZMod p)*evalGen f i = _
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,zsmul_eq_mul]; rfl

theorem eval_mem [Fact p.Prime] (f : Tests (Presented a b c) p) :
    evalGen f ∈ vanish (ZMod p) a b c := by
  apply (mem_vanish _).mpr
  intro j
  rw [← dot_column,dot_eval]
  have h : (relations a b c).mkQ (column a b c j) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_range_self j))
  rw [h,map_zero]

def evaluate (p a b c : ℕ) [Fact p.Prime] :
    Tests (Presented a b c) p →ₗ[ZMod p] vanish (ZMod p) a b c where
  toFun f := ⟨evalGen f,eval_mem f⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem eval_bijective [Fact p.Prime] : Function.Bijective (evaluate p a b c) := by
  constructor
  · intro f g h
    have he : evalGen f = evalGen g := congrArg Subtype.val h
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := (relations a b c).mkQ_surjective x
    rw [← dot_eval,← dot_eval,he]
  intro v
  have h : relations a b c ≤ (dot v.val).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr ((dot_column v.val j).trans ((mem_vanish _).mp v.property j))
  refine ⟨(relations a b c).liftQ _ h,Subtype.ext (funext fun i ↦ ?_)⟩
  change dot v.val (Pi.single i 1) = v.val i
  simp [dot,Pi.single_apply]

def dualEquiv (p a b c : ℕ) [Fact p.Prime] :
    Tests (Presented a b c) p ≃ₗ[ZMod p] space (ZMod p) a b c :=
  (LinearEquiv.ofBijective _ eval_bijective).trans (LinearEquiv.ofBijective _ split_bijective)

theorem rank_iff (p a b c r : ℕ) [Fact p.Prime] (hr : 0 < r) :
    r ≤ finrank (ZMod p) (Tests (Presented a b c) p) ↔ ∃ j : ℕ, 0 < j ∧ r ≤ level a b c (p^j) := by
  rw [(dualEquiv p a b c).finrank_eq,dim_iff _ _ _ _ _ hr]

end TilingBoxes
