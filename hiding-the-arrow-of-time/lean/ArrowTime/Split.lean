module
public import ArrowTime.Noisy
@[expose] public section

/-! Split the coordinates into two groups. Noise and the uniform law
factor exactly, even if one of the groups is empty. -/

noncomputable section
open Finset
namespace ArrowTime

theorem uniform_congr {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) :
    uniformMass X = uniformMass Y := by rw [uniformMass, uniformMass,Fintype.card_congr e]

theorem uniform_prod (X Y : Type) [Fintype X] [Fintype Y] :
    uniformMass (X × Y) = uniformMass X * uniformMass Y := by
  simp [uniformMass,Fintype.card_prod,mul_comm]

variable {P I C : Type}

def unpair (s : I ⊕ C ≃ P) : (P → Bool) ≃ (I → Bool) × (C → Bool) :=
  (s.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow I C Bool)

theorem unpair_fst (s : I ⊕ C ≃ P) (x : P → Bool) (i : I) :
    (unpair s x).1 i = x (s (.inl i)) := rfl

theorem unpair_snd (s : I ⊕ C ≃ P) (x : P → Bool) (i : C) :
    (unpair s x).2 i = x (s (.inr i)) := rfl

def rest (e : I ↪ P) := ↥(Set.range e)ᶜ

def splitAlong (e : I ↪ P) : I ⊕ rest e ≃ P := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl (rest e))).trans
    (Equiv.Set.sumCompl (Set.range e))

theorem splitAlong_fst (e : I ↪ P) (x : P → Bool) :
    (unpair (splitAlong e) x).1 = x ∘ e := rfl

variable [Fintype P] [Fintype I] [Fintype C]

theorem noise_split (s : I ⊕ C ≃ P) (x y : P → Bool) :
    noiseLaw x y = noiseLaw (unpair s x).1 (unpair s y).1 *
      noiseLaw (unpair s x).2 (unpair s y).2 := by
  unfold noiseLaw
  rw [← Equiv.prod_comp s (fun p => channel (x p) (y p)), Fintype.prod_sum_type]
  rfl

variable [DecidableEq P] [DecidableEq I]

theorem noise_projection (e : I ↪ P) (x : P → Bool) (g : (I → Bool) → ℝ) :
    ∑ y : P → Bool, noiseLaw x y * g (y ∘ e) =
      ∑ z : I → Bool, noiseLaw (x ∘ e) z * g z := by
  classical
  let : Fintype (rest e) := by unfold rest; infer_instance
  let s := splitAlong e
  calc
    _ = ∑ z : (I → Bool) × (rest e → Bool),
        noiseLaw (x ∘ e) z.1 * noiseLaw (unpair s x).2 z.2 * g z.1 := by
      refine Fintype.sum_equiv (unpair s) _ _ fun y => ?_
      rw [noise_split s]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← sum_mul, ← mul_sum,noiseLaw_total,mul_one]

theorem uniform_projection (e : I ↪ P) (g : (I → Bool) → ℝ) :
    ∑ y : P → Bool, uniformMass (P → Bool) * g (y ∘ e) =
      ∑ z : I → Bool, uniformMass (I → Bool) * g z := by
  classical
  let : Fintype (rest e) := by unfold rest; infer_instance
  let s := splitAlong e
  calc
    _ = ∑ z : (I → Bool) × (rest e → Bool),
        uniformMass (I → Bool) * uniformMass (rest e → Bool) * g z.1 := by
      refine Fintype.sum_equiv (unpair s) _ _ fun y => ?_
      rw [uniform_congr (unpair s),uniform_prod]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      dsimp only
      rw [← sum_mul, ← mul_sum,uniformMass_sum,mul_one]

end ArrowTime
