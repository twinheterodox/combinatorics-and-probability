module
public import ArrowTime.Volume
@[expose] public section

/-! Counting the matrices producing any given image. For a fixed nonzero
input a translation in a single column can move the image by any vector.
For a dual test use a single row and leave the label column untouched. -/

open Finset
namespace ArrowTime.Code

theorem count_uniform {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    (F : X → Y) (add : ∀ x t, F (x+t) = F x + F t) (onto : Function.Surjective F)
    (g : Y → ℕ) : (∑ x, g (F x)) * Fintype.card Y = Fintype.card X * ∑ y, g y := by
  have move (y : Y) : ∑ x, g (F x) = ∑ x, g (F x + y) := by
    obtain ⟨t,rfl⟩ := onto y
    symm
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, add]
  calc
    _ = ∑ y, ∑ x, g (F x + y) := by
      simp_rw [← move]
      simp [mul_comm]
    _ = ∑ _ : X, ∑ y, g y := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.addLeft (F x)) g
    _ = _ := by simp

variable {I J : Type} [Fintype I] [Fintype J]

def linear (A : I → J → Bit) : (J → Bit) →ₗ[Bit] (I → Bit) where
  toFun u i := ∑ j, A i j * u j
  map_add' := by intros; funext i; simp [mul_add, sum_add_distrib]
  map_smul' := by
    intro c x
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _

def dual (A : I → Option J → Bit) : (I → Bit) →ₗ[Bit] (J → Bit) :=
  linear (fun j i => A i (some j))

omit [Fintype I] in
theorem linear_apply (A : I → J → Bit) (u : J → Bit) (i : I) :
    linear A u i = ∑ j, A i j * u j := rfl

omit [Fintype J] in
theorem dual_apply (A : I → Option J → Bit) (v : I → Bit) (j : J) :
    dual A v j = ∑ i, A i (some j) * v i := rfl

omit [Fintype I] in
theorem linear_sum (A B : I → J → Bit) (u : J → Bit) :
    linear (A+B) u = linear A u + linear B u := by
  funext i
  simp only [linear_apply, Pi.add_apply, add_mul, sum_add_distrib]

omit [Fintype J] in
theorem dual_sum (A B : I → Option J → Bit) (v : I → Bit) :
    dual (A+B) v = dual A v + dual B v := by
  funext j
  simp only [dual_apply, Pi.add_apply, add_mul, sum_add_distrib]

variable [DecidableEq I] [DecidableEq J]

omit [Fintype I] [DecidableEq I] in
theorem linear_onto {u : J → Bit} (hu : u ≠ 0) :
    Function.Surjective (fun A : I → J → Bit => linear A u) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  have one : u j = 1 := bit_one _ hj
  intro y
  refine ⟨fun i k => if k = j then y i else 0,?_⟩
  funext i
  simp [linear_apply, ite_mul, one]

omit [Fintype J] [DecidableEq J] in
theorem dual_onto {v : I → Bit} (hv : v ≠ 0) :
    Function.Surjective (fun A : I → Option J → Bit => dual A v) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have one : v i = 1 := bit_one _ hi
  intro y
  refine ⟨fun k j => if k = i then j.elim 0 y else 0,?_⟩
  funext j
  simp [dual_apply, ite_mul, one]

theorem linear_count {u : Option J → Bit} (hu : u ≠ 0) :
    (∑ A : I → Option J → Bit, if light (linear A u) then 1 else 0) * 2^Fintype.card I =
      Fintype.card (I → Option J → Bit) * volume I := by
  have h := count_uniform (fun A : I → Option J → Bit => linear A u)
    (fun B C => linear_sum B C u) (linear_onto hu) (fun v => if light v then 1 else 0)
  rw [Fintype.card_fun (α := I) (β := Bit), ZMod.card] at h
  exact h

theorem dual_count {v : I → Bit} (hv : v ≠ 0) :
    (∑ A : I → Option J → Bit, if dual A v = 0 then 1 else 0) * 2^Fintype.card J =
      Fintype.card (I → Option J → Bit) := by
  have h := count_uniform (fun A : I → Option J → Bit => dual A v)
    (fun B C => dual_sum B C v) (dual_onto hv) (fun u => if u = 0 then 1 else 0)
  rw [Fintype.card_fun (α := J) (β := Bit), ZMod.card] at h
  simpa only [Fintype.sum_ite_eq', mul_one] using h

end ArrowTime.Code
