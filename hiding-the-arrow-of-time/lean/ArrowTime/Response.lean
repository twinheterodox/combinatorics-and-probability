module
public import ArrowTime.FreeRows
public import ArrowTime.Split
@[expose] public section

/-! Source and response sites on the rectangle. A permutation changing
only unobserved sources can add any prescribed vector to the prediction.
It leaves every response site, including those not read, unchanged. -/

noncomputable section
open Finset
namespace ArrowTime

def ofBool (b : Bool) : Bit := if b then 1 else 0
theorem to_ofBool : ∀ b, toBool (ofBool b) = b := by decide
theorem of_mask : ∀ a b, ofBool (toBool a ^^ b) = a + ofBool b := by decide

structure Response (w L : ℕ) (I J C : Type) [Fintype I] [Fintype J] where
  slots : J ⊕ C ≃ Site w L
  source : I ↪ C
  matrix : I → Option J → Bit
  good : Code.Good matrix

namespace Response

variable {w L : ℕ} {I J C : Type} [Fintype I] [Fintype J] (a : Response w L I J C)

def input : I ↪ Site w L where
  toFun i := a.slots (.inr (a.source i))
  inj' := fun _ _ e => a.source.injective (Sum.inr.inj (a.slots.injective e))

def reply (x : Frame w L) : J → Bool := (unpair a.slots x).1

def predict (x : Frame w L) : J → Bool :=
  fun j => toBool (Code.dual a.matrix (fun i => ofBool (x (a.input i))) j)

def liftMask (z : I → Bit) : Frame w L :=
  Function.extend a.input (fun i => toBool (z i)) (fun _ => false)

theorem lift_input (z : I → Bit) (i : I) : a.liftMask z (a.input i) = toBool (z i) :=
  a.input.injective.extend_apply _ _ i

theorem lift_reply (z : I → Bit) (j : J) : a.liftMask z (a.slots (.inl j)) = false := by
  apply Function.extend_apply'
  rintro ⟨i,hi⟩
  exact Sum.inr_ne_inl (a.slots.injective hi)

theorem mask_predict (z : I → Bit) (x : Frame w L) :
    a.predict (maskPerm (a.liftMask z) x) =
      maskPerm (fun j => toBool (Code.dual a.matrix z j)) (a.predict x) := by
  have eq : (fun i => ofBool (maskPerm (a.liftMask z) x (a.input i))) =
      z + (fun i => ofBool (x (a.input i))) := by
    funext i
    rw [maskPerm_apply,lift_input,of_mask]
    rfl
  funext j
  unfold predict
  rw [eq,map_add, Pi.add_apply,toBool_add]
  rfl

variable [DecidableEq I] [DecidableEq J]

theorem change_prediction (S : Finset (Site w L)) (hs : 16 * S.card ≤ Fintype.card I)
    (q : J → Bool) : ∃ E : Equiv.Perm (Frame w L), ∀ x,
      Agrees S x (E x) ∧ a.reply (E x) = a.reply x ∧
      a.predict (E x) = maskPerm q (a.predict x) := by
  let T := S.preimage a.input a.input.injective.injOn
  have card : T.card ≤ S.card :=
    card_le_card_of_injOn a.input (fun _ hi => mem_preimage.mp hi) a.input.injective.injOn
  obtain ⟨z,hz,eq⟩ := Code.free_rows a.matrix a.good T
    ((Nat.mul_le_mul_left _ card).trans hs) (fun j => ofBool (q j))
  refine ⟨maskPerm (a.liftMask z), fun x => ⟨?_,?_,?_⟩⟩
  · intro p hp
    have zero : a.liftMask z p = false := by
      by_cases he : ∃ i, a.input i = p
      · obtain ⟨i,rfl⟩ := he
        rw [lift_input, hz i (mem_preimage.mpr hp), toBool_zero]
      · exact Function.extend_apply' _ _ p he
    simp [maskPerm_apply,zero]
  · funext j
    simp [reply,unpair_fst,maskPerm_apply,lift_reply]
  · simp only [mask_predict,eq,to_ofBool]

theorem predict_mean (S : Finset (Site w L)) (hs : 16 * S.card ≤ Fintype.card I)
    (m : Frame w L → ℝ)
    (fixed : ∀ x y, Agrees S x y → a.reply y = a.reply x → m y = m x)
    (f : (J → Bool) → ℝ) :
    ∑ x, m x * f (a.predict x) = (∑ x, m x) * ∑ z, uniformMass (J → Bool) * f z := by
  have move (q : J → Bool) :
      ∑ x, m x * f (maskPerm q (a.predict x)) = ∑ x, m x * f (a.predict x) := by
    obtain ⟨E,h⟩ := a.change_prediction S hs q
    refine Fintype.sum_equiv E _ _ fun x => ?_
    rw [fixed x _ (h x).1 (h x).2.1,(h x).2.2]
  have shift (x : Frame w L) :
      ∑ q, uniformMass (J → Bool) * f (maskPerm q (a.predict x)) =
        ∑ z, uniformMass (J → Bool) * f z :=
    Fintype.sum_equiv (maskPerm (a.predict x)) _ _ fun q => by rw [maskPerm_comm]
  calc
    _ = ∑ q : J → Bool, uniformMass (J → Bool) * ∑ x, m x * f (maskPerm q (a.predict x)) := by
      simp_rw [move]
      rw [← sum_mul,uniformMass_sum,one_mul]
    _ = ∑ x, m x * ∑ q, uniformMass (J → Bool) * f (maskPerm q (a.predict x)) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun q _ => mul_left_comm _ _ _
    _ = _ := by simp_rw [shift]; rw [← sum_mul]

end Response
end ArrowTime
