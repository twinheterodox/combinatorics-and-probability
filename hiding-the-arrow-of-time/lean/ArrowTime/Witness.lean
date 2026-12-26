module
public import ArrowTime.Exchange
@[expose] public section

/-! A witness is a parity of output coordinates which vanishes on every
codeword but takes value one on the offset. Separate the two projected
cosets by a linear functional, then recover its actual set of coordinates. -/

noncomputable section
open Finset
namespace ArrowTime

abbrev Bit := ZMod 2

theorem bit_one : ∀ b : Bit, b ≠ 0 → b = 1 := by decide
theorem bit_dbl : ∀ b : Bit, b + b = 0 := by decide

def toBool (b : Bit) : Bool := decide (b = 1)

theorem toBool_add : ∀ b c : Bit, toBool (b+c) = (toBool b ^^ toBool c) := by decide
theorem toBool_zero : toBool 0 = false := by decide

namespace Code
variable {I U : Type} [AddCommGroup U] [Module Bit U]
variable (A : U →ₗ[Bit] (I → Bit)) (a : I → Bit)

/-- The parity test on these rows returns the message bit identically. -/
def Witness (T : Finset I) : Prop :=
  (∀ u, ∑ i ∈ T, A u i = 0) ∧ ∑ i ∈ T, a i = 1

variable [DecidableEq I]

def clip (S : Finset I) : (I → Bit) →ₗ[Bit] (I → Bit) where
  toFun x i := if i ∈ S then x i else 0
  map_add' := by intros; ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' := by intros; ext i; by_cases h : i ∈ S <;> simp [h]

theorem clip_apply (S : Finset I) (x : I → Bit) (i : I) :
    clip S x i = if i ∈ S then x i else 0 := rfl

theorem clip_eq (S : Finset I) (x y : I → Bit) :
    clip S x = clip S y ↔ ∀ i ∈ S, x i = y i := by
  constructor
  · intro e i hi
    simpa only [clip_apply, ite_eq_left hi] using congrFun e i
  · intro h
    funext i
    by_cases hi : i ∈ S
    · simp only [clip_apply, ite_eq_left hi, h i hi]
    · simp only [clip_apply, ite_eq_right hi]

def basisBit (i : I) : I → Bit := Pi.single i 1

theorem clip_sum (S : Finset I) (x : I → Bit) :
    clip S x = ∑ i ∈ S, x i • basisBit i := by
  funext j
  simp [clip_apply, basisBit, Pi.single_apply]

theorem support_parity (S : Finset I) (φ : (I → Bit) →ₗ[Bit] Bit) :
    ∃ T ⊆ S, ∀ x : I → Bit, φ (clip S x) = ∑ i ∈ T, x i := by
  refine ⟨S.filter (fun i => φ (basisBit i) ≠ 0), filter_subset _ _, fun x => ?_⟩
  rw [clip_sum, map_sum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  by_cases hi : φ (basisBit i) = 0
  · simp [hi]
  · rw [ite_eq_left hi, bit_one _ hi, mul_one]

theorem avoid_iff (S : Finset I) :
    (∃ u, ∀ i ∈ S, A u i = a i) ↔ ∀ T ⊆ S, ¬ Witness A a T := by
  constructor
  · rintro ⟨u,hu⟩ T hT ⟨hz,ho⟩
    have eq : ∑ i ∈ T, A u i = ∑ i ∈ T, a i :=
      sum_congr rfl fun i hi => hu i (hT hi)
    rw [hz, ho] at eq
    exact zero_ne_one eq
  · intro h
    by_contra nh
    have missing : clip S a ∉ LinearMap.range ((clip S).comp A) := by
      rintro ⟨u,hu⟩
      exact nh ⟨u,(clip_eq S (A u) a).mp hu⟩
    obtain ⟨φ,ne,ker⟩ := Submodule.exists_le_ker_of_notMem missing
    obtain ⟨T,sub,parity⟩ := support_parity S φ
    apply h T sub
    constructor
    · intro u
      rw [← parity]
      exact LinearMap.mem_ker.mp (ker (LinearMap.mem_range_self ((clip S).comp A) u))
    · rw [← parity]
      exact bit_one _ ne

variable [Fintype U]

def sameLaw (S : Finset I) : Prop :=
  ∀ f : (I → Bit) → ℝ,
    ∑ u, uniformMass U * f (clip S (A u)) =
      ∑ u, uniformMass U * f (clip S (A u + a))

theorem law_iff (S : Finset I) : sameLaw A a S ↔ ∀ T ⊆ S, ¬ Witness A a T := by
  rw [← avoid_iff]
  constructor
  · intro h
    by_contra nh
    classical
    let f : (I → Bit) → ℝ := fun y => if y = clip S a then 1 else 0
    have vanish (u : U) : f (clip S (A u)) = 0 :=
      ite_eq_right (fun e => nh ⟨u,(clip_eq S (A u) a).mp e⟩)
    have hp : 0 < ∑ u, uniformMass U * f (clip S (A u + a)) := by
      refine sum_pos' (fun u _ => mul_nonneg (uniformMass_pos U).le ?_) ⟨0,mem_univ _,?_⟩
      · dsimp [f]; split <;> norm_num
      · simpa [f] using uniformMass_pos U
    have eq := h f
    simp_rw [vanish, mul_zero, sum_const_zero] at eq
    exact hp.ne eq
  · rintro ⟨u,hu⟩ f
    have h := (clip_eq S (A u) a).mpr hu
    symm
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun v => ?_
    simp only [Equiv.coe_addRight, map_add, h]

end Code
end ArrowTime
