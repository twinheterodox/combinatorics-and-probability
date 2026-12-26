module
public import ArrowTime.Pairing
@[expose] public section

/-! A swap followed by an independent binary increment. The swap can have
fixed points for spare sites. The increment law is arbitrary in this file. -/

noncomputable section
open Finset
namespace ArrowTime

variable {I : Type}

def maskPerm (m : I → Bool) : Equiv.Perm (I → Bool) :=
  Function.Involutive.toPerm (fun x i => m i ^^ x i) (by
    intro x
    funext i
    simp)

theorem maskPerm_apply (m x : I → Bool) (i : I) : maskPerm m x i = (m i ^^ x i) := rfl

theorem maskPerm_twice (m x : I → Bool) : maskPerm m (maskPerm m x) = x := by
  funext i
  simp [maskPerm_apply]

theorem maskPerm_comm (m x : I → Bool) : maskPerm m x = maskPerm x m := by
  funext i
  exact Bool.xor_comm _ _

def uniformMass (X : Type) [Fintype X] : ℝ := (Fintype.card X : ℝ)⁻¹

theorem uniformMass_pos (X : Type) [Fintype X] [Nonempty X] : 0 < uniformMass X := by
  unfold uniformMass
  positivity

theorem uniformMass_sum (X : Type) [Fintype X] [Nonempty X] :
    ∑ _ : X, uniformMass X = 1 := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [uniformMass, h]

structure LayerSwap (w L : ℕ) where
  site : Equiv.Perm (Site w L)
  twice : Function.Involutive site

namespace LayerSwap

variable {w L k : ℕ} (p : LayerSwap w L)

def act : Equiv.Perm (Frame w L) :=
  Function.Involutive.toPerm (fun x i => x (p.site i)) (by
    intro x
    funext i
    exact congrArg x (p.twice i))

theorem act_apply (x : Frame w L) (i : Site w L) : p.act x i = x (p.site i) := rfl

theorem act_twice (x : Frame w L) : p.act (p.act x) = x := by
  funext i
  exact congrArg x (p.twice i)

def increment (x y : Frame w L) : Frame w L := maskPerm (p.act x) y

theorem reverse_increment (x y : Frame w L) :
    p.increment y x = p.act (p.increment x y) := by
  funext i
  simp only [increment, maskPerm_apply, act_apply, p.twice i]
  exact Bool.xor_comm _ _

variable (q : Frame w L → ℝ)

def kernel (x y : Frame w L) : ℝ := q (p.increment x y)

theorem row (x : Frame w L) : ∑ y, p.kernel q x y = ∑ z, q z :=
  Equiv.sum_comp (maskPerm (p.act x)) q

theorem column (y : Frame w L) : ∑ x, p.kernel q x y = ∑ z, q z := by
  refine Fintype.sum_equiv (p.act.trans (maskPerm y)) _ q fun x => ?_
  exact congrArg q (maskPerm_comm _ _)

theorem stationary (hq : ∑ z, q z = 1) (y : Frame w L) :
    ∑ x, uniformMass (Frame w L) * p.kernel q x y = uniformMass (Frame w L) := by
  rw [← mul_sum, p.column, hq, mul_one]

def joint (x y : Frame w L) : ℝ := uniformMass (Frame w L) * p.kernel q x y

/-- With equal priors the full frames give precisely the optimal test between
the increment and its layer exchange. -/
theorem error_increment :
    error (p.joint q) = (∑ z, min (q z) (q (p.act z))) / 2 := by
  let g := fun z => min (q z) (q (p.act z))
  have e (x y) : min (p.joint q x y) (p.joint q y x) =
      uniformMass (Frame w L) * g (p.increment x y) := by
    unfold joint kernel
    rw [p.reverse_increment x y]
    exact (mul_min_of_nonneg _ _ (uniformMass_pos (Frame w L)).le).symm
  unfold error
  simp_rw [e]
  have rowEq (x : Frame w L) : (∑ y, uniformMass (Frame w L) * g (p.increment x y)) = uniformMass (Frame w L) * ∑ z, g z := by
    rw [← mul_sum]
    exact congrArg (fun a => uniformMass (Frame w L) * a) (p.row g x)
  simp_rw [rowEq]
  rw [← sum_mul, uniformMass_sum, one_mul]

/-- A deterministic test returning true for reverse play. -/
theorem error_le_of_decoder (back : Frame w L → Bool) {η : ℝ}
    (forward : (∑ z, if back z then q z else 0) ≤ η)
    (reverse : (∑ z, if back (p.act z) then 0 else q z) ≤ η) :
    error (p.joint q) ≤ η := by
  have h : (∑ z, if back z then 0 else q (p.act z)) ≤ η := by
    have eq := Equiv.sum_comp p.act (fun z => if back (p.act z) then 0 else q z)
    simp only [p.act_twice] at eq
    exact eq.le.trans reverse
  rw [p.error_increment]
  have le : (∑ z, min (q z) (q (p.act z))) ≤
      (∑ z, if back z then q z else 0) + (∑ z, if back z then 0 else q (p.act z)) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    cases h : back z <;> simp
  linarith

def HasMasks (k : ℕ) : Prop :=
  ∀ S : Finset (Site w L), S.card ≤ k → ∃ m : Frame w L,
    (∀ i ∈ S, m i = false) ∧ ∀ z, q z = q (maskPerm m (p.act z))

theorem pairing (masks : p.HasMasks q k) : EndpointPairing (p.kernel q) k := by
  intro S b
  obtain ⟨m, vanishes, exchange⟩ := masks S b
  have changeEnd (x y : Frame w L) : p.kernel q x y = p.kernel q y (maskPerm m x) := by
    rw [kernel, kernel, exchange, ← p.reverse_increment]
    congr 1
    funext i
    simp only [increment, maskPerm_apply]
    exact Bool.xor_left_comm _ _ _
  refine ⟨maskPerm m, ?_, ?_, changeEnd⟩
  · intro x i hi
    simp [maskPerm_apply, vanishes i hi]
  · intro x y
    simpa only [maskPerm_twice] using (changeEnd (maskPerm m y) x).symm

theorem blind (masks : p.HasMasks q k) :
    Blind (fun _ => uniformMass (Frame w L)) (p.kernel q) k :=
  (p.pairing q masks).adaptive _

end LayerSwap
end ArrowTime
