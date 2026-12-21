module

public import DiceCrossing.Backbone

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {P Q F J : ℚ[X]} {f g n m i j k : ℕ}

def blend (t : Hand A) (c : ℕ) := stamp A t.a + C (c:ℚ) * stamp A t.u

theorem blend_start (t : Hand A) (c : ℕ) : starts (blend t c) t.f := by
  obtain ⟨P,hp,he⟩ := t.mid
  obtain ⟨R,hr,_⟩ := t.bot
  refine ⟨P+C (c:ℚ)*(X^(t.p-t.f)*R),?_,?_⟩
  · rw [blend,hp,hr,show X^t.p*R = X^t.f*(X^(t.p-t.f)*R) from by
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le t.later.le]]
    ring
  rw [coeff_add,coeff_C_mul,he,coeff_X_pow_mul',ite_eq_right (by have := t.later; omega)]
  ring

theorem blend_binary (t : Hand A) {c : ℕ} (hc : c ≤ 1) : Binary (blend t c) := by
  intro n
  rw [blend,coeff_add,coeff_C_mul]
  rcases binary_stamp A t.a n with e|e
  · rw [e,zero_add]
    interval_cases c
    · simp [digit]
    simpa using binary_stamp A t.u n
  have a : PowerSeries.coeff n (ink A t.a) = 1 := by rwa [ink,Polynomial.coeff_coe]
  have r := ink_other _ a t.ne
  rw [ink,Polynomial.coeff_coe] at r
  simp [digit,e,r]

namespace Deal
variable (d : Deal A B)

theorem blend_left (c n : ℕ) :
    (blend d.t c * stamp B 1).coeff n = ((d.lineAt n).i + c*(d.lineAt n).r : ℕ) := by
  rw [blend,add_mul,mul_assoc,coeff_add,coeff_C_mul,Nat.cast_add,Nat.cast_mul,
    d.read_i,d.read_r]; rfl

theorem blend_right (c n : ℕ) :
    (stamp A 1 * blend d.s c).coeff n = ((d.lineAt n).j + c*(d.lineAt n).y : ℕ) := by
  rw [blend,mul_add,mul_left_comm (stamp A 1),coeff_add,coeff_C_mul,Nat.cast_add,Nat.cast_mul,
    d.read_j,d.read_y]; rfl

theorem blend_pair (a b n : ℕ) :
    (blend d.t a * blend d.s b).coeff n =
    ((d.lineAt n).k+a*(d.lineAt n).l+b*(d.lineAt n).g+a*b*(d.lineAt n).z : ℕ) := by
  have h : blend d.t a * blend d.s b =
      stamp A d.t.a * stamp B d.s.a +
      C (a:ℚ) * (stamp A d.t.u * stamp B d.s.a) +
      C (b:ℚ) * (stamp A d.t.a * stamp B d.s.u) +
      C (a:ℚ) * (C (b:ℚ) * (stamp A d.t.u * stamp B d.s.u)) := by unfold blend; ring
  rw [h]
  simp only [coeff_add,coeff_C_mul,Nat.cast_add,Nat.cast_mul,d.read_k,d.read_l,d.read_g,d.read_z,cell]
  ring

open Layout
theorem need_copy {rs : List Row} (hs : Cross.Listed d.colors (codes rs))
    (he : two (d.lineAt (2*d.t.f)) = true) (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    copyTest rs a b = true := by
  by_cases ht : rs.all (balanced a b) = true
  swap
  · simp [copyTest,ht]
  have all (n : ℕ) : balanced a b (d.lineAt n) = true := by
    by_cases h : d.lineAt n = blank
    · simp [balanced,h,blank]
    exact List.all_eq_true.mp ht _ (d.belongs hs h)
  have tm := d.times
  have tr : Tracks (stamp A 1) (stamp B 1) (blend d.t a) (blend d.s b) d.t.f := by
    refine ⟨stamp_base d.t,stamp_base d.s,binary_stamp _ _,binary_stamp _ _,d.unit_bound,
      blend_start ..,by rw [←d.ef]; exact blend_start ..,blend_binary _ ha,blend_binary _ hb,
      tm.1,?_⟩
    intro i hi
    rw [d.blend_left,d.blend_right]
    exact congrArg Nat.cast ((of_decide_eq_true (all (d.t.f+i))).2 (d.k_zero (by omega))
      (d.l_zero (by omega)) (d.g_zero (by omega)) (d.z_zero (by omega)))
  obtain ⟨x,y⟩ := tr.copies (by
    intro i _ _
    rw [d.blend_pair]
    exact_mod_cast (of_decide_eq_true (all _)).1)
  have u := x.entry tr.right
  have v := y.reverse tr.left
  rw [d.blend_left,d.no_f,d.no_sides.1,zero_add,sub_zero] at u
  rw [d.blend_right,d.no_f,d.no_sides.2,zero_add,sub_zero] at v
  have e : d.lineAt (2*d.t.f) ≠ blank := by
    intro eq; have k := d.core.1; rw [eq] at k; contradiction
  rw [copyTest,Bool.or_eq_true]
  refine Or.inr (List.any_eq_true.mpr ⟨_,d.belongs hs e,(Bool.and_eq_true ..).mpr
    ⟨he,decide_eq_true ?_⟩⟩)
  rw [two_mul]
  have f := (tr.lower (d.t.f+d.t.f)).bounds.2
  have g := (tr.upper (d.t.f+d.t.f)).bounds.2
  rw [←u] at f
  rw [←v] at g
  constructor
  · exact_mod_cast f
  exact_mod_cast g

end Deal

end DiceCrossing
