module

public import DiceCrossing.HandConic

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {a : ℝ}

namespace Hand
variable (t : Hand B)

theorem tail_zero (t : Hand B) {x : ℝ} (hx : x ≠ 1)
    (i : ℤ) (hi : B.labels.max' B.nonempty - base B ≤ i) : bit B x i = 0 := by
  apply bit_off
  rintro ⟨hj,he⟩
  have hl := B.labels.le_max' _ hj
  rw [show base B+i = B.labels.max' B.nonempty by omega,t.right] at he
  exact hx he.symm

theorem last_light (h : Letac.uniform A B) (c : Chart A a) (ha : a+t.a=1)
    (f g : Probe) (hf : f 1 = 0) (hg : g 1 = 0)
    (hf' : f a ≠ 0) (hg' : g a = 0) (hu : g (a*t.a) ≠ 0) :
    bit B t.a (B.labels.max' B.nonempty - base B - t.f) = 1 := by
  obtain ⟨Q,eq,q,rq⟩ := stamp_tail t.first t.firstLo
  obtain ⟨R,er,r,rr⟩ := stamp_tail t.second t.secondLo
  obtain ⟨x,y,z,w,hx,e⟩ := t.equation h c ha f g hf hg hf' hg' hu
  rw [eq,er] at e
  have l : bit B 1 0 = 1 := bit_one.mpr (by rw [add_zero]; exact ⟨min'_mem ..,t.left⟩)
  have pl : (stamp B 1).coeff 0 = 1 := by rw [stamp_at,Nat.cast_zero,l]; simp
  obtain ⟨ep,u,v,ee⟩ := extraction t.pos t.later pl q r x y z w hx e
  rw [ep,Nat.cast_mul,Nat.cast_ofNat] at rr
  let m := B.labels.max' B.nonempty - base B
  have st : bit B t.u (2*t.f) = 1 := by
    simpa [ep] using t.second
  have lo (i : ℤ) (hi : i < 0) : bit B t.u (i+2*t.f) = 0 :=
    t.secondLo _ (by rw [ep]; push_cast; omega)
  let s : Indicators := {
    f := t.f
    pos := t.pos
    F := bit B 1
    G := fun i => bit B t.a (i+t.f)
    H := fun i => bit B t.u (i+2*t.f)
    bits := fun i => ⟨(bit_bound ..).1,(bit_bound ..).2,(bit_bound ..).1,
      (bit_bound ..).2,bit_bound ..⟩
    disj := fun i => by simpa only [sub_add_cancel] using t.disjoint_bits i
    start := ⟨l,by simpa using t.first,by simpa using st⟩
    neg := fun i hi => ⟨bit_negative _ hi,t.firstLo _ (by omega),lo i hi⟩
    P := stamp B 1
    Q := Q
    R := R
    readF := read_stamp B 1
    readG := rq
    readH := rr
    c := u
    d := v
    eq := ee }
  have hm : bit B 1 m = 1 := bit_one.mpr (by
    unfold m; rw [add_sub_cancel]; exact ⟨max'_mem ..,t.right⟩)
  have z0 : bit B t.a (m-2*t.f+t.f) = 1 :=
    s.last m hm (fun _ hi => t.tail_zero t.small.2.ne _ hi)
      (fun _ hi => t.tail_zero t.other.2.ne _ hi)
  rw [show m-2*(t.f:ℤ)+t.f=m-t.f by omega] at z0
  exact z0
end Hand
end DiceCrossing
