module

public import DiceCrossing.Frame

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {a b : ℝ}

theorem pick_probes (ha : free a) (hb : a+b=1) :
    ∃ f g : Probe, f 1 = 0 ∧ g 1 = 0 ∧ f a ≠ 0 ∧ g a = 0 ∧ g (a*b) ≠ 0 := by
  obtain ⟨f,hf,hf'⟩ := detects ha.irrational
  by_contra! h
  obtain ⟨r,t,ht⟩ := dual (x:=a*b) (a:=a) (fun g hg hga => h f g hf hg hf' hga)
  have e := ha r (t-1) 1 (by push_cast; rw [show b=1-a by linarith] at ht; linarith)
  exact one_ne_zero e.2.2

theorem project_read (B : Die) (f : Probe) {x : ℤ} (hx : x ∈ B.labels) :
    (project B f).coeff (x-base B).toNat = f (B.weight x) :=
  Encoding.read (base:=base B) (fun _ hj => B.labels.min'_le _ hj) hx _

theorem third (h : Letac.uniform A B) (c : Chart A a) {x : ℤ}
    (hx : x ∈ B.labels) (hb : a+B.weight x=1)
    (f g : Probe) (hf : f 1 = 0) (hg : g 1 = 0)
    (hf' : f a ≠ 0) (hg' : g a = 0) (hu : g (a*B.weight x) ≠ 0) :
    ∃ j ∈ B.labels, B.weight j ≠ 1 ∧ B.weight j ≠ B.weight x := by
  by_contra! n
  have z : project B g = 0 := by
    ext i
    rw [project,read_mask,coeff_zero]
    split
    next hh =>
      by_cases he : B.weight (base B+i) = 1
      · rwa [he]
      rw [n _ hh he,show B.weight x = 1-a by linarith,map_sub,hg,hg',sub_zero]
    rfl
  have eq := c.symmetry h hf hg
  rw [z,zero_mul,mul_eq_zero] at eq
  rcases eq with e|e
  · have a1 := project_read B f hx
    rw [e,coeff_zero,show B.weight x=1-a by linarith,map_sub,hf] at a1
    exact hf' (by linarith)
  · have a1 := project_read B (shift a g) hx
    rw [e,coeff_zero,shift_apply] at a1
    exact hu a1.symm

namespace Hand
variable (t : Hand B)

theorem projection (f : Probe) :
    project B f = C (f 1)*stamp B 1 + C (f t.a)*stamp B t.a + C (f t.u)*stamp B t.u := by
  ext i
  simp only [project,stamp,coeff_add,coeff_C_mul,read_mask]
  have l := t.small.2.ne
  have e := t.other.2.ne
  have n := t.ne
  by_cases hi : base B + i ∈ B.labels
  · rcases t.all _ hi with d|d|d <;> simp [hi,d,l,e,n,Ne.symm l,Ne.symm e,Ne.symm n]
  simp [hi]

end Hand
end DiceCrossing
