module

public import DiceCrossing.Rows

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Tri

def num (z : ℤ) : Tri := ⟨z,0,0⟩
def unit : Tri := num 1
def x : Tri := ⟨0,1,0⟩
def b : Tri := ⟨1,-1,0⟩
def w : Tri := ⟨0,1,-1⟩
def add (p q : Tri) : Tri := ⟨p.k+q.k,p.l+q.l,p.m+q.m⟩
def sub (p q : Tri) : Tri := ⟨p.k-q.k,p.l-q.l,p.m-q.m⟩
def sc (z : ℤ) (p : Tri) : Tri := ⟨z*p.k,z*p.l,z*p.m⟩
def step (t p : Tri) : Tri := ⟨-t.k*p.m,p.k-t.l*p.m,p.l-t.m*p.m⟩
def times (t p q : Tri) : Tri :=
  (sc p.k q).add ((sc p.l (step t q)).add (sc p.m (step t (step t q))))

variable {a : ℝ} {t : Tri}

@[simp] theorem ev_num (n : ℤ) : (num n).eval a = n := by simp [num,eval]
@[simp] theorem ev_unit : unit.eval a = 1 := by simp [unit]
@[simp] theorem ev_x : x.eval a = a := by simp [x,eval]
@[simp] theorem ev_b : b.eval a = 1-a := by simp [b,eval]; ring
@[simp] theorem ev_w : w.eval a = a*(1-a) := by simp [w,eval]; ring
@[simp] theorem ev_add (p q : Tri) : (p.add q).eval a = p.eval a + q.eval a := by
  simp [add,eval]; ring
@[simp] theorem ev_sub (p q : Tri) : (p.sub q).eval a = p.eval a - q.eval a := by
  simp [sub,eval]; ring
@[simp] theorem ev_sc (n : ℤ) (p : Tri) : (sc n p).eval a = n*p.eval a := by
  simp [sc,eval]; ring
theorem ev_step (h : Law a t) (p : Tri) : (t.step p).eval a = p.eval a*a := by
  have e := h.root
  unfold root eval at e
  simp [step,eval]
  linear_combination -(p.m:ℝ)*e

theorem ev_times (h : Law a t) (p q : Tri) :
    (t.times p q).eval a = p.eval a*q.eval a := by
  simp [times,ev_step h]
  unfold eval
  ring

theorem exactness (h : Law a t) (p q : Tri) (e : p.eval a = q.eval a) : p = q := by
  have eq : ((p.k-q.k:ℤ):ℝ) + (p.l-q.l:ℤ)*a + (p.m-q.m:ℤ)*a^2 = 0 := by
    unfold eval at e; push_cast; linarith
  obtain ⟨r,s,v⟩ := h.lin (p.k-q.k:ℤ) (p.l-q.l:ℤ) (p.m-q.m:ℤ) (by exact_mod_cast eq)
  have a1 : p.k=q.k := sub_eq_zero.mp (by exact_mod_cast r)
  have a2 : p.l=q.l := sub_eq_zero.mp (by exact_mod_cast s)
  have a3 : p.m=q.m := sub_eq_zero.mp (by exact_mod_cast v)
  cases p; cases q; congr
end Tri
end DiceCrossing
