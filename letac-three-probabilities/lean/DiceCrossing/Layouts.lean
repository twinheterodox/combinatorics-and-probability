module

public import DiceCrossing.ExtractCubic

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Tri Together

/-- The lower three coefficients of (c + dx) times a quadratic. -/
def linPart (c d : ℤ) (p : Tri) :=
  (sc c p).add (sc d ⟨0,p.k,p.l⟩)

theorem ev_lin (c d : ℤ) (p : Tri) (a : ℝ) :
    (linPart c d p).eval a = (c+d*a)*p.eval a - d*p.m*a^3 := by
  simp [linPart,Tri.eval,sc,Tri.add]
  ring

namespace Layout

def early (p : Row) := decide (p.r=1 ∧ p.y=1 ∧ p.k=0 ∧ p.l=0 ∧ p.g=0 ∧ p.z=0)
def two (e : Row) := decide (e.r≠e.y ∧ e.k=1 ∧ e.l=0 ∧ e.g=0 ∧ e.z=0)
def solo (e : Row) := decide (e.r=1 ∧ e.y=0 ∧ e.k=1 ∧ e.l=0 ∧ e.g=0 ∧ e.z=0)
def alone (s : Row) := decide (s.l=1 ∧ s.g=0 ∧ s.z=0)
def new (q : Row) := decide (q.y=1 ∧ q.g=0 ∧ q.z=0)
def between (q : Row) := decide (q.y=1 ∧ q.l=0 ∧ q.g=0 ∧ q.z=0 ∧
  (q.k=2 ∧ q.r≤1 ∨ q.k=1 ∧ (q.r=0 ∨ q.r=2) ∨ q.k=0 ∧ q.r=1))
def companion (q w : Row) :=
  decide (w.l=q.r+(if q.k=2 then 1 else 0) ∧ w.g=1 ∧ w.z=0)

def denom (e : Row) : ℤ := e.r - (e.y:ℤ)
def left (p e : Row) := (residual e).sub (sc e.y (residual p))
def right (p e : Row) := (sc (denom e) (residual p)).sub (left p e)

def pair (p e s : Row) (f : Plate → Bool) :=
  let u := left p e
  let v := right p e
  let m := ((linPart (1+s.r) (-1) u).add (linPart s.y 1 v)).sub (sc (denom e) (residual s))
  m.test (v.m-u.m) fun t => Plate.check ⟨t,denom e,u,v⟩ f

def middle (e q s : Row) (f : Plate → Bool) :=
  let u := residual e
  let v := (residual q).sub (sc q.r u)
  let m := ((linPart (1+s.r) (-1) u).add (sc s.y v)).sub (residual s)
  m.test (-u.m) fun t => Plate.check ⟨t,1,u,v⟩ f

def last (e s q : Row) (f : Plate → Bool) :=
  let u := residual e
  let m := (linPart (1+s.r) (-1) u).sub (residual s)
  m.test (-u.m) fun t =>
    let v := ((residual q).sub (sc q.r u)).sub (sc q.l (u.sub (t.step u)))
    Plate.check ⟨t,1,u,v⟩ f

end Layout
end DiceCrossing
