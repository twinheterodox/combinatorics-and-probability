module

public import DiceCrossing.Coordinates

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

/-- Both new weights have the same (possibly signed) denominator. -/
structure Plate where
  t : Tri
  d : ℤ
  u : Tri
  v : Tri
  deriving DecidableEq

namespace Plate
open Tri
variable (p : Plate) {a u v : ℝ}

structure At (a u v : ℝ) : Prop where
  law : Law a p.t
  den : p.d ≠ 0
  left : p.u.eval a = p.d*u
  right : p.v.eval a = p.d*v

def amount (s : Row) :=
  let d := p.d
  let e := d*d
  let ub := p.u.sub (p.t.step p.u)
  let av := p.t.step p.v
  let uv := p.t.times p.u p.v
  (sc (s.i*e) x).add ((sc (s.j*e) b).add ((sc (s.r*d) p.u).add ((sc (s.y*d) p.v).add
    ((sc (s.k*e) w).add ((sc (s.l*d) ub).add ((sc (s.g*d) av).add (sc s.z uv)))))))

def accepts (s : Row) : Bool := decide (p.amount s = num (p.d*p.d))

theorem accepts_of (h : p.At a u v) {s : Row} (hs : s.mass a u v = 1) :
    p.accepts s = true := by
  apply decide_eq_true
  apply exactness h.law
  simp only [amount,ev_add,ev_sc,ev_x,ev_b,ev_w,ev_sub,ev_step h.law,ev_times h.law,
    h.left,h.right,ev_num,Int.cast_mul,Int.cast_natCast]
  unfold Row.mass at hs
  linear_combination (p.d:ℝ)^2*hs

def permits (f : Row → Bool) := (Row.pool.filter f).any p.accepts

theorem permits_of (h : p.At a u v) {s : Row} (hs : s.Valid a u v)
    {f : Row → Bool} (e : f s = true) : p.permits f = true :=
  List.any_eq_true.mpr ⟨_,List.mem_filter.mpr ⟨hs.1,e⟩,p.accepts_of h hs.2⟩

def active := Row.pool.filter p.accepts

theorem contains (h : p.At a u v) {s : Row} (hs : s.Valid a u v) : s ∈ p.active :=
  List.mem_filter.mpr ⟨hs.1,p.accepts_of h hs.2⟩

end Plate
end DiceCrossing
