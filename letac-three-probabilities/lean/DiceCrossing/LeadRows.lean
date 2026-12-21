module

public import DiceCrossing.Equation

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die}

namespace Deal
variable (d : Deal A B)
include d

theorem times : 0 < d.t.f ∧ d.t.f < d.t.p ∧ d.t.p ≤ d.s.p ∧ d.s.f = d.t.f :=
  ⟨d.t.pos,d.t.later,d.order,d.ef⟩

theorem coeff (n : ℕ) :
    ∃ r s : ℚ, (r:ℝ) + s*d.t.a + cell A B d.t.u 1 n*d.t.u + cell A B 1 d.s.u n*d.s.u +
    cell A B d.t.a d.s.a n*(d.t.a*d.s.a) + cell A B d.t.u d.s.a n*(d.t.u*d.s.a) +
    cell A B d.t.a d.s.u n*(d.t.a*d.s.u) + cell A B d.t.u d.s.u n*(d.t.u*d.s.u) = 0 := by
  obtain ⟨r,e⟩ := d.row n
  exact ⟨r,_,e⟩

theorem baseRow :
    ∃ r s c : ℚ, (d.t.p < d.s.p → c = 0) ∧ (d.t.p = d.s.p → c = 1) ∧
    (r:ℝ) + s*d.t.a + d.t.u + c*d.s.u +
       cell A B d.t.a d.s.a d.t.p*(d.t.a*d.s.a) = 0 := by
  obtain ⟨r,s,e⟩ := d.coeff d.t.p
  have tm := d.times
  refine ⟨r,s,cell A B 1 d.s.u d.t.p,fun h => (d.t.top.mul d.s.bot).zero (by omega),
    fun h => (d.t.top.mul d.s.bot).one (by omega),?_⟩
  unfold cell at *
  rw [(d.t.bot.mul d.s.top).one (by omega),(d.t.bot.mul d.s.mid).zero (by omega),
    (d.t.mid.mul d.s.bot).zero (by omega),(d.t.bot.mul d.s.bot).zero (by omega)] at e
  simpa only [Rat.cast_zero,Rat.cast_one,one_mul,zero_mul,add_zero] using e

theorem upperRow :
    ∃ r s k l m c : ℚ, (d.t.p < d.s.p → c = 0) ∧ (d.t.p = d.s.p → c = 1) ∧
    (r:ℝ) + s*d.t.a + k*d.t.u + l*d.s.u + m*(d.t.a*d.s.a) + d.t.u*d.s.a +
      c*(d.t.a*d.s.u) = 0 := by
  obtain ⟨r,s,e⟩ := d.coeff (d.t.p+d.t.f)
  have tm := d.times
  refine ⟨r,s,cell A B d.t.u 1 (d.t.p+d.t.f),cell A B 1 d.s.u (d.t.p+d.t.f),
    cell A B d.t.a d.s.a (d.t.p+d.t.f),cell A B d.t.a d.s.u (d.t.p+d.t.f),
    fun h => (d.t.mid.mul d.s.bot).zero (by omega),
    fun h => (d.t.mid.mul d.s.bot).one (by omega),?_⟩
  unfold cell at *
  rw [(d.t.bot.mul d.s.mid).one (by omega),(d.t.bot.mul d.s.bot).zero (by omega)] at e
  simpa only [Rat.cast_zero,Rat.cast_one,one_mul,zero_mul,add_zero] using e

theorem squareRow :
    ∃ r s : ℚ, (r:ℝ) + s*d.t.a + cell A B d.t.u 1 (2*d.t.f)*d.t.u +
      cell A B 1 d.s.u (2*d.t.f)*d.s.u + d.t.a*d.s.a = 0 := by
  obtain ⟨r,s,e⟩ := d.coeff (2*d.t.f)
  have tm := d.times
  refine ⟨r,s,?_⟩
  unfold cell at *
  rw [(d.t.bot.mul d.s.mid).zero (by omega),(d.t.mid.mul d.s.bot).zero (by omega),
    (d.t.bot.mul d.s.bot).zero (by omega),(d.t.mid.mul d.s.mid).one (by omega)] at e
  simpa only [Rat.cast_zero,Rat.cast_one,one_mul,zero_mul,add_zero] using e

end Deal
end DiceCrossing
