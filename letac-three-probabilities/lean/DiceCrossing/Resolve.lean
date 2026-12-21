module

public import DiceCrossing.FiveCases

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac.Rolls
namespace Five

def options (x y z : ℝ) := z = 0 ∨ z = x ∨ z = y

structure Row (a b u v t l r : ℝ) : Prop where
  ha : free a
  hh : high a
  ha' : 0 < a ∧ a < 1
  hb' : 0 < b ∧ b < 1
  hu' : 0 < u ∧ u < 1
  hv' : 0 < v ∧ v < 1
  sum : a+b=1
  eq2 : u+t+a*b=1
  eq3 : l+r+a*t+u*b=1
  finish : ∃ w x y z : ℝ,
    options a u w ∧ options b v x ∧ options a u y ∧ options b v z ∧
    w+x+a*r+u*t+l*b=1 ∧ y+z+a*x+u*r+l*t+w*b=1

variable {a b u v t l r w x y z : ℝ}

theorem choose {A U : Poly} {d : ℝ} (ea : val a A = x*d) (eu : val a U = y*d)
    (h : options x y z) : ∃ p ∈ [([]:Poly), A, U], val a p = z*d := by
  rcases h with h|h|h
  · exact ⟨[],by simp,by simp [h,val]⟩
  · exact ⟨A,by simp,by rwa [h]⟩
  exact ⟨U,by simp,by rwa [h]⟩

theorem resolve (e : Start) (hr : e.ruled) (h : Row a b u v t l r)
    (he : e.realizes a b u v t l r) : False := by
  obtain ⟨d,A,B,U,V,T,L,R⟩ := he
  obtain ⟨w,x,y,z,hw,hx,hy,hz,p,q⟩ := h.finish
  obtain ⟨W,hw',w'⟩ := choose A U hw
  obtain ⟨X,hx',x'⟩ := choose B V hx
  obtain ⟨Y,hy',y'⟩ := choose A U hy
  obtain ⟨Z,hz',z'⟩ := choose B V hz
  obtain ⟨cs,hcs⟩ := hr
  obtain ⟨zs,hzs⟩ := e.proves hcs (W,X)
    (List.mem_flatMap.mpr ⟨W,hw',List.mem_map.mpr ⟨X,hx',rfl⟩⟩)
  obtain ⟨c,hc⟩ := e.both _ hzs (Y,Z)
    (List.mem_flatMap.mpr ⟨Y,hy',List.mem_map.mpr ⟨Z,hz',rfl⟩⟩)
  apply exclude a h.ha h.hh hc
  · simp only [Start.fourth,eval_minus,eval_mul,eval_plus,A,B,U,T,L,R,w',x']
    linear_combination (val a e.D)^2 * p
  simp only [Start.fifth,eval_minus,eval_mul,eval_plus,A,B,U,T,L,R,w',x',y',z']
  linear_combination (val a e.D)^2 * q

theorem Row.diagonal (h : Row a b u v v l r) :
    ¬ ((l=0 ∧ r=0) ∨ (l=a ∧ r=b) ∨ (l=u ∧ r=v)) := by
  have e := h.eq3
  have m := h.eq2
  have s := h.sum
  rintro (⟨e₁,e₂⟩|⟨e₁,e₂⟩|⟨e₁,e₂⟩)
  · linarith [mul_lt_mul_of_pos_left h.hv'.2 h.ha'.1,mul_lt_mul_of_pos_right h.hu'.2 h.hb'.1]
  · linarith [mul_pos h.ha'.1 h.hv'.1,mul_pos h.hu'.1 h.hb'.1]
  have h1 := mul_pos h.ha'.1 h.ha'.1
  have h2 := mul_pos h.hb'.1 h.hb'.1
  rcases le_total a b with hle|hle
  · have ha : b < u+v := by nlinarith
    linarith [mul_lt_mul_of_pos_left ha h.ha'.1,mul_le_mul_of_nonneg_left hle h.hu'.1.le]
  have hb : a < u+v := by nlinarith
  linarith [mul_lt_mul_of_pos_left hb h.hb'.1,mul_le_mul_of_nonneg_right hle h.hv'.1.le]

end Five
end DiceCrossing
