module

public import DiceCrossing.Deck

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Together Letac.Rolls
namespace Layout

variable {a u v : ℝ} {p e s : Row} {t : Tri}

theorem unequal (h : Law a t) (hp : p.mass a u v = 1) (he : e.mass a u v = 1)
    (h₁ : early p = true) (h₂ : e.k=1 ∧ e.l=0 ∧ e.g=0 ∧ e.z=0) :
    e.r ≠ e.y := by
  intro eq
  obtain ⟨r,y,k,l,g,z⟩ := of_decide_eq_true h₁
  obtain ⟨K,L,G,Z⟩ := h₂
  simp only [Row.mass,r,y,k,l,g,z,K,L,G,Z,eq,Nat.cast_one,Nat.cast_zero] at hp he
  obtain ⟨_,_,b⟩ := h.lin (e.j-1-(e.y:ℚ)*(p.j-1)) (e.i-(e.j:ℚ)+1-(e.y:ℚ)*(p.i-p.j))
    (-1) (by push_cast; linear_combination he - (e.y:ℝ)*hp)
  norm_num at b

theorem pair_deck (h : Law a t) (hu : ¬ affine a u) (hv : ¬ affine (1-a) v)
    (hp : p.Valid a u v) (he : e.Valid a u v) (hs : s.Valid a u v)
    (h₁ : early p = true) (h₂ : two e = true) (h₃ : Together.next s = true)
    (hc : coverPair p = true) : ∃ P : Plate, P.At a u v ∧ inFirst P = true := by
  have pass := List.all_eq_true.mp (List.all_eq_true.mp hc e
    (List.mem_filter.mpr ⟨he.1,h₂⟩)) s (List.mem_filter.mpr ⟨hs.1,h₃⟩)
  have e1 := hp.2
  have e2 := he.2
  have e3 := hs.2
  obtain ⟨r,y,k,l,g,z⟩ := of_decide_eq_true h₁
  obtain ⟨n,K,L,G,Z⟩ := of_decide_eq_true h₂
  obtain ⟨ll,gg,zz⟩ := of_decide_eq_true h₃
  simp only [Row.mass,r,y,k,l,g,z,K,L,G,Z,ll,gg,zz,Nat.cast_one,Nat.cast_zero] at e1 e2 e3
  have d : denom e ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast n)
  have lo : (left p e).eval a = denom e*u := by
    simp [left,eval_residual,rest,k,K,denom]
    linear_combination (e.y:ℝ)*e1 - e2
  have hi : (right p e).eval a = denom e*v := by
    simp only [right,Tri.ev_sub,Tri.ev_sc,lo,eval_residual,rest,k,Nat.cast_zero]
    linear_combination -(denom e:ℝ)*e1
  let P : Plate := ⟨t,denom e,left p e,right p e⟩
  have atP : P.At a u v := ⟨h,d,lo,hi⟩
  refine ⟨P,atP,Plate.run atP hu hv ?_⟩
  have top : (right p e).m - (left p e).m ≠ 0 := by
    simp [right,left,Tri.sub,Tri.sc,Together.residual,Tri.add,Tri.unit,Tri.num,Tri.x,Tri.b,Tri.w,k,K]
  unfold pair at pass
  apply Tri.recover h (f:=fun t => Plate.check ⟨t,denom e,left p e,right p e⟩ inFirst) _ top pass
  simp only [Tri.ev_add,Tri.ev_sub,ev_lin,Tri.ev_sc,eval_residual,lo,hi,rest]
  push_cast
  linear_combination (denom e:ℝ)*e3
end Layout
end DiceCrossing
