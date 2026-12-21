module

public import DiceCrossing.Deck

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Together Letac.Rolls
namespace Layout

variable {a u v : ℝ} {q e s : Row} {t : Tri}

theorem alone_eq (he : e.mass a u v = 1) (h : solo e = true) :
    (Together.residual e).eval a = u ∧ (Together.residual e).m = 1 := by
  obtain ⟨r,y,k,l,g,z⟩ := of_decide_eq_true h
  simp only [Row.mass,r,y,k,l,g,z,Nat.cast_one,Nat.cast_zero] at he
  constructor
  · rw [eval_residual,rest,k]; push_cast; linarith
  simp [Together.residual,Tri.sub,Tri.sc,Tri.add,Tri.unit,Tri.num,Tri.x,Tri.b,Tri.w,k]

theorem between_deck (h : Law a t) (hu : ¬ affine a u) (hv : ¬ affine (1-a) v)
    (he : e.Valid a u v) (hq : q.Valid a u v) (hs : s.Valid a u v)
    (h₁ : solo e = true) (h₂ : between q = true) (h₃ : alone s = true)
    (hc : coverMiddle e q = true) : ∃ P : Plate, P.At a u v ∧ inMiddle e q P = true := by
  have pass := List.all_eq_true.mp hc s (List.mem_filter.mpr ⟨hs.1,h₃⟩)
  obtain ⟨lo,m⟩ := alone_eq he.2 h₁
  have e2 := hq.2
  have e3 := hs.2
  obtain ⟨y,l,g,z,_⟩ := of_decide_eq_true h₂
  obtain ⟨ll,gg,zz⟩ := of_decide_eq_true h₃
  simp only [Row.mass,y,l,g,z,ll,gg,zz,Nat.cast_one,Nat.cast_zero] at e2 e3
  let V := (Together.residual q).sub (Tri.sc q.r (Together.residual e))
  have hi : V.eval a = v := by
    simp [V,eval_residual q,lo,rest]; linarith
  let P : Plate := ⟨t,1,Together.residual e,V⟩
  have atP : P.At a u v := ⟨h,one_ne_zero,by simp [P,lo],by simp [P,hi]⟩
  refine ⟨P,atP,Plate.run atP hu hv ?_⟩
  apply Tri.recover h (f:=fun t => Plate.check ⟨t,1,Together.residual e,V⟩ (inMiddle e q)) _ (show -(Together.residual e).m ≠ 0 by rw [m]; decide) pass
  change ((linPart (1+s.r) (-1) (Together.residual e)).add (Tri.sc s.y V) |>.sub (Together.residual s)).eval a + _ = 0
  rw [Tri.ev_sub,Tri.ev_add,ev_lin,Tri.ev_sc,lo,hi,eval_residual,rest]
  push_cast
  linarith

theorem last_deck (h : Law a t) (hu : ¬ affine a u) (hv : ¬ affine (1-a) v)
    (he : e.Valid a u v) (hq : q.Valid a u v) (hs : s.Valid a u v)
    (h₁ : solo e = true) (h₂ : new q = true) (h₃ : Later.third e 0 s = true)
    (hc : coverLast e s = true) : ∃ P : Plate, P.At a u v ∧ inLast e s P = true := by
  have pass := List.all_eq_true.mp hc q (List.mem_filter.mpr ⟨hq.1,h₂⟩)
  obtain ⟨lo,m⟩ := alone_eq he.2 h₁
  have e2 := hq.2
  have e3 := hs.2
  obtain ⟨y,g,z⟩ := of_decide_eq_true h₂
  obtain ⟨_,Y,_,ll,gg,zz⟩ := of_decide_eq_true h₃
  simp only [Row.mass,y,g,z,Y,ll,gg,zz,Nat.cast_one,Nat.cast_zero] at e2 e3
  let U := Together.residual e
  let V := ((Together.residual q).sub (Tri.sc q.r U)).sub (Tri.sc q.l (U.sub (t.step U)))
  have hi : V.eval a = v := by
    simp [V,U,eval_residual q,lo,Tri.ev_step h,rest]; linarith
  let P : Plate := ⟨t,1,U,V⟩
  have atP : P.At a u v := ⟨h,one_ne_zero,by simp [P,U,lo],by simp [P,hi]⟩
  refine ⟨P,atP,Plate.run atP hu hv ?_⟩
  apply Tri.recover h (f:=fun t => Plate.check ⟨t,1,U,((Together.residual q).sub (Tri.sc q.r U)).sub (Tri.sc q.l (U.sub (t.step U)))⟩ (inLast e s)) _ (show -(Together.residual e).m ≠ 0 by rw [m]; decide) pass
  rw [Tri.ev_sub,ev_lin,lo,eval_residual,rest]
  push_cast
  linarith
end Layout
end DiceCrossing
