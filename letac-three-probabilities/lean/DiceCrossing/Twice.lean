module

public import DiceCrossing.Backbone

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {P Q F J : ℚ[X]} {f g n m i j k : ℕ}

namespace Deal
variable (d : Deal A B)

theorem cap (w : Row) (m : w ∈ Row.pool) : w.size ≤ 4 := by
  have e := (List.mem_filter.mp m).1
  simp only [Row.stock,List.mem_flatMap,List.mem_range,List.mem_map] at e
  obtain ⟨i,hi,j,hj,r,hr,y,hy,k,hk,l,hl,g,hg,z,hz,rfl⟩ := e
  simp only [Row.size]
  omega

theorem jump (four : few A B) (p : 2*d.t.f ≤ d.t.p) (hi : i < d.t.f)
    (h : d.matchesFirst i) :
    d.matchesFirst (i+1) ∨
    (0 < i ∧ (d.lineAt (2*d.t.f+i)).k = 2 ∧ d.units i=0 ∧
      (stamp A 1).coeff i = 0 ∧ (stamp B 1).coeff i = 0 ∧
      (stamp B d.s.a).coeff (d.t.f+i)=1) := by
  rcases (d.tracks p).step hi h.1 h.2 with ⟨a,b⟩ | ⟨ip,a,b,c,e⟩
  · exact Or.inl ⟨h.1.next a,h.2.next b⟩
  have x := h.1.entry (stamp_base d.s)
  have y := h.2.reverse (stamp_base d.t)
  have z := (d.tracks p).transfer ip h.1 h.2
  have du : (stamp A 1*stamp B 1).coeff i = d.units i := (d.read_units i).symm
  have l : ((d.lineAt (d.t.f+i)).i : ℚ) = d.units i+1 := by
    rw [d.read_i,cell,x,a,c,du,sub_zero]
  have r : ((d.lineAt (d.t.f+i)).j : ℚ) = d.units i+1 := by
    rw [d.read_j,cell,y,b,e,du,sub_zero]
  have ll : (d.lineAt (d.t.f+i)).i = d.units i+1 := by exact_mod_cast l
  have rr : (d.lineAt (d.t.f+i)).j = d.units i+1 := by exact_mod_cast r
  have w := (d.validAt four (n:=d.t.f+i) (by intro x; rw [x] at ll; simp [blank] at ll)).1
  have u := of_decide_eq_true (List.mem_filter.mp w).2
  unfold Row.size at u
  have z0 : d.units i=0 := by omega
  refine Or.inr ⟨ip,?_,z0,c,e,b⟩
  suffices ((d.lineAt (2*d.t.f+i)).k : ℚ) = 2 by exact_mod_cast this
  rw [d.read_k,cell,z,du,z0,a,b,c,e]
  norm_num

theorem common_copy (four : few A B) (p : 2*d.t.f ≤ d.t.p)
    (no : ∀ i, 0 < i → i < d.t.f → (d.lineAt (2*d.t.f+i)).k ≠ 2) :
    d.matchesFirst d.t.f := by
  suffices ∀ i ≤ d.t.f, d.matchesFirst i from this _ le_rfl
  intro j hj
  induction j with
  | zero => exact ⟨Copy.base (d.tracks p).first,Copy.base (d.tracks p).second⟩
  | succ i ih =>
    rcases d.jump four p hj (ih (by omega)) with h|⟨pos,k,_⟩
    · exact h
    exact (no i pos hj k).elim

theorem thirds (p : d.t.p=2*d.t.f)
    (h : d.matchesFirst d.t.f) :
    (d.lineAt (3*d.t.f)).k = (d.lineAt (2*d.t.f)).j ∧
    (d.lineAt (4*d.t.f)).l = (d.lineAt (3*d.t.f)).r + (d.lineAt (2*d.t.f)).j ∧
    (d.lineAt (4*d.t.f)).k = (d.lineAt (3*d.t.f)).i + (d.lineAt (3*d.t.f)).j := by
  have := d.times
  have ll := d.no_sides
  have a : (stamp A d.t.a).coeff (d.t.f+d.t.f)=0 := by
    have e := h.1.entry (stamp_base d.s)
    have y := d.read_i (2*d.t.f)
    rw [(d.reduced p h).1,two_mul,cell,e,d.no_f,ll.1,Nat.cast_zero] at y
    linarith
  have ext := h.1.next (a.trans ll.1.symm)
  have e := h.2.hit d.t.bot
  rw [show d.t.p+(d.t.f+d.t.f)=4*d.t.f by omega,show d.t.p+d.t.f=3*d.t.f by omega,ll.2] at e
  have b := h.2.reverse (stamp_base d.t)
  rw [d.no_f,ll.2] at b
  have x := ext.transport h.2 (k:=3*d.t.f) (i:=2*d.t.f) (j:=2*d.t.f) (u:=d.t.f)
    (by omega) (by omega) (by omega) (by omega)
  have y := ext.transport h.2 (k:=4*d.t.f) (i:=3*d.t.f) (j:=3*d.t.f) (u:=2*d.t.f)
    (by omega) (by omega) (by omega) (by omega)
  have z := d.read_i (2*d.t.f)
  rw [(d.reduced p h).1,Nat.cast_zero,cell] at z
  rw [d.no_f,←z] at x
  rw [d.no_two] at y
  refine ⟨?_,?_,?_⟩
  · apply Nat.cast_injective (R:=ℚ)
    rw [d.read_k,d.read_j,cell,cell,x]; ring
  · apply Nat.cast_injective (R:=ℚ)
    rw [Nat.cast_add,d.read_l,d.read_r,d.read_j,cell,cell,cell,e,two_mul,b]; ring
  apply Nat.cast_injective (R:=ℚ)
  rw [Nat.cast_add,d.read_k,d.read_i,d.read_j,cell,cell,cell,y]; ring

end Deal
end DiceCrossing
