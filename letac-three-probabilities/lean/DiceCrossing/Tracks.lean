module

public import DiceCrossing.Match

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {P Q F J : ℚ[X]} {f g n m i j k : ℕ}

def Binary (P : ℚ[X]) := ∀ n, digit (P.coeff n)

theorem binary_stamp (A : Die) (x : ℝ) : Binary (stamp A x) := by
  intro n
  simpa only [ink,Polynomial.coeff_coe] using ink_digit A x n

theorem digit.bounds {q : ℚ} (h : digit q) : 0 ≤ q ∧ q ≤ 1 := by
  rcases h with h|h <;> rw [h] <;> norm_num

theorem endpoints (f0 : F.coeff 0 = 1) (j0 : J.coeff 0 = 1)
    (bf : Binary F) (bj : Binary J) (hi : 0 < i) :
    F.coeff i + J.coeff i ≤ (F*J).coeff i := by
  rw [coeff_mul]
  have sub : ({(i,0),(0,i)} : Finset (ℕ × ℕ)) ⊆ antidiagonal i := by
    simp [Finset.insert_subset_iff]
  have e := sum_le_sum_of_subset_of_nonneg (f := fun p => F.coeff p.1 * J.coeff p.2)
    sub (fun p _ _ => mul_nonneg (bf p.1).bounds.1 (bj p.2).bounds.1)
  simpa [sum_pair,hi.ne',f0,j0] using e

structure Tracks (F J P Q : ℚ[X]) (f : ℕ) : Prop where
  left : F.coeff 0 = 1
  right : J.coeff 0 = 1
  top : Binary F
  side : Binary J
  units : ∀ i, (F*J).coeff i ≤ 1
  first : starts P f
  second : starts Q f
  lower : Binary P
  upper : Binary Q
  pos : 0 < f
  same : ∀ i < f, (P*J).coeff (f+i) = (F*Q).coeff (f+i)

namespace Tracks
variable (h : Tracks F J P Q f)
include h

theorem step (hi : i < f) (hp : Copy P F f (f+i)) (hq : Copy Q J f (f+i)) :
    (P.coeff (f+i) = F.coeff i ∧ Q.coeff (f+i) = J.coeff i) ∨
    (0 < i ∧ P.coeff (f+i) = 1 ∧ Q.coeff (f+i) = 1 ∧ F.coeff i = 0 ∧ J.coeff i = 0) := by
  by_cases z : i = 0
  · subst i
    left
    rw [Nat.add_zero,h.left,h.right,h.first.one rfl,h.second.one rfl]
    trivial
  have e := h.same i hi
  rw [hp.entry h.right,hq.reverse h.left] at e
  have a := (endpoints h.left h.right h.top h.side (Nat.pos_of_ne_zero z)).trans (h.units _)
  have hi0 := Nat.pos_of_ne_zero z
  rcases h.lower (f+i) with p|p <;> rcases h.upper (f+i) with q|q <;>
    rcases h.top i with r|r <;> rcases h.side i with s|s <;>
    first | exact Or.inl ⟨by linarith,by linarith⟩ | exact Or.inr ⟨hi0,p,q,r,s⟩

theorem transfer (hi : 0 < i) (hp : Copy P F f (f+i)) (hq : Copy Q J f (f+i)) :
    (P*Q).coeff (2*f+i) =
      (F*J).coeff i + (P.coeff (f+i)-F.coeff i) + (Q.coeff (f+i)-J.coeff i) := by
  rw [hp.transport hq (i:=f+i) (j:=f+i) (u:=i) (by omega) (by omega) (by omega) (by omega),
    hp.entry h.right,hq.reverse h.left]
  ring

theorem copies (limit : ∀ i, 0 < i → i < f → (P*Q).coeff (2*f+i) ≤ 1) :
    Copy P F f (f+f) ∧ Copy Q J f (f+f) := by
  suffices ∀ i ≤ f, Copy P F f (f+i) ∧ Copy Q J f (f+i) from this f le_rfl
  intro i hi
  induction i with
  | zero => exact ⟨Copy.base h.first,Copy.base h.second⟩
  | succ i ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    rcases h.step hi p q with ⟨a,b⟩|⟨pos,a,b,c,d⟩
    · exact ⟨p.next a,q.next b⟩
    have e := limit i pos hi
    rw [h.transfer pos p q,a,b,c,d] at e
    linarith [endpoints h.left h.right h.top h.side pos]
end Tracks

end DiceCrossing
