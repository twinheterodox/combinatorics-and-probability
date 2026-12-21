module

public import DiceCrossing.Deal

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die}

def cell (A B : Die) (x y : ℝ) (n : ℕ) : ℚ :=
  (stamp A x * stamp B y).coeff n

def pile (A B : Die) (n : ℕ) :=
  pairs A B ((n:ℤ)+(base A+base B))

theorem cell_cast (A B : Die) (x y : ℝ) (n : ℕ) :
    (cell A B x y n : ℝ) = ∑ j ∈ pile A B n,
      (if A.weight j.1 = x then (1:ℝ) else 0) * (if B.weight j.2 = y then 1 else 0) := by
  unfold cell stamp pile
  let k := (n:ℤ)+(base A+base B)
  have hk : base A + base B ≤ k := by unfold k; omega
  have e : (k-(base A+base B)).toNat = n := by unfold k; omega
  conv_lhs => rw [← e,convolution _ _ _ _ hk]
  push_cast
  simp only [apply_ite Rat.cast, Rat.cast_zero, Rat.cast_one]
  rfl

theorem stamp_base (t : Hand A) : (stamp A 1).coeff 0 = 1 := by
  have l : bit A 1 0 = 1 := bit_one.mpr (by rw [add_zero]; exact ⟨min'_mem ..,t.left⟩)
  rw [stamp_at,Nat.cast_zero,l]; simp

def starts (P : ℚ[X]) (n : ℕ) := ∃ Q : ℚ[X], P = X^n * Q ∧ Q.coeff 0 = 1

theorem starts.mul {P Q : ℚ[X]} {i j : ℕ} (hp : starts P i) (hq : starts Q j) :
    starts (P*Q) (i+j) := by
  obtain ⟨S,rfl,h⟩ := hp
  obtain ⟨T,rfl,k⟩ := hq
  exact ⟨S*T,by rw [pow_add]; ring,by rw [mul_coeff_zero,h,k,mul_one]⟩

theorem starts.zero {P : ℚ[X]} {i j : ℕ} (hp : starts P i) (h : j < i) :
    P.coeff j = 0 := by
  obtain ⟨S,rfl,_⟩ := hp
  simp [coeff_X_pow_mul',h.not_ge]

theorem starts.one {P : ℚ[X]} {i j : ℕ} (hp : starts P i) (h : j = i) :
    P.coeff j = 1 := by
  obtain ⟨S,rfl,he⟩ := hp
  subst j
  simp [coeff_X_pow_mul',he]

namespace Hand
variable (t : Hand A)
include t

theorem top : starts (stamp A 1) 0 := ⟨_,by rw [pow_zero,one_mul],stamp_base t⟩

theorem mid : starts (stamp A t.a) t.f := by
  obtain ⟨Q,h,e,_⟩ := stamp_tail t.first t.firstLo
  exact ⟨Q,h,e⟩

theorem bot : starts (stamp A t.u) t.p := by
  obtain ⟨Q,h,e,_⟩ := stamp_tail t.second t.secondLo
  exact ⟨Q,h,e⟩

theorem partition (i : ℤ) (hi : i ∈ A.labels) :
    A.weight i = (if A.weight i = 1 then (1:ℝ) else 0) +
     (if A.weight i = t.a then 1 else 0)*t.a + (if A.weight i = t.u then 1 else 0)*t.u := by
  have h := t.small.2.ne
  have j := t.other.2.ne
  have k := t.ne
  rcases t.all i hi with e|e|e <;> simp [e,h,j,k,Ne.symm h,Ne.symm j,Ne.symm k]

end Hand
end DiceCrossing
