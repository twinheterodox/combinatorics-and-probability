module

public import DiceCrossing.Letac.Monochrome

@[expose] public section
noncomputable section
namespace Letac.Counts
open Finset
variable {a b : ℝ} {l : ℕ}

/-- Descent for the smaller root of the endpoint quadratic. -/
theorem no_multiple (hb : 0 < b ∧ b < 1) (eq : b*b + 1 = (l+1)*b)
    (k : ℕ) (hk : 0 < k) (j : ℤ) (hj : k*b = (j : ℝ)) : False := by
  induction k using Nat.strong_induction_on generalizing j with
  | ind k ih =>
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hp : 0 < j := by
      have : (0 : ℝ) < j := hj ▸ mul_pos hk' hb.1
      exact_mod_cast this
    have hlt : j < (k : ℤ) := by
      have : (j : ℝ) < k := hj ▸ mul_lt_of_lt_one_right hk' hb.2
      exact_mod_cast this
    apply ih j.toNat (by omega) (by omega) ((l+1)*j-k)
    rw [← Int.cast_natCast (R := ℝ) j.toNat,Int.toNat_of_nonneg hp.le]
    push_cast
    linarith only [congrArg (fun t : ℝ ↦ t*b) hj,congrArg (fun t : ℝ ↦ (l+1)*t) hj,
      congrArg (fun t : ℝ ↦ k*t) eq]

theorem at_most_one (hb : 0 < b ∧ b < 1) (hab : a+b=1) (he : a*b+l*b=1)
    (n p q m : ℕ) (h : q + b*(n : ℝ) + (a*p+a*b*m) = 1) : m ≤ 1 := by
  by_contra! hm
  have eq : b*b + 1 = (l+1)*b := by nlinarith
  apply no_multiple hb eq (q+p+m-1) (by omega) (((l:ℤ)*(q+p-1))+q+m+n-1)
  rw [Nat.cast_sub (by omega)]
  push_cast
  have el : a*b = 1-l*b := by linarith
  have ea : a = 1-b := by linarith
  rw [el,ea] at h
  have h' := congrArg (fun t : ℝ ↦ (l+1-b)*t) h
  have ec : (l+1-b)*b=1 := by nlinarith
  have h'' := congrArg (fun t : ℝ ↦ (n-p-l*m)*t) ec
  linarith only [h',h'']

variable {A B : Die}

theorem rigid (h : uniform A B) (ua : A.light.Nonempty) (ub : B.light.Nonempty)
    (hA : ∀ i ∈ A.light, A.weight i = a) (hB : ∀ j ∈ B.light, B.weight j = b)
    (hb : 0 < b ∧ b < 1)
    (hab : a+b=1) (hl : 2 ≤ l) (he : a*b+l*b=1) : False := by
  apply monochrome h ua ub hA hB _ hl he
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu e
  let S := (A.light ×ˢ B.light).filter fun t ↦ t.1+t.2=x+y
  have hp : (x,y) ∈ S := mem_filter.mpr ⟨hx,rfl⟩
  have hq : (u,v) ∈ S := mem_filter.mpr ⟨hu,e.symm⟩
  have hn : (pairs A B (x+y)).Nonempty := by
    obtain ⟨hi,hj⟩ := mem_product.mp (show (x,y) ∈ A.light ×ˢ B.light from hx)
    exact ⟨(x,y),mem_pairs.mpr ⟨light_sub A hi,light_sub B hj,rfl⟩⟩
  have hm := (mass_split h hA hB _).trans (h.normalized hn)
  rw [natural,natural,natural,natural] at hm
  exact card_le_one_iff.mp (show S.card ≤ 1 from at_most_one hb hab he _ _ _ _ hm) hp hq

end Letac.Counts
