module

public import DiceCrossing.Ratios

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open PowerSeries

def regular (f n : ℕ) (P : Series) := ∀ i < n, ¬ f ∣ i → coeff i P = 0

structure Edge (f n i : ℕ) : Prop where
  pos : 0 < f
  off : ¬ f ∣ i
  next : i < n+f
  short : i = n ∨ f ≤ n

variable {P Q : Series} {f n i : ℕ}

theorem regular.mul (h : regular f n P) (k : regular f n Q) :
    regular f n (P*Q) := by
  intro i hi he
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨j,l⟩ hj
  have e : j+l=i := mem_antidiagonal.mp hj
  change coeff j P * coeff l Q = 0
  by_cases hd : f ∣ j
  · rw [k _ (by omega) (fun hl => he (e ▸ dvd_add hd hl)),mul_zero]
  rw [h _ (by omega) hd,zero_mul]

namespace Edge
variable (z : Edge f n i)
include z

theorem shifted_away (r s : ℕ) (hrs : r+f ≤ s)
    (hr : f ∣ r) (hs : f ∣ s) (h : regular f n P) :
    shifted (r+i) s P = 0 := by
  rw [shifted,coeff_X_pow_mul']
  split
  next le =>
    apply h _ (by have := z.next; omega)
    intro hd
    have hx := dvd_add hs hd
    rw [Nat.add_sub_of_le le] at hx
    exact z.off ((Nat.dvd_add_right hr).mp hx)
  rfl

theorem zero_part (h : regular f n P) (hp : coeff 0 P = 0) (j : ℕ)
    (hj : j < i) (hl : ¬ f ∣ (i-j) ∧ n ≤ i-j ∨ ¬ f ∣ j ∧ j < n) :
    coeff j P = 0 := by
  rcases hl with hl|hl
  · have hn := z.next
    have he := z.short
    by_cases hz : j=0
    · rwa [hz]
    exact h _ (by omega) (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  exact h _ hl.2 hl.1

theorem cross (h : regular f n P) (k : regular f n Q)
    (hp : coeff 0 P = 0) (hq : coeff 0 Q = 0) : coeff i (P*Q) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨j,l⟩ hj
  have e : j+l=i := mem_antidiagonal.mp hj
  change coeff j P * coeff l Q = 0
  by_cases he : j=0
  · rw [he,hp,zero_mul]
  by_cases hl : l=0
  · rw [hl,hq,mul_zero]
  apply mul_eq_zero.mpr
  by_cases hd : f ∣ j
  · have ht : ¬ f ∣ l := fun v => z.off (e ▸ dvd_add hd v)
    exact .inr (k _ (by have := Nat.le_of_dvd (by omega) hd; have := z.next; omega) ht)
  by_cases hjn : j < n
  · exact .inl (h _ hjn hd)
  exact .inr (z.zero_part k hq l (by omega) (.inl (by rwa [show i-l=j by omega, and_iff_left (le_of_not_gt hjn)])))

theorem product (h : regular f n P) (k : regular f n Q)
    (hp : constantCoeff P = 1) (hq : constantCoeff Q = 1) :
    coeff i (P*Q) = coeff i P + coeff i Q := by
  have shift (R : Series) (hr : regular f n R) : regular f n (R-1) := by
    intro j hj he
    have hn : j ≠ 0 := by rintro rfl; exact he (dvd_zero _)
    rw [map_sub,hr _ hj he,coeff_one,ite_eq_right hn,sub_zero]
  have c := z.cross (shift P h) (shift Q k)
    (by simp [coeff_zero_eq_constantCoeff_apply,hp])
    (by simp [coeff_zero_eq_constantCoeff_apply,hq])
  have ne : i ≠ 0 := by intro hi; exact z.off (by rw [hi]; exact dvd_zero _)
  rw [sub_mul,mul_sub,one_mul,mul_one,map_sub,map_sub,map_sub,coeff_one,ite_eq_right ne] at c
  linarith

end Edge
end DiceCrossing
