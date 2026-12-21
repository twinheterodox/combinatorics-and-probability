module

public import DiceCrossing.Blocks

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls PowerSeries
variable {A B : Die} {d : Deal A B} {n f i : ℕ} {P D : Series}

theorem no_unit_term (h : regular f n P) (hi : i < n)
    (e : ∀ j ≤ i, f ∣ i-j → coeff j D = 0) : coeff i (P*D) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨j,k⟩ hj
  have l : j+k=i := mem_antidiagonal.mp hj
  change coeff j P * coeff k D = 0
  by_cases hd : f ∣ j
  · rw [e k (by omega) (by rwa [show i-k=j by omega]),mul_zero]
  rw [h _ (by omega) hd,zero_mul]

theorem vanish_double {x y r : ℚ} (hx : digit x) (hy : digit y)
    (hr : 1 < r) (e : y - r*x = 0) : x = 0 := by
  rcases hx with hx|hx
  · exact hx
  rw [hx,mul_one] at e
  rcases hy with hy|hy <;> linarith

def Down (A : Die) (f : ℕ) := ∀ i : ℕ, i < 5*f → base A+i ∈ A.labels →
  ∃ j ≤ i, f ∣ i-j ∧ coeff j (ink A 1) = 1

theorem descend {t : Hand A} (s : Scale t) (ef : t.f = f)
    (ep : t.p = 2*f ∨ t.p = 3*f) (h : regular f (3*f) s.H)
    (e : regular f (4*f) (s.H-C 2*s.G) ∨ regular f (4*f) (s.H-C 3*s.G)) :
    Down A f := by
  intro i hi hm
  by_contra! hn
  have z (j : ℕ) (hj : j ≤ i) (hd : f ∣ i-j) : coeff j (ink A 1) = 0 :=
    (ink_digit ..).resolve_right (hn j hj hd)
  have p : f ∣ t.p := by rcases ep with q|q <;> simp [q]
  have off {m : ℕ} (hl : m ≤ i) (he : f ∣ m) :
      ∀ j ≤ i-m, f ∣ i-m-j → coeff j (ink A 1) = 0 := by
    intro j hj hd
    exact z j (by omega) (by rw [show i-j=m+(i-m-j) by omega]; exact dvd_add he hd)
  rcases t.all _ hm with ho|ha|hu
  · exact one_ne_zero (((ink_hit ..).mpr ⟨hm,ho⟩).symm.trans (z _ le_rfl (by simp)))
  · have hh := (ink_hit ..).mpr ⟨hm,ha⟩
    have he : t.f ≤ i := by
      by_contra! ht
      rw [ink_read,t.firstLo _ (by omega)] at hh
      norm_num at hh
    have q := off he (ef ▸ dvd_rfl)
    let j := i-t.f
    have hj : j < 4*f := by unfold j; omega
    have hg : coeff j (s.G*ink A 1) = 1 := by rw [s.readG,Nat.add_sub_of_le he,hh]
    have dh : digit (coeff j (s.H*ink A 1)) := by rw [s.readH]; exact ink_digit ..
    have l (r : ℚ) (hr : 1 < r) (er : regular f (4*f) (s.H-C r*s.G)) : False := by
      have v := no_unit_term er hj q
      rw [sub_mul,mul_assoc,map_sub,coeff_C_mul] at v
      exact one_ne_zero (hg.symm.trans (vanish_double (.inr hg) dh hr v))
    exact e.elim (l 2 (by norm_num)) (l 3 (by norm_num))
  have hh := (ink_hit ..).mpr ⟨hm,hu⟩
  have he : t.p ≤ i := by
    by_contra! ht
    rw [ink_read,t.secondLo _ (by omega)] at hh
    norm_num at hh
  have hv := no_unit_term h (show i-t.p < 3*f by omega) (off he p)
  rw [s.readH,Nat.add_sub_of_le he,hh] at hv
  exact one_ne_zero hv

theorem both_down (d : Deal A B) (c : CubicProbe d.t.a d.s.a) : Down A d.t.f ∧ Down B d.t.f := by
  obtain ⟨t⟩ := scale d.t
  obtain ⟨s⟩ := scale d.s
  have w := blocks t s c
  obtain ⟨p,q⟩ := d.orders c
  obtain ⟨x,y⟩ := w.linear c
  exact ⟨descend t rfl (.inl p) w.th (.inl x),descend s d.ef q w.sh y⟩

end DiceCrossing
