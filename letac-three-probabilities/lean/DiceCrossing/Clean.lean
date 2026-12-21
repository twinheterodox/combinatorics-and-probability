module

public import DiceCrossing.Line

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls
variable {A B : Die} {i j f n : ℕ}

theorem full.clean (hg : full A B f n) (h : Letac.uniform A B)
    (da : Down A f) (db : Down B f) (hn : n ≤ 5)
    (ha : base A+i ∈ A.labels) (hb : base B+j ∈ B.labels)
    (e : i+j=n*f) : f ∣ i := by
  by_contra ht
  have hi : i ≠ 0 := fun hi => ht (hi ▸ dvd_zero _)
  have hj : j ≠ 0 := by
    intro hz
    apply ht
    rw [hz,add_zero] at e
    rw [e]; simp
  have le : i+j ≤ 5*f := e ▸ Nat.mul_le_mul_right f hn
  obtain ⟨x,hx,dx,ex⟩ := da i (by omega) ha
  obtain ⟨y,hy,dy,ey⟩ := db j (by omega) hb
  have hf : 0 < f := by omega
  have hd : f ∣ x+y := by
    rw [show x+y=n*f-((i-x)+(j-y)) by omega]
    exact Nat.dvd_sub (dvd_mul_left ..) (dvd_add dx dy)
  obtain ⟨m,em⟩ := hd
  have hm : 0 < m := by
    by_contra! hz
    have h0 : x = 0 := by rw [show m=0 by omega,mul_zero] at em; omega
    exact ht (by simpa [h0] using dx)
  rw [mul_comm] at em
  have hmn : m ≤ n := (Nat.mul_le_mul_right_iff hf).mp (by omega)
  exact (hg m hm hmn).no_pair h ((entry_hit one_ne_zero).mpr ((ink_hit ..).mp ex))
    ((entry_hit one_ne_zero).mpr ((ink_hit ..).mp ey)) em

theorem full.line (hg : full A B f n) (h : Letac.uniform A B) (hf : 0 < f)
    (da : Down A f) (db : Down B f) (hn : n ≤ 5) (hp : 0 < n) :
    ∑ i ∈ range (n+1), entry A (i*f) * entry B ((n-i)*f) = 1 := by
  rw [←h.normalized (hg n hp le_rfl).nonempty]
  let test (i : ℕ) := base A+(i*f:ℕ) ∈ A.labels ∧ base B+((n-i)*f:ℕ) ∈ B.labels
  rw [←sum_filter_of_ne (p:=test) (by
    intro i _ hi
    exact ⟨entry_member (left_ne_zero_of_mul hi),entry_member (right_ne_zero_of_mul hi)⟩)]
  apply sum_bij (fun i _ => (base A+(i*f:ℕ),base B+((n-i)*f:ℕ)))
  · intro i hi
    obtain ⟨he,hx,hy⟩ := mem_filter.mp hi
    have hi' := mem_range.mp he
    have e := Nat.sub_mul n i f
    have hle := Nat.mul_le_mul_right f (Nat.le_of_lt_succ hi')
    exact mem_pairs.mpr ⟨hx,hy,by omega⟩
  · intro i _ j _ eq
    have e : i*f=j*f := by simpa using (Prod.mk.inj eq).1
    exact (Nat.mul_right_cancel hf e)
  · rintro ⟨x,y⟩ hx
    obtain ⟨a,b,e⟩ := mem_pairs.mp hx
    have xa : base A ≤ x := min'_le _ _ a
    have yb : base B ≤ y := min'_le _ _ b
    let i := (x-base A).toNat
    let j := (y-base B).toNat
    have xi : base A+i=x := by unfold i; omega
    have yj : base B+j=y := by unfold j; omega
    have ij : i+j=n*f := by omega
    obtain ⟨k,hk⟩ := hg.clean h da db hn (i:=i) (j:=j) (by rwa [xi]) (by rwa [yj]) ij
    rw [mul_comm] at hk
    have he : k ≤ n := (Nat.mul_le_mul_right_iff hf).mp (by omega)
    have hy : (n-k)*f=j := by rw [Nat.sub_mul]; omega
    refine ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
    · unfold test; rw [←hk,hy,xi,yj]; exact ⟨a,b⟩
    rw [←hk,hy,xi,yj]
  intro i hi
  obtain ⟨_,a,b⟩ := mem_filter.mp hi
  simp only [entry,ite_eq_left a,ite_eq_left b]

end DiceCrossing
