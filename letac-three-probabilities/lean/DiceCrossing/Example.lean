module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset

def b (a : ℝ) := 1-a
def u (a : ℝ) := (1+a^2)/2
def v (a : ℝ) := (b a)^2/2

/-- A representation is an ordered pair of integer labels. -/
def reps (A B : Finset ℤ) (n : ℤ) := (A ×ˢ B).filter (fun p => p.1+p.2 = n)

def weight (x y : ℤ → ℝ) (p : ℤ × ℤ) := x p.1 * y p.2

/-- Support and weights, scaled on each die by its largest probability.
Only the unit and the u and v classes need explicit witnesses. -/
structure Table (a : ℝ) where
  A : Finset ℤ
  B : Finset ℤ
  x : ℤ → ℝ
  y : ℤ → ℝ
  left : ∀ i ∈ A, x i = 1 ∨ x i = a ∨ x i = u a
  right : ∀ j ∈ B, y j = 1 ∨ y j = b a ∨ y j = v a
  unitA : ∃ i ∈ A, x i = 1
  unitB : ∃ j ∈ B, y j = 1
  hasU : ∃ i ∈ A, x i = u a
  hasV : ∃ j ∈ B, y j = v a

def uniform {a : ℝ} (D : Table a) : Prop :=
  ∃ c : ℝ, ∀ n, (reps D.A D.B n).Nonempty →
    (∑ p ∈ reps D.A D.B n, weight D.x D.y p) = c

-- Proofs

-- Target
theorem local_identities (a : ℝ) (ha : a^3+a^2+3*a = 1) :
    a+b a = 1 ∧ u a+v a+a*b a = 1 ∧ u a+u a*b a+a*v a = 1 ∧
    u a+v a+a*v a+u a*v a = 1 := by
  unfold u v b
  refine ⟨by ring,by ring,by ring,?_⟩
  linear_combination (a-1)/4 * ha

variable {a : ℝ}

private theorem root (ha : a^3+a^2+3*a = 1) : 2955/10000 < a ∧ a < 2957/10000 := by
  have inc (x y : ℝ) (h : x ≤ y) : x^3+x^2+3*x ≤ y^3+y^2+3*y := by
    have hp : 0 ≤ x^2+x*y+y^2+x+y+3 := by
      nlinarith [sq_nonneg (x+y+1),sq_nonneg x,sq_nonneg y]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hp]
  constructor
  · by_contra! e
    linarith [inc _ _ e]
  · by_contra! e
    linarith [inc _ _ e]

private theorem intervals (ha : a^3+a^2+3*a = 1) :
    5436/10000 ≤ u a ∧ u a ≤ 5438/10000 ∧
    7043/10000 ≤ b a ∧ b a ≤ 7045/10000 ∧
    248/1000 ≤ v a ∧ v a ≤ 2482/10000 := by
  obtain ⟨hl,hh⟩ := root ha
  unfold u v b
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

private theorem box {x y lo hi l r : ℝ} (hx : lo ≤ x) (hx' : x ≤ hi)
    (hy : l ≤ y) (hy' : y ≤ r) (h0 : 0 ≤ lo) (h1 : 0 ≤ l) :
    lo*l ≤ x*y ∧ x*y ≤ hi*r :=
  ⟨mul_le_mul hx hy h1 (h0.trans hx),mul_le_mul hx' hy' (h1.trans hy) (h0.trans (hx.trans hx'))⟩

private def codes : List ℕ := [0,1000,296,544,704,248,208,383,73,135]

private def near (r : ℝ) (k : ℕ) := (k : ℝ)-1 ≤ 1000*r ∧ 1000*r ≤ (k : ℝ)+1

private theorem uv (ha : a^3+a^2+3*a = 1) : near (u a*v a) 135 := by
  obtain ⟨ul,uh,_,_,vl,vh⟩ := intervals ha
  obtain ⟨h1,h2⟩ := box ul uh vl vh (by norm_num) (by norm_num)
  unfold near
  constructor <;> norm_num <;> linarith

private theorem encode (ha : a^3+a^2+3*a = 1) {x y : ℝ}
    (hx : x = 1 ∨ x = a ∨ x = u a) (hy : y = 1 ∨ y = b a ∨ y = v a) :
    ∃ k ∈ codes, near (x*y) k ∧
      (k = 544 → x = u a ∧ y = 1) ∧ (k = 248 → x = 1 ∧ y = v a) := by
  obtain ⟨al,ah⟩ := root ha
  obtain ⟨ul,uh,bl,bh,vl,vh⟩ := intervals ha
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact ⟨1000, by decide, by norm_num [near]⟩
  · refine ⟨704,by decide,?_⟩; norm_num [near]; constructor <;> linarith
  · refine ⟨248,by decide,?_⟩; norm_num [near]; constructor <;> linarith
  · refine ⟨296,by decide,?_⟩; norm_num [near]; constructor <;> linarith
  · obtain ⟨h1,h2⟩ := box al.le ah.le bl bh (by norm_num) (by norm_num)
    refine ⟨208,by decide,?_⟩; norm_num [near]; constructor <;> linarith
  · obtain ⟨h1,h2⟩ := box al.le ah.le vl vh (by norm_num) (by norm_num)
    refine ⟨73,by decide,?_⟩; norm_num [near]; constructor <;> linarith
  · refine ⟨544,by decide,?_⟩; norm_num [near]; constructor <;> linarith
  · obtain ⟨h1,h2⟩ := box ul uh bl bh (by norm_num) (by norm_num)
    refine ⟨383,by decide,?_⟩; norm_num [near]; constructor <;> linarith
  · exact ⟨135,by decide,uv ha,by norm_num⟩

/- A row with a uv pair has at most three more entries. The zero code pads
shorter rows. Each error is at most one part in a thousand. -/
set_option maxHeartbeats 800000 in
private theorem triples : ∀ i ∈ codes, ∀ j ∈ codes, ∀ k ∈ codes,
    861 ≤ i+j+k → i+j+k ≤ 869 →
    (i = 544 ∨ j = 544 ∨ k = 544) ∧ (i = 248 ∨ j = 248 ∨ k = 248) := by
  decide +kernel

variable {D : Table a} {n : ℤ}

private theorem mem {i j : ℤ} (hi : i ∈ D.A) (hj : j ∈ D.B) :
    (i,j) ∈ reps D.A D.B (i+j) :=
  mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,rfl⟩

private theorem parts {p : ℤ × ℤ} (h : p ∈ reps D.A D.B n) :
    p.1 ∈ D.A ∧ p.2 ∈ D.B ∧ p.1 + p.2 = n := by
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp h1).1,(mem_product.mp h1).2,h2⟩

private theorem positive (ha : a^3+a^2+3*a = 1) {p : ℤ × ℤ} (h : p ∈ reps D.A D.B n) :
    0 ≤ weight D.x D.y p ∧ weight D.x D.y p ≤ 1 := by
  obtain ⟨h1,h2,_⟩ := parts h
  obtain ⟨al,ah⟩ := root ha
  obtain ⟨ul,uh,bl,bh,vl,vh⟩ := intervals ha
  have hx : 0 ≤ D.x p.1 ∧ D.x p.1 ≤ 1 := by
    rcases D.left _ h1 with e | e | e <;> constructor <;> linarith
  have hy : 0 ≤ D.y p.2 ∧ D.y p.2 ≤ 1 := by
    rcases D.right _ h2 with e | e | e <;> constructor <;> linarith
  exact ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

private theorem full (ha : a^3+a^2+3*a = 1) (hun : uniform D)
    (hn : (reps D.A D.B n).Nonempty) : (∑ p ∈ reps D.A D.B n, weight D.x D.y p) = 1 := by
  obtain ⟨c,h⟩ := hun
  rw [h n hn]
  obtain ⟨i,hi,ex⟩ := D.unitA
  obtain ⟨j,hj,ey⟩ := D.unitB
  have mij := mem (D := D) hi hj
  apply le_antisymm
  · let l := D.A.min' ⟨i,hi⟩
    let r := D.B.min' ⟨j,hj⟩
    have hl : l ∈ D.A := D.A.min'_mem _
    have hr : r ∈ D.B := D.B.min'_mem _
    have mlr := mem (D := D) hl hr
    rw [← h (l+r) ⟨_,mlr⟩,sum_eq_single_of_mem (l,r) mlr]
    · exact (positive ha mlr).2
    · intro p hp ep
      obtain ⟨hp1,hp2,he⟩ := parts hp
      have h1 : l ≤ p.1 := D.A.min'_le _ hp1
      have h2 : r ≤ p.2 := D.B.min'_le _ hp2
      exact (ep (Prod.ext (by change p.1 = l; omega) (by change p.2 = r; omega))).elim
  · have e := single_le_sum (f := weight D.x D.y) (fun _ hp => (positive ha hp).1) mij
    rw [h _ ⟨_,mij⟩] at e
    simpa [weight,ex,ey] using e

private def occurs (D : Table a) (n : ℤ) (x y : ℝ) :=
  ∃ i ∈ D.A, ∃ j ∈ D.B, i+j = n ∧ D.x i = x ∧ D.y j = y

private def flag (D : Table a) (n : ℤ) (k : ℕ) :=
  (k = 544 → occurs D n (u a) 1) ∧ (k = 248 → occurs D n 1 (v a))

private theorem peel (ha : a^3+a^2+3*a = 1) (s : Finset (ℤ × ℤ))
    (hs : s ⊆ reps D.A D.B n) (r : ℕ) (hr : s.card ≤ r+1) :
    ∃ i ∈ codes, ∃ t ⊆ reps D.A D.B n, t.card ≤ r ∧
      near ((∑ p ∈ s, weight D.x D.y p) - ∑ p ∈ t, weight D.x D.y p) i ∧ flag D n i := by
  rcases s.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · subst s
    exact ⟨0,by decide,∅,empty_subset _,by simp,by norm_num [near],by norm_num [flag]⟩
  obtain ⟨hl,hh,he⟩ := parts (hs hp)
  obtain ⟨k,hk,hn,hu,hv⟩ := encode ha (D.left _ hl) (D.right _ hh)
  have hc := card_erase_add_one hp
  refine ⟨k,hk,s.erase p,(erase_subset _ _).trans hs,by omega,?_,?_,?_⟩
  · rw [← sum_erase_add _ _ hp, add_sub_cancel_left]
    exact hn
  · intro e
    exact ⟨_,hl,_,hh,he,hu e⟩
  · intro e
    exact ⟨_,hl,_,hh,he,hv e⟩

private theorem required (ha : a^3+a^2+3*a = 1) (hun : uniform D)
    (limit : ∀ m, (reps D.A D.B m).card ≤ 4)
    {l r : ℤ} (hl : l ∈ D.A) (hr : r ∈ D.B) (el : D.x l = u a) (er : D.y r = v a) :
    occurs D (l+r) (u a) 1 ∧ occurs D (l+r) 1 (v a) := by
  have hm := mem (D := D) hl hr
  have hw := full ha hun ⟨_,hm⟩
  rw [← sum_erase_add _ _ hm] at hw
  have he : weight D.x D.y (l,r) = u a*v a := by simp [weight,el,er]
  rw [he] at hw
  obtain ⟨i,hi,s,hsub,hc,ni,fi⟩ := peel ha _ (erase_subset (l,r) (reps D.A D.B (l+r)))
    2 (by have := card_erase_add_one hm; have := limit (l+r); omega)
  obtain ⟨j,hj,t,ht,htc,nj,fj⟩ := peel ha s hsub 1 hc
  obtain ⟨k,hk,z,_,hzc,nk,fk⟩ := peel ha t ht 0 htc
  rw [card_eq_zero.mp (by omega : z.card = 0),sum_empty,sub_zero] at nk
  have nz := uv ha
  unfold near at ni nj nk nz
  norm_num at nz
  have hlow : (861 : ℝ) ≤ (i : ℝ) + j + k := by linarith only [ni.2,nj.2,nk.2,nz.2,hw]
  have hhigh : (i : ℝ) + j + k ≤ 869 := by linarith only [ni.1,nj.1,nk.1,nz.1,hw]
  obtain ⟨e,f⟩ := triples i hi j hj k hk (by exact_mod_cast hlow) (by exact_mod_cast hhigh)
  exact ⟨e.elim fi.1 (fun g => g.elim fj.1 fk.1), f.elim fi.2 (fun g => g.elim fj.2 fk.2)⟩

/- Two first-die labels of weight at least u cannot tie if both
second-die labels have weight one, since 2u is strictly greater than one. -/
private theorem unique (ha : a^3+a^2+3*a = 1) (hun : uniform D)
    {i j k l : ℤ} (hi : i ∈ D.A) (hj : j ∈ D.B) (hk : k ∈ D.A) (hl : l ∈ D.B)
    (ex : D.x i = u a) (ey : D.y j = 1) (ek : u a ≤ D.x k) (el : D.y l = 1)
    (tie : i+j = k+l) : i = k := by
  by_contra ne
  have h1 := mem (D := D) hi hj
  have h2 := mem (D := D) hk hl
  rw [← tie] at h2
  have sub : {(i,j),(k,l)} ⊆ reps D.A D.B (i+j) := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> assumption
  have h := sum_le_sum_of_subset_of_nonneg (f := weight D.x D.y) sub
    (fun _ h _ => (positive ha h).1)
  rw [sum_pair (by simp [ne]),full ha hun ⟨_,h1⟩] at h
  simp only [weight,ex,ey,el,mul_one] at h
  linarith [(intervals ha).1]

/- Fix a second-die label s of weight v. Every i of weight u has a
partner k of weight u with i+s = k+h and h of weight one. If two
choices give the same k, crossing gives two u pairs on one total.
Finiteness therefore lets us prescribe k instead of i. -/
private theorem onto (ha : a^3+a^2+3*a = 1) (hun : uniform D)
    (limit : ∀ m, (reps D.A D.B m).card ≤ 4)
    {k s : ℤ} (hk : k ∈ D.A) (hs : s ∈ D.B) (ek : D.x k = u a) (es : D.y s = v a) :
    ∃ i ∈ D.A, ∃ h ∈ D.B, D.x i = u a ∧ D.y h = 1 ∧ i+s = k+h := by
  classical
  let T := D.A.filter (fun i => D.x i = u a)
  have step (i : T) : ∃ j : T, ∃ h ∈ D.B, D.y h = 1 ∧ i.val+s = j.val+h := by
    obtain ⟨hi,ei⟩ := mem_filter.mp i.property
    obtain ⟨j,hj,h,hh,he,ej,eh⟩ := (required ha hun limit hi hs ei es).1
    exact ⟨⟨j,mem_filter.mpr ⟨hj,ej⟩⟩,h,hh,eh,he.symm⟩
  choose f h hh eh tie using step
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨hi,ei⟩ := mem_filter.mp i.property
    obtain ⟨hj,ej⟩ := mem_filter.mp j.property
    have left := tie i
    rw [eq] at left
    have right := tie j
    exact Subtype.ext (unique ha hun hi (hh j) hj (hh i) ei (eh j) ej.ge (eh i) (by omega))
  obtain ⟨i,ei⟩ := Finite.surjective_of_injective inj (⟨k,mem_filter.mpr ⟨hk,ek⟩⟩ : T)
  obtain ⟨hi,ex⟩ := mem_filter.mp i.property
  have e := tie i
  rw [ei] at e
  exact ⟨_,hi,_,hh i,ex,eh i,e⟩

-- Target
theorem five_representations (a : ℝ) (ha : a^3+a^2+3*a = 1) (D : Table a) (hun : uniform D) :
    ∃ n : ℤ, 5 ≤ (reps D.A D.B n).card := by
  by_contra! small
  have limit (m : ℤ) : (reps D.A D.B m).card ≤ 4 := Nat.le_of_lt_succ (small m)
  obtain ⟨x,hx,ex⟩ := D.hasU
  obtain ⟨y,hy,ey⟩ := D.hasV
  obtain ⟨⟨k,hk,l,hl,e1,ek,el⟩,⟨r,hr,s,hs,e2,er,es⟩⟩ := required ha hun limit hx hy ex ey
  obtain ⟨i,hi,h,hh,ei,eh,e⟩ := onto ha hun limit hk hs ek es
  have ub := (intervals ha).2.1
  have same := unique ha hun hi hl hr hh ei el (by rw [er]; linarith) eh (by omega)
  rw [same,er] at ei
  linarith

end DiceCrossing
