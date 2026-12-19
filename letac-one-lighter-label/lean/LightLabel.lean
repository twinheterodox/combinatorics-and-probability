module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace LightLabel
open Finset

def total (U : Finset ℤ) (t : ℤ) (a : ℝ) (b : ℤ → ℝ) (n : ℤ) :=
  (∑ u ∈ U, b (n-u)) + a * b (n-t)

/-- Normalized dice in the symmetric case. S is the positive support of the
second die. Missing labels have weight zero. -/
structure Dice where
  U : Finset ℤ
  m : ℤ
  t : ℤ
  a : ℝ
  S : Finset ℤ
  b : ℤ → ℝ
  zero : 0 ∈ U
  first : ∀ u ∈ U, 0 ≤ u
  symmetry : ∀ u ∈ U, m-u ∈ U
  light : 0 < t ∧ t < m ∧ t ∉ U
  wt : 0 < a ∧ a < 1
  bounds : ∀ i, 0 ≤ b i ∧ b i ≤ 1
  support : ∀ i, i ∈ S ↔ 0 < b i
  start : b 0 = 1
  neg : ∀ i, i < 0 → b i = 0
  binary : ∀ n, total U t a b n = 0 ∨ total U t a b n = 1

variable (D : Dice)

def nextUnit (x y : ℤ) : Prop :=
  x ∈ D.U ∧ y ∈ D.U ∧ x < y ∧ ∀ z ∈ D.U, x < z → y ≤ z

def helpers (i : ℤ) := D.U.filter fun u => 0 < D.b (i+D.t-u)

def lighter := D.S.filter fun j => D.b j < 1

-- Proofs

private def row (n : ℤ) := ∑ u ∈ D.U, D.b (n-u)

private theorem cap (n : ℤ) : row D n + D.a * D.b (n-D.t) ≤ 1 := by
  change total D.U D.t D.a D.b n ≤ 1
  rcases D.binary n with h | h <;> rw [h]; norm_num

private theorem capRow (n : ℤ) : row D n ≤ 1 :=
  (le_add_of_nonneg_right (mul_nonneg D.wt.1.le (D.bounds _).1)).trans (cap D n)

private theorem term {x : ℤ} (h : x ∈ D.U) (n : ℤ) : D.b (n-x) ≤ row D n :=
  single_le_sum (f := fun u => D.b (n-u)) (fun _ _ => (D.bounds _).1) h

private theorem two {x y : ℤ} (hx : x ∈ D.U) (hy : y ∈ D.U) (e : x ≠ y) (n : ℤ) :
    D.b (n-x) + D.b (n-y) ≤ row D n := by
  rw [← sum_pair (f := fun u => D.b (n-u)) e]
  exact sum_le_sum_of_subset_of_nonneg (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption) (fun _ _ _ => (D.bounds _).1)

private theorem diff {x y : ℤ} (hx : x ∈ D.U) (hy : y ∈ D.U) (e : x ≠ y) :
    D.b (y-x) = 0 := by
  have h := (two D hx hy e y).trans (capRow D y)
  rw [sub_self, D.start] at h
  linarith [(D.bounds (y-x)).1]

private theorem below (i : ℤ) (hi : i < D.t) (hp : 0 < D.b i) : D.b i = 1 := by
  induction i using (measure Int.toNat).wf.induction with
  | h i ih =>
    have h0 : 0 ≤ i := le_of_not_gt fun e => (D.neg i e).not_gt hp
    have hrow : row D i = D.b i := by
      unfold row
      rw [sum_eq_single_of_mem 0 D.zero, sub_zero]
      intro u hu ne
      by_contra e
      have hpos := lt_of_le_of_ne (D.bounds (i-u)).1 (Ne.symm e)
      have hn : 0 ≤ i-u := le_of_not_gt fun f => (D.neg _ f).not_gt hpos
      have hu0 := D.first u hu
      have he := ih (i-u) (show (i-u).toNat < i.toNat by omega) (by omega) hpos
      have bad := (two D hu D.zero ne i).trans (capRow D i)
      rw [he,sub_zero] at bad
      linarith
    have h := D.binary i
    unfold total at h
    rw [show (∑ u ∈ D.U, D.b (i-u)) = D.b i from hrow, D.neg (i-D.t) (by omega),mul_zero,add_zero] at h
    exact h.resolve_left hp.ne'

private theorem middle : D.b D.t = 1-D.a := by
  have e : row D D.t = D.b D.t := by
    unfold row
    rw [sum_eq_single_of_mem 0 D.zero, sub_zero]
    intro u hu ne
    by_contra h
    have hu0 := D.first u hu
    have eq := below D (D.t-u) (by omega) (lt_of_le_of_ne (D.bounds _).1 (Ne.symm h))
    have a := term D hu D.t
    have c := cap D D.t
    rw [sub_self,D.start] at c
    linarith [D.wt.1]
  have h := D.binary D.t
  change row D D.t + _ = 0 ∨ row D D.t + _ = 1 at h
  rw [e,sub_self,D.start] at h
  rcases h with h | h <;> linarith [(D.bounds D.t).1,D.wt.1]

private theorem rowAt {y : ℤ} (hy : y ∈ D.U) (ny : 0 < y) : row D (D.t+y) = 1 := by
  have zy := diff D D.zero hy ny.ne
  rw [sub_zero] at zy
  have b := term D hy (D.t+y)
  rw [add_sub_cancel_right,middle] at b
  have h := D.binary (D.t+y)
  unfold total at h
  rw [add_sub_cancel_left,zy,mul_zero,add_zero] at h
  exact h.resolve_left (by change row D _ ≠ 0; linarith [D.wt.2])

private theorem exhausted {x y z : ℤ} (hx : x ∈ D.U) (hy : y ∈ D.U) (hz : z ∈ D.U)
    (xy : x < y) (yz : y < z) (e : D.b (D.t+y-x) = D.a) : D.b (D.t+z-x) = 0 := by
  let n := D.t+(D.m-x)
  have sub : {D.m-x,D.m-y,D.m-z} ⊆ D.U := by
    intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> apply D.symmetry <;> assumption
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun u => D.b (n-u)) sub
    (fun _ _ _ => (D.bounds _).1)).trans (capRow D n)
  rw [sum_insert (by simp; omega),sum_pair (by omega),
    show n-(D.m-x) = D.t by unfold n; omega,
    show n-(D.m-y) = D.t+y-x by unfold n; omega,
    show n-(D.m-z) = D.t+z-x by unfold n; omega, middle,e] at h
  linarith [(D.bounds (D.t+z-x)).1]

private theorem successor {x y : ℤ} (hx : x ∈ D.U) (hy : y ∈ D.U) (xy : x < y) :
    ∃ z, nextUnit D x z ∧ z ≤ y := by
  let T := D.U.filter (x < ·)
  have mem : y ∈ T := mem_filter.mpr ⟨hy,xy⟩
  have h : T.Nonempty := ⟨y,mem⟩
  have hz := mem_filter.mp (T.min'_mem h)
  exact ⟨T.min' h,⟨hx,hz.1,hz.2,fun k hk e => T.min'_le k (mem_filter.mpr ⟨hk,e⟩)⟩,
    T.min'_le y mem⟩

private theorem adjacent (x y : ℤ) (h : nextUnit D x y) : D.b (D.t+y-x) = D.a := by
  induction x using (measure Int.toNat).wf.induction generalizing y with
  | h x ih =>
    obtain ⟨hx,hy,xy,hgap⟩ := h
    have x0 := D.first x hx
    have hrow := rowAt D hy (by omega)
    have sub : {x,y} ⊆ D.U := by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
    have eq : (∑ u ∈ ({x,y} : Finset ℤ), D.b (D.t+y-u)) = row D (D.t+y) := by
      apply sum_subset sub
      intro z hz nz
      simp only [mem_insert,mem_singleton,not_or] at nz
      rcases lt_or_gt_of_ne nz.1 with zx | xz
      · obtain ⟨w,hw,wx⟩ := successor D hz hx zx
        have z0 := D.first z hz
        exact exhausted D hz hw.2.1 hy hw.2.2.1 (by omega)
          (ih z (show z.toNat < x.toNat by omega) w hw)
      · have yz := hgap z hz xz
        by_contra e
        have hb := below D (D.t+y-z) (by omega) (lt_of_le_of_ne (D.bounds _).1 (Ne.symm e))
        have bad := (two D hz hy nz.2 (D.t+y)).trans (capRow D _)
        rw [hb,add_sub_cancel_right,middle] at bad
        linarith [D.wt.2]
    rw [sum_pair xy.ne,add_sub_cancel_right,middle,hrow] at eq
    linarith

-- Target
theorem chain (x y : ℤ) (hx : x ∈ D.U) (hy : y ∈ D.U) (xy : x < y) :
    (nextUnit D x y → D.b (D.t+y-x) = D.a) ∧
    (¬nextUnit D x y → D.b (D.t+y-x) = 0) := by
  refine ⟨adjacent D x y, fun h => ?_⟩
  obtain ⟨z,hz,zy⟩ := successor D hx hy xy
  have ne : z ≠ y := fun he => h (he ▸ hz)
  exact exhausted D hx hz.2.1 hy hz.2.2.1 (lt_of_le_of_ne zy ne) (adjacent D x z hz)

private theorem smallest {r x y : ℤ} (hf : nextUnit D 0 r) (h : nextUnit D x y) :
    r ≤ y-x := by
  by_contra! lt
  let n := D.t+y-x
  have e : D.b n = D.a := adjacent D x y h
  have hr : row D n = D.a := by
    unfold row
    rw [sum_eq_single_of_mem 0 D.zero, sub_zero, e]
    intro z hz ne
    have hz0 := D.first z hz
    have rz := hf.2.2.2 z hz (by omega)
    by_contra f
    have hb := below D (n-z) (by unfold n; omega) (lt_of_le_of_ne (D.bounds _).1 (Ne.symm f))
    have bad := (two D hz D.zero ne n).trans (capRow D n)
    rw [hb,sub_zero,e] at bad
    linarith [D.wt.1]
  have hz := diff D h.1 h.2.1 h.2.2.1.ne
  have c := D.binary n
  unfold total at c
  rw [show (∑ u ∈ D.U, D.b (n-u)) = D.a from hr,show n-D.t = y-x by unfold n; omega,
      hz,mul_zero,add_zero] at c
  exact c.elim D.wt.1.ne' D.wt.2.ne

-- Target
theorem gap_bounds (r l x y : ℤ) (hf : nextUnit D 0 r) (hl : nextUnit D l D.m)
    (h : nextUnit D x y) :
    r = D.m-l ∧ r ≤ y-x ∧
    ∀ i ∈ D.U, ∀ j ∈ D.U, i < j → ¬nextUnit D i j → y-x ≠ j-i := by
  have flip : nextUnit D (D.m-r) D.m := by
    refine ⟨D.symmetry _ hf.2.1,hl.2.1,by have := hf.2.2.1; omega,?_⟩
    intro z hz lz
    by_contra! e
    have := hf.2.2.2 _ (D.symmetry _ hz) (by omega)
    omega
  have eq : r = D.m-l := by
    have h1 := smallest D hf hl
    by_contra e
    have := hl.2.2.2 _ flip.1 (by omega)
    have := hf.2.2.1
    omega
  refine ⟨eq, smallest D hf h, ?_⟩
  intro i hi j hj ij ne he
  have hc := (chain D i j hi hj ij).2 ne
  rw [show D.t+j-i = D.t+y-x by omega,adjacent D x y h] at hc
  exact D.wt.1.ne' hc

private theorem helping {i : ℤ} (hi : i ∈ D.S) :
    (helpers D i).Nonempty ∧ ∀ u ∈ helpers D i, i+D.t-u ∈ lighter D := by
  have hpos := (D.support _).mp hi
  have ha := mul_pos D.wt.1 hpos
  have hb := (mul_le_mul_of_nonneg_left (D.bounds i).2 D.wt.1.le).trans_lt (by simpa using D.wt.2)
  have h := D.binary (i+D.t)
  unfold total at h
  rw [add_sub_cancel_right] at h
  have nn : 0 ≤ row D (i+D.t) := sum_nonneg fun _ _ => (D.bounds _).1
  have hrow : row D (i+D.t) + D.a * D.b i = 1 :=
    h.resolve_left (by change row D _ + _ ≠ 0; linarith)
  constructor
  · by_contra e
    have z : row D (i+D.t) = 0 := by
      apply sum_eq_zero
      intro u hu
      exact le_antisymm (le_of_not_gt fun f => e ⟨u,mem_filter.mpr ⟨hu,f⟩⟩) (D.bounds _).1
    linarith
  · intro u hu
    obtain ⟨h1,h2⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(D.support _).mpr h2, by linarith [term D h1 (i+D.t)]⟩

private theorem regroup :
    (∑ i ∈ D.S, ((helpers D i).card : ℝ) * D.b i) =
    ∑ j ∈ lighter D, ∑ u ∈ D.U, D.b (j+u-D.t) := by
  have h (i : ℤ) : ((helpers D i).card : ℝ) * D.b i =
      ∑ u ∈ D.U, if 0 < D.b (i+D.t-u) then D.b i else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  simp_rw [h]
  rw [sum_comm, sum_comm (s := lighter D)]
  refine sum_congr rfl ?_
  intro u hu
  rw [← sum_filter]
  have sub : (lighter D).filter (fun j => j+u-D.t ∈ D.S) ⊆ lighter D :=
    filter_subset _ _
  refine Eq.trans ?_ (sum_subset (f := fun j => D.b (j+u-D.t)) sub ?_)
  · apply sum_nbij' (fun i => i+D.t-u) (fun j => j+u-D.t)
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(helping D hi).2 u (mem_filter.mpr ⟨hu,hp⟩),by
        rwa [show i+D.t-u+u-D.t = i by omega]⟩
    · intro j hj
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj',by
        rw [show j+u-D.t+D.t-u = j by omega]
        exact (D.support j).mp (mem_filter.mp hj).1⟩
    · intros; omega
    · intros; omega
    · intros; congr 1; omega
  · intro j hj hn
    exact le_antisymm (le_of_not_gt fun e =>
      hn (mem_filter.mpr ⟨hj,(D.support _).mpr e⟩)) (D.bounds _).1

-- Target
theorem mass_bound :
    (∀ i ∈ D.S, (helpers D i).Nonempty) ∧
    (∑ i ∈ D.S, D.b i) ≤ (∑ i ∈ D.S, ((helpers D i).card : ℝ) * D.b i) ∧
    (∑ i ∈ D.S, ((helpers D i).card : ℝ) * D.b i) ≤ ((lighter D).card : ℝ) := by
  refine ⟨fun _ hi => (helping D hi).1, sum_le_sum ?_, ?_⟩
  · intro i hi
    have h : 1 ≤ (helpers D i).card := card_pos.mpr (helping D hi).1
    exact le_mul_of_one_le_left (D.bounds _).1 (by exact_mod_cast h)
  · rw [regroup]
    calc
      _ ≤ ∑ _j ∈ lighter D, (1 : ℝ) := by
        refine sum_le_sum fun j _ => LE.le.trans (le_of_eq ?_) (capRow D (j+D.m-D.t))
        unfold row
        apply sum_nbij' (D.m - ·) (D.m - ·) D.symmetry D.symmetry
        · intros; omega
        · intros; omega
        · intros; congr 1; omega
      _ = _ := by simp

end LightLabel
