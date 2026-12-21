module

public import DiceCrossing.Reach

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac.Rolls
namespace Five
abbrev Poly := List ℤ

def val (a : ℝ) : Poly → ℝ
  | [] => 0
  | j::p => j+a*val a p

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | i::p, j::q => (i+j)::plus p q

def times (r : ℤ) (p : Poly) := p.map (r*·)

def mul : Poly → Poly → Poly
  | [], _ => []
  | i::p, q => plus (times i q) (0::mul p q)

def minus (p q : Poly) := plus p (times (-1) q)

def zero (p : Poly) := p.all (· == 0)

variable (a : ℝ)

@[simp] theorem eval_plus (p q : Poly) : val a (plus p q) = val a p + val a q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons i p ih =>
    cases q with
    | nil => simp [plus,val]
    | cons j q => rw [plus,val,val,val,ih,Int.cast_add]; ring

@[simp] theorem eval_times (i : ℤ) (p : Poly) : val a (times i p) = i*val a p := by
  unfold times
  induction p with
  | nil => simp [val]
  | cons j p ih => rw [List.map_cons,val,val,ih,Int.cast_mul]; ring

@[simp] theorem eval_mul (p q : Poly) : val a (mul p q) = val a p * val a q := by
  induction p with
  | nil => simp [mul,val]
  | cons i p ih => rw [mul,eval_plus,eval_times,val,val,ih]; ring

@[simp] theorem eval_minus (p q : Poly) : val a (minus p q) = val a p - val a q := by
  simp [minus,sub_eq_add_neg]

theorem sound {p : Poly} (h : zero p) : val a p = 0 := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [zero,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [val,h.1,ih h.2]; simp

structure Small where
  r : ℤ
  s : ℤ
  t : ℤ
  u : ℤ

def Small.test (x : Small) := !(x.r == 0 && x.s == 0 && x.t == 0 && x.u == 0)

def Small.poly (x : Small) : Poly := [x.r,x.s,x.t,x.u]

theorem Small.nonzero (x : Small) (hf : free a) (hh : high a) (hz : x.test) :
    val a x.poly ≠ 0 := by
  intro e
  simp only [poly,val] at e
  have u := hh x.r x.s x.t x.u (by push_cast; linarith)
  have u0 : x.u = 0 := by exact_mod_cast u
  rw [u0,Int.cast_zero] at e
  obtain ⟨r,s,t⟩ := hf x.r x.s x.t (by push_cast; linarith)
  have r0 : x.r=0 := by exact_mod_cast r
  have s0 : x.s=0 := by exact_mod_cast s
  have t0 : x.t=0 := by exact_mod_cast t
  simp [test,u0,r0,s0,t0] at hz

def product : List Small → Poly
  | [] => [1]
  | p::ps => mul p.poly (product ps)

theorem product_ok (hf : free a) (hh : high a) {ps : List Small} (h : ps.all Small.test) :
    val a (product ps) ≠ 0 := by
  induction ps with
  | nil => simp [product,val]
  | cons p ps ih =>
    rw [product,eval_mul]
    rw [List.all_cons,Bool.and_eq_true] at h
    exact mul_ne_zero (p.nonzero _ hf hh h.1) (ih h.2)

structure Certificate where
  u : Poly
  v : Poly
  factors : List Small

def check (p q : Poly) (c : Certificate) :=
  c.factors.all Small.test &&
    zero (minus (plus (mul c.u p) (mul c.v q)) (product c.factors))

theorem exclude (hf : free a) (hh : high a) {p q : Poly} {c : Certificate} (h : check p q c)
    (hp : val a p = 0) (hq : val a q = 0) : False := by
  rw [check,Bool.and_eq_true] at h
  have z := sound a h.2
  exact product_ok a hf hh h.1 (by simpa [hp,hq] using z)

end Five
end DiceCrossing
