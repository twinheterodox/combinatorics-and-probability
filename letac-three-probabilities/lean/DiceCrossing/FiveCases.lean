module

public import DiceCrossing.ShortPolys

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac.Rolls
namespace Five

structure Start where
  D : Poly
  A : Poly
  B : Poly
  U : Poly
  V : Poly
  T : Poly
  L : Poly
  R : Poly

namespace Start
variable (e : Start)

def lhs := [([] : Poly),e.A,e.U]
def rhs := [([] : Poly),e.B,e.V]

def choices := e.lhs.flatMap fun i => e.rhs.map fun j => (i,j)

def fourth (r : Poly × Poly) :=
  minus (plus (mul e.D (plus r.1 r.2))
    (plus (mul e.A e.R) (plus (mul e.U e.T) (mul e.L e.B)))) (mul e.D e.D)

def fifth (r s : Poly × Poly) :=
  minus (plus (mul e.D (plus s.1 s.2))
    (plus (mul e.A r.2) (plus (mul e.U e.R) (plus (mul e.L e.T) (mul r.1 e.B))))) (mul e.D e.D)

def checked (r : Poly × Poly) : List (Poly × Poly) → List Certificate → Bool
  | [], [] => true
  | s::ss, c::cs => check (e.fourth r) (e.fifth r s) c && checked r ss cs
  | _, _ => false

def certified : List (Poly × Poly) → List (List Certificate) → Prop
  | [], [] => True
  | r::rs, c::cs => e.checked r e.choices c = true ∧ certified rs cs
  | _, _ => False

theorem proves {rs : List (Poly × Poly)} {cs : List (List Certificate)}
    (h : e.certified rs cs) (r : Poly × Poly) (hr : r ∈ rs) :
    ∃ z, e.checked r e.choices z = true := by
  induction rs generalizing cs with
  | nil => simp at hr
  | cons x xs ih =>
    cases cs with
    | nil => simp [certified] at h
    | cons y ys =>
      rw [certified] at h
      rcases List.mem_cons.mp hr with rfl|ht
      · exact ⟨_,h.1⟩
      exact ih h.2 ht

theorem both (r : Poly × Poly) {ss : List (Poly × Poly)} {cs : List Certificate}
    (h : e.checked r ss cs) (s : Poly × Poly) (hs : s ∈ ss) :
    ∃ c, check (e.fourth r) (e.fifth r s) c = true := by
  induction ss generalizing cs with
  | nil => simp at hs
  | cons x xs ih =>
    cases cs with
    | nil => simp [checked] at h
    | cons y ys =>
      rw [checked,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hs with rfl|ht
      · exact ⟨_,h.1⟩
      exact ih h.2 ht

def ruled := ∃ cs, e.certified e.choices cs

def realizes (a b u v t l r : ℝ) :=
  val a e.D ≠ 0 ∧ val a e.A = a*val a e.D ∧ val a e.B = b*val a e.D ∧
    val a e.U = u*val a e.D ∧ val a e.V = v*val a e.D ∧ val a e.T = t*val a e.D ∧
    val a e.L = l*val a e.D ∧ val a e.R = r*val a e.D

end Start
end Five
end DiceCrossing
