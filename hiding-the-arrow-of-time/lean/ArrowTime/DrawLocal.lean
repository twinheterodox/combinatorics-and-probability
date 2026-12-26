module
public import ArrowTime.Packed
@[expose] public section

/-! Use the first site of each tile pair for its seed fields. Each
reading and comparison can reach every site that provides its variables. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Drawing
open Canvas
variable {E V : Type} {n w L r t : ℕ} [Fintype E] [Nonempty E] (a : Drawing E V n)
    (fit : a.canvas.Fits t w L) (ht : 0 < t)

def center (fit : a.canvas.Fits t w L) (ht : 0 < t) (p : a.Pos) :=
  fit.grid.layer false (p,⟨0,ht⟩,⟨0,ht⟩)

include ht fit in
theorem seed_eq (size : 3*(2*(n*4)*t) ≤ r) (b : Bool) (p : a.Pos) (i : Tile t)
    (x y : Site w L → Fields E)
    (h : ∀ j ∈ neighborhood r (fit.grid.layer b (p,i)), x j = y j)
    (v : V) (j : ℕ) (lt : j < a.height v)
    (near : (a.canvas.pix p).Near ((a.pix (a.owner v)).move j) 2) :
    a.seeds (a.center fit ht) x v j = a.seeds (a.center fit ht) y v j := by
  have hu := a.used_of_height v (by omega)
  rw [height,ite_eq_left hu] at lt
  rw [← a.at_read _ _ lt] at near
  unfold seeds center
  rw [h _ (fit.close size near b false i _)]

include ht fit in
theorem local_seeds (size : 3*(2*(n*4)*t) ≤ r) (offset : Bool → E → Bit) :
    Code.LocalInputs (a.center fit ht) (a.outer (a.center fit ht) offset) fit.grid r := by
  intro b p i
  refine ⟨fit.close size (Pixel.near_self _ _) b false i _,?_⟩
  intro x y h
  have use := a.seed_eq fit ht size b p i x y h
  rcases p with ⟨⟨e|v,j⟩,lt⟩
  · change j < a.width e at lt
    change a.system.row _ (fun u => a.seeds (a.center fit ht) x u j) e =
      a.system.row _ (fun u => a.seeds (a.center fit ht) y u j) e
    apply congrArg (offset b e + ·)
    exact sum_congr rfl fun u hu => use u j (lt.trans_le (a.tall e u hu))
      ((a.nearby e u hu).move (n := 0) (i := j) (j := j) (by omega) (by omega))
  · change j < a.height v - 1 at lt
    apply congrArg₂ (· + ·) (use v j (by omega) (Pixel.near_self _ _))
      (use v (j+1) (by omega) _)
    exact (Pixel.near_self (a.pix (a.owner v)) 0).move (n := 2) (i := j) (by omega) (by omega)

end ArrowTime.Drawing
