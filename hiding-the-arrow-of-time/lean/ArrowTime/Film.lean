module
public import ArrowTime.Join
@[expose] public section

/-! Convert the row of blocks into a movie on the actual screen.
Unused sites and the two layers are handled by the general tile lift. -/
noncomputable section
open Finset Real
open scoped Classical
namespace ArrowTime.Layout
open Clusters

variable {E V : Type} [Fintype E] [Nonempty E] {w L r n t k m : ℕ}

theorem from_drawing (a : Drawing E V n) (off : Bool → E → Bit) (bad : Finset a.Pos → Prop)
    {η s : ℝ} (fit : a.canvas.Fits t w L) (size : 3*(2*(n*4)*t) ≤ r)
    (big : 16 < t*t) (hide : a.Hidden off m) (cost : 16*k < t*t*m)
    (hs : 0 ≤ s) (sq : s^2 = exp (-(tileRate * (t*t))))
    (low : Drawing.factor n s ≤ 1) (sep : a.Apart off bad) :
    ∀ [_d : DecidableEq a.Pos], Bound a.canvas.neighbors (Drawing.factor n s) Set.univ η bad →
    ∃ b : Movie w L r, b.uniform ∧ Blind b.initial b.rule.transition k ∧ b.bayes ≤ η := by
  let canonical : DecidableEq a.Pos := inferInstance
  intro d bound
  rw [Subsingleton.elim d canonical] at bound
  exact a.movie off bad fit size big hide cost hs sq low sep bound

variable {q h s u l : ℕ} {b z : ℝ}

theorem Row.fit (a : Row q l h s u) [Nonempty ↥a.net] (height : extent s u * t ≤ w)
    (width : q*extent s u * (64*t) ≤ L) : a.good.draw.canvas.Fits t w L := by
  have inside (p : a.good.draw.Pos) : (film q s u).In (a.good.draw.canvas.pix p) :=
    a.confined _ (a.good.draw.line p).property _ ⟨_,a.good.draw.below p,rfl⟩
  constructor
  · intro p
    have hy : (a.good.draw.canvas.pix p).y < extent s u := by
      simpa [film] using (inside p).2.2.2
    exact (Nat.mul_le_mul_right t hy).trans height
  · intro p
    have hx : (a.good.draw.canvas.pix p).x < q*extent s u := by
      simpa [film] using (inside p).2.1
    exact (Nat.mul_le_mul_right (64*t) hx).trans width

theorem Block.movie (block : Block l h u m s (Drawing.factor 8 z) b)
    (hl : 0 < l) (hu : 0 < u) (hq : 0 < q)
    (height : extent s u * t ≤ w) (width : q*extent s u * (64*t) ≤ L)
    (size : 3*(64*t) ≤ r) (big : 16 < t*t) (price : 16*k < t*t*(q*m))
    (hs : 0 ≤ z) (sq : z^2 = exp (-(tileRate * (t*t)))) (low : Drawing.factor 8 z ≤ 1) :
    ∃ b' : Movie w L r, b'.uniform ∧ Blind b'.initial b'.rule.transition k ∧
      b'.bayes ≤ q*(cost (extent s u) u (Drawing.factor 8 z)+b) := by
  choose C boxes placed flex dec using fun i : Fin q => block (origin s u i)
  let a : Row q l h s u := ⟨hu,hq,⟨0,hl⟩,C,boxes,placed⟩
  let : Nonempty ↥a.net := a.inhabited.to_subtype
  have nonneg : 0 ≤ Drawing.factor 8 z := by unfold Drawing.factor; positivity
  obtain ⟨bad,charge,apart⟩ := a.reject nonneg dec a.good
  have pay : levy (film q s u) (Drawing.factor 8 z) u + q*b =
      q*(cost (extent s u) u (Drawing.factor 8 z)+b) := by
    simp only [levy,cost,film,Nat.cast_mul]
    ring
  rw [pay] at charge
  exact from_drawing _ _ bad (a.fit height width) size big (a.good.hidden (a.hide flex))
    price hs sq low apart charge

end ArrowTime.Layout
