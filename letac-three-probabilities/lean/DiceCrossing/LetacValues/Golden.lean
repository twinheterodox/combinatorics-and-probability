module

public import DiceCrossing.LetacValues.Third
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Letac
namespace Golden.Table
open Finset
variable {A B : Die} {x : ℤ} {a b c : ℝ} {m n u v : ℤ}
  (h : Table A B x a b c m n u v)
include h

/-- If v is negative, an a-position needs a c-predecessor. That predecessor
also has a c-successor. Interchanging the steps produces a row which would
need both an a and a c input, contrary to the count at a c-position. -/
theorem zero : v = 0 := by
  have hle := h.negative_n
  have hl := h.link
  by_contra ne
  have hv : v < 0 := by omega
  obtain ⟨z,hz,hza⟩ := h.toData.present (d:=a) (Or.inl rfl)
  have e := (h.at_a hz hza).2
  unfold fst at e
  have hc : 0 < copies B (incoming A B x z) c := by
    by_contra! he
    have hn := nonneg B (incoming A B x z) b
    rw [le_antisymm he (nonneg ..),mul_zero] at e
    omega
  obtain ⟨y,hy,hyc⟩ := exists_of_pos hc
  obtain ⟨hyl,step⟩ := mem_incoming.mp hy
  obtain ⟨d,hd,hw,hwc⟩ := h.follows hv hyl hyc
  have hi : z ∈ incoming A B x (z+d) :=
    mem_incoming.mpr ⟨hz,by rwa [show z+d-z=d by omega]⟩
  have hj : y+d ∈ incoming A B x (z+d) :=
    mem_incoming.mpr ⟨hw,by rwa [show z+d-(y+d)=z-y by omega]⟩
  have h₁ := counted hi hza
  have h₂ := counted hj hwc
  have hp : 2 ≤ fst B (incoming A B x (z+d)) a c m := by
    rw [fst,h.one_m,one_mul]
    omega
  obtain ⟨hz',he'⟩ := h.large_fst hp
  have := (h.only_c hv hz' he').1
  omega

theorem powers : b=a^2 ∧ c=a^3 := by
  have hv := h.aa
  rw [h.one_u,h.zero,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero] at hv
  have e : b = a^2 := by linarith [h.total]
  have hc := h.coords
  rw [h.one_m,h.link,h.zero] at hc
  push_cast at hc
  exact ⟨e,by nlinarith [congrArg (fun t : ℝ ↦ a*t) h.total]⟩

end Golden.Table

theorem uniform.golden {A B : Die} {x : ℤ} (h : uniform A B)
    (hx : A.light = {x}) (hc : B.values.card = 3) :
    A.weight x = (Real.sqrt 5 - 1)/2 ∧
    B.values = {A.weight x, (A.weight x)^2, (A.weight x)^3} := by
  obtain ⟨b,c,m,n,H⟩ := Golden.setup h hx hc
  obtain ⟨u,v,T⟩ := H.table
  obtain ⟨he,hf⟩ := T.powers
  refine ⟨?_,by rw [H.vals,he,hf]⟩
  have hp := H.ha.1
  have hs : (2*A.weight x + 1)^2 = 5 := by linarith [H.total]
  have hu := Real.sqrt_sq (show 0 ≤ 2*A.weight x + 1 by linarith)
  rw [hs] at hu
  linarith

end Letac
