module

public import DiceCrossing.LetacRolls.Plane

@[expose] public section
noncomputable section
namespace Letac.Rolls
variable {x y a : ℝ}

def cross (a x y : ℝ) := ∀ f g : Probe, f 1 = 0 → g 1 = 0 →
  f x * g (a*y) + f y * g (a*x) = g x * f (a*y) + g y * f (a*x)

theorem cross.one (ha : free a) (h : cross a 1 y) : affine a y := by
  obtain ⟨g,hg,hn⟩ := detects ha.irrational
  apply dual
  intro f hf hfa
  have he := h f g hf hg
  rw [hf,hg,mul_one,hfa,zero_mul,zero_mul,mul_zero,add_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_right hn

theorem cross.pencil (hx : collinear a x) (hy : collinear a y) (h : cross a x y) (k : ℚ) :
    collinear a (x+(k:ℝ)*y) := by
  intro f g hf hg
  rw [mul_add,mul_left_comm a (k:ℝ) y,← Rat.smul_def,← Rat.smul_def]
  simp only [map_add,map_smul,smul_eq_mul]
  linear_combination (hx f g hf hg) + k * (h f g hf hg) + k^2 * (hy f g hf hg)

theorem determinant (ha : free a) (hx : 0 < x) (hy : 0 < y)
    {u v p q : ℚ} (he : x⁻¹ = u + (v:ℝ)*a) (he' : y⁻¹ = p + (q:ℝ)*a)
    {k : ℚ} (hk : 0 < k)
    (hp : affine a (x+(k:ℝ)*y)⁻¹) : u*q = v*p := by
  obtain ⟨s,d,hs⟩ := hp
  have hm : x⁻¹*y⁻¹ = (y⁻¹ + k*x⁻¹)*(x+k*y)⁻¹ := by field_simp
  rw [he,he',hs] at hm
  obtain ⟨e₀,e₁,e₂⟩ := ha (u*p-(p+k*u)*s) (u*q+v*p-((q+k*v)*s+(p+k*u)*d))
    (v*q-(q+k*v)*d) (by push_cast;linear_combination hm)
  have heq : -k * (u*q-v*p)^2 = 0 := by
    linear_combination (q+k*v)^2 * e₀ - (p+k*u)*(q+k*v)*e₁ + (p+k*u)^2*e₂
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr hk.ne')))

theorem cross.ratio (ha : free a) (hx : 0 < x) (hy : 0 < y)
    (hx' : collinear a x) (hy' : collinear a y) (h : cross a x y) :
    ∃ r : ℚ, (r:ℝ) = x/y := by
  obtain ⟨u,v,he⟩ := hx'.inverse ha hx.ne'
  obtain ⟨p,q,he'⟩ := hy'.inverse ha hy.ne'
  have hd := determinant ha hx hy he he' (by norm_num : (0:ℚ)<1)
    ((h.pencil hx' hy' 1).inverse ha (by positivity))
  have eq : (u:ℝ)*q = v*p := by exact_mod_cast hd
  have aux (c : ℚ) (hc : y⁻¹ = c*x⁻¹) : ∃ r : ℚ, (r:ℝ) = x/y := by
    refine ⟨c,?_⟩
    field_simp at hc ⊢
    linarith
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      intro hv
      simp [hu,hv,hx.ne'] at he
    apply aux (q/v)
    rw [he,he',Rat.cast_div]
    field_simp
    linarith
  apply aux (p/u)
  rw [he,he',Rat.cast_div]
  field_simp
  linarith [congrArg (· * a) eq]

end Letac.Rolls
