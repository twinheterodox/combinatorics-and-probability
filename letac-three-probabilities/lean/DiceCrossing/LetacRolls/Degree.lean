module

public import DiceCrossing.LetacRolls.Dimension

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset

variable {A B : Die} {x : ℤ} {a : ℝ}

theorem no_linear (hi : Irrational a) {u v : ℚ} (he : (u:ℝ) + v*a = 0) : u=0 ∧ v=0 := by
  by_cases hv : v=0
  · simp [hv] at he
    exact ⟨he,hv⟩
  exact False.elim (hi ⟨-u/v,by push_cast;field_simp;linarith⟩)

theorem real_root {r s t : ℚ} (ht : t ≠ 0) (he : (r:ℝ)+s*a+t*a^2=0)
    {z : ℂ} (hz : (r:ℂ)+s*z+t*z^2=0) : z.im=0 := by
  have ha : (r:ℂ)+s*(a:ℂ)+t*(a:ℂ)^2=0 := by exact_mod_cast he
  have e : (z-a)*((s:ℂ)+t*(z+a))=0 := by linear_combination hz - ha
  rcases mul_eq_zero.mp e with h|h
  · rw [sub_eq_zero.mp h,Complex.ofReal_im]
  have hi := congrArg Complex.im h
  simpa [ht] using hi

theorem high_degree (h : uniform A B) (hd : dimension A ≤ 2)
    (hx : x ∈ A.labels) (hi : Irrational (A.weight x)) : free (A.weight x) := by
  intro r s t he
  by_cases ht : t=0
  · rw [ht,Rat.cast_zero,zero_mul,add_zero] at he
    exact ⟨(no_linear hi he).1,(no_linear hi he).2,ht⟩
  let K := IntermediateField.adjoin ℚ ({A.weight x}:Set ℝ)
  have fi : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact (h.integral hx).tower_top
  let w : K := ⟨A.weight x,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have eq : (r:K)+s*w+t*w^2=0 := by
    apply K.val.injective
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_ratCast,map_ratCast,map_ratCast,map_zero]
    exact he
  have real (σ : K →ₐ[ℚ] ℂ) : (σ w).im=0 := by
    apply real_root ht he
    simpa only [map_add,map_mul,map_ratCast,map_pow,map_zero] using congrArg σ eq
  have all (i) (hm : i ∈ A.labels) : RealIn K (A.weight i) := by
    obtain ⟨u,v,hu⟩ := coordinate hd hx hi i hm
    refine ⟨u+v*w,?_,fun σ ↦ ?_⟩
    · change K.val ((u:K)+v*w) = A.weight i
      rw [map_add,map_mul,map_ratCast,map_ratCast]
      exact hu.symm
    simp [real]
  have hf := (h.field_fair all).1
  exact False.elim (hi ⟨1,by
    rw [Rat.cast_one,Die.weight,hf x hx _ (min'_mem _ A.nonempty),div_self (A.pos _ (min'_mem _ A.nonempty)).ne']⟩)

theorem chart (h : uniform A B) (hd : dimension A ≤ 2) (hx : x ∈ A.labels)
    (hi : Irrational (A.weight x)) : Nonempty (Chart A (A.weight x)) := by
  have aff (i : ℤ) : ∃ u v : ℚ, i ∈ A.labels → A.weight i = (u:ℝ) + v * A.weight x := by
    by_cases hm : i ∈ A.labels
    · obtain ⟨u,v,he⟩ := coordinate hd hx hi i hm
      exact ⟨u,v,fun _ ↦ he⟩
    exact ⟨0,0,fun hi ↦ False.elim (hm hi)⟩
  choose u v hu using aff
  exact ⟨⟨u,v,hu,high_degree h hd hx hi,⟨x,hx,rfl⟩⟩⟩

end Letac.Rolls
