module

public import DiceCrossing.Lower

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Module Submodule
variable {A B : Die}

structure Deal (A B : Die) where
  h : Letac.uniform A B
  t : Hand A
  s : Hand B
  ef : s.f = t.f
  order : t.p ≤ s.p
  sum : t.a+s.a = 1
  ga : 3 ≤ dimension A
  gb : 3 ≤ dimension B

theorem fit (h : Letac.uniform A B) (ha3 : three A) (hb3 : three B)
    (hn : ¬ A.fair) : Nonempty (Deal A B) ∨ Nonempty (Deal B A) := by
  have hn' := mt h.fair_iff.mpr hn
  obtain ⟨t,et,ft⟩ := hand h ha3 (lights hn) (more_weights h hb3 hn _)
  obtain ⟨s,es,fs⟩ := hand h.swap hb3 (lights hn') (more_weights h.swap ha3 hn' _)
  obtain ⟨ef,ea⟩ := common_first h (lights hn) (lights hn')
  rw [←et,←es] at ea
  have ht := lower h hb3 hn
  have hs := lower h.swap ha3 hn'
  rcases le_total t.p s.p with hp|hp
  · exact .inl ⟨⟨h,t,s,by omega,hp,ea,ht,hs⟩⟩
  exact .inr ⟨⟨h.swap,s,t,by omega,hp,(add_comm ..).trans ea,hs,ht⟩⟩

namespace Hand
variable (t : Hand A)

theorem irr (h : Letac.uniform A B) : Irrational t.a := by
  obtain ⟨hi,he⟩ := bit_one.mp t.first
  rw [←he]
  exact light_irrational h (off_light h t.small.2 hi he)

theorem integ (h : Letac.uniform A B) : IsIntegral ℤ t.a := by
  obtain ⟨hi,he⟩ := bit_one.mp t.first
  rw [←he]
  exact h.integral hi

theorem independent (ht : 3 ≤ dimension A) : ¬ affine t.a t.u := by
  rintro ⟨r,s,he⟩
  let b := A.p (base A)
  let S := ({b,b*t.a}:Finset ℝ)
  have hn : b ≠ 0 := (A.pos _ (show base A ∈ A.labels from min'_mem ..)).ne'
  have le : span ℚ (A.p '' (A.labels:Set ℤ)) ≤ span ℚ (S:Set ℝ) := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have hi' : A.p i = A.weight i*b := (div_mul_cancel₀ _ hn).symm
    rw [hi']
    change _ ∈ span ℚ (({b,b*t.a}:Finset ℝ) : Set ℝ)
    rw [coe_insert,coe_singleton]
    apply mem_span_pair.mpr
    rcases t.all i hi with e|e|e
    · exact ⟨1,0,by simp [e]⟩
    · exact ⟨0,1,by simp [e,mul_comm]⟩
    exact ⟨r,s,by rw [e,he,Rat.smul_def,Rat.smul_def]; ring⟩
  have ll := (Submodule.finrank_mono le).trans (finrank_span_finset_le_card S)
  have bd : S.card ≤ 2 := by simpa using card_insert_le b {b*t.a}
  exact (show ¬ 3 ≤ 2 by decide) (ht.trans (ll.trans bd))

end Hand
end DiceCrossing
