module

public import DiceCrossing.LastLight

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls
variable {A B : Die}

theorem lights (hn : ¬ A.fair) : A.light.Nonempty :=
  card_pos.mp (Nat.pos_of_ne_zero (mt A.fair_iff.mpr hn))

theorem lower (h : Letac.uniform A B) (hb3 : three B) (hn : ¬ A.fair) :
    3 ≤ dimension A := by
  by_contra! hd
  have ha := lights hn
  have hb := lights (mt h.fair_iff.mpr hn)
  have hx := min'_mem _ ha
  have hy := min'_mem _ hb
  obtain ⟨c⟩ := chart h (by omega) (mem_filter.mp hx).1 (light_irrational h hx)
  obtain ⟨ed,hab⟩ := common_first h ha hb
  obtain ⟨f,g,hf,hg,hf',hg',hu⟩ := pick_probes c.basis hab
  obtain ⟨t,et,ef⟩ := hand h.swap hb3 hb
    (third h c (mem_filter.mp hy).1 hab f g hf hg hf' hg' hu)
  have e := t.last_light h c (by rwa [et]) f g hf hg hf' hg' (by rwa [et])
  obtain ⟨hl,_⟩ := bit_one.mp e
  let m := B.labels.max' B.nonempty
  have equ := h.unique (mem_pairs.mpr
    (show base A ∈ A.labels ∧ m ∈ B.labels ∧ base A + m = base A + m from
      ⟨min'_mem ..,max'_mem ..,rfl⟩))
    (h.maximal (least A B)).1 (h.maximal (greatest A B)).2
  have hm : (A.light.min' ha, base B+(m-base B-t.f)) ∈ pairs A B (base A+m) :=
    mem_pairs.mpr ⟨(mem_filter.mp hx).1,hl,by omega⟩
  rw [equ,mem_singleton] at hm
  have eq : A.light.min' ha = base A := congrArg Prod.fst hm
  have hn0 : base A ∉ A.light := (h.maximal (least A B)).1
  exact hn0 (eq ▸ hx)

open Module Submodule

theorem more_weights (h : Letac.uniform A B) (hb3 : three B) (hn : ¬ A.fair)
    (x : ℤ) :
    ∃ j ∈ A.labels, A.weight j ≠ 1 ∧ A.weight j ≠ A.weight x := by
  by_contra! hn'
  have ge := lower h hb3 hn
  let S := ({A.p (base A),A.p x}:Finset ℝ)
  have le : span ℚ (A.p '' (A.labels:Set ℤ)) ≤ span ℚ (S:Set ℝ) := by
    apply span_mono
    rintro _ ⟨i,hi,rfl⟩
    have h₀ : base A ∈ A.labels := min'_mem ..
    have nz := (A.pos _ h₀).ne'
    by_cases e : A.weight i = 1
    · exact mem_insert.mpr (.inl ((div_eq_one_iff_eq nz).mp e))
    exact mem_insert.mpr (.inr (mem_singleton.mpr ((div_left_inj₀ nz).mp (hn' i hi e))))
  have ll := (Submodule.finrank_mono le).trans (finrank_span_finset_le_card S)
  have bd : S.card ≤ 2 := by simpa using card_insert_le (A.p (base A)) {A.p x}
  exact (show ¬ 3 ≤ 2 by decide) (ge.trans (ll.trans bd))

end DiceCrossing
