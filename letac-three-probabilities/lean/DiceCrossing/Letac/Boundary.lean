module

public import DiceCrossing.Letac.Collisions
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x y u v : ℤ}

/-- One orientation for both ends of a support. -/
def extreme (low : Bool) (S : Finset ℤ) (hne : S.Nonempty) : ℤ :=
  if low then S.min' hne else S.max' hne

variable {d : Bool}

theorem extreme_mem (d : Bool) (S : Finset ℤ) (hne : S.Nonempty) : extreme d S hne ∈ S := by
  cases d
  · exact S.max'_mem hne
  · exact S.min'_mem hne

theorem extreme_le {S : Finset ℤ} (hne : S.Nonempty) (hx : x ∈ S) :
    (d = true → extreme d S hne ≤ x) ∧ (d = false → x ≤ extreme d S hne) := by
  constructor
  · rintro rfl
    exact S.min'_le _ hx
  · rintro rfl
    exact S.le_max' _ hx

theorem extreme_pairs (d : Bool) (A B : Die) :
    pairs A B (extreme d A.labels A.nonempty + extreme d B.labels B.nonempty) =
      {(extreme d A.labels A.nonempty,extreme d B.labels B.nonempty)} := by
  cases d
  · exact greatest A B
  · exact least A B

/-- The two edge contributions are the only ones at the first or last mixed total. -/
theorem uniform.edge (h : uniform A B) (ha : A.light.Nonempty) (hb : B.light.Nonempty) (d : Bool) :
    let x := extreme d A.light ha
    let y := extreme d B.light hb
    let a := extreme d A.labels A.nonempty
    let b := extreme d B.labels B.nonempty
    x + b = a + y ∧ pairs A B (x+b) = {(x,b),(a,y)} := by
  let x := extreme d A.light ha
  let y := extreme d B.light hb
  let a := extreme d A.labels A.nonempty
  let b := extreme d B.labels B.nonempty
  have hx : x ∈ A.light := extreme_mem ..
  have hy : y ∈ B.light := extreme_mem ..
  have hA : a ∈ A.labels := extreme_mem ..
  have hB : b ∈ B.labels := extreme_mem ..
  have h₁ : (x,b) ∈ pairs A B (x+b) := mem_pairs.mpr ⟨(mem_filter.mp hx).1,hB,rfl⟩
  have h₂ : (a,y) ∈ pairs A B (a+y) := mem_pairs.mpr ⟨hA,(mem_filter.mp hy).1,rfl⟩
  have step : ∀ {C D : Die} (hu : uniform C D)
      (hc : C.light.Nonempty) {i j : ℤ},
      (i,j) ∈ pairs C D (extreme d C.light hc + extreme d D.labels D.nonempty) →
      (i,j) ≠ (extreme d C.light hc,extreme d D.labels D.nonempty) → j ∈ D.light := by
    intro C D hu hc i j hm hn
    obtain ⟨hi,hj,he⟩ := mem_pairs.mp hm
    have hle := extreme_le (d := d) D.nonempty hj
    have hi' : i ∉ C.light := by
      intro e
      have hle' := extreme_le (d := d) hc e
      apply hn
      rw [Prod.mk.injEq]
      by_cases hd : d = true
      · have := hle.1 hd
        have := hle'.1 hd
        omega
      · have := hle.2 (Bool.eq_false_iff.mpr hd)
        have := hle'.2 (Bool.eq_false_iff.mpr hd)
        omega
    by_contra hj'
    have hs := hu.unique hm hi' hj'
    have hz : (extreme d C.light hc,extreme d D.labels D.nonempty) ∈
        pairs C D (extreme d C.light hc + extreme d D.labels D.nonempty) :=
      mem_pairs.mpr ⟨(mem_filter.mp (extreme_mem ..)).1,extreme_mem ..,rfl⟩
    rw [hs,mem_singleton] at hz
    exact hn hz.symm
  have eq : x + b = a + y := by
    obtain ⟨i,j,hm,hn⟩ := h.competitor hx hB
    obtain ⟨k,l,hm',hn'⟩ := h.swap.competitor hy hA
    have hle := extreme_le (d := d) hb (step h ha hm hn)
    have hle' := extreme_le (d := d) ha (step h.swap hb hm' hn')
    obtain ⟨hi,_,he⟩ := mem_pairs.mp hm
    obtain ⟨hk,_,he'⟩ := mem_pairs.mp hm'
    have ha' := extreme_le (d := d) A.nonempty hi
    have hb' := extreme_le (d := d) B.nonempty hk
    by_cases hd : d = true
    · have := hle.1 hd
      have := hle'.1 hd
      have := ha'.1 hd
      have := hb'.1 hd
      omega
    · have hdf := Bool.eq_false_iff.mpr hd
      have := hle.2 hdf
      have := hle'.2 hdf
      have := ha'.2 hdf
      have := hb'.2 hdf
      omega
  refine ⟨eq,?_⟩
  change pairs A B (x+b) = {(x,b),(a,y)}
  ext ⟨i,j⟩
  rw [mem_insert,mem_singleton]
  constructor
  · intro hm
    by_cases hn : (i,j) = (x,b)
    · exact Or.inl hn
    right
    have hle := extreme_le (d := d) hb (step h ha hm hn)
    obtain ⟨hi,_,he⟩ := mem_pairs.mp hm
    have ha' := extreme_le (d := d) A.nonempty hi
    rw [Prod.mk.injEq]
    by_cases hd : d = true
    · have := hle.1 hd
      have := ha'.1 hd
      omega
    · have hdf := Bool.eq_false_iff.mpr hd
      have := hle.2 hdf
      have := ha'.2 hdf
      omega
  · rintro (e|e)
    · exact e.symm ▸ h₁
    · rw [e,eq]
      exact h₂

theorem uniform.complement (h : uniform A B) (ha : A.light.Nonempty) (hb : B.light.Nonempty)
    (d : Bool) :
    A.p (extreme d A.light ha) / A.p (extreme d A.labels A.nonempty) +
    B.p (extreme d B.light hb) / B.p (extreme d B.labels B.nonempty) = 1 := by
  obtain ⟨_,hp⟩ := h.edge ha hb d
  have hq := extreme_pairs d A B
  have he := h _ _ (hp.symm ▸ insert_nonempty ..) (hq.symm ▸ singleton_nonempty _)
  have hn : extreme d A.light ha ≠ extreme d A.labels A.nonempty := by
    intro e
    exact (h.maximal hq).1 (e ▸ extreme_mem d A.light ha)
  rw [singleton_mass hq,mass,hp,sum_insert (by simp [hn]),sum_singleton] at he
  have hA := A.pos _ (extreme_mem d _ A.nonempty)
  have hB := B.pos _ (extreme_mem d _ B.nonempty)
  field_simp
  linarith

end Letac
