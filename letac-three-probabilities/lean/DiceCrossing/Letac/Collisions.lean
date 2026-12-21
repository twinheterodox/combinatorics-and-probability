module

public import DiceCrossing.Letac.Endpoints

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x y k : ℤ}

theorem mem_swap (h : (x,y) ∈ pairs A B k) : (y,x) ∈ pairs B A k := by
  obtain ⟨hx,hy,he⟩ := mem_pairs.mp h
  exact mem_pairs.mpr ⟨hy,hx,(add_comm y x).trans he⟩

theorem mass_swap (A B : Die) (k : ℤ) : mass A B k = mass B A k := by
  exact sum_bij' (fun t _ ↦ t.swap) (fun t _ ↦ t.swap)
    (fun ⟨_,_⟩ h ↦ mem_swap h) (fun ⟨_,_⟩ h ↦ mem_swap h)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ mul_comm ..)

theorem uniform.swap (h : uniform A B) : uniform B A := by
  rintro k l ⟨⟨x,y⟩,hx⟩ ⟨⟨u,v⟩,hu⟩
  rw [mass_swap,mass_swap B A l]
  exact h _ _ ⟨_,mem_swap hx⟩ ⟨_,mem_swap hu⟩

theorem Die.le_maximal (hx : x ∈ A.labels) (hu : x ∉ A.light)
    (hy : y ∈ A.labels) : A.p y ≤ A.p x :=
  le_of_not_gt fun hp ↦ hu (mem_filter.mpr ⟨hx,y,hy,hp⟩)

theorem Die.fair_iff (A : Die) : A.fair ↔ A.light.card = 0 := by
  rw [card_eq_zero,← not_nonempty_iff_eq_empty]
  constructor
  · rintro h ⟨x,hx⟩
    obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
    exact he.ne (h _ hx _ hy)
  · intro h x hx y hy
    exact le_antisymm (Die.le_maximal hy (fun e ↦ h ⟨_,e⟩) hx)
      (Die.le_maximal hx (fun e ↦ h ⟨_,e⟩) hy)

/-- A pair of maximal labels completely fills its total. -/
theorem uniform.unique (h : uniform A B) (hm : (x,y) ∈ pairs A B k)
    (ha : x ∉ A.light) (hb : y ∉ B.light) : pairs A B k = {(x,y)} := by
  obtain ⟨hx,hy,_⟩ := mem_pairs.mp hm
  have hd := least A B
  have ht := h k _ ⟨_,hm⟩ (hd.symm ▸ singleton_nonempty _)
  have hp : mass A B k ≤ A.p x * B.p y := by
    rw [ht,singleton_mass hd]
    exact mul_le_mul (Die.le_maximal hx ha (min'_mem ..))
      (Die.le_maximal hy hb (min'_mem ..)) (B.pos _ (min'_mem ..)).le (A.pos x hx).le
  ext ⟨u,v⟩
  rw [mem_singleton]
  constructor
  · intro hu
    by_contra hn
    have hh := mem_pairs.mp hu
    exact hp.not_gt (single_lt_sum (f := fun t : ℤ × ℤ ↦ A.p t.1 * B.p t.2) hn hm hu
      (mul_pos (A.pos _ hh.1) (B.pos _ hh.2.1))
      (fun ⟨i,j⟩ hij _ ↦ mul_nonneg (A.pos _ (mem_pairs.mp hij).1).le
        (B.pos _ (mem_pairs.mp hij).2.1).le))
  · intro he
    exact he.symm ▸ hm

/-- A light label paired with the least label must have a competing representation. -/
theorem uniform.competitor (h : uniform A B) (hx : x ∈ A.light) (hy : y ∈ B.labels) :
    ∃ u v, (u,v) ∈ pairs A B (x+y) ∧ (u,v) ≠ (x,y) := by
  by_contra! hn
  have he : pairs A B (x+y) = {(x,y)} := by
    ext ⟨u,v⟩
    rw [mem_singleton]
    refine ⟨hn u v, fun e ↦ ?_⟩
    rw [e]
    exact mem_pairs.mpr ⟨(mem_filter.mp hx).1,hy,rfl⟩
  exact (h.maximal he).1 hx

theorem uniform.partner (h : uniform A B) (ha : A.light.Nonempty) :
    ∃ v ∈ B.light, A.light.min' ha + B.labels.min' B.nonempty ≥
      A.labels.min' A.nonempty + v := by
  obtain ⟨u,v,hm,hn⟩ := h.competitor (min'_mem _ ha) (min'_mem _ B.nonempty)
  obtain ⟨hu,hv,he⟩ := mem_pairs.mp hm
  have hy := B.labels.min'_le _ hv
  have hl : u ∉ A.light := by
    intro he'
    have := A.light.min'_le u he'
    exact hn (Prod.ext (by dsimp; omega) (by dsimp; omega))
  have hl' : v ∈ B.light := by
    by_contra he'
    have hh := h.unique hm hl he'
    have hz : (A.light.min' ha,B.labels.min' B.nonempty) ∈ pairs A B
        (A.light.min' ha + B.labels.min' B.nonempty) :=
      mem_pairs.mpr ⟨(mem_filter.mp (min'_mem _ ha)).1,min'_mem ..,rfl⟩
    rw [hh,mem_singleton] at hz
    exact hn hz.symm
  exact ⟨v,hl',he ▸ add_le_add_left (A.labels.min'_le u hu) v⟩

theorem uniform.first_light (h : uniform A B) (ha : A.light.Nonempty) (hb : B.light.Nonempty) :
    A.light.min' ha - A.labels.min' A.nonempty =
      B.light.min' hb - B.labels.min' B.nonempty := by
  obtain ⟨v,hv,h₁⟩ := h.partner ha
  obtain ⟨u,hu,h₂⟩ := h.swap.partner hb
  have := B.light.min'_le _ hv
  have := A.light.min'_le _ hu
  omega

theorem uniform.fair_iff (h : uniform A B) : A.fair ↔ B.fair := by
  rw [Die.fair_iff,Die.fair_iff,card_eq_zero,card_eq_zero,
    ← not_nonempty_iff_eq_empty,← not_nonempty_iff_eq_empty]
  exact ⟨fun ha hb ↦ ha ((h.swap.partner hb).imp (fun _ h' ↦ h'.1)),
    fun hb ha ↦ hb ((h.partner ha).imp (fun _ h' ↦ h'.1))⟩

end Letac
