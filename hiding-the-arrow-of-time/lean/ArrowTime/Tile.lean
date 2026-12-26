module
public import ArrowTime.GoodMatrix
@[expose] public section

/-! Minimum-distance decoding and parity checks for one tile. -/

noncomputable section
open Finset
namespace ArrowTime.Code

variable {I J : Type} [Fintype I] [Fintype J] (A : I → Option J → Bit)

def word (u : Option J → Bit) : I → Bool := fun i => toBool (linear A u i)

omit [Fintype I] in
theorem word_apply (u : Option J → Bit) (i : I) :
    word A u i = toBool (A i none * u none + ∑ j, A i (some j) * u (some j)) := by
  rw [word,linear_apply,Fintype.sum_option]

theorem dist_eq (u t : Option J → Bit) :
    hammingDist (word A u) (word A t) = wt (linear A (u - t)) := by
  have test : ∀ b c : Bit, toBool b ≠ toBool c ↔ b - c ≠ 0 := by decide
  simp only [hammingDist, word, wt, map_sub, Pi.sub_apply, test]

theorem separated (h : Good A) {u t : Option J → Bit} (hne : u ≠ t) :
    Fintype.card I < 16 * hammingDist (word A u) (word A t) := by
  rw [dist_eq]
  exact lt_of_not_ge (h.distance _ (sub_ne_zero.mpr hne))

variable [DecidableEq J]

def decode (x : I → Bool) : Option J → Bit :=
  Classical.choose (exists_min_image univ (fun u => hammingDist (word A u) x) univ_nonempty)

theorem nearest (x : I → Bool) (u : Option J → Bit) :
    hammingDist (word A (decode A x)) x ≤ hammingDist (word A u) x :=
  (Classical.choose_spec (exists_min_image univ (fun t => hammingDist (word A t) x)
    univ_nonempty)).2 u (mem_univ _)

theorem correct (h : Good A) {x : I → Bool} {u : Option J → Bit}
    (few : 32 * hammingDist (word A u) x < Fintype.card I) : decode A x = u := by
  by_contra hn
  have far := separated A h hn
  have close := nearest A x u
  have tri := hammingDist_triangle (word A (decode A x)) x (word A u)
  rw [hammingDist_comm x] at tri
  omega

variable [DecidableEq I]

def mark (T : Finset I) (i : I) : Bit := if i ∈ T then 1 else 0

omit [Fintype I] in
theorem mark_ne {T : Finset I} (ne : T.Nonempty) : mark T ≠ 0 := by
  obtain ⟨i,hi⟩ := ne
  intro e
  simpa [mark,hi] using congrFun e i

theorem mark_weight (T : Finset I) : wt (mark T) = T.card := by
  simp [wt,mark]

omit [Fintype J] [DecidableEq J] in
theorem mark_dual (T : Finset I) (j : J) :
    dual A (mark T) j = ∑ i ∈ T, A i (some j) := by
  simp [dual_apply,mark,mul_ite]

omit [DecidableEq J] in
theorem parity_cost (h : Good A) {T : Finset I} (ne : T.Nonempty)
    (cancel : ∀ j, ∑ i ∈ T, A i (some j) = 0) : Fintype.card I < 16 * T.card := by
  have hz : dual A (mark T) = 0 := funext fun j => (mark_dual A T j).trans (cancel j)
  have bound := h.orthogonal _ (mark_ne ne) hz
  rwa [light,mark_weight,not_le] at bound

theorem witness_cost (h : Good A) {T : Finset I}
    (hw : Witness (linear (fun i j => A i (some j))) (fun i => A i none) T) :
    Fintype.card I < 16 * T.card := by
  apply parity_cost A h
  · by_contra! he
    simpa [he] using hw.2
  · intro j
    simpa [basisBit,linear_apply,Pi.single_apply] using hw.1 (basisBit j)

end ArrowTime.Code
