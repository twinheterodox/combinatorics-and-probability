module
public import ArrowTime.Placed
@[expose] public section

/-! To join a row of blocks, a single lightly read block suffices to
absorb the label. For recovery, require all blocks to be correct. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout
open Clusters

def Reject (S : Net) (σ b : ℝ) : Prop :=
  ∀ [Nonempty ↥S] (h : Good S), ∃ bad,
    Bound h.draw.canvas.neighbors σ Set.univ b bad ∧ h.draw.Apart (offset S) bad

variable {I : Type} [Fintype I] {k m h t : ℕ} {B : Box} {S N : Net} {C : I → Panel k}
  {σ b c : ℝ}

theorem close_hide (dis : Nest B C) (ins : ∀ i, Inside (C i) h)
    (flex : ∀ i, Flex (C i) m)
    (cover : S ⊆ N ∪ univ.biUnion fun i => (C i).net)
    (link : ∀ i : I, ∀ x : State, (∀ j, readPort (C j) x =
      fun _ => if j = i then 1 else 0) →
      ∃ y : State, Solves N y ∧ ∀ p : Pin, p.rank ≤ h → y p = x p) :
    Hides S (Fintype.card I*m) := by
  intro T sub lt
  have small := (load_le T dis ins).trans_lt lt
  obtain ⟨i,hi⟩ : ∃ i, load C T i < m := by
    by_contra! hn
    have ge := sum_le_sum (s := univ) (fun j _ => hn j)
    exact small.not_ge (by simpa using ge)
  let v (p : I × Fin k) : Bit := if p.1 = i then 1 else 0
  have zero (j : I) (hj : m ≤ load C T j) (l : Fin k) : v (j,l) = 0 := by
    have ne : j ≠ i := by rintro rfl; omega
    simp [v,ne]
  obtain ⟨x,eq,ok⟩ := assemble T v dis ins flex zero
  obtain ⟨y,hy,lo⟩ := link i x fun j => funext fun l => congrFun eq (j,l)
  refine ⟨y,?_⟩
  intro e he
  rcases mem_union.mp (cover (sub he)) with a|a
  · exact hy _ a
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp a
  exact ok y lo j _ (mem_inter.mpr ⟨he,hj⟩)

theorem close_dec (hs : 0 ≤ σ) (own : N ⊆ S) (sub : ∀ i, (C i).net ⊆ S)
    (pad : ∀ e ∈ N, Padded B t e) (dec : ∀ i, Resolves (C i) σ b)
    (pay : levy B σ t + Fintype.card I * b ≤ c)
    (no : ∀ x, Solves N x → (∀ i, readPort (C i) x = 0) → False) :
    Reject S σ c := by
  intro _ h
  choose bad charge ok using fun i => dec i h (sub i)
  have g := either (U := Set.univ) hs univ bad (fun _ => b)
    (fun i _ => (charge i).mono (Set.subset_univ _) le_rfl (fun _ => id))
  rw [sum_const,card_univ,nsmul_eq_mul] at g
  have x := (h.bound hs B t).mono (Set.subset_univ _) le_rfl (fun _ => id)
  refine ⟨_,(x.or g hs).mono (Set.Subset.refl _) pay (fun _ => id),?_⟩
  intro R T hr ht y eq
  have compat : h.compatible R T y := by
    intro e er et
    rw [← h.row]
    exact eq e er et
  obtain ⟨r,u⟩ := not_or.mp hr
  obtain ⟨s,v⟩ := not_or.mp ht
  exact no y (fun e he => h.secure compat r s e (own he) (pad e he))
    (fun i => ok i R T y compat (fun a => u ⟨i,mem_univ _,a⟩) (fun a => v ⟨i,mem_univ _,a⟩))

end ArrowTime.Layout
