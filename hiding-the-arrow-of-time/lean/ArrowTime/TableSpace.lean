module
public import ArrowTime.Table
@[expose] public section

/-! Geometry of the check columns. Padding for each inlet uses the
height of its tallest copy, including when a port is read by the parent. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout
variable {I : Type}

def ApartAt (t : ℕ) (f : I → ℕ) :=
  ∀ i j, f i < f j + t → f j < f i + t → i = j

def Short (p : Pixel) (h t u : ℕ) (l : List Pin) : Prop :=
  l.length ≤ 1 ∧ ∀ q ∈ l, q.pix = p ∧ t ≤ q.cap ∧ q.cap ≤ u ∧ q.rank ≤ h

theorem short_empty (p : Pixel) (h t u : ℕ) : Short p h t u [] := by simp [Short]

namespace Table
variable {J K : Type} {k : ℕ} [Encodable J] [Encodable K] (a : Table k J K)

theorem short (le : a.t ≤ a.u) (j : J) (i : ℕ) :
    Short ((a.shaft j).atPos i) (a.h+1) a.t a.u ((a.scan j).inlet i) := by
  cases i with
  | zero =>
    change Short _ _ _ _ (seats a.f (fun i => [a.port i]) j)
    apply seat_cases (P := fun j => Short ((a.shaft j).atPos 0) (a.h+1) a.t a.u)
    · intro; exact short_empty _ _ _ _
    · intro i; simp [Short,port,shaft,Ray.atPos,fresh,Pin.rank,le]
  | succ i =>
    change Short _ _ _ _ (seats a.slot (a.tap j) i)
    apply seat_cases (P := fun i => Short ((a.shaft j).atPos (i+1)) (a.h+1) a.t a.u)
    · intro; exact short_empty _ _ _ _
    · intro z
      unfold tap
      split
      · exact short_empty _ _ _ _
      · simp [Short,wire,cross,level,shaft,Ray.atPos,fresh,Pin.rank,le]

theorem legal_scan {B : Box} (ht : 0 < a.t) (le : a.t ≤ a.u)
    (j : J) (room : ∀ i ≤ a.depth, Room B a.t a.u ((a.shaft j).atPos i)) :
    ∀ e ∈ (a.scan j).net, Legal B (a.h+1) a.t e := by
  apply (a.scan j).legal_rows ht le rfl room (fun i _ => (a.short le j i).1)
    (fun i _ => (a.short le j i).2)
  intro i _ _
  exact ⟨rfl,rfl,rank_fresh _ _ _ _⟩

theorem scan_clear (sep : ApartAt a.t a.col) {j z : J} {p : Pixel} {e f : Line}
    (he : e ∈ (a.scan j).net) (hf : f ∈ (a.scan z).net)
    (oe : Occupies e p) (of' : Occupies f p) : e = f := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hf
  have u := Ray.bounds ((a.scan j).strip.hit (mem_range.mp hi) oe)
  have v := Ray.bounds ((a.scan z).strip.hit (mem_range.mp hn) of')
  change a.col j ≤ p.x ∧ p.x < a.col j + a.t ∧ _ at u
  change a.col z ≤ p.x ∧ p.x < a.col z + a.t ∧ _ at v
  have := sep j z (u.1.trans_lt v.2.1) (v.1.trans_lt u.2.1)
  subst z
  exact (a.scan j).strip.eq (mem_range.mp hi) (mem_range.mp hn) oe of'

end Table
end ArrowTime.Layout
