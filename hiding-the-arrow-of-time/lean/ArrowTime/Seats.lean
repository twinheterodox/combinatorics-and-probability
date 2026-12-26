module
public import ArrowTime.Scan
public import ArrowTime.Track
@[expose] public section

/-! Names of local variables live at a single height. Slots give an
arbitrary injection from a set of inputs to the positions on a line. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout
variable {I : Type}

def fresh [Encodable I] (h : ℕ) (i : I) (p : Pixel) (t : ℕ) : Pin :=
  ⟨p,t,Nat.pair h (Encodable.encode i)⟩

@[simp] theorem rank_fresh [Encodable I] (h : ℕ) (i : I) (p : Pixel) (t : ℕ) :
    (fresh h i p t).rank = h := by simp [Pin.rank,fresh]

def write [Encodable I] (h : ℕ) (a : I → Bit) (x : State) : State :=
  fun p => if p.rank = h then ((Encodable.decode p.name.unpair.2).map a).getD 0 else x p

@[simp] theorem read_fresh [Encodable I] (h : ℕ) (a : I → Bit) (x : State) (i : I)
    (p : Pixel) (t : ℕ) : write h a x (fresh h i p t) = a i := by
  simp [write,fresh,Pin.rank]

theorem read_lower [Encodable I] (h : ℕ) (a : I → Bit) (x : State) (p : Pin)
    (lt : p.rank < h) : write h a x p = x p := by simp [write,lt.ne]

variable {J : Type} (f : I ↪ J) (v : I → List Pin)

def seats := Function.extend f v (fun _ => [])
theorem occupied (i : I) : seats f v (f i) = v i := f.injective.extend_apply _ _ _
theorem vacant (j : J) (a : ¬ ∃ i, f i = j) : seats f v j = [] :=
  Function.extend_apply' _ _ _ a

theorem seat_cases {P : J → List Pin → Prop} (nil : ∀ j, P j [])
    (some : ∀ i, P (f i) (v i)) (j : J) : P j (seats f v j) := by
  by_cases a : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := a; rw [occupied]; exact some i
  · rw [vacant f v j a]; exact nil _

theorem seat_sum [Fintype I] (g : I ↪ ℕ) (x : State) {n : ℕ} (lt : ∀ i, g i < n) :
    ∑ k ∈ range n, valList x (seats g v k) = ∑ i, valList x (v i) := by
  have sub : univ.image g ⊆ range n := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (lt i)
  rw [← sum_subset sub, sum_image g.injective.injOn]
  · simp only [occupied]
  · intro a _ ne
    have h : ¬ ∃ i, g i = a := by simpa using ne
    simp [vacant g v a h,valList]

def prepend (l : List Pin) (v : ℕ → List Pin) : ℕ → List Pin
  | 0 => l
  | n+1 => v n

namespace Scan
variable (s : Scan)

theorem sum_eq [Fintype I] {g : I ↪ ℕ} {l : List Pin} {w : I → List Pin}
    (eq : s.inlet = prepend l (seats g w)) (lt : ∀ i, g i < s.last) (x : State) :
    s.partialSum x (s.last+1) = valList x l + ∑ i, valList x (w i) := by
  unfold partialSum signal
  rw [sum_range_succ',eq,add_comm]
  exact congrArg (valList x l + ·) (seat_sum w g x lt)

theorem extend_from {x y : State} (balance : s.partialSum x (s.last+1) = s.label)
    (agree : ∀ i, s.signal y i = s.signal x i)
    (carry : ∀ i, 0 < i → i ≤ s.last →
      y (s.carryPin i) = s.label + s.partialSum x i) :
    Solves s.net y := by
  have a (i : ℕ) : s.partialSum y i = s.partialSum x i := by simp [partialSum,agree]
  apply s.extend
  · rwa [a]
  · intro i hi li; rw [a,carry i hi li]

end Scan
end ArrowTime.Layout
