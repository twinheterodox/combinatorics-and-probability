module
public import ArrowTime.Grow
public import ArrowTime.Close
@[expose] public section

/-! A row of equal square blocks with an extra margin for the final
running sum. Each root contributes its first input bit. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout

def extent (s t : ℕ) := s + 32*t
def film (q s t : ℕ) : Box := ⟨⟨0,0⟩,q*extent s t,extent s t⟩
def origin {q : ℕ} (s t : ℕ) (i : Fin q) : Pixel := ⟨10*t+1 + i.val*s,0⟩

structure Row (q k h s t : ℕ) where
  pos : 0 < t
  many : 0 < q
  first : Fin k
  child : Fin q → Panel k
  box : ∀ i, (child i).box = square (origin s t i) s
  placed : ∀ i, Placed (child i) h t

namespace Row
variable {q k h s t : ℕ} (a : Row q k h s t)

include a in
theorem wide : q*s + 32*t ≤ q*extent s t := by
  unfold extent
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ a.many) _

theorem bounds {i : Fin q} {p : Pixel} (hp : (a.child i).box.In p) :
    10*t+1+i.val*s ≤ p.x ∧ p.x < 10*t+1+i.val*s+s ∧ p.y < s := by
  rw [a.box] at hp
  simpa [square,Box.In,origin] using hp

theorem nest : Nest (film q s t) a.child := by
  constructor
  · intro i p hp
    have x := a.bounds hp
    have y := scaled (s := s) i.isLt
    have w := a.wide
    have pos := a.pos
    simp only [Box.In,film,show extent s t = s+32*t from rfl] at *
    omega
  · intro i j p u v
    have x := a.bounds u
    have y := a.bounds v
    exact Fin.ext (separate (s := s) (by omega) (by omega))

def tap (i : Fin q) := (a.child i).port a.first
def atX (i : Fin q) := (a.tap i).pix.x - (10*t+1)

theorem between (i : Fin q) : i.val*s ≤ a.atX i ∧ a.atX i < i.val*s+s ∧
    (a.tap i).pix.x = 10*t+(a.atX i+1) := by
  have b := a.bounds (((a.placed i).tip a.first).1)
  unfold atX tap
  omega

def slots : Fin q ↪ ℕ :=
  ⟨a.atX,by
    intro i j eq
    have x := a.between i
    have y := a.between j
    exact Fin.ext (separate (s := s) (by omega) (by omega))⟩

theorem lt (i : Fin q) : a.slots i < q*s+1 :=
  ((a.between i).2.1.trans_le (scaled i.isLt)).trans (Nat.lt_succ_self _)

def bar (t : ℕ) : Ray := ⟨false,⟨10*t,10*t⟩⟩
def scan : Scan :=
  ⟨bar t,7,t,q*s+1,prepend [] (seats a.slots (fun i => [a.tap i])),
    fun n => fresh (h+1) n ((bar t).atPos n) t,1⟩

theorem on_line (i : Fin q) : (a.tap i).pix = (bar t).atPos (a.slots i + 1) := by
  have y := (a.placed i).row a.first
  rw [a.box] at y
  have x := (a.between i).2.2
  have e : ∀ p z : Pixel, p.x = z.x → p.y = z.y → p = z := by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl
  exact e _ _ x (by simpa [tap,square,origin,bar,Ray.atPos] using y)

theorem short (n : ℕ) :
    Short ((bar t).atPos n) (h+1) t t (a.scan.inlet n) := by
  cases n with
  | zero => exact short_empty _ _ _ _
  | succ n =>
    change Short _ _ _ _ (seats a.slots (fun i => [a.tap i]) n)
    apply seat_cases (P := fun j => Short ((bar t).atPos (j+1)) (h+1) t t)
    · intro; exact short_empty _ _ _ _
    · intro i
      refine ⟨le_rfl,?_⟩
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨a.on_line i,((a.placed i).cap _).ge,((a.placed i).cap _).le,
        (((a.placed i).tip _).2.le.trans (Nat.le_succ _))⟩

theorem legal_scan : ∀ e ∈ a.scan.net, Legal (film q s t) (h+1) t e := by
  apply a.scan.legal_rows a.pos le_rfl rfl _ (fun i _ => (a.short i).1)
    (fun i _ => (a.short i).2) (fun _ _ _ => ⟨rfl,rfl,rank_fresh _ _ _ _⟩)
  intro i hi
  have pos := a.pos
  have w := a.wide
  change i ≤ q*s+1 at hi
  change Room _ _ _ ((bar t).atPos i)
  simp only [Room,bar,Ray.atPos,Bool.false_eq_true,↓reduceIte,film,extent] at *
  omega

end Row
end ArrowTime.Layout
