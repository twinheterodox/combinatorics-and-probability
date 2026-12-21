module

public import DiceCrossing.SearchCubic

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

/-- Counts in a sum row, omitting the all-unit cell. -/
structure Row where
  i : ℕ
  j : ℕ
  r : ℕ
  y : ℕ
  k : ℕ
  l : ℕ
  g : ℕ
  z : ℕ
  deriving DecidableEq

namespace Row
variable (w : Row)

def size := w.i+w.j+w.r+w.y+w.k+w.l+w.g+w.z

def mass {R : Type} [CommRing R] (x u v : R) : R :=
  let b := 1-x
  w.i*x+w.j*b+w.r*u+w.y*v+w.k*(x*b)+w.l*(u*b)+w.g*(x*v)+w.z*(u*v)

def stock : List Row :=
  (List.range 5).flatMap fun i =>
  (List.range (5-i)).flatMap fun j =>
  (List.range (5-i-j)).flatMap fun r =>
  (List.range (5-i-j-r)).flatMap fun y =>
  (List.range (5-i-j-r-y)).flatMap fun k =>
  (List.range (5-i-j-r-y-k)).flatMap fun l =>
  (List.range (5-i-j-r-y-k-l)).flatMap fun g =>
  (List.range (5-i-j-r-y-k-l-g)).map fun z => ⟨i,j,r,y,k,l,g,z⟩

theorem mem_stock (h : w.size ≤ 4) : w ∈ stock := by
  unfold size at h
  unfold stock
  refine List.mem_flatMap.mpr ⟨w.i,?_,List.mem_flatMap.mpr ⟨w.j,?_,
    List.mem_flatMap.mpr ⟨w.r,?_,List.mem_flatMap.mpr ⟨w.y,?_,
    List.mem_flatMap.mpr ⟨w.k,?_,List.mem_flatMap.mpr ⟨w.l,?_,
    List.mem_flatMap.mpr ⟨w.g,?_,List.mem_map.mpr ⟨w.z,?_,rfl⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals rw [List.mem_range]; omega

def pool := stock.filter fun w => decide (w.i=0 ∨ w.j=0 ∨ w.size ≤ 2)

def Valid (a u v : ℝ) := w ∈ pool ∧ w.mass a u v = 1

theorem valid {a u v : ℝ} (ha : 0<a ∧ a<1) (hu : 0<u) (hv : 0<v)
    (h : w.size ≤ 4) (he : w.mass a u v = 1) : w.Valid a u v := by
  refine ⟨List.mem_filter.mpr ⟨w.mem_stock h,decide_eq_true ?_⟩,he⟩
  by_contra! hn
  have p : ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ n*x := fun n x hx => by positivity
  have q (n : ℕ) (x : ℝ) (hx : 0 < x) (hn : 0 < n) : 0 < n*x := by positivity
  obtain ⟨i,j,r,y,k,l,g,z⟩ := w
  cases i <;> cases j <;> simp [size] at hn
  simp only [mass,Nat.cast_succ,add_mul,one_mul] at he
  have hb : 0 < 1-a := sub_pos.mpr ha.2
  have hk := mul_pos ha.1 hb
  have hl := mul_pos hu hb
  have hg := mul_pos ha.1 hv
  have hz := mul_pos hu hv
  rename_i i j
  have : 0 < i ∨ 0 < j ∨ 0 < r ∨ 0 < y ∨ 0 < k ∨ 0 < l ∨ 0 < g ∨ 0 < z := by omega
  have nn := p i _ ha.1
  have mm := p j _ hb
  have aa := p r _ hu
  have bb := p y _ hv
  have cc := p k _ hk
  have dd := p l _ hl
  have ee := p g _ hg
  have ff := p z _ hz
  rcases this with t|t|t|t|t|t|t|t
  · linarith [q _ _ ha.1 t]
  · linarith [q _ _ hb t]
  · linarith [q _ _ hu t]
  · linarith [q _ _ hv t]
  · linarith [q _ _ hk t]
  · linarith [q _ _ hl t]
  · linarith [q _ _ hg t]
  · linarith [q _ _ hz t]

end Row
end DiceCrossing
