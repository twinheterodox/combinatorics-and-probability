module

public import DiceCrossing.CrossSum

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac
namespace Cross

def scoreOf (u : ℕ → ℤ) (v : ℕ → ℕ → ℤ) : Score where
  single := u
  pair x y := v (min x y) (max x y)
  symm x y := by rw [min_comm,max_comm]

def rule (rs : List Row) (w : Score) :=
  rs.all (fun r => decide (0 ≤ w.total r)) &&
  (compatible rs).scan w.exchanged (List.range 9) []

variable {A B : Die} {rs : List Row} {w : Score} {D : Coloring A B}

theorem remove (h : Listed D rs) (e : rule rs w = true) {k : ℤ} (hk : (pairs A B k).Nonempty) :
    w.total (types D.tag (pairs A B k)) = 0 := by
  rw [rule,Bool.and_eq_true] at e
  have lo (j) (hj : j ∈ sums A B) : 0 ≤ w.total (types D.tag (pairs A B j)) :=
    of_decide_eq_true (List.all_eq_true.mp e.1 _ (h (in_sums hj)))
  have hi : (∑ j ∈ sums A B, w.total (types D.tag (pairs A B j))) ≤ 0 := by
    rw [crossing]
    refine sum_nonpos fun j _ => ?_
    refine ((compatible _).unbounded w.exchanged e.2 (compatible_diff D h j) ?_).1
    intro u hu
    obtain ⟨p,_,rfl⟩ := mem_types.mp hu
    exact List.mem_range.mpr (D.bound _)
  have m : k ∈ sums A B := by
    obtain ⟨p,hp⟩ := hk
    exact mem_image.mpr ⟨p,mem_filter.mp hp⟩
  exact le_antisymm ((single_le_sum lo m).trans hi) (lo k m)
end Cross

def Row.raw (s : Row) : List ℕ :=
  List.replicate s.j 1 ++ List.replicate s.y 2 ++ List.replicate s.i 3 ++
  List.replicate s.k 4 ++ List.replicate s.g 5 ++ List.replicate s.r 6 ++
  List.replicate s.l 7 ++ List.replicate s.z 8

def Row.code (s : Row) := s.raw
def codes (rs : List Row) := [0] :: rs.map Row.code

def exclude (test : List Row → Bool) : List Cross.Score → List Row → Bool
  | [], rs => !test rs
  | w::ws, rs => Cross.rule (codes rs) w &&
      (decide (0 < w.total [0]) || exclude test ws (rs.filter fun r => decide (w.total r.code = 0)))

variable {A B : Die} {D : Cross.Coloring A B} {test : List Row → Bool}

theorem exclusion (unit : ∃ k, (pairs A B k).Nonempty ∧
      Cross.types D.tag (pairs A B k) = [0])
    (requires : ∀ rs, Cross.Listed D (codes rs) → test rs = true)
    (ws : List Cross.Score) {rs : List Row} (valid : Cross.Listed D (codes rs))
    (e : exclude test ws rs = true) : False := by
  induction ws generalizing rs with
  | nil => simp [exclude,requires rs valid] at e
  | cons w ws ih =>
    simp only [exclude,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with ⟨h,hp|he⟩
    · obtain ⟨k,hk,h₀⟩ := unit
      have r := Cross.remove valid h hk
      rw [h₀] at r
      omega
    apply ih _ he
    intro k hk
    have m := valid hk
    have r := Cross.remove valid h hk
    simp only [codes,List.mem_cons,List.mem_map,List.mem_filter,decide_eq_true_eq] at m ⊢
    rcases m with h|⟨s,hs,hs'⟩
    · exact Or.inl h
    exact Or.inr ⟨s,⟨hs,hs' ▸ r⟩,hs'⟩

end DiceCrossing
