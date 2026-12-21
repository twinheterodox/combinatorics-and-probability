module

public import DiceCrossing.CrossScore

@[expose] public section
namespace DiceCrossing.Cross
open Letac Letac.Rolls

open List


structure Graph where
  edge : ℕ → ℕ → Bool
  symm : ∀ i j, edge i j = edge j i

namespace Graph
variable (G : Graph) (w : Score) {r b xs : Row}

def clique (r : Row) := r.Pairwise (fun i j ↦ G.edge i j = true)

/-- Scan the multiplicities zero, one and two. The score check at a double
also certifies that adding further copies cannot increase the score. -/
def scan : Row → Row → Bool
  | [], b => w.check b
  | x::s, b => scan s b &&
      (if b.all (fun j ↦ G.edge j x) then
        scan s (b ++ [x]) && (if G.edge x x then scan s (b ++ [x,x]) else true)
      else true)

theorem transport (h : r.Perm b) : G.clique r ↔ G.clique b :=
  h.pairwise_iff (fun {i j} e ↦ by rw [G.symm];exact e)

theorem finite (hc : G.scan w xs b = true) (hl : G.clique (b ++ r))
    (hm : ∀ i ∈ r, i ∈ xs) (hn : ∀ i, r.count i ≤ 2) : w.bound (b ++ r) := by
  induction xs generalizing r b with
  | nil =>
    have he : r = [] := by cases r with
      | nil => rfl
      | cons i t => exact (List.not_mem_nil (hm i (by simp))).elim
    rw [he,append_nil]
    exact w.of_check hc
  | cons x s ih =>
    rw [scan,Bool.and_eq_true] at hc
    by_cases hx : x ∈ r
    · have hp := perm_cons_erase hx
      have he : ∀ j ∈ b, G.edge j x = true := fun j hj ↦ (pairwise_append.mp hl).2.2 j hj x hx
      rw [ite_eq_left (all_eq_true.mpr he),Bool.and_eq_true] at hc
      have step {t u : Row} (hh : r.Perm (t++u))
          (h₀ : x ∉ u) (hscan : G.scan w s (b++t) = true) : w.bound (b++r) := by
        have perm : (b++r).Perm ((b++t)++u) := by rw [append_assoc];exact hh.append_left b
        apply w.of_perm perm
        apply ih hscan ((G.transport perm).mp hl)
        · intro i hi
          have h := mem_cons.mp (hm i (hh.mem_iff.mpr (mem_append_right t hi)))
          exact h.resolve_left (fun he ↦ h₀ (he ▸ hi))
        intro i
        have h := hn i
        rw [hh.count_eq,count_append] at h
        omega
      by_cases ht : x ∈ r.erase x
      · have eq := hp.trans ((perm_cons_erase ht).cons x)
        have ed := (G.transport hp).mp (pairwise_append.mp hl).2.1
        have ex := (pairwise_cons.mp ed).1 _ ht
        rw [ite_eq_left ex] at hc
        refine step (t:=[x,x]) (u:=(r.erase x).erase x) eq ?_ hc.2.2
        have h := hn x
        rw [eq.count_eq,count_cons_self,count_cons_self] at h
        rw [← count_pos_iff]
        omega
      exact step (t:=[x]) hp ht hc.2.1
    apply ih hc.1 hl _ hn
    exact fun i hi ↦ (mem_cons.mp (hm i hi)).resolve_left (fun h ↦ hx (h ▸ hi))

theorem unbounded {r : Row} (hc : G.scan w xs [] = true) (hl : G.clique r)
    (hm : ∀ i ∈ r, i ∈ xs) : w.bound r := by
  by_cases hn : ∀ i, r.count i ≤ 2
  · exact G.finite w hc hl hm hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have hm' : i ∈ r := count_pos_iff.mp (by omega)
  have hp := perm_cons_erase hm'
  have hq := (pairwise_cons.mp ((G.transport hp).mp hl)).2
  apply w.of_perm hp
  apply w.extra (by rw [count_erase_self];omega)
  exact unbounded (r:=r.erase i) hc hq (fun j hj ↦ hm j (mem_of_mem_erase hj))
termination_by r.length
decreasing_by have := hp.length_eq; simp only [length_cons] at this;omega

end Graph

end DiceCrossing.Cross
