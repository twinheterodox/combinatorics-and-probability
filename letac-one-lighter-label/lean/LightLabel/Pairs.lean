module

public import LightLabel.Levels

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def pairs : ℕ → Finset ℝ
  | 0 => ∅
  | n+1 => insert (D.b (↑(n+1)*D.t)) (insert (D.b (↑(n+1)*D.t+D.r)) (pairs n))

theorem in_pairs {n : ℕ} (hn : n < D.d) {b : ℝ} (hb : b ∈ D.pairs n) :
    ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ (b = D.b (j*D.t) ∨ b = D.b (j*D.t+D.r)) := by
  induction n with
  | zero => simp [pairs] at hb
  | succ n ih =>
    rw [pairs,mem_insert,mem_insert] at hb
    rcases hb with he|he|he
    · exact ⟨n+1,by omega,le_rfl,.inl he⟩
    · exact ⟨n+1,by omega,le_rfl,.inr he⟩
    obtain ⟨j,hj,hj',he⟩ := ih (by omega) he
    exact ⟨j,hj,by omega,he⟩

theorem pair_subset {n : ℕ} (hn : n < D.d) : D.pairs n ⊆ D.vals := by
  intro b hb
  obtain ⟨j,hj,hj',rfl|rfl⟩ := D.in_pairs hn hb
  · exact (D.level_zero hj (by omega)).mem
  · exact (D.level_gap hj (by omega)).mem

theorem pair_info {n j : ℕ} (hn : n < D.d) {i a : ℤ} (hl : D.Level i j a)
    (hb : D.b i ∈ D.pairs n) : j ≤ n ∧ (a = 1 ∧ D.b i = D.b (j*D.t) ∨ a = -(j:ℤ)) := by
  obtain ⟨k,hk,hk',he|he⟩ := D.in_pairs hn hb
  · obtain ⟨rfl,rfl⟩ := hl.compare (D.level_zero hk (by omega)) he
    exact ⟨hk',.inl ⟨rfl,he⟩⟩
  · obtain ⟨rfl,rfl⟩ := hl.compare (D.level_gap hk (by omega)) he
    exact ⟨hk',.inr rfl⟩

theorem pair_count {n : ℕ} (hn : n < D.d) : (D.pairs n).card = 2*n := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    have hd : n < D.d := by omega
    have hx := D.level_zero (show 0 < n+1 by omega) hn
    have hy := D.level_gap (show 0 < n+1 by omega) hn
    rw [pairs,card_insert_of_notMem,card_insert_of_notMem,ih hd]
    · omega
    · intro hb
      have := (D.pair_info hd hy hb).1
      omega
    · rw [mem_insert]
      rintro (he|he)
      · have := (hx.compare hy he).2
        omega
      · have := (D.pair_info hd hx he).1
        omega

theorem extra_two (ht : 2*D.r < D.t) {j : ℕ} (hp : 3 ≤ j) (hd : j < D.d) {n : ℕ}
    (hn : n < D.d) : D.b (j*D.t+2*D.r) ∉ D.pairs n := by
  intro h
  have := (D.pair_info hn (D.level_two ht hp hd) h).2
  have := D.r_large hd hp
  omega

end Table
end LightLabel
