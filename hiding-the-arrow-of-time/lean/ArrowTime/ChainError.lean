module
public import ArrowTime.Chain
@[expose] public section

/-! The sum of decoded links is correct unless some tile is wrong.
A union bound suffices, with no independence hypothesis. -/

noncomputable section
open Finset
namespace ArrowTime.Chain
variable {q w L : ℕ} {ρ : ℝ} (a : Fin q ↪ Site w L)

theorem robust (hq : 0 < q) :
    Code.Robust (link a) test ρ (q * ρ) := by
  classical
  intro c z Y _ μ g pos h
  let bad (b : Fin q) (y : Y) := if g y b ≠ link a c z b then μ y else 0
  have hn (b y) : 0 ≤ bad b y := by
    unfold bad
    split <;> first | exact pos _ | exact le_rfl
  have one (b) : ∑ y, bad b y ≤ ρ := by
    simpa [bad] using h {b}
  calc
    _ ≤ ∑ y, ∑ b, bad b y := by
      refine sum_le_sum fun y _ => ?_
      split
      · exact sum_nonneg fun b _ => hn b y
      next e =>
        have ne : g y ≠ link a c z := fun eq => e (eq ▸ telescope a hq c z)
        obtain ⟨b,hb⟩ := Function.ne_iff.mp ne
        have eq : bad b y = μ y := ite_eq_left hb
        exact eq.ge.trans (single_le_sum (fun i _ => hn i y) (mem_univ b))
    _ ≤ (q:ℝ) * ρ := by
      rw [sum_comm]
      simpa using (sum_le_sum (s := univ) fun b _ => one b)

end ArrowTime.Chain
