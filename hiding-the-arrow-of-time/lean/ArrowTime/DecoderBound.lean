module
public import ArrowTime.Certificates
@[expose] public section

/-! A cover for failures on the abstract rows gives a uniform error
estimate for the observed bits, with arbitrary fixed-set noise. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime
open Clusters
variable {P E V Y : Type} [DecidableEq P] [Fintype P] [Fintype Y]
    {N : P → Finset P} {U : Set P} {D : ℕ} {s b : ℝ}
    {C : Set (Finset P)} {p : Finset P → Prop} {μ : Y → ℝ}
    {g : Y → P → Bit} {u : P → Bit}

theorem Clusters.Bound.error (loc : Local N C) (hu : Pass C u)
    (degree : ∀ i, (N i).card ≤ D) (hμ : ∀ y, 0 ≤ μ y)
    (fail : Code.Failures μ g u (s^2)) (hs : 0 ≤ s) (small : 2^(D+1)*(2*s) ≤ 1)
    (bound : Bound N (2^(D+1)*(2*s)) U b p) :
    mass μ (fun y => p (errors (repair C (g y)) u)) ≤ b := by
  obtain ⟨W,hw,hp,hb⟩ := bound
  apply le_trans _ hb
  apply le_trans (mass_cover hμ W
    (fun F y => Clusters.Witness N (anchors F) (price F) (errors (g y) u)) ?_)
  · exact sum_le_sum fun F _ => Clusters.tail N degree hμ fail hs small _ _
  intro y hy
  obtain ⟨F,hf,met⟩ := hp _ hy
  exact ⟨F,hf,charged_witness N _ _ (half_errors loc hu (g y)) F (hw _ hf).1 met⟩

namespace Parallel

variable (a : Parallel E V P) (offset : Bool → E → Bit) (test : (E → Bit) → Bool)

def Fails (N : P → Finset P) (R : Finset P) : Prop :=
  ∃ (c : Bool) (x : V → Bit) (z : E → Bit), test z ≠ c ∧
    ∀ e, z e ≠ a.row (offset c) x e → a.Broken N R e

theorem decoder_bound (sym : Sym N) (loc : Local N a.checks)
    (degree : ∀ i, (N i).card ≤ D) (hs : 0 ≤ s) (small : 2^(D+1)*(2*s) ≤ 1)
    (bound : Bound N (2^(D+1)*(2*s)) U b (a.Fails offset test N))
    (c : Bool) (x : V → ℕ → Bit) (hμ : ∀ y, 0 ≤ μ y)
    (fail : Code.Failures μ g (a.clean (offset c) x) (s^2)) :
    (∑ y, if test (a.estimate (g y)) = c then 0 else μ y) ≤ b := by
  apply le_trans _ (bound.error loc (a.clean_pass _ _) degree hμ fail hs small)
  unfold mass
  apply sum_le_sum
  intro y _
  split
  · split <;> simp [hμ]
  · rename_i ne
    obtain ⟨w,hw⟩ := a.after_repair sym loc (offset c) x (g y)
    exact le_of_eq (ite_eq_left ⟨c,w,_,ne,hw⟩).symm

omit [Fintype Y] in
theorem robust {w L : ℕ} {Z : Type} (seed : (Site w L → Z) → V → ℕ → Bit)
    (sym : Sym N) (loc : Local N a.checks) (degree : ∀ i, (N i).card ≤ D)
    (hs : 0 ≤ s) (small : 2^(D+1)*(2*s) ≤ 1)
    (bound : Bound N (2^(D+1)*(2*s)) U b (a.Fails offset test N)) :
    Code.Robust (fun c z => a.clean (offset c) (seed z)) (test ∘ a.estimate) (s^2) b := by
  intro c z Y inst ν g nn hf
  exact a.decoder_bound offset test sym loc degree hs small bound c (seed z) nn hf

end Parallel
end ArrowTime
