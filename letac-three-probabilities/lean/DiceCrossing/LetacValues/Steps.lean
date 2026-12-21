module

public import DiceCrossing.Letac.Basic

@[expose] public section
noncomputable section
namespace Letac.Steps
open Finset
variable {D Y : Finset ℤ} {p q : ℤ}

/-- Positive positions along a path stay in the prescribed set. -/
def walk (D Y : Finset ℤ) : ℕ → ℤ → Prop
  | 0, _ => True
  | n+1, x => ∃ d ∈ D, x+d ∈ Y ∧ walk D Y n (x+d)

def closed (D Y : Finset ℤ) : Prop :=
  ∀ z d e, d ∈ D → e ∈ D → d ≠ e → z-d ∈ Y → z-e ∈ Y → z ∈ Y

/-- Translate the first edge of a path to complete a parallelogram. -/
theorem transfer (cl : closed D Y) (n : ℕ) {x d : ℤ} (hd : d ∈ D)
    (hy : x+d ∈ Y) (hw : walk D Y (n+1) x) : walk D Y n (x+d) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨e,he,hz,hw'⟩ := hw
    by_cases eq : d=e
    · exact eq.symm ▸ hw'
    have hh : x+e+d ∈ Y := cl (x+e+d) d e hd he eq
      (by rwa [show x+e+d-d=x+e by omega]) (by rwa [show x+e+d-e=x+d by omega])
    have hw'' := ih hh hw'
    rw [show x+e+d=x+d+e by omega] at hh hw''
    exact ⟨e,he,hh,hw''⟩

/-- A finite set closed under two distinct incoming steps and having an
incoming step at every point has an outgoing step at every point too. -/
theorem successor (cl : closed D Y)
    (pre : ∀ y ∈ Y, ∃ d ∈ D, y-d ∈ Y) (hp : p ∈ Y) :
    ∃ d ∈ D, p+d ∈ Y := by
  classical
  by_contra! hn
  let F : ℕ → Finset ℤ := fun n ↦ Y.filter (walk D Y n)
  have witness (n : ℕ) : ∃ x ∈ F n, ¬ walk D Y (n+1) x := by
    induction n with
    | zero =>
      refine ⟨p,mem_filter.mpr ⟨hp,trivial⟩,?_⟩
      rintro ⟨d,hd,hy,_⟩
      exact hn d hd hy
    | succ n ih =>
      obtain ⟨x,hx,hh⟩ := ih
      obtain ⟨hy,hw⟩ := mem_filter.mp hx
      obtain ⟨d,hd,hq⟩ := pre x hy
      have he : x-d+d=x := by omega
      refine ⟨x-d,mem_filter.mpr ⟨hq,⟨d,hd,by rwa [he],by rwa [he]⟩⟩,fun hw' ↦ hh ?_⟩
      simpa only [he] using transfer cl (n+1) (x:=x-d) hd (by rwa [he]) hw'
  have shorten (n : ℕ) (x : ℤ) (hw : walk D Y (n+1) x) : walk D Y n x := by
    induction n generalizing x with
    | zero => trivial
    | succ _ ih =>
      obtain ⟨e,he,hz,hw'⟩ := hw
      exact ⟨e,he,hz,ih _ hw'⟩
  have dec (n : ℕ) : (F (n+1)).card < (F n).card := by
    obtain ⟨x,hx,hn⟩ := witness n
    apply card_lt_card
    constructor
    · intro i hi
      obtain ⟨hy,hw⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hy,shorten n i hw⟩
    · exact fun sub ↦ hn (mem_filter.mp (sub hx)).2
  have bound (n : ℕ) : (F n).card + n ≤ (F 0).card := by
    induction n with
    | zero => rfl
    | succ n ih => have := dec n; omega
  have := bound ((F 0).card+1)
  omega

end Letac.Steps
