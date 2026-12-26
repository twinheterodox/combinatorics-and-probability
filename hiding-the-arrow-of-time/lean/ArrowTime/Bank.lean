module
public import ArrowTime.Moments
public import ArrowTime.Witness
@[expose] public section

/-! Binary equations for one branching step. The port values occupy
distinct coordinates among the last two field symbols. All other output
bits are zero. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace ArrowTime.Bank
variable {I J K : Type} [Fintype I] {k l d : ℕ}

abbrev Rows (d l : ℕ) := Fin (d+2) × Fin l
abbrev Word (l : ℕ) := Fin l → Bit

def pad (f : Fin k ↪ J) (u : Word k) : J → Bit :=
  Function.extend f u (fun _ => 0)

theorem pad_read (f : Fin k ↪ J) (u : Word k) (i : Fin k) :
    pad f u (f i) = u i := f.injective.extend_apply _ _ _

structure Good (A : Matrix J (I × Fin l) Bit) (f : Fin k ↪ J) (d : ℕ) : Prop where
  fill : ∀ (S : Finset I), d+2 ≤ S.card → ∀ u : Word k,
    ∃ x : I × Fin l → Bit, (∀ i, i ∉ S → ∀ j, x (i,j) = 0) ∧ A.mulVec x = pad f u
  detect : ∀ (S : Finset I), S.card ≤ d → ∀ (u : Word k) (x : I × Fin l → Bit),
    (∀ i, i ∉ S → ∀ j, x (i,j) = 0) → A.mulVec x = pad f u → u = 0

variable [Field K] [Algebra Bit K] (φ : K ≃ₗ[Bit] Word l) (α : I → K)

def symbols (x : I × Fin l → Bit) (i : I) := φ.symm (fun j => x (i,j))

def equations (d : ℕ) : (I × Fin l → Bit) →ₗ[Bit] (Rows d l → Bit) where
  toFun x r := φ (Moments.moment α (symbols φ x) r.1.val) r.2
  map_add' := by
    intro x y
    have eq : symbols φ (x+y) = symbols φ x + symbols φ y := by
      funext i
      exact map_add φ.symm (fun j => x (i,j)) (fun j => y (i,j))
    funext r
    simp only [eq,Moments.moment,Pi.add_apply,add_mul,sum_add_distrib,map_add]
  map_smul' := by
    intro b x
    have eq : symbols φ (b • x) = b • symbols φ x := by
      funext i
      exact map_smul φ.symm b (fun j => x (i,j))
    funext r
    simp only [eq,Moments.moment,Pi.smul_apply,smul_mul_assoc,← smul_sum,map_smul,
      RingHom.id_apply]

theorem valid (inj : Function.Injective α) (f : Fin k ↪ Rows d l)
    (late : ∀ i, d ≤ (f i).1.val) :
    Good (LinearMap.toMatrix' (equations φ α d)) f d := by
  constructor
  · intro S size u
    obtain ⟨x,hx,hm⟩ := Moments.solve inj S size
      (fun r => φ.symm (fun j => pad f u (r,j)))
    let y : I × Fin l → Bit := fun p => φ (x p.1) p.2
    have back : symbols φ y = x := funext fun i => φ.symm_apply_apply (x i)
    refine ⟨y,fun i hi j => by simp [y,hx i hi],?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    funext r
    change φ (Moments.moment α (symbols φ y) r.1.val) r.2 = _
    rw [back,hm,φ.apply_symm_apply]
  · intro S small u x supp eq
    rw [LinearMap.toMatrix'_mulVec] at eq
    have atRow (r : Fin (d+2)) :
        φ (Moments.moment α (symbols φ x) r.val) = fun j => pad f u (r,j) :=
      funext fun j => congrFun eq (r,j)
    have zero : symbols φ x = 0 := by
      apply Moments.detect inj _ S small
      · intro i hi
        unfold symbols
        rw [show (fun j => x (i,j)) = 0 from funext (supp i hi),map_zero]
      intro n hn
      let r : Fin (d+2) := ⟨n,by omega⟩
      apply φ.injective
      change φ (Moments.moment α (symbols φ x) r.val) = _
      rw [atRow,map_zero]
      funext j
      apply Function.extend_apply'
      rintro ⟨i,hi⟩
      have h := late i
      rw [hi] at h
      exact hn.not_ge h
    funext i
    rw [← pad_read f u i,← eq]
    change φ (Moments.moment α (symbols φ x) (f i).1.val) (f i).2 = 0
    simp [zero,Moments.moment]

end ArrowTime.Bank
