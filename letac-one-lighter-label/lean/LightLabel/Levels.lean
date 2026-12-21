module

public import LightLabel.AtLight

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def lights := D.S.filter (fun i ↦ D.b i < 1)
def vals := D.lights.image D.b

theorem mem_lights {i : ℤ} : i ∈ D.lights ↔ 0 < D.b i ∧ D.b i < 1 := by
  rw [lights,mem_filter,D.support]

theorem light_at {j : ℕ} (hp : 0 < j) (hd : j < D.d) {i : ℤ}
    (he : D.P j i ≠ 0) : i ∈ D.lights := by
  rw [D.mem_lights]
  refine ⟨lt_of_le_of_ne (D.bounds i).1 (fun h ↦ he (D.P_zero h.symm hd)),
    lt_of_le_of_ne (D.bounds i).2 fun h ↦ he ?_⟩
  simpa [scalar,hp.ne'] using D.coord_digit (i:=i) (z:=1) (by simpa using h) j hd

theorem same_coord {i k : ℤ} (h : D.b i = D.b k) {j : ℕ} (hd : j < D.d) :
    D.P j i = D.P j k :=
  D.unique ((D.eval_coords i).trans (h.trans (D.eval_coords k).symm)) _ hd

structure Level (i : ℤ) (j : ℕ) (a : ℤ) : Prop where
  pos : 0 < j
  deg : j < D.d
  nz : a ≠ 0
  eq : D.P j i = a
  high : ∀ k, j < k → k < D.d → D.P k i = 0

theorem level {j : ℕ} (hp : 0 < j) (hd : j < D.d) {v : ℤ} (hv : v < D.t)
    {a : ℤ} (ha : a ≠ 0) (he : (D.R j).coeff v = a) : D.Level (j*D.t+v) j a := by
  refine ⟨hp,hd,ha,(D.at_offset hd _).trans he,?_⟩
  intro k hk hk'
  have hle := mul_le_mul_of_nonneg_right (show (j:ℤ)+1 ≤ k by omega) D.tpos.le
  apply D.vanish hk'
  linarith

theorem level_zero {j : ℕ} (hp : 0 < j) (hd : j < D.d) : D.Level (j*D.t) j 1 := by
  simpa using D.level hp hd D.tpos one_ne_zero (D.R_zero j hd)

theorem level_gap {j : ℕ} (hp : 0 < j) (hd : j < D.d) :
    D.Level (j*D.t+D.r) j (-j:ℤ) :=
  D.level hp hd D.before (by omega) (D.R_gap hd)

theorem level_two (ht : 2*D.r < D.t) {j : ℕ} (hp : 3 ≤ j) (hd : j < D.d) :
    D.Level (j*D.t+2*D.r) j ((D.R j).coeff (2*D.r)) :=
  D.level (by omega) hd ht (by have := D.r_large hd hp;omega) rfl

variable {D : Table} {i i' a a' : ℤ} {j j' : ℕ}

theorem Level.mem (h : D.Level i j a) : D.b i ∈ D.vals :=
  mem_image_of_mem _ (D.light_at h.pos h.deg (h.eq ▸ h.nz))

theorem Level.compare (h : D.Level i j a) (h' : D.Level i' j' a') (he : D.b i = D.b i') :
    j = j' ∧ a = a' := by
  rcases lt_trichotomy j j' with hl|hl|hl
  · exact False.elim (h'.nz (h'.eq.symm.trans
      ((D.same_coord he.symm h'.deg).trans (h.high _ hl h'.deg))))
  · subst j'
    exact ⟨rfl,h.eq.symm.trans ((D.same_coord he h.deg).trans h'.eq)⟩
  · exact False.elim (h.nz (h.eq.symm.trans
      ((D.same_coord he h.deg).trans (h'.high _ hl h.deg))))

end Table
end LightLabel
