module
public import ArrowTime.Cells
@[expose] public section

/-! Each block works at any choice of origin. At height zero each input
bit is displayed once. Its port is still spaced for the wider parent. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout

def Block (k h u m s : ℕ) (σ b : ℝ) : Prop :=
  ∀ o : Pixel, ∃ P : Panel k, P.box = square o s ∧ Placed P h u ∧ Flex P m ∧ Resolves P σ b

def cost (s t : ℕ) (σ : ℝ) := ((s*s*32 : ℕ) : ℝ) * σ^t
def leafSize (k u : ℕ) := 20*u+k*u

namespace Leaf
variable {k u : ℕ} (o : Pixel)

def port (u : ℕ) (i : Fin k) :=
  fresh 0 i ⟨o.x+10*u+i.val*u,o.y+10*u⟩ u

def row (u : ℕ) (i : Fin k) : Line := ⟨(port o u i).pix,6,1,[port o u i],0⟩

def panel (k u : ℕ) : Panel k :=
  ⟨square o (leafSize k u),univ.image (row (k := k) o u),port o u⟩

theorem room (hu : 0 < u) (i : Fin k) :
    Room (square o (leafSize k u)) 1 u (port o u i).pix := by
  have h := scaled (s := u) i.isLt
  simp only [port,fresh,Room,square,leafSize]
  omega

theorem legal_row (hu : 0 < u) (e : Line) (he : e ∈ (panel o k u).net) :
    Legal (panel o k u).box 0 1 e := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  apply legal (by decide) hu rfl (room o hu i) (by simp [row])
  intro p hp
  have eq : p = port o u i := List.mem_singleton.mp hp
  rw [eq]
  exact ⟨Pixel.near_self _ _,hu,le_rfl,(rank_fresh _ _ _ _).le⟩

theorem sep (u : ℕ) : ApartAt u (fun i : Fin k => (port o u i).pix.x) := by
  intro i j a b
  simp only [port,fresh] at a b
  exact Fin.ext (separate (s := u) (by omega) (by omega))

theorem placed (hu : 0 < u) : Placed (panel o k u) 0 u := by
  have tips (i : Fin k) : (panel o k u).box.In (port o u i).pix :=
    (room o hu i).pad (i := 0) hu (Pixel.near_self _ _)
  refine ⟨⟨fun e he => (legal_row o hu e he).center,
    fun e he => (legal_row o hu e he).pin,fun i => ⟨tips i,rank_fresh _ _ _ _⟩⟩,
    ⟨fun e he => (legal_row o hu e he).valid,?_⟩,
    fun e he _ h => (legal_row o hu e he).occupies h,?_,?_,fun _ => rfl,fun _ => rfl,
    fun i => (Nat.le_add_right _ _).trans (room o hu i).2.1,?_,sep o u⟩
  · intro e he f hf _ p x y
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    obtain ⟨n,hn,rfl⟩ := x
    obtain ⟨m,hm,eq⟩ := y
    have ex := congrArg Pixel.x eq
    change (port o u i).pix.x + n = (port o u j).pix.x + m at ex
    change n < 1 at hn
    change m < 1 at hm
    exact congrArg (row o u) (sep o u i j (by dsimp; omega) (by dsimp; omega))
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (by decide : (6 : Layer) < 7)
  · intro e he lane
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact False.elim ((by decide : ¬ ((6 : Layer) = 4 ∨ (6 : Layer) = 5)) lane)
  · simp only [panel,square,leafSize]; omega

theorem flex : Flex (panel o k u) 1 := by
  intro T sub v h
  let x := write 0 v 0
  refine ⟨x,funext fun i => read_fresh _ _ _ _ _ _,?_⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp (sub he)
  have eq : v = 0 := h.resolve_left (not_lt.mpr (card_pos.mpr ⟨_,he⟩))
  simp [x,row,Line.eval,port,eq]

theorem resolve {σ b : ℝ} (hu : 0 < u) (hs : 0 ≤ σ)
    (pay : cost (leafSize k u) 1 σ ≤ b) : Resolves (panel o k u) σ b := by
  have pay' : levy (panel o k u).box σ 1 ≤ b := by
    simpa only [levy,panel,square,cost] using pay
  apply resolve_base _ hs pay' (fun e he => (legal_row o hu e he).pad)
  intro x ok
  funext i
  have eq := ok _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  simpa [row,Line.eval,panel,readPort] using eq

end Leaf

theorem foundation {k u : ℕ} {σ b : ℝ} (hu : 0 < u) (hs : 0 ≤ σ)
    (pay : cost (leafSize k u) 1 σ ≤ b) : Block k 0 u 1 (leafSize k u) σ b :=
  fun o => ⟨Leaf.panel o k u,rfl,Leaf.placed o hu,Leaf.flex o,Leaf.resolve o hu hs pay⟩

end ArrowTime.Layout
