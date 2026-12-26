module
public import ArrowTime.Flex
@[expose] public section

/-! The translates of parallel tracks stay separate if their transverse
intervals do. A track may also be reused beyond the end of another. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout

def Room (B : Box) (t u : ℕ) (p : Pixel) : Prop :=
  B.corner.x + (2+4*t) ≤ p.x ∧ p.x + u + (2+4*t) ≤ B.corner.x + B.width ∧
  B.corner.y + (2+4*t) ≤ p.y ∧ p.y + u + (2+4*t) ≤ B.corner.y + B.height

theorem Room.pad {B : Box} {p : Pixel} {t u : ℕ} (hp : Room B t u p)
    {i : ℕ} (hi : i < u) {q : Pixel} (hq : (p.move i).Near q (2+4*t)) : B.In q := by
  simp only [Room,Pixel.Near,Pixel.move,Box.In] at *
  omega

structure Legal (B : Box) (h t : ℕ) (e : Line) : Prop where
  valid : e.Valid
  pad : Padded B t e
  rank : ∀ p ∈ e.pins, p.rank ≤ h

theorem legal {B : Box} {h t u : ℕ} {e : Line} (ht : 0 < t) (le : t ≤ u)
    (width : e.width = t) (room : Room B t u e.pix) (len : e.pins.length ≤ 3)
    (loc : ∀ p ∈ e.pins, e.pix.Near p.pix 1 ∧ t ≤ p.cap ∧ p.cap ≤ u ∧ p.rank ≤ h) :
    Legal B h t e := by
  refine ⟨⟨width.symm ▸ ht,len,fun p hp => ⟨(loc p hp).1,width.trans_le (loc p hp).2.1⟩⟩,
    ⟨width.ge,?_⟩,fun p hp => (loc p hp).2.2.2⟩
  intro i hi q hq
  apply room.pad _ hq
  rcases hi with hi|⟨p,hp,hi⟩
  · exact hi.trans_le (width.trans_le le)
  · exact hi.trans_le (loc p hp).2.2.1

namespace Legal
variable {B : Box} {h t : ℕ} {e : Line} (a : Legal B h t e)
include a

theorem occupies {q : Pixel} (o : Occupies e q) : B.In q := by
  obtain ⟨j,hj,rfl⟩ := o
  exact a.pad.2 j (.inl hj) _ (Pixel.near_self _ _)

theorem center : B.In e.pix := a.occupies ⟨0,a.valid.1,rfl⟩

theorem pin (p : Pin) (hp : p ∈ e.pins) : B.In p.pix ∧ p.rank ≤ h :=
  ⟨a.pad.2 0 (.inl a.valid.1) _ (((a.valid.2.2 p hp).1).mono (by omega)),a.rank _ hp⟩
end Legal

structure Ray where
  vert : Bool
  base : Pixel

namespace Ray
def atPos (r : Ray) (i : ℕ) : Pixel :=
  if r.vert then ⟨r.base.x,r.base.y+i⟩ else ⟨r.base.x+i,r.base.y⟩

def cross (v : Bool) (p : Pixel) := if v then p.x else p.y
def along (v : Bool) (p : Pixel) := if v then p.y else p.x

theorem cross_at (r : Ray) (i j : ℕ) :
    cross r.vert ((r.atPos i).move j) = cross r.vert r.base + j := by
  cases r with | mk v p => cases v <;> rfl

theorem along_at (r : Ray) (i j : ℕ) :
    along r.vert ((r.atPos i).move j) = along r.vert r.base + i + j := by
  cases r with | mk v p => cases v <;> rfl

theorem near (r : Ray) (i : ℕ) : (r.atPos i).Near (r.atPos (i+1)) 1 := by
  simp only [atPos,Pixel.Near]
  split <;> simp <;> omega

theorem unique (r : Ray) {i k j z : ℕ}
    (e : (r.atPos i).move j = (r.atPos k).move z) : i = k := by
  have a := congrArg (cross r.vert) e
  have b := congrArg (along r.vert) e
  rw [cross_at,cross_at] at a
  rw [along_at,along_at] at b
  omega

def Hits (r : Ray) (n t : ℕ) (p : Pixel) :=
  ∃ i < n, ∃ j < t, p = (r.atPos i).move j

theorem bounds {r : Ray} {n t : ℕ} {p : Pixel} (a : r.Hits n t p) :
    cross r.vert r.base ≤ cross r.vert p ∧ cross r.vert p < cross r.vert r.base+t ∧
    along r.vert r.base ≤ along r.vert p ∧ along r.vert p < along r.vert r.base+n+t := by
  obtain ⟨i,hi,j,hj,rfl⟩ := a
  rw [cross_at,along_at]
  omega

end Ray
variable {I : Type} {r : Ray} {n t : ℕ} {g : ℕ → Line}

def Strip (r : Ray) (n t : ℕ) (g : ℕ → Line) : Prop :=
  ∀ i < n, (g i).pix = r.atPos i ∧ (g i).width = t

theorem Strip.hit (a : Strip r n t g) {i : ℕ} (hi : i < n)
    {p : Pixel} (o : Occupies (g i) p) : r.Hits n t p := by
  obtain ⟨j,hj,rfl⟩ := o
  exact ⟨i,hi,j,(a i hi).2 ▸ hj,by rw [(a i hi).1]⟩

theorem Strip.eq (a : Strip r n t g) {i j : ℕ} (hi : i < n) (hj : j < n)
    {p : Pixel} (x : Occupies (g i) p) (y : Occupies (g j) p) : g i = g j := by
  obtain ⟨l,_,rfl⟩ := x
  obtain ⟨z,_,eq⟩ := y
  rw [(a i hi).1,(a j hj).1] at eq
  exact congrArg g (r.unique eq)

end ArrowTime.Layout
