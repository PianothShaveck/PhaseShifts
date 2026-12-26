module

public import Decimal.TowerDigits
public import Decimal.Starts

@[expose] public section

namespace Decimal.Section7

/-- Literal right-hand position of the 2020 assertion as restated in Section 7 of v5.
    No substitution of S at the later height is built into this predicate. -/
def AbsoluteLaw (a b l v : ℕ) : Prop :=
  ordinary (pairAt a b (S a b)) = ordinary (pairAt a (b+l) (S a b+l*v))

def Conjecture2Odd : Prop :=
  ∀ a b h v, Dom a → Odd a → a≤b → 0<S a b → b≠1 →
    FirstStable a h → Stable a h v → AbsoluteLaw a b 1 v

def Conjecture2Even : Prop :=
  ∀ a b h v, Dom a → Even a → a≤b → 0<S a b → b≠2 →
    FirstStable a h → Stable a h v → AbsoluteLaw a b 2 v

/-- The measured columns, including an independent check of the advanced position. -/
def Row (a b l v b' j j' : ℕ) (p q : ℕ × ℕ) : Prop :=
  b+l=b' ∧ S a b=j ∧ S a b+l*v=j' ∧ S a (b+l)=j' ∧
  pairAt a b (S a b)=p ∧ pairAt a (b+l) (S a b+l*v)=q ∧
  ordinary (pairAt a b (S a b))=6 ∧ ordinary (pairAt a (b+l) (S a b+l*v))=4 ∧
  circular (pairAt a b (S a b))=4 ∧ circular (pairAt a (b+l) (S a b+l*v))=4

theorem row_of {a b l v b' j j' h : ℕ} {p q : ℕ × ℕ}
    (st : Stable a h v) (hb : h≤b) (eb : b+l=b') (ej : S a b=j) (ej' : j+l*v=j')
    (ep : pairAt a b j=p) (eq : pairAt a b' j'=q) (hp : ordinary p=6) (hq : ordinary q=4) :
    Row a b l v b' j j' p q := by
  have pos : S a b+l*v=j' := by rw [ej,ej']
  have adv : S a (b+l)=j' := (advance st hb l).trans pos
  refine ⟨eb,ej,pos,adv,?_⟩
  rw [pos,eb,ej,ep,eq,circular,circular,hp,hq]
  simp [fold10]

theorem row_fails {a b l v b' j j' p q} (r : Row a b l v b' j j' p q) :
    ¬AbsoluteLaw a b l v := by
  obtain ⟨_,_,_,_,_,_,d,e,_⟩ := r
  unfold AbsoluteLaw
  rw [d,e]; decide

theorem table2_odd :
    Dom 3 ∧ Odd 3 ∧ 3≤(3:ℕ) ∧ 0<S 3 3 ∧ (3:ℕ)≠1 ∧
    FirstStable 3 2 ∧ Stable 3 2 1 ∧
    Row 3 3 1 1 4 2 3 (9,3) (9,5) ∧ ¬AbsoluteLaw 3 3 1 1 := by
  have s : S 3 3=2 := counts_three 2
  have r : Row 3 3 1 1 4 2 3 (9,3) (9,5) :=
    row_of start_three.2 (by decide) rfl s rfl pairs_three.1 pairs_three.2 (by decide) (by decide)
  exact ⟨by unfold Dom; decide,by decide,le_rfl,by omega,by decide,
    start_three.1,start_three.2,r,row_fails r⟩

theorem table2_even :
    Dom 4 ∧ Even 4 ∧ 4≤(4:ℕ) ∧ 0<S 4 4 ∧ (4:ℕ)≠2 ∧
    FirstStable 4 2 ∧ Stable 4 2 1 ∧
    Row 4 4 2 1 6 3 5 (2,8) (3,7) ∧ ¬AbsoluteLaw 4 4 2 1 := by
  have s : S 4 4=3 := counts_four 3
  have r : Row 4 4 2 1 6 3 5 (2,8) (3,7) :=
    row_of start_four.2 (by decide) rfl s rfl pairs_four.1 pairs_four.2 (by decide) (by decide)
  exact ⟨by unfold Dom; decide,by decide,le_rfl,by omega,by decide,
    start_four.1,start_four.2,r,row_fails r⟩

theorem refute_odd : ¬Conjecture2Odd := by
  obtain ⟨d,o,b,s,e,f,v,_,bad⟩ := table2_odd
  exact fun H => bad (H 3 3 2 1 d o b s e f v)

theorem refute_even : ¬Conjecture2Even := by
  obtain ⟨d,o,b,s,e,f,v,_,bad⟩ := table2_even
  exact fun H => bad (H 4 4 2 1 d o b s e f v)
end Decimal.Section7
