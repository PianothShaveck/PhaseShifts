module

public import Decimal.Starts

@[expose] public section

namespace Decimal.Section7

theorem spell_at {a h w} (hh : FirstStable a h) (hw : APS a w) :
    Spells (fun j => phaseDigit a (h+j)) w := by
  obtain ⟨k,hk,hs⟩ := hw
  obtain rfl := hh.unique hk
  exact hs

/-- Either branch can be chosen anew at every index. -/
def EitherSign (x y : ℕ) :=
  (y : ZMod 10)=(x : ZMod 10) ∨ (y : ZMod 10) = -(x : ZMod 10)

theorem seven_shifts :
    Dom 7 ∧ Odd 7 ∧ FirstStable 7 2 ∧ Stable 7 2 2 ∧ APS 7 [2,6,8,4] ∧
    2≤(7:ℕ) ∧ phaseDigit 7 7=6 ∧ phaseDigit 7 8=8 ∧
    ¬EitherSign (phaseDigit 7 7) (phaseDigit 7 8) := by
  have H := (spell_at start_seven.1 seven).2.1
  have e7 : phaseDigit 7 7=6 := H 5
  have e8 : phaseDigit 7 8=8 := H 6
  refine ⟨by unfold Dom; decide,by decide,start_seven.1,start_seven.2,seven,by decide,e7,e8,?_⟩
  rw [e7,e8,EitherSign]; decide +kernel

theorem no_signed_one_step :
    ¬(∀ a h, Dom a → Odd a → FirstStable a h →
      ∀ b, h≤b → EitherSign (phaseDigit a b) (phaseDigit a (b+1))) := by
  obtain ⟨ha,ho,hh,_,_,hb,_,_,bad⟩ := seven_shifts
  exact fun H => bad (H 7 2 ha ho hh 7 hb)
end Decimal.Section7
