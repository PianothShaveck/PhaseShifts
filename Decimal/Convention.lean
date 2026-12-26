module

public import Decimal.OneStep

@[expose] public section

namespace Decimal.Section7
set_option maxHeartbeats 1500000

theorem first_appearances :
    FirstAt (fun _ => True) 19 [4,8,6,2] ∧ FirstAt (fun _ => True) 21 [2,4,8,6] ∧
    rows[11]?=some (19,[4,8,6,2]) ∧ rows[12]?=some (21,[2,4,8,6]) := by
  exact ⟨order_all.2.2.2 (19,[4,8,6,2]) (by decide +kernel),
    order_all.2.2.2 (21,[2,4,8,6]) (by decide +kernel),by decide +kernel⟩

theorem twentyOne :
    S 21 0=0 ∧ (∀ b, 1≤b → S 21 b=b+1) ∧
    FirstStable 21 2 ∧ Stable 21 2 1 ∧ APS 21 [2,4,8,6] ∧
    [phaseDigit 21 1,phaseDigit 21 2,phaseDigit 21 3,phaseDigit 21 4,phaseDigit 21 5]=[6,2,4,8,6] := by
  have hw := first_appearances.2.1.2.2.1
  refine ⟨by simp [S],?_,start_twentyOne.1,start_twentyOne.2,hw,?_⟩
  · intro b hb
    obtain ⟨k,rfl⟩ : ∃ k,b=k+1 := ⟨b-1,by omega⟩
    exact counts_twentyOne k
  · have H := (spell_at start_twentyOne.1 hw).2.1
    have e : phaseDigit 21 1=6 := by decide +kernel
    rw [e,show phaseDigit 21 2=2 from H 0,show phaseDigit 21 3=4 from H 1,
      show phaseDigit 21 4=8 from H 2,show phaseDigit 21 5=6 from H 3]

/-- Counterfactual convention: use the actual common suffix at zero as well.
    The digit at every positive height stays unchanged. -/
def RawStable (a h v : ℕ) := 1≤h ∧ ∀ k, h≤k+1 →
    stableDigits a (k+1)=stableDigits a k+v

theorem alternate_twentyOne :
    stableDigits 21 0=1 ∧ (∀ b, 1≤b → stableDigits 21 b=S 21 b) ∧
    RawStable 21 1 1 ∧ (∀ h v, RawStable 21 h v → 1≤h) ∧
    Spells (fun j => phaseDigit 21 (1+j)) [6,2,4,8] := by
  have h0 : stableDigits 21 0=1 := by decide +kernel
  have e (b) (hb : 1≤b) : stableDigits 21 b=S 21 b := by rw [S,ite_eq_right (by omega)]
  have C := twentyOne.2.1
  refine ⟨h0,e,⟨by decide,?_⟩,fun _ _ h => h.1,?_⟩
  · intro k _
    rw [e _ (by omega),C _ (by omega)]
    cases k with
    | zero => rw [h0]
    | succ k => rw [e _ (by omega),C _ (by omega)]
  · have H := spell_at start_twentyOne.1 first_appearances.2.1.2.2.1
    refine ⟨by decide,?_,?_⟩
    · intro j
      cases j with
      | zero => decide +kernel
      | succ i =>
        change phaseDigit 21 (1+(i+1))=_
        rw [show 1+(i+1)=2+i by omega,show phaseDigit 21 (2+i)=_ from H.2.1 i]
        have e4 : ∀ t : Fin 4, readAt [2,4,8,6] t.val=readAt [6,2,4,8] (t.val+1) := by
          decide +kernel
        have h := e4 ⟨i%4,by omega⟩
        have em : (i%4+1)%4=(i+1)%4 := (Nat.mod_modEq i 4).add_right 1
        simpa only [readAt,List.length_cons,List.length_nil,Nat.mod_mod,em] using h
    · intro p hp hper
      change 4≤p
      apply H.2.2 p hp
      intro j
      have hh := hper (j+1)
      change phaseDigit 21 (1+(j+1+p))=phaseDigit 21 (1+(j+1)) at hh
      rw [show 1+(j+1+p)=2+(j+p) by omega,show 1+(j+1)=2+j by omega] at hh
      exact hh

/-- Only one value is changed here. No claim about a live external database. -/
def replace21 (a : ℕ) (w : Word) : Prop :=
  if a=21 then w=[6,2,4,8] else APS a w

def firstReplaced (n : ℕ) (w : Word) :=
  Dom n ∧ replace21 n w ∧ ∀ a, Dom a → replace21 a w → n≤a

theorem order_with_replacement :
    firstReplaced 19 [4,8,6,2] ∧ firstReplaced 23 [2,4,8,6] := by
  obtain ⟨⟨d19,_,a19,f19⟩,⟨_,_,_,f21⟩,_⟩ := first_appearances
  have d23 : Dom 23 := by unfold Dom; decide
  have a23 : APS 23 [2,4,8,6] := initial_correct 23 d23 (by decide)
  refine ⟨⟨d19,by simpa [replace21] using a19,?_⟩,
          ⟨d23,by simpa [replace21] using a23,?_⟩⟩
  · intro n hn h
    by_cases he : n=21
    · omega
    rw [replace21,ite_eq_right he] at h
    exact f19 n hn trivial h
  · intro n hn h
    by_cases he : n=21
    · simp [replace21,he] at h
    rw [replace21,ite_eq_right he] at h
    have := f21 n hn trivial h
    by_contra! hlt
    obtain rfl : n=22 := by omega
    have hw : APS 22 [6,2,4,8] := initial_correct 22 hn (by decide)
    exact (by decide : ([2,4,8,6] : Word) ≠ [6,2,4,8]) (h.unique hw)
end Decimal.Section7
