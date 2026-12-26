module

public import Decimal.Semantics

@[expose] public section

/- Section 7. A single sign on the full decimal tail. -/
namespace Decimal.Section7

set_option maxHeartbeats 1500000

/-- Both digits are read at the same zero-based position, shorter tower first. -/
def pairAt (a b j : ℕ) : ℕ × ℕ :=
  (decimalDigit (tet a b) j, decimalDigit (tet a (b+1)) j)

/-- Ordinary absolute difference, with subtraction in the integers. -/
def ordinary (p : ℕ × ℕ) : ℕ := ((p.1 : ℤ) - (p.2 : ℤ)).natAbs
def fold10 (d : ℕ) : ℕ := min d (10-d)
def circular (p : ℕ × ℕ) : ℕ := fold10 (ordinary p)

/-- The bridge works for arbitrary decimal digits, including equal digits. -/
theorem circular_digits {x y : ℕ} (hx : x<10) (hy : y<10) :
    circular (x,y) = fold10 ((x+10-y)%10) := by
  simp only [circular, ordinary, fold10]
  omega

theorem circular_at {a b} (ha : 2≤a) (hb : 1≤b) :
    circular (pairAt a b (S a b)) = fold10 (phaseDigit a b) := by
  rw [signed_digit ha hb]
  exact circular_digits (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem advance {a h v b} (hs : Stable a h v) (hb : h≤b) (l : ℕ) :
    S a (b+l) = S a b + l*v := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.add_succ,hs.2 _ (by omega),ih,Nat.succ_mul,Nat.add_assoc]

theorem circular_advanced {a h v b} (ha : 2≤a) (hs : Stable a h v) (hb : h≤b) (l : ℕ) :
    circular (pairAt a (b+l) (S a b+l*v)) = fold10 (phaseDigit a (b+l)) := by
  rw [← advance hs hb l]
  exact circular_at ha (by have := hs.1; omega)

/-- A single choice from the minimal length. No dependence on the height. -/
def epsilon (L : ℕ) : ZMod 10 := if L=4 then -1 else 1

theorem opposite :
    ∀ w ∈ W21, w.length ∣ 4 ∧ (w.length=1 ∨ w.length=2 ∨ w.length=4) ∧
      ∀ i : Fin 4, if w.length=4 then readAt w (i.val+2)+readAt w i.val=10
        else readAt w (i.val+2)=readAt w i.val := by
  decide +kernel

theorem word_rule {w} (hw : w ∈ W21) (j : ℕ) :
    if w.length=4 then readAt w (j+2)+readAt w j=10
      else readAt w (j+2)=readAt w j := by
  obtain ⟨hd,_,H⟩ := opposite w hw
  have e : j%4 ≡ j [MOD w.length] := (Nat.mod_modEq j 4).of_dvd hd
  have e' : (j%4+2)%w.length=(j+2)%w.length := e.add_right 2
  have e0 : j%4%w.length=j%w.length := e
  simpa only [readAt,e',e0] using H ⟨j%4,by omega⟩

theorem exact_two_steps {a h w} (ha : Dom a) (hh : FirstStable a h) (hw : APS a w) :
    (w.length=1 ∨ w.length=2 ∨ w.length=4) ∧
    ∀ b, h≤b → if w.length=4 then phaseDigit a (b+2)+phaseDigit a b=10
      else phaseDigit a (b+2)=phaseDigit a b := by
  have hm := (decimal_exact w).mp ⟨a,ha,hw⟩
  obtain ⟨k,hk,hsp⟩ := hw
  obtain rfl := hh.unique hk
  refine ⟨(opposite w hm).2.1,?_⟩
  intro b hb
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  have e (i) : phaseDigit a (h+i)=readAt w i := hsp.2.1 i
  rw [Nat.add_assoc,e,e]
  exact word_rule hm j

theorem corollary6_at {a h w} (ha : Dom a) (hh : FirstStable a h) (hw : APS a w) :
    (w.length=1 ∨ w.length=2 ∨ w.length=4) ∧
    ∀ b, h≤b →
      (phaseDigit a (b+2) : ZMod 10) = epsilon w.length * (phaseDigit a b : ZMod 10) ∧
      fold10 (phaseDigit a (b+2)) = fold10 (phaseDigit a b) ∧
      circular (pairAt a (b+2) (S a (b+2))) = circular (pairAt a b (S a b)) := by
  obtain ⟨len,law⟩ := exact_two_steps ha hh hw
  refine ⟨len,?_⟩
  intro b hb
  have hp := hh.pos
  rw [circular_at ha.1 (by omega),circular_at ha.1 (by omega)]
  specialize law b hb
  by_cases e : w.length=4
  · rw [ite_eq_left e] at law
    have d : fold10 (phaseDigit a (b+2))=fold10 (phaseDigit a b) := by unfold fold10; omega
    refine ⟨?_,d,d⟩
    rw [epsilon,ite_eq_left e,neg_one_mul,eq_neg_iff_add_eq_zero,← Nat.cast_add,law]
    decide
  · rw [ite_eq_right e] at law
    simp only [epsilon,e,ite_false,law,one_mul,and_self]

/-- Unconditional on the domain. The word, speed and sign are fixed before b. -/
theorem corollary6 (a : ℕ) (ha : Dom a) :
    ∃ h v w, FirstStable a h ∧ Stable a h v ∧ 0<v ∧ APS a w ∧
      (w.length=1 ∨ w.length=2 ∨ w.length=4) ∧
      ∀ b, h≤b →
        (phaseDigit a (b+2) : ZMod 10) = epsilon w.length * (phaseDigit a b : ZMod 10) ∧
        fold10 (phaseDigit a (b+2)) = fold10 (phaseDigit a b) ∧
        circular (pairAt a (b+2) (S a b+2*v)) = circular (pairAt a b (S a b)) := by
  obtain ⟨w,hw,_⟩ := unique_word ha
  obtain ⟨h,hh,sp⟩ := hw
  obtain ⟨v,hv⟩ := hh.1
  have hw : APS a w := ⟨h,hh,sp⟩
  obtain ⟨len,all⟩ := corollary6_at ha hh hw
  refine ⟨h,v,w,hh,hv,positive_speed ha hv,hw,len,?_⟩
  intro b hb
  rw [← advance hv hb 2]
  exact all b hb
end Decimal.Section7
