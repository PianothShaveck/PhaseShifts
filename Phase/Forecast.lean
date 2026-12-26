module

public import Phase.FalseHit

@[expose] public section

namespace Phase
variable {r a b p m h v n : ℕ}

theorem lifting {x : ℕ} (hp : p.Prime) (hx : 1<x) (hm : 0<m)
    (hd : p ∣ x-1) (h2 : p=2 → 4 ∣ x-1) :
    padicValNat p (x^m-1) = padicValNat p (x-1) + padicValNat p m ∧
    raw p (x^m-1) = raw p (x-1) * raw p m := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz,hz'⟩ := split_val hp.one_lt (show 0<x-1 by omega)
  obtain ⟨u,hu,hu'⟩ := split_val hp.one_lt hm
  have ht := (PhaseValuation.divIff (p:=p) (k:=1) (show x-1≠0 by omega)).mp
    (by simpa using hd)
  have he : 2 ≤ padicValNat p (x-1) ∨ (p.Prime ∧ p≠2) := by
    by_cases h : p=2
    · left; apply (PhaseValuation.divIff (by omega : x-1≠0)).mp
      rw [h]; exact h2 h
    · exact .inr ⟨hp,h⟩
  have hl : Lead p x (padicValNat p (x-1)) (z : ZMod p) := ⟨z,by omega,rfl⟩
  obtain ⟨g,hg,hgu⟩ := hl.power ht he (padicValNat p m) u
  rw [← hu] at hg
  have e : x^m-1=p^(padicValNat p (x-1)+padicValNat p m)*g := by omega
  have ng : ¬p ∣ g := by
    rw [← ZMod.natCast_eq_zero_iff,hgu]
    exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff ..).mp hz')
      (mt (ZMod.natCast_eq_zero_iff ..).mp hu')
  exact ⟨val_exact hp.one_lt e ng,by rw [raw_eq hp.one_lt e ng,raw_eq hp.one_lt hz hz',
    raw_eq hp.one_lt hu hu',hgu]⟩

theorem later {q : ℕ} (ha : 1<a) (hd : q ∣ gap a b) (hn : b≤n) :
    tower a n ≡ tower a b [MOD q] := by
  have div (i) (hi : b ≤ i) : q ∣ gap a i := by
    induction i,hi using Nat.le_induction with
    | base => exact hd
    | succ i _ ih => exact ih.trans (gap_chain ha i)
  induction n,hn using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ i hi ih => exact ((Nat.modEq_iff_dvd' (grows ha i).le).mpr (div i hi)).symm.trans ih

theorem next_congr (ha : 1<a) (hr : 1<r) (hv : 0<v) (H : Anchor r a h v)
    (hb : h≤b) (hn : b<n) :
    tower a n ≡ tower a (b+1) [MOD r^(count r a b+1)] := by
  apply later ha _ hn
  apply (Nat.modEq_iff_dvd' (grows ha (b+1)).le).mp
  apply (suffix ha hr (by omega) _).mpr
  rw [H.inc (by omega)]; omega

/-- Additive form of (3). The second equality reads the permanent column. -/
theorem forecast (ha : 1<a) (hr : 1<r) (hv : 0<v) (H : Anchor r a h v)
    (hb : h≤b) (hn : b<n) :
    tower a n + r^count r a b * (digit r a b).val ≡ tower a b [MOD r^(count r a b+1)] ∧
    ((tower a n / r^count r a b : ℕ) : ZMod r) =
      ((tower a b / r^count r a b : ℕ) : ZMod r) - digit r a b := by
  have bp := H.1.trans_le hb
  have c := next_congr ha hr hv H hb hn
  rw [pow_succ] at c
  constructor
  · have : NeZero r := ⟨by omega⟩
    let j := count r a b
    let u := gap a b / r^j
    have e : r^j * u = gap a b := Nat.mul_div_cancel'
      ((Nat.modEq_iff_dvd' (grows ha b).le).mp ((suffix ha hr bp _).mpr le_rfl))
    have z : r ∣ u + (digit r a b).val := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,ZMod.natCast_zmod_val,digit]
      exact add_neg_cancel _
    rw [pow_succ]
    apply (c.add_right _).trans
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by have := grows ha b; omega)]
    have t := Nat.mul_dvd_mul_left (r^j) z
    rwa [Nat.mul_add,e,gap, ← Nat.sub_add_comm (grows ha b).le] at t
  · rw [digit_diff ha hr bp,sub_sub_cancel,ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (tower a (b+1)),show
      tower a n % (r^count r a b*r) = _ from c]

theorem local_growth (ha : 1<a) (hv : Slowest r a v) (H : Anchor r a h v)
    (hp : p ∈ r.primeFactors) (hb : h≤b) :
    W p a b < W p a (b+1) := by
  have pr := Nat.prime_of_mem_primeFactors hp
  by_cases hd : p ∣ a
  · have := shared_double ha pr hd (H.1.trans_le hb)
    have := (val_pos ha pr b).mpr (into ha hv H hp hb)
    omega
  · rw [(unit_step ha pr hd (into ha hv H hp (by omega : h≤b+1))).1]
    exact Nat.lt_add_of_pos_right (hv.pos.trans_le (hv.lower p hp hd))

theorem error_congr (ha : 1<a) (hv : Slowest r a v) (H : Anchor r a h v)
    (hp : p ∈ r.primeFactors) (hb : h≤b) (hn : b<n) :
    tower a n ≡ tower a (b+1) [MOD p^(W p a b+1)] :=
  later ha ((PhaseValuation.divGeneral (Nat.prime_of_mem_primeFactors hp).ne_one
    (gap_pos ha (b+1)).ne').mpr (local_growth ha hv H hp hb)) hn
end Phase
