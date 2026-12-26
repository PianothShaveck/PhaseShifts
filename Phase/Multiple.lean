module

public import Phase.Start

@[expose] public section

namespace Phase
open ArithmeticFunction
variable {r a b p v h : ℕ}

theorem multiple (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hd : r ∣ a) (b : ℕ) :
    count r a (b+1) = padicValNat r a * tower a b ∧
    digit r a (b+1) = raw r a ^ tower a b ∧ digit r a (b+1) ≠ 0 := by
  let : NeZero r := ⟨by omega⟩
  obtain ⟨w,hw,hn⟩ := split_val hr (show 0 < a by omega)
  let y := a ^ gap a b - 1
  have h1 : y+1 = a ^ gap a b := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  have hy : (y : ZMod r) = -1 := by
    have h0 := congrArg (fun n : ℕ => (n : ZMod r)) h1
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,(ZMod.natCast_eq_zero_iff _ _).mpr hd,
      zero_pow (gap_pos ha b).ne'] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hnw : ¬r ∣ w^tower a b := by
    intro ht
    exact hn (sf_dvd sf fun p hp => (Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow
      ((Nat.dvd_of_mem_primeFactors hp).trans ht))
  have hnz : (w : ZMod r)^tower a b ≠ 0 := by
    rw [← Nat.cast_pow,ne_eq,ZMod.natCast_eq_zero_iff]
    exact hnw
  have he : gap a (b+1) = r^(padicValNat r a * tower a b)*(w^tower a b*y) := by
    have hw' := congrArg (fun n => n^tower a b) hw
    rw [gap_step ha,tower,show a ^ tower a b = _ from hw',mul_pow,←pow_mul,mul_assoc]
  have hne : ¬r ∣ w^tower a b*y := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_pow,hy,mul_neg_one]
    exact neg_ne_zero.mpr hnz
  have hc : count r a (b+1) = padicValNat r a * tower a b := val_exact hr he hne
  refine ⟨hc,?_⟩
  rw [digit,hc,Nat.div_eq_of_eq_mul_right (by positivity) he,raw_eq hr hw hn,
      Nat.cast_mul,Nat.cast_pow,hy,mul_neg_one,neg_neg]
  exact ⟨rfl,hnz⟩

theorem diverges (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hd : r ∣ a) (b : ℕ) :
    (b+1 : ℤ) ≤ speed r a (b+2) := by
  rw [speed,show b+2-1=b+1 by omega,(multiple ha hr sf hd (b+1)).1,(multiple ha hr sf hd b).1]
  have he : 0 < padicValNat r a := by
    rw [Nat.pos_iff_ne_zero,← Nat.one_le_iff_ne_zero,← PhaseValuation.divGeneral
      (by omega : r ≠ 1) (by omega : a ≠ 0),pow_one]
    exact hd
  have ht := tower_lb ha b
  have hm : 2*tower a b ≤ tower a (b+1) := by
    rcases strict_power ha _ (tower_pos ha b) with h|⟨rfl,h⟩
    · exact h.le
    · rw [tower]
      have hp := tower_pos ha b
      rcases (by omega : tower 2 b = 1 ∨ tower 2 b = 2) with e|e <;> rw [e] <;> decide
  have h1 := Nat.mul_le_mul_left (padicValNat r a) hm
  have h2 := Nat.le_mul_of_pos_left (tower a b) he
  rw [← mul_assoc,mul_comm _ 2,mul_assoc] at h1
  omega

theorem no_anchor (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hd : r ∣ a) :
    ¬ Anchor r a h v := by
  intro H
  have hh := diverges ha hr sf hd (h+v)
  rw [H.2.1 _ (by omega)] at hh
  omega

theorem constant_multiple (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hd : r ∣ a) :
    LeastPeriod r a 1 := by
  refine ⟨by decide,⟨r+1,by omega,?_⟩,fun _ e _ => e⟩
  rintro (_|b) hb
  · omega
  rw [(multiple ha hr sf hd (b+1)).2.1,(multiple ha hr sf hd b).2.1]
  apply crt_ext hr sf
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨pr⟩
  rw [map_pow,map_pow]
  by_cases hz : proj hp (raw r a) = 0
  · rw [hz, zero_pow (tower_pos ha (b+1)).ne',zero_pow (tower_pos ha b).ne']
  obtain ⟨u,hu⟩ := isUnit_iff_ne_zero.mpr hz
  have ht := Nat.totient_pos.mpr pr.pos
  have hh := Nat.totient_lt p pr.one_lt
  have hpr := Nat.le_of_dvd (by omega : 0 < r) (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨z,hz'⟩ := (carmichael_dvd_totient p).trans (gap_dvd ha ht (by omega : p.totient ≤ b))
  have e : tower a (b+1) = tower a b + ArithmeticFunction.carmichael p*z := by
    rw [← hz',gap,Nat.add_sub_of_le (grows ha b).le]
  rw [← hu,e,pow_add,pow_mul,← Units.val_pow_eq_pow_val u (carmichael p),ArithmeticFunction.pow_carmichael]
  simp

end Phase
