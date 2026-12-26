module

public import Phase.Basic

@[expose] public section

namespace Phase

variable {a m p b : ℕ}

theorem tower_lb (ha : 1 < a) (b : ℕ) : b < tower a b := by
  induction b with
  | zero => exact Nat.one_pos
  | succ b ih => have := grows ha b; omega

theorem gap_dvd (ha : 1 < a) (hm : 0 < m) (hb : m ≤ b) : m ∣ gap a b := by
  induction m using Nat.strong_induction_on generalizing b with
  | ind m ih =>
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hd
    by_cases hk : k = 0
    · simp [hk]
    have hpk : 1 < p^k := one_lt_pow₀ hp.one_lt hk
    have hu := Nat.le_of_dvd hm hd
    cases b with
    | zero => omega
    | succ b =>
      rw [gap_step ha]
      by_cases h : p ∣ a
      · apply dvd_mul_of_dvd_left
        rw [tower]
        have := Nat.lt_two_pow_self (n := k)
        have := Nat.pow_le_pow_left hp.two_le k
        have := tower_lb ha b
        exact (pow_dvd_pow_of_dvd h k).trans (pow_dvd_pow a (by omega))
      · apply dvd_mul_of_dvd_right
        have H := Nat.totient_lt _ hpk
        obtain ⟨z,hz⟩ := ih (p^k).totient (by omega)
          (Nat.totient_pos.mpr (by omega)) (b := b) (by omega)
        have he := (Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right k)).pow z
        rw [← pow_mul, ← hz, one_pow] at he
        exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp he.symm

theorem stabilizes (ha : 1 < a) (hm : 0 < m) (hb : m ≤ b) (j : ℕ) :
    tower a (b+j) ≡ tower a b [MOD m] := by
  induction j with
  | zero => exact Nat.ModEq.refl _
  | succ j ih =>
    exact ((Nat.modEq_iff_dvd' (grows ha (b+j)).le).mpr
      (gap_dvd ha hm (by omega))).symm.trans ih

def raw (p x : ℕ) : ZMod p := ((x / p^padicValNat p x : ℕ) : ZMod p)

theorem split_val {x : ℕ} (hp : 1 < p) (hx : 0 < x) :
    ∃ w, x = p^padicValNat p x * w ∧ ¬ p ∣ w := by
  obtain ⟨w,hw⟩ := PhaseValuation.powerDivides (p := p) (n := x)
  refine ⟨w,hw,fun h => ?_⟩
  have hd : p^(padicValNat p x+1) ∣ x :=
    by rw [pow_succ]; exact dvd_trans (Nat.mul_dvd_mul_left _ h) (dvd_of_eq hw.symm)
  have := (PhaseValuation.divGeneral (by omega : p ≠ 1) hx.ne').mp hd
  omega

theorem raw_eq {x k w : ℕ} (hp : 1 < p) (hx : x = p^k*w) (hw : ¬ p ∣ w) :
    raw p x = (w : ZMod p) := by
  rw [raw,val_exact hp hx hw,Nat.div_eq_of_eq_mul_right (by positivity) hx]

theorem raw_ne {x : ℕ} (hp : 1 < p) (hx : 0 < x) : raw p x ≠ 0 := by
  obtain ⟨w,hw,hn⟩ := split_val hp hx
  rw [raw_eq hp hw hn]
  exact mt (ZMod.natCast_eq_zero_iff _ _).mp hn

theorem shared (ha : 1 < a) (hp : p.Prime) (hd : p ∣ a) (b : ℕ) :
    W p a (b+1) = padicValNat p a * tower a b ∧
    raw p (gap a (b+1)) = -(raw p a ^ tower a b) := by
  obtain ⟨w,hw,hn⟩ := split_val hp.one_lt (show 0 < a by omega)
  let y := a ^ gap a b - 1
  have h1 : y+1 = a ^ gap a b := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  have hy : (y : ZMod p) = -1 := by
    have h0 := congrArg (fun n : ℕ => (n : ZMod p)) h1
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,(ZMod.natCast_eq_zero_iff _ _).mpr hd,
      zero_pow (gap_pos ha b).ne'] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have : Fact p.Prime := ⟨hp⟩
  have hny : ¬ p ∣ y := by rw [← ZMod.natCast_eq_zero_iff,hy]; exact neg_ne_zero.mpr one_ne_zero
  have he : gap a (b+1) = p^(padicValNat p a * tower a b)*(w^tower a b*y) := by
    have hw' := congrArg (fun n => n^tower a b) hw
    rw [gap_step ha,tower,show a ^ tower a b = _ from hw',mul_pow,←pow_mul,mul_assoc]
  have hne := hp.not_dvd_mul (mt hp.dvd_of_dvd_pow hn : ¬ p ∣ w^tower a b) hny
  refine ⟨val_exact hp.one_lt he hne, ?_⟩
  rw [raw_eq hp.one_lt he hne,Nat.cast_mul,Nat.cast_pow,hy,raw_eq hp.one_lt hw hn]
  ring

end Phase
