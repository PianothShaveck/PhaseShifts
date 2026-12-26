module

public import Phase.Sentinel

@[expose] public section

namespace Phase
variable {r a b p j : ℕ}

theorem suffix (ha : 1 < a) (hr : 1 < r) (hb : 0 < b) (j : ℕ) :
    tower a b ≡ tower a (b+1) [MOD r^j] ↔ j ≤ count r a b := by
  rw [count,ite_eq_right hb.ne', W,Nat.modEq_iff_dvd' (grows ha b).le]
  exact PhaseValuation.divGeneral (by omega : r ≠ 1) (gap_pos ha b).ne'

theorem digit_diff (ha : 1 < a) (hr : 1 < r) (hb : 0 < b) :
    digit r a b = ((tower a b / r^count r a b : ℕ) : ZMod r) -
      ((tower a (b+1) / r^count r a b : ℕ) : ZMod r) := by
  have hd := (Nat.modEq_iff_dvd' (grows ha b).le).mp ((suffix ha hr hb _).mpr le_rfl)
  let q := gap a b / r^count r a b
  have he : tower a (b+1) = tower a b + r^count r a b*q := by
    rw [show r^count r a b*q = gap a b from Nat.mul_div_cancel' hd,gap,Nat.add_sub_of_le (grows ha b).le]
  rw [he,Nat.add_mul_div_left _ _ (by positivity),Nat.cast_add]
  change -(q : ZMod r) = _
  ring

theorem digit_ne (ha : 1 < a) (hr : 1 < r) (hb : 0 < b) :
    digit r a b ≠ 0 := by
  rw [digit,neg_ne_zero,ne_eq,ZMod.natCast_eq_zero_iff]
  intro hd
  have h : r^(count r a b+1) ∣ gap a b := by
    rw [pow_succ]
    apply (Nat.mul_dvd_mul_left _ hd).trans
    exact dvd_of_eq (Nat.mul_div_cancel'
      ((Nat.modEq_iff_dvd' (grows ha b).le).mp ((suffix ha hr hb _).mpr le_rfl)))
  exact (Nat.not_succ_le_self _) ((suffix ha hr hb _).mp
    ((Nat.modEq_iff_dvd' (grows ha b).le).mpr h))

def signedUnit (p a b : ℕ) : ZMod p := -raw p (gap a b)

theorem signed_start (p a : ℕ) : signedUnit p a 0 = -raw p (a-1) := by
  rw [signedUnit,gap0]

theorem signed_step (ha : 1 < a) (hp : p.Prime) (hu : ¬p ∣ a) (b : ℕ) :
    if stride p a ∣ gap a b then
      W p a (b+1) = W p a b + slope p a ∧
      signedUnit p a (b+1) = (tower a (b+1) : ZMod p) * coef p a * signedUnit p a b
    else W p a (b+1) = 0 ∧
      signedUnit p a (b+1) = (tower a b.succ : ZMod p) - tower a (b+2) := by
  split
  next hd =>
    obtain ⟨he,hc⟩ := unit_step ha hp hu ((stride_dvd ha hp hu b).mpr hd)
    exact ⟨he,by rw [signedUnit,signedUnit,hc,mul_neg]⟩
  next hd =>
    have he := PhaseValuation.zero (mt (stride_dvd ha hp hu b).mp hd)
    refine ⟨he,?_⟩
    rw [signedUnit,raw,he,pow_zero,Nat.div_one,gap,Nat.cast_sub (grows ha (b+1)).le,neg_sub]

theorem odd_data (ha : 1 < a) (hp : p.Prime) (hu : ¬ p ∣ a) (ho : p ≠ 2) :
    let d := orderOf (a : ZMod p)
    slope p a = padicValNat p (a^d-1) ∧ coef p a = raw p (a^d-1) * (d : ZMod p)⁻¹ := by
  let d := orderOf (a : ZMod p)
  have he : stride p a = d := ite_eq_right ho
  have hd : 0 < d := he ▸ (stride_data ha hp hu).1
  have hdd : d ∣ p-1 := by
    rw [show d = orderOf (a : ZMod p) from rfl,orderOf_dvd_iff_pow_eq_one,← sub_test ha,
      ← Nat.totient_prime hp,← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))]
    exact (Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hu).symm).symm
  have hnd : ¬p ∣ d :=
    fun e => (not_lt.mpr (Nat.le_of_dvd hd e)) ((Nat.le_of_dvd
      (by have := hp.one_lt; omega) hdd).trans_lt (by have := hp.one_lt; omega))
  rw [slope,coef,he,PhaseValuation.zero hnd,
    raw_eq hp.one_lt (show d=p^0*d by simp) hnd]
  exact ⟨rfl,rfl⟩

theorem binary_data (ha : 1 < a) (hu : ¬ 2 ∣ a) :
    slope 2 a = padicValNat 2 (a^2-1)-1 ∧ coef 2 a = 1 ∧ ∀ b, 2 ∣ gap a b := by
  refine ⟨?_,?_,?_⟩
  · rw [slope,stride,ite_eq_left rfl,show padicValNat 2 2=1 from
      val_exact (by decide) (u := 1) (by decide) (by decide)]
  · have hh : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact hh _ (stride_data ha Nat.prime_two hu).2.2.2
  · intro b
    have ht (i : ℕ) : ¬2 ∣ tower a i := by
      cases i with
      | zero => exact (by decide : ¬2 ∣ 1)
      | succ j =>
        rw [tower]
        exact mt Nat.prime_two.dvd_of_dvd_pow hu
    have := ht b
    have := ht (b+1)
    have := grows ha b
    rw [gap]
    omega

theorem squarefree_law (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a) :
    ∃ h v, Slowest r a v ∧ Anchor r a h v ∧
      (∃ p ∈ r.primeFactors, Active r a h p) ∧
      (∀ j, digit r a (h+j) = digit r a h * multiplier r a h v ^ j) ∧
      LeastPeriod r a (period r a h v) ∧
      period r a h v ∣ ArithmeticFunction.carmichael r ∧
      (∀ d, 0 < d → (From r a h d ↔ period r a h v ∣ d ∧ Clean r a h)) ∧
      From r a (h+1) (period r a h v) := by
  obtain ⟨v,hv⟩ := slowest_exists ha sf hn
  obtain ⟨h,H⟩ := anchor_exists ha hr sf hv
  exact ⟨h,v,hv,H,active_exists ha hr sf hn hv H,geometric ha hr sf hn hv H le_rfl,
    period_least ha hr sf hn hv H,period_bound ha sf h v,
    fun _ hd => from_anchor ha hr sf hn hv H hd,
    fun _ hb => sufficient ha hr sf hn hv H (by omega) (.inl hb) dvd_rfl⟩

end Phase
