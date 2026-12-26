module

public import Phase.Lift
public import Phase.Converge

@[expose] public section

namespace Phase
variable {a p b : ℕ}

noncomputable def stride (p a : ℕ) := if p = 2 then 2 else orderOf (a : ZMod p)
noncomputable def slope (p a : ℕ) := padicValNat p (a^stride p a-1) - padicValNat p (stride p a)
noncomputable def coef (p a : ℕ) := raw p (a^stride p a-1) * (raw p (stride p a))⁻¹

theorem sub_test (ha : 1 < a) (n : ℕ) :
    p ∣ a^n-1 ↔ (a : ZMod p)^n = 1 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow n a (by omega)), ← ZMod.natCast_eq_natCast_iff,
    Nat.cast_one, Nat.cast_pow, eq_comm]

theorem stride_data (ha : 1 < a) (hp : p.Prime) (hu : ¬ p ∣ a) :
    0 < stride p a ∧ 0 < slope p a ∧
    (2 ≤ padicValNat p (a^stride p a-1) ∨ (p.Prime ∧ p ≠ 2)) ∧
    coef p a ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : 0 < stride p a := by
    unfold stride
    split
    · decide
    · rw [← ZMod.coe_unitOfCoprime a (hp.coprime_iff_not_dvd.mpr hu).symm,orderOf_units]
      exact orderOf_pos _
  have hx : 0 < a^stride p a-1 := Nat.sub_pos_of_lt (one_lt_pow₀ ha hd.ne')
  have hc : coef p a ≠ 0 := mul_ne_zero (raw_ne hp.one_lt hx) (inv_ne_zero (raw_ne hp.one_lt hd))
  refine ⟨hd, ?_, ?_⟩
  · unfold slope
    apply Nat.sub_pos_of_lt
    by_cases h : p = 2
    · subst p
      have hd2 : stride 2 a = 2 := ite_eq_left rfl
      rw [hd2,show padicValNat 2 2 = 1 from val_exact (by decide) (u := 1) (by decide) (by decide)]
      apply (PhaseValuation.divIff (by rw [hd2] at hx; exact hx.ne')).mp
      obtain ⟨k,hk⟩ : ∃ k, a = 2*k+1 := ⟨a/2, by omega⟩
      exact ⟨k^2+k, by rw [hk]; apply Nat.sub_eq_of_eq_add; ring⟩
    · have hdd : stride p a ∣ p-1 := by
        rw [stride,ite_eq_right h,orderOf_dvd_iff_pow_eq_one,← sub_test ha,
          ← Nat.totient_prime hp,← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))]
        exact (Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hu).symm).symm
      have hnd : ¬p ∣ stride p a :=
        fun e => (not_lt.mpr (Nat.le_of_dvd hd e)) ((Nat.le_of_dvd (by have := hp.one_lt; omega) hdd).trans_lt (by have := hp.one_lt; omega))
      rw [PhaseValuation.zero hnd]
      apply (PhaseValuation.divIff hx.ne').mp
      rw [pow_one, sub_test ha,stride,ite_eq_right h]
      rw [← ZMod.coe_unitOfCoprime a (hp.coprime_iff_not_dvd.mpr hu).symm,orderOf_units]
      rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
  · refine ⟨?_,hc⟩
    by_cases h : p = 2
    · subst p
      left
      apply (PhaseValuation.divIff hx.ne').mp
      obtain ⟨k,hk⟩ : ∃ k, a = 2*k+1 := ⟨a/2, by omega⟩
      rw [stride,ite_eq_left rfl,hk]
      exact ⟨k^2+k, by apply Nat.sub_eq_of_eq_add; ring⟩
    · exact .inr ⟨hp,h⟩

theorem stride_dvd (ha : 1 < a) (hp : p.Prime) (hu : ¬ p ∣ a) (b : ℕ) :
    p ∣ gap a (b+1) ↔ stride p a ∣ gap a b := by
  have hc : ¬ p ∣ tower a (b+1) := by rw [tower]; exact mt hp.dvd_of_dvd_pow hu
  rw [gap_step ha,hp.dvd_mul,or_iff_right hc,sub_test ha,stride]
  split
  next e =>
    subst p
    have ht (i : ℕ) : tower a i % 2 = 1 := by
      cases i with
      | zero => rfl
      | succ i =>
        rw [tower]
        have : ¬ 2 ∣ a ^ tower a i := mt hp.dvd_of_dvd_pow hu
        omega
    have ht1 := ht b
    have ht2 := ht (b+1)
    have h1 : (a : ZMod 2) = 1 := by
      rw [← Nat.cast_one (R := ZMod 2), ZMod.natCast_eq_natCast_iff]
      exact show a%2=1%2 by omega
    rw [h1,one_pow]
    simp only [true_iff]
    exact (Nat.modEq_iff_dvd' (grows ha b).le).mp (ht1.trans ht2.symm)
  next => exact orderOf_dvd_iff_pow_eq_one.symm

theorem unit_step (ha : 1 < a) (hp : p.Prime) (hu : ¬ p ∣ a)
    (h : p ∣ gap a (b+1)) :
    W p a (b+1) = W p a b + slope p a ∧
    raw p (gap a (b+1)) = (tower a (b+1) : ZMod p) * coef p a * raw p (gap a b) := by
  let : Fact p.Prime := ⟨hp⟩
  let d := stride p a
  let t := padicValNat p (a^d-1)
  let e := padicValNat p d
  obtain ⟨hd,hsl,hs,_⟩ := stride_data ha hp hu
  have ht : e < t := Nat.lt_of_sub_pos hsl
  obtain ⟨j,hj⟩ := (stride_dvd ha hp hu b).mp h
  have hj0 : 0 < j := by have H := gap_pos ha b; rw [hj] at H; exact Nat.pos_of_mul_pos_left H
  let k := padicValNat p j
  obtain ⟨v,hv,hvn⟩ := split_val hp.one_lt hd
  obtain ⟨m,hm,hmn⟩ := split_val hp.one_lt hj0
  have he : gap a b = p^(e+k)*(v*m) := by
    calc gap a b = d * j := hj
         _ = (p^e*v)*(p^k*m) := congrArg₂ (· * ·) hv hm
         _ = _ := by rw [pow_add]; ring
  have hx : 0 < a^d-1 := Nat.sub_pos_of_lt (one_lt_pow₀ ha hd.ne')
  obtain ⟨w,hw,hwn⟩ := split_val hp.one_lt hx
  have hl : Lead p (a^d) t w := ⟨w,by change a^d = 1+p^padicValNat p (a^d-1)*w; omega,rfl⟩
  obtain ⟨y,hy,hyc⟩ := hl.power (by omega) hs k m
  have hz : gap a (b+1) = p^(t+k)*(tower a (b+1)*y) := by
    rw [gap_step ha,hj,hm,pow_mul]
    change tower a (b+1)*((a^d)^(p^k*m)-1) = _
    rw [hy,Nat.add_sub_cancel_left]
    ring
  have hnv : (v : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hvn
  have hny : ¬ p ∣ y := by
    rw [← ZMod.natCast_eq_zero_iff,hyc]
    exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff _ _).mp hwn)
      (mt (ZMod.natCast_eq_zero_iff _ _).mp hmn)
  have hn := hp.not_dvd_mul (show ¬ p ∣ tower a (b+1) by rw [tower]; exact mt hp.dvd_of_dvd_pow hu) hny
  have hf := hp.not_dvd_mul hvn hmn
  constructor
  · rw [W,W,val_exact hp.one_lt hz hn,val_exact hp.one_lt he hf]
    change t+k = e+k+(t-e)
    omega
  · rw [raw_eq hp.one_lt hz hn,raw_eq hp.one_lt he hf,coef,raw_eq hp.one_lt hw hwn,
        raw_eq hp.one_lt hv hvn,Nat.cast_mul,Nat.cast_mul,hyc]
    field_simp

end Phase
