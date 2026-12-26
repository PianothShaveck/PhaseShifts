module

public import Decimal.Spec

@[expose] public section

namespace Decimal
set_option maxHeartbeats 1500000
/- jump generalizes next5 of @cdev9 PR 218026 (Apache-2.0) from 4 to any d prime to 5. -/
lemma jump {d s c : ℕ} (hg : 0<s) (hc : ¬5∣c) (hd : ¬5∣d) {n : ℕ} (hn : 2  ≤  n) (hp : ¬5∣n) (HB : n^d=1+5^s*c) (k : ℕ) (he : d∣delta n k) :
    val 5 n (k+1) = val 5 n k+s ∧
    unit 5 n (k+1)*d ≡ n^(tet n k)*c*unit 5 n k [MOD 5] := by
  obtain ⟨v,hv⟩ := he
  have hv0 : v≠0 := by intro h; rw [h,mul_zero] at hv; exact (dpos hn k).ne' hv
  obtain ⟨u,hu,hu'⟩ := split_val (p:=5) hv0
  have hj : val 5 n k = padicValNat 5 v := by
    unfold val; rw [hv,PhaseValuation.mul (by omega) hv0,PhaseValuation.zero hd,zero_add]
  have HU : unit 5 n k = d*u := by
    unfold unit; rw [hj,hv]
    conv_lhs => lhs; rw [hu]
    rw [show d*(5^(padicValNat 5 v)*u)=5^(padicValNat 5 v)*(d*u) by ring,Nat.mul_div_cancel_left _ (by positivity)]
  obtain ⟨w,hw,hw'⟩ := scale hn k (Or.inr ⟨rfl,hg⟩) HB (hv.trans (congrArg (d*·) hu))
  have hnu : ¬ 5 ∣ n^(tet n k)*(c*u) := by
    intro h; rcases Nat.prime_five.dvd_mul.mp h with hh | hh
    · exact hp (Nat.prime_five.dvd_of_dvd_pow hh)
    · exact (Nat.prime_five.dvd_mul.mp hh).elim hc hu'
  have hwu : ¬ 5∣w := fun h => hnu ((hw'.dvd_iff (dvd_refl 5)).mp h)
  have hv' : val 5 n (k+1)=s+padicValNat 5 v := val_of_mul (dpos hn _).ne' hw hwu
  have H : unit 5 n (k+1)=w := by unfold unit; rw [hv',hw,Nat.mul_div_cancel_left _ (by positivity)]
  refine ⟨by omega,?_⟩
  rw [H,HU]; convert hw'.mul_right d using 1; ring


abbrev F := ZMod 5
def mu (d s c : ℕ) : F := c / ((2:F)^s*d)
def z (n k : ℕ) : F := -(unit 5 n k : F) / 2^val 5 n k
def digit (x : F) : ℕ := 6*x.val%10
def orbit (x m : F) (i : ℕ) : ℕ := digit (x*m^i)
def cycle (x m : F) : Word := pack (orbit x m)
lemma mu_ne {d s c : ℕ} (hc : ¬5∣c) (hd : ¬5∣d) : mu d s c ≠ 0 :=
  div_ne_zero ((ZMod.natCast_eq_zero_iff _ _).not.mpr hc)
    (mul_ne_zero (pow_ne_zero _ (by decide)) ((ZMod.natCast_eq_zero_iff _ _).not.mpr hd))
lemma z_ne {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : z n k ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr ((ZMod.natCast_eq_zero_iff _ _).not.mpr (unit_spec (p:=5) hn k).2))
    (pow_ne_zero _ (by decide))
lemma flow {n d s c : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) (hg : 0<s) (hc : ¬5∣c)
    (hd : ¬5∣d) (HB : n^d=1+5^s*c) (k : ℕ) (he : d∣delta n k) :
    val 5 n (k+1)=val 5 n k+s ∧ z n (k+1)=z n k * (tet n (k+1) * mu d s c) := by
  obtain ⟨hv,hu⟩ := jump hg hc hd hn hp HB k he
  have H := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
  push_cast at H
  have hd' : (d:F) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr hd
  refine ⟨hv,?_⟩
  unfold z mu
  rw [hv,pow_add,tet,Nat.cast_pow]
  field_simp [show (2:F) ≠ 0 by decide]
  linear_combination -H

/- The tag calculation adapts good5 from the same PR, with a signed residue. -/
lemma phase_z {n k : ℕ} (hn : 2 ≤ n) (hl : val 5 n k < val 2 n k) :
    phaseDigit n k = digit (z n k) := by
  obtain ⟨hu,ht,h2,h5⟩ := tag_data hn k
  have he : stableDigits n k=val 5 n k := min_eq_right hl.le
  have htwo : 2∣tag n k := PhaseValuation.positive (by omega)
  have heq : unit 5 n k=2^(val 5 n k)*tag n k := by
    rw [he] at hu
    unfold unit
    conv_lhs => lhs; rw [hu]
    rw [show 10^(val 5 n k)*tag n k=5^(val 5 n k)*(2^(val 5 n k)*tag n k) by rw [← mul_assoc,← mul_pow]; norm_num,
        Nat.mul_div_cancel_left _ (by positivity)]
  have eq : z n k = -(tag n k : F) := by
    rw [z,heq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; field_simp [show (2:F) ≠ 0 by decide]
  rw [eq,digit]
  change (10-tag n k%10)%10=_
  have h : ∀ x : F, 6*(-x).val%10=(10-(6*x.val)%10)%10 := by decide +kernel
  rw [h,ZMod.val_natCast]; omega

lemma by_orbit {a b : ℕ} {m : F} (hn : 2 ≤ a) (hb : FirstStable a b)
    (hl : ∀ k, b ≤ k → val 5 a k < val 2 a k) (hm : m≠0)
    (hr : ∀ k, b ≤ k → z a (k+1)=z a k*m) :
    APS a (cycle (z a b) m) := by
  have tab : ∀ x m : F, x≠0 → m≠0 → Checked (orbit x m) (cycle x m) := by decide +kernel
  apply certify hb _ (tab _ _ (z_ne hn b) hm)
  intro j
  have hz : z a (b+j)=z a b*m^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.add_succ,hr _ (by omega),ih,pow_succ,mul_assoc]
  have h4 : ∀ y : F, y≠0 → y^4=1 := by decide +kernel
  have mp : m^j=m^(j%4) := by
    conv_lhs => rw [← Nat.mod_add_div j 4,pow_add,pow_mul,h4 _ hm,one_pow,mul_one]
  rw [phase_z hn (hl _ (by omega)),hz,mp]; rfl

lemma permitted : ∀ m r : F, m≠0 → r≠0 → (m^2 = -1 → r≠4) → cycle (m*r) m ∈ E14 := by
  decide +kernel
lemma general : ∀ x m : F, x≠0 → m≠0 → cycle x m ∈ W21 := by decide +kernel
end Decimal
