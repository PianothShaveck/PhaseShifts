module

public import Decimal.TwoSteps

@[expose] public section

namespace Decimal.Section7
set_option maxHeartbeats 1500000

/-- Binary powering with bounded intermediates. The correctness bound is explicit. -/
def sqmod (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, e => ((sqmod a m d (e/2))^2 * a^(e%2))%m

theorem sqmod_spec (a m d e : ℕ) (h : e<2^d) :
    a^e ≡ sqmod a m d e [MOD m] := by
  induction d generalizing e with
  | zero =>
    have : e=0 := by simpa using h
    rw [this,sqmod,pow_zero]
  | succ d ih =>
    rw [pow_succ] at h
    have q := (ih (e/2) (by omega)).pow 2
    rw [sqmod]
    refine Nat.ModEq.trans ?_ (Nat.mod_modEq _ m).symm
    conv_lhs => rw [show e=e/2*2+e%2 by omega,pow_add,pow_mul]
    exact q.mul_right _

/-- A period for powers above a threshold, sufficient also for nonunits. -/
theorem exponent_reduce {a m k x y : ℕ} (period : a^(k+m) ≡ a^k [MOD m])
    (hx : k≤x) (hy : k≤y) (eq : x ≡ y [MOD m]) : a^x ≡ a^y [MOD m] := by
  have next (t) (ht : k≤t) : a^(t+m) ≡ a^t [MOD m] := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show k+i+m=k+m+i by omega,pow_add _ (k+m),pow_add _ k i]
    exact period.mul_right _
  have aux (u v : ℕ) (hu : k≤u) (le : u≤v) (e : u ≡ v [MOD m]) : a^v ≡ a^u [MOD m] := by
    obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' le).mp e
    rw [show v=u+m*q by omega]
    clear hq
    induction q with
    | zero => simp [Nat.ModEq]
    | succ q ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (next _ (by omega)).trans ih
  rcases le_total x y with h|h
  · exact (aux x y hx h eq).symm
  · exact aux y x hy h eq.symm

theorem certificate {a m k : ℕ}
    (bnd : k+m<2^20) (test : sqmod a m 20 (k+m) ≡ a^k [MOD m]) :
    a^(k+m) ≡ a^k [MOD m] :=
  (sqmod_spec _ _ _ _ bnd).trans test

theorem push {a m k b x y : ℕ} (ha : 2≤a) (hk : k≤a) (hb : 1≤b)
    (per : a^(k+m) ≡ a^k [MOD m]) (prev : tet a b ≡ x [MOD m])
    (ok : k≤x ∧ x<2^20 ∧ sqmod a m 20 x=y) : tet a (b+1) ≡ y [MOD m] := by
  have low : k≤tet a b := by
    have H : StrictMono (tet a) := strictMono_nat_of_lt_succ (tet_lt ha)
    have h1 : tet a 1=a := by simp [tet]
    have h := H.monotone hb
    rw [h1] at h
    exact hk.trans h
  rw [tet]
  exact (exponent_reduce per low ok.1 prev).trans
    ((sqmod_spec _ _ _ _ ok.2.1).trans (by rw [ok.2.2]))

theorem residues_three :
    tet 3 3 ≡ 4987 [MOD 10000] ∧ tet 3 4 ≡ 9387 [MOD 10000] ∧
    tet 3 5 ≡ 5387 [MOD 10000] := by
  have p : 3^(0+10000) ≡ 3^0 [MOD 10000] := certificate (by decide) (by decide +kernel)
  have h2 : tet 3 2 ≡ 27 [MOD 10000] := by decide
  have h3 := push (y:=4987) (by decide) (by decide) (by decide) p h2 (by decide +kernel)
  have h4 := push (y:=9387) (by decide) (by decide) (by decide) p h3 (by decide +kernel)
  exact ⟨h3,h4,push (by decide) (by decide) (by decide) p h4 (by decide +kernel)⟩

theorem residues_four :
    tet 4 4 ≡ 392896 [MOD 1000000] ∧ tet 4 5 ≡ 208896 [MOD 1000000] ∧
    tet 4 6 ≡ 328896 [MOD 1000000] ∧ tet 4 7 ≡ 728896 [MOD 1000000] := by
  have p : 4^(3+1000000) ≡ 4^3 [MOD 1000000] := certificate (by decide) (by decide +kernel)
  have h2 : tet 4 2 ≡ 256 [MOD 1000000] := by decide
  have h3 := push (y:=84096) (by decide) (by decide) (by decide) p h2 (by decide +kernel)
  have h4 := push (y:=392896) (by decide) (by decide) (by decide) p h3 (by decide +kernel)
  have h5 := push (y:=208896) (by decide) (by decide) (by decide) p h4 (by decide +kernel)
  have h6 := push (y:=328896) (by decide) (by decide) (by decide) p h5 (by decide +kernel)
  exact ⟨h4,h5,h6,push (by decide) (by decide) (by decide) p h6 (by decide +kernel)⟩

theorem digit_congr {x y m j : ℕ} (he : x ≡ y [MOD m]) (hd : 10^(j+1) ∣ m) :
    decimalDigit x j = decimalDigit y j := by
  rw [pow_succ] at hd
  unfold decimalDigit
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self y]
  exact congrArg (· / 10^j) (show x % (10^j*10) = y % (10^j*10) from he.of_dvd hd)

theorem pair_cert {a b m x y j : ℕ} {p : ℕ × ℕ}
    (hx : tet a b ≡ x [MOD m]) (hy : tet a (b+1) ≡ y [MOD m])
    (hd : 10^(j+1) ∣ m) (test : (decimalDigit x j,decimalDigit y j)=p) :
    pairAt a b j=p := by
  rw [pairAt,digit_congr hx hd,digit_congr hy hd,test]

theorem pairs_three : pairAt 3 3 2=(9,3) ∧ pairAt 3 4 3=(9,5) := by
  obtain ⟨h3,h4,h5⟩ := residues_three
  exact ⟨pair_cert h3 h4 (by decide) (by decide),pair_cert h4 h5 (by decide) (by decide)⟩

theorem pairs_four : pairAt 4 4 3=(2,8) ∧ pairAt 4 6 5=(3,7) := by
  obtain ⟨h4,h5,h6,h7⟩ := residues_four
  exact ⟨pair_cert h4 h5 (by decide) (by decide),pair_cert h6 h7 (by decide) (by decide)⟩
end Decimal.Section7
