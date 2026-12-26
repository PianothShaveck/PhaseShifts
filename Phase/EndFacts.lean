module
public import Phase.Details

@[expose] public section
namespace Decimal

set_option maxHeartbeats 3000000

/-- All sixteen nonzero pairs, before imposing the even-base restriction. -/
theorem sixteen :
    (W21.take 16).Nodup ∧ (W21.take 16).length=16 ∧
    (∀ x m : F, x≠0 → m≠0 → cycle x m ∈ W21.take 16 ∧
      (cycle x m ∈ E14 ↔ ¬ (m^2 = -1 ∧ x/m=4)) ∧
      ((cycle x m).length=4 ↔ m=2 ∨ m=3)) ∧
    (∀ w ∈ W21.take 16, ∃ x m : F, x≠0 ∧ m≠0 ∧ cycle x m=w) ∧
    (8:F)/2=4 ∧ (2:F)/3=4 ∧ cycle 1 2=[6,2,4,8] := by
  decide +kernel

theorem odd_bound {a : ℕ} (ha : 5 ≤ a) (ho : a%2=1) :
    2^s2 a ≤ a+1 ∧ a+1 < 2^(a-1) ∧ s2 a < a-1 := by
  have large : a+1 < 2^(a-1) := by
    clear ho
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [show k+1-1=k-1+1 by omega,pow_succ];omega
  have aux (n : ℕ) (hn : 0<n) (hm : n%4=2) : padicValNat 2 n=1 := by
    have := (PhaseValuation.divIff (p:=2) (k:=2) hn.ne')
    have := (PhaseValuation.divIff (p:=2) (k:=1) hn.ne')
    norm_num at *
    omega
  have bound : 2^s2 a ≤ a+1 := by
    have eq : a^2-1=(a-1)*(a+1) := by
      have := Nat.sub_add_cancel (show 1≤a by omega)
      have := one_lt_pow₀ (a:=a) (n:=2) (by omega) (by decide)
      nlinarith [Nat.sub_add_cancel (show 1≤a^2 by omega)]
    rw [s2,eq,PhaseValuation.mul (by omega) (by omega)]
    by_cases h : a%4=1
    · rw [aux (a+1) (by omega) (by omega),Nat.add_sub_cancel]
      exact (Nat.le_of_dvd (by omega : 0<a-1) PhaseValuation.powerDivides).trans (by omega)
    · rw [aux (a-1) (by omega) (by omega),add_comm,Nat.add_sub_cancel]
      exact Nat.le_of_dvd (by omega) PhaseValuation.powerDivides
  refine ⟨bound,large,?_⟩
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0<2) h
  omega

theorem odd_shared_increment {a b : ℕ} (ha : 2≤a) (ho : a%2=1) (hp : 5∣a)
    (hb : 2≤b) :
    s2 a<a-1 ∧ val 5 a b+(a-1) ≤ val 5 a (b+1) := by
  have le : 5 ≤ a := Nat.le_of_dvd (by omega) hp
  refine ⟨(odd_bound le ho).2.2,?_⟩
  have t : a ≤ val 5 a b := by
    induction b,hb using Nat.le_induction with
    | base =>
      rw [valstep_nonunit ha hp 1]
      have hv : 1 ≤ padicValNat 5 a :=
        Nat.pos_of_ne_zero ((PhaseValuation.nonzero (by omega)).mp hp)
      simpa [tet] using Nat.mul_le_mul_left a hv
    | succ k hk ih =>
      have := nonunit_double ha hp k (by omega)
      omega
  have := nonunit_double ha hp b (by omega)
  omega

end Decimal
