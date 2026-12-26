module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace PhaseValuation
variable {p n a b k : ℕ}
theorem powerDivides : p^padicValNat p n ∣ n := by
  rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p n
theorem notNext [Fact p.Prime] (hn : n≠0) : ¬p^(padicValNat p n+1)∣n := by
  rw [Nat.padicValNat_def]; exact pow_succ_multiplicity_not_dvd hn
theorem divIff [Fact p.Prime] (hn : n≠0) : p^k∣n ↔ k≤padicValNat p n := by
  rw [Nat.padicValNat_def]; exact multiplicity_dvd_iff_le hn
theorem nonzero [Fact p.Prime] (hn : n≠0) : p∣n ↔ padicValNat p n≠0 := by
  rw [Nat.padicValNat_def]; exact dvd_iff_multiplicity_ne_zero hn
theorem positive (h : 1≤padicValNat p n) : p∣n := by
  rw [Nat.padicValNat_def] at h; exact dvd_of_one_le_multiplicity h
theorem zero (h : ¬p∣n) : padicValNat p n=0 := by
  rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd h
theorem self (h : 1<p) : padicValNat p p=1 := by
  rw [Nat.padicValNat_def]; exact Nat.multiplicity_self h
theorem mul [Fact p.Prime] (ha : a≠0) (hb : b≠0) :
    padicValNat p (a*b)=padicValNat p a+padicValNat p b := by
  simp only [Nat.padicValNat_def]; exact Nat.multiplicity_mul ha hb
theorem pow [Fact p.Prime] (a b : ℕ) :
    padicValNat p (a^b)=b*padicValNat p a := by
  simp only [Nat.padicValNat_def]; rw [Nat.multiplicity_pow]
theorem divGeneral {p a n : ℕ} (hp : p ≠ 1) (ha : a ≠ 0) :
    p ^ n ∣ a ↔ n ≤ padicValNat p a := by
  rw [Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity hp ha
end PhaseValuation

/- Define both towers here so that Lean shares the same generated matcher
   as in the stand-alone statement module. The recursive equations are unchanged.
   Decimal.tet is adapted from @NOELOO6, Left to Solve, Apache-2.0. See NOTICE.txt. -/

namespace Decimal
def tet (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => n ^ tet n k
end Decimal

namespace Phase
def tower (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | b+1 => a ^ tower a b
end Phase
