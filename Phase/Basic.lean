module

public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import PhaseSupport

@[expose] public section

namespace Phase


def gap (a b : ℕ) := tower a (b+1) - tower a b
def W (p a b : ℕ) := padicValNat p (gap a b)
def count (r a b : ℕ) := if b = 0 then 0 else W r a b
def speed (r a b : ℕ) : ℤ := (count r a b : ℤ) - count r a (b-1)
def digit (r a b : ℕ) : ZMod r := -((gap a b / r ^ count r a b : ℕ) : ZMod r)
def Anchor (r a h v : ℕ) : Prop :=
  0 < h ∧ (∀ b ≥ h, speed r a b = v) ∧
  ∀ k : ℕ, 0 < k → (∀ b ≥ k, speed r a b = v) → h ≤ k

def From (r a k d : ℕ) := ∀ b ≥ k, digit r a (b+d) = digit r a b
def Eventually (r a d : ℕ) := ∃ k, 0 < k ∧ From r a k d
def LeastPeriod (r a d : ℕ) :=
  0 < d ∧ Eventually r a d ∧ ∀ n : ℕ, 0 < n → Eventually r a n → d ≤ n

variable {a r x k u : ℕ}
theorem grows (ha : 1 < a) (b : ℕ) : tower a b < tower a (b+1) := by
  rw [tower]
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left ha _)

theorem tower_pos (ha : 1 < a) (b : ℕ) : 0 < tower a b := by
  cases b with
  | zero => exact Nat.one_pos
  | succ n => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (grows ha n)

theorem gap_pos (ha : 1 < a) (b : ℕ) : 0 < gap a b := Nat.sub_pos_of_lt (grows ha b)

theorem gap0 (a : ℕ) : gap a 0 = a - 1 := by simp [gap, tower]

theorem gap_step (ha : 1 < a) (b : ℕ) :
    gap a (b+1) = tower a (b+1) * (a ^ gap a b - 1) := by
  unfold gap
  rw [tower, Nat.mul_sub, mul_one]
  conv_lhs =>
    lhs
    arg 2
    rw [← Nat.add_sub_of_le (grows ha b).le]
  rw [pow_add]
  rfl

theorem val_exact (hr : 1 < r) (hx : x = r^k * u) (hu : ¬ r ∣ u) :
    padicValNat r x = k := by
  have hx0 : x ≠ 0 := by
    have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero _)
    rw [hx]
    exact mul_ne_zero (pow_ne_zero _ (by omega)) hu0
  have hv := fun j => PhaseValuation.divGeneral (show r ≠ 1 by omega)
    (n := j) hx0
  apply le_antisymm
  · by_contra! h
    have t := (hv (k+1)).mpr h
    rw [hx, pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)] at t
    exact hu t
  · exact (hv k).mp ⟨u,hx⟩

theorem signed_digit (ha : 1 < a) (r b : ℕ) :
    digit r a b = (((tower a b : ℤ) - tower a (b+1)) / (r ^ count r a b : ℕ) : ℤ) := by
  have h : r ^ count r a b ∣ gap a b := by
    unfold count W
    split
    · simp
    · exact PhaseValuation.powerDivides
  have z : (tower a b : ℤ) - tower a (b+1) = -(gap a b : ℤ) := by
    rw [gap, Nat.cast_sub (grows ha b).le, neg_sub]
  rw [z, Int.neg_ediv_of_dvd (by exact_mod_cast h), ← Int.natCast_ediv]
  rw [digit, Int.cast_neg, Int.cast_natCast]

end Phase
