module

public import Phase.Unit
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section

namespace Phase
variable {r a b p x k : ℕ}

theorem sf_dvd (sf : Squarefree r) (H : ∀ p ∈ r.primeFactors, p ∣ x) : r ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← Nat.prod_primeFactors_of_squarefree sf, Nat.prod_primeFactors_dvd_iff hx]
  exact fun q hq => (Nat.prime_of_mem_primeFactors hq).mem_primeFactors (H q hq) hx

theorem cofactor (sf : Squarefree r) (hp : p ∈ r.primeFactors) :
    ¬ p ∣ r/p := by
  intro hd
  apply Nat.squarefree_iff_prime_squarefree.mp sf p (Nat.prime_of_mem_primeFactors hp)
  exact (Nat.mul_dvd_mul_left p hd).trans (dvd_of_eq (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)))

theorem sf_power (sf : Squarefree r) (H : ∀ p ∈ r.primeFactors, p^k ∣ x) :
    r^k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hd := sf_dvd sf (x := x) (fun p h => (dvd_pow_self p (Nat.succ_ne_zero k)).trans (H p h))
    obtain ⟨y,rfl⟩ := hd
    rw [pow_succ']
    apply Nat.mul_dvd_mul_left
    apply ih
    intro p hp
    have cp := ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr (cofactor sf hp)).pow_left k
    apply cp.dvd_of_dvd_mul_left
    have eq := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.mul_dvd_mul_iff_left (Nat.prime_of_mem_primeFactors hp).pos, ← mul_assoc p (r/p), eq, ← pow_succ']
    exact H p hp

theorem count_le (ha : 1 < a) (hp : p ∈ r.primeFactors) (b : ℕ) :
    count r a b ≤ W p a b := by
  rw [count]
  split
  · exact Nat.zero_le _
  · rw [W,W,← PhaseValuation.divGeneral (Nat.prime_of_mem_primeFactors hp).ne_one (gap_pos ha b).ne']
    exact (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) _).trans PhaseValuation.powerDivides

theorem le_count (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hb : 0 < b)
    (H : ∀ p ∈ r.primeFactors, k ≤ W p a b) : k ≤ count r a b := by
  rw [count, ite_eq_right hb.ne', W,← PhaseValuation.divGeneral (by omega : r ≠ 1) (gap_pos ha b).ne']
  exact sf_power sf fun p hp => (PhaseValuation.divGeneral
    (Nat.prime_of_mem_primeFactors hp).ne_one (gap_pos ha b).ne').mpr (H p hp)

theorem attains (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hb : 0 < b) :
    ∃ p ∈ r.primeFactors, W p a b = count r a b := by
  by_contra! h
  have E := le_count ha hr sf hb (k := count r a b+1) fun p hp => by
    have := count_le ha hp b
    have := h p hp
    omega
  omega

theorem val_pos (ha : 1 < a) (hp : p.Prime) (b : ℕ) :
    0 < W p a b ↔ p ∣ gap a b := by
  rw [W, Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero,← PhaseValuation.divGeneral hp.ne_one (gap_pos ha b).ne',pow_one]

theorem shared_inc (ha : 1 < a) (hp : p.Prime) (hd : p ∣ a) (b : ℕ) :
    W p a (b+1)+ (b+1) ≤ W p a (b+2) := by
  rw [(shared ha hp hd b).1,(shared ha hp hd (b+1)).1]
  have ht := tower_lb ha b
  have he : 0 < padicValNat p a := by
    rw [Nat.pos_iff_ne_zero,← Nat.one_le_iff_ne_zero,← PhaseValuation.divGeneral hp.ne_one (by omega : a ≠ 0),pow_one]
    exact hd
  have H (n : ℕ) (hn : 0 < n) : 2*n ≤ a^n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · simp [h]; omega
      specialize ih (by omega)
      rw [pow_succ]
      have := Nat.mul_le_mul_left (a^n) (show 2 ≤ a by omega)
      omega
  have hh : 2*tower a b ≤ tower a (b+1) := H _ (by omega)
  nlinarith

end Phase
