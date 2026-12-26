module

public import Phase.Law

@[expose] public section

namespace Phase
open ArithmeticFunction
variable {r a b p h v d k : ℕ}

noncomputable def period (r a h v : ℕ) : ℕ := by
  classical
  exact r.primeFactors.lcm fun p => if Active r a h p then orderOf (factor r a h v p) else 1

theorem period_dvd :
    period r a h v ∣ d ↔ ∀ p ∈ r.primeFactors, Active r a h p → factor r a h v p ^ d = 1 := by
  classical
  rw [period,Finset.lcm_dvd_iff]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  by_cases ht : Active r a h p
  · rw [ite_eq_left ht,orderOf_dvd_iff_pow_eq_one]
    simp [ht]
  · simp [ht]

theorem period_pos (ha : 1 < a) (sf : Squarefree r) (h v : ℕ) :
    0 < period r a h v := by
  classical
  rw [Nat.pos_iff_ne_zero,period,Finset.lcm_ne_zero_iff]
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  split
  next hi =>
    obtain ⟨u,hu⟩ := isUnit_iff_ne_zero.mpr (factor_ne ha sf hp hi v)
    rw [← hu,orderOf_units]
    exact (orderOf_pos u).ne'
  next => exact one_ne_zero

theorem period_bound (ha : 1 < a) (sf : Squarefree r) (h v : ℕ) :
    period r a h v ∣ carmichael r := by
  apply period_dvd.mpr
  intro p hp hi
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨u,hu⟩ := isUnit_iff_ne_zero.mpr (factor_ne ha sf hp hi v)
  rw [← hu,← orderOf_dvd_iff_pow_eq_one,orderOf_units]
  exact (orderOf_dvd_of_pow_eq_one (pow_carmichael u)).trans
    (carmichael_dvd (Nat.dvd_of_mem_primeFactors hp))

theorem lambda_sf (sf : Squarefree r) :
    carmichael r = r.primeFactors.lcm (fun p => p-1) := by
  have hpw : Set.Pairwise (↑r.primeFactors : Set ℕ) (fun i j => Nat.Coprime (id i) (id j)) :=
    fun _ hi _ hj hij => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr hij
  have eq := carmichael_finsetProd (f := id) hpw
  rw [show r.primeFactors.prod id = r from Nat.prod_primeFactors_of_squarefree sf] at eq
  rw [eq]
  apply Finset.lcm_congr rfl
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  change carmichael p = p-1
  rw [← Nat.totient_prime pr]
  by_cases hh : p = 2
  · subst p
    simpa only [pow_one] using carmichael_two_pow_of_le_two_eq_totient (n := 1) (by decide)
  · simpa only [pow_one] using carmichael_pow_of_prime_ne_two 1 pr hh

def Clean (r a h : ℕ) :=
  ∀ p ∈ r.primeFactors, p ∣ a → W p a h ≠ count r a h

theorem necessary (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hb : h ≤ b)
    (he : digit r a (b+d) = digit r a b) : period r a h v ∣ d := by
  rw [geometric ha hr sf hn hv H hb] at he
  apply period_dvd.mpr
  intro p hp hi
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hnz := (visible ha sf hp b).mpr ((tied_iff ha hv H hp hi.1 hb).mpr hi.2)
  have he' := congrArg (proj hp) he
  rw [map_mul,map_pow,multiplier,proj_crt] at he'
  exact mul_left_cancel₀ hnz (he'.trans (mul_one _).symm)

theorem sufficient (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hb : h ≤ b)
    (hc : h < b ∨ Clean r a h) (hd : period r a h v ∣ d) :
    digit r a (b+d) = digit r a b := by
  rw [geometric ha hr sf hn hv H hb]
  apply crt_ext hr sf
  intro p hp
  rw [map_mul,map_pow,multiplier,proj_crt]
  by_cases hz : proj hp (digit r a b) = 0
  · rw [hz,zero_mul]
  have hi : Active r a h p := by
    rcases lt_or_eq_of_le hb with h'|rfl
    · exact (on_tail ha hr sf hn hv H hp h').mp hz
    · have hq := (visible ha sf hp _).mp hz
      exact ⟨fun he => hc.resolve_left (lt_irrefl _) p hp he hq,hq⟩
  rw [period_dvd.mp hd p hp hi,mul_one]

theorem eventual_iff (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) :
    Eventually r a d ↔ period r a h v ∣ d := by
  constructor
  · rintro ⟨k,_,he⟩
    exact necessary ha hr sf hn hv H (le_max_left h k) (he _ (le_max_right _ _))
  · exact fun hd => ⟨h+1,by omega,fun b hb =>
      sufficient ha hr sf hn hv H (by omega) (.inl hb) hd⟩

theorem period_least (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) : LeastPeriod r a (period r a h v) :=
  ⟨period_pos ha sf h v, (eventual_iff ha hr sf hn hv H).mpr dvd_rfl,
    fun _ hd he => Nat.le_of_dvd hd ((eventual_iff ha hr sf hn hv H).mp he)⟩

theorem from_anchor (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hd : 0 < d) :
    From r a h d ↔ period r a h v ∣ d ∧ Clean r a h := by
  constructor
  · intro he
    refine ⟨necessary ha hr sf hn hv H le_rfl (he h le_rfl),?_⟩
    intro p hp hx hy
    have hz := (visible ha sf hp h).mpr hy
    rw [← he h le_rfl] at hz
    exact ((on_tail ha hr sf hn hv H hp (by omega : h < h+d)).mp hz).1 hx
  · exact fun he _ hb => sufficient ha hr sf hn hv H hb (.inr he.2) he.1

end Phase
