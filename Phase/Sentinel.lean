module

public import Phase.Multiple

@[expose] public section

namespace Phase.Sentinel
open Phase

private theorem primes (p : ℕ) (hp : p ∈ Nat.primeFactors 15) : p = 3 ∨ p = 5 := by
  have pr := Nat.prime_of_mem_primeFactors hp
  rcases pr.dvd_mul.mp (show p ∣ 3*5 from Nat.dvd_of_mem_primeFactors hp) with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp h)

private theorem p3 : 3 ∈ Nat.primeFactors 15 :=
  (show Nat.Prime 3 by decide).mem_primeFactors (by decide) (by decide)

private theorem d3 : stride 3 5 = 2 := by
  rw [stride,ite_eq_right (by decide : 3 ≠ 2)]
  have he : orderOf (5 : ZMod 3) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
  exact (Nat.dvd_prime Nat.prime_two).mp he |>.resolve_left
    (fun h => (by decide : (5 : ZMod 3)^1 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp (by rw [h])))

private theorem slope3 : slope 3 5 = 1 := by
  rw [slope,d3,show padicValNat 3 (5^2-1)=1 from
    val_exact (by decide) (u := 8) (by decide) (by decide),
    PhaseValuation.zero (by decide : ¬3 ∣ 2)]

private theorem w3 (b : ℕ) : W 3 5 b = b := by
  induction b with
  | zero => exact PhaseValuation.zero (by decide : ¬3 ∣ 4)
  | succ b ih =>
    have h2 : 2 ∣ gap 5 b := by
      cases b with
      | zero => exact (by decide : 2 ∣ 4)
      | succ n =>
        apply (stride_dvd (by decide : 1 < 5) Nat.prime_two (by decide) n).mpr
        rw [stride,ite_eq_left rfl]
        have ht (i : ℕ) : ¬2 ∣ tower 5 i := by
          cases i with
          | zero => exact (by decide : ¬2 ∣ 1)
          | succ j =>
            rw [tower]
            exact mt Nat.prime_two.dvd_of_dvd_pow (by decide)
        rw [gap]
        have := ht n
        have := ht (n+1)
        have := grows (by decide : 1 < 5) n
        omega
    have he := (stride_dvd (by decide : 1 < 5) (by decide : Nat.Prime 3) (by decide) b).mpr
      (d3.symm ▸ h2 : stride 3 5 ∣ gap 5 b)
    rw [(unit_step (by decide) (by decide : Nat.Prime 3) (by decide) he).1,ih,slope3]

private theorem sf : Squarefree 15 := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hh := hp.mem_primeFactors ((dvd_mul_right p p).trans hd) (by decide)
  rcases primes p hh with rfl|rfl <;> revert hd <;> decide

private theorem counts (b : ℕ) : count 15 5 b = b := by
  apply le_antisymm
  · exact (count_le (by decide : 1 < 5) p3 b).trans_eq (w3 b)
  cases b with
  | zero => exact le_rfl
  | succ n =>
    apply le_count (by decide) (by decide) sf (by omega)
    intro p hp
    rcases primes p hp with rfl|rfl
    · exact (w3 _).ge
    · rw [(shared (by decide : 1 < 5) (by decide : Nat.Prime 5) (by decide) n).1,
        show padicValNat 5 5 = 1 from val_exact (by decide) (u := 1) (by decide) (by decide),
        one_mul]
      exact tower_lb (by decide) n

private theorem slow : Slowest 15 5 1 := by
  refine ⟨by decide, ?_, 3,p3,by decide,slope3⟩
  intro p hp hu
  rcases primes p hp with rfl|rfl
  · exact slope3.ge
  · exact False.elim (hu (dvd_refl _))

theorem anchor : Anchor 15 5 1 1 := by
  refine ⟨by decide,?_,fun _ hk _ => hk⟩
  intro b hb
  rw [speed,counts,counts]
  omega

private theorem mult : multiplier 15 5 1 1 = 10 := by
  classical
  apply crt_ext (by decide) sf
  intro p hp
  rw [multiplier,proj_crt,factor]
  rcases primes p hp with rfl|rfl
  · have hi : Active 15 5 1 3 := ⟨by decide,(w3 1).trans (counts 1).symm⟩
    rw [ite_eq_left hi,coef,d3,
      raw_eq (by decide : 1 < 3) (show 5^2-1=3^1*8 by decide) (by decide),
      raw_eq (by decide : 1 < 3) (show 2=3^0*2 by decide) (by decide)]
    change _ = proj hp ((10 : ℕ) : ZMod 15)
    rw [map_natCast,pow_one]
    have e : ((2 : ℕ) : ZMod 3)⁻¹ = (2 : ZMod 3) :=
      inv_eq_of_mul_eq_one_right (by decide)
    rw [show 15 / 3 = (5 : ℕ) from rfl,
      show ((5 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) by decide,e]
    decide
  · rw [ite_eq_right (fun hi : Active 15 5 1 5 => hi.1 (dvd_refl _))]
    change _ = proj hp ((10 : ℕ) : ZMod 15)
    rw [map_natCast]
    decide

theorem digits : digit 15 5 1 = 2 ∧ ∀ b ≥ 2, digit 15 5 b = 5 := by
  have he : digit 15 5 1 = 2 := by rw [digit,counts]; decide
  have step (b : ℕ) (hb : 1 ≤ b) : digit 15 5 (b+1) = digit 15 5 b * 10 := by
    rw [advance (by decide) (by decide) sf (by decide) slow anchor hb,mult]
  refine ⟨he,?_⟩
  intro b hb
  induction b,hb using Nat.le_induction with
  | base => change digit 15 5 (1+1) = 5; rw [step 1 le_rfl,he]; decide
  | succ b hb ih => rw [step b (by omega),ih]; decide

theorem sentinel_data :
    (∀ b, W 3 5 (b+1)=b+1 ∧ W 5 5 (b+1)=tower 5 b) ∧
    coef 3 5=1 ∧ -raw 3 (gap 5 1)=1 ∧ -raw 5 (gap 5 1)=1 ∧
    multiplier 15 5 1 1=10 ∧ count 15 5 1=1 ∧
    ¬ (∃ d, 0<d ∧ From 15 5 1 d) ∧ From 15 5 2 1 := by
  refine ⟨fun b => ⟨w3 _,?_⟩,?_,by decide +kernel,by decide +kernel,mult,counts 1,?_,?_⟩
  · rw [(shared (by decide : 1<5) (by decide : Nat.Prime 5) (by decide) b).1,
      PhaseValuation.self (by decide : 1<5),one_mul]
  · rw [coef,d3]; decide +kernel
  · rintro ⟨d,hd,H⟩
    have := H 1 le_rfl
    rw [digits.1,digits.2 _ (by omega)] at this
    exact (by decide : (5:ZMod 15) ≠ 2) this
  · intro b hb
    rw [digits.2 b hb,digits.2 _ (by omega)]

end Phase.Sentinel
