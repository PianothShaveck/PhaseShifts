module

public import Phase.First

@[expose] public section

namespace Phase.FalseHit
open Phase

private theorem pr3 : 3 ∈ Nat.primeFactors 6 :=
  (show Nat.Prime 3 by decide).mem_primeFactors (by decide) (by decide)
private theorem pr2 : 2 ∈ Nat.primeFactors 6 :=
  Nat.prime_two.mem_primeFactors (by decide) (by decide)
private theorem primes (p : ℕ) (hp : p ∈ Nat.primeFactors 6) : p = 2 ∨ p = 3 := by
  have pr := Nat.prime_of_mem_primeFactors hp
  rcases pr.dvd_mul.mp (show p ∣ 2*3 from Nat.dvd_of_mem_primeFactors hp) with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp h)

private theorem sf : Squarefree 6 := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hh := hp.mem_primeFactors ((dvd_mul_right p p).trans hd) (by decide)
  rcases primes p hh with rfl|rfl <;> revert hd <;> decide

private theorem w2 (b : ℕ) : W 2 22 (b+1) = tower 22 b := by
  rw [(shared (by decide : 1 < 22) Nat.prime_two (by decide) b).1,
    show padicValNat 2 22 = 1 from val_exact (by decide) (u := 11) (by decide) (by decide),
    one_mul]

private theorem w3 (b : ℕ) : W 3 22 b = b+1 := by
  have hd : stride 3 22 = 1 := by
    rw [stride,ite_eq_right (by decide : 3 ≠ 2),show ((22 : ℕ) : ZMod 3) = 1 by decide,orderOf_one]
  have h : padicValNat 3 21 = 1 := val_exact (by decide) (u := 7) (by decide) (by decide)
  have he : slope 3 22 = 1 := by
    rw [slope,hd,PhaseValuation.zero (by decide : ¬3 ∣ 1)]
    exact h
  induction b with
  | zero => exact h
  | succ b ih =>
    have hh := (stride_dvd (by decide : 1 < 22) (by decide : Nat.Prime 3) (by decide) b).mpr
      (by rw [hd]; exact one_dvd _)
    rw [(unit_step (by decide) (by decide : Nat.Prime 3) (by decide) hh).1,ih,he]

private theorem counts (n : ℕ) : count 6 22 (n+2) = n+2+1 := by
  apply le_antisymm
  · exact (count_le (by decide : 1 < 22) pr3 _).trans_eq (w3 _)
  apply le_count (by decide) (by decide) sf (by omega)
  intro p hp
  rcases primes p hp with rfl|rfl
  · rw [w2]
    induction n with
    | zero => exact (by decide : 3 ≤ 22)
    | succ n ih =>
      have := grows (by decide : 1 < 22) (n+1)
      omega
  · exact (w3 _).ge

theorem example22 : speed 6 22 1 = 1 ∧ speed 6 22 2 = 2 ∧ Anchor 6 22 3 1 ∧
    (22 : ZMod 6) * digit 6 22 1 = 0 := by
  have h : count 6 22 1 = 1 := by
    apply le_antisymm
    · exact (count_le (by decide : 1 < 22) pr2 1).trans_eq (w2 0)
    apply le_count (by decide) (by decide) sf (by decide)
    intro p hp
    rcases primes p hp with rfl|rfl
    · exact (w2 0).ge
    · exact (show 1 ≤ 1+1 by decide).trans (w3 1).ge
  have e : speed 6 22 2 = 2 := by
    have hh : count 6 22 2 = 3 := counts 0
    rw [speed,hh,show 2-1=(1:ℕ) by decide,h]
    decide
  refine ⟨?_,e,⟨by decide,?_,?_⟩,?_⟩
  · rw [speed,h]; rfl
  · intro b hb
    obtain ⟨n,rfl⟩ : ∃ n, b = n+3 := ⟨b-3,by omega⟩
    rw [speed,show n+3-1=n+2 by omega,counts n,show n+3=n+1+2 by omega,counts (n+1)]
    omega
  · intro k _ hk
    by_contra! hlt
    have := hk 2 (by omega)
    omega
  · rw [digit,h]
    decide

theorem false_data :
    (∀ b, W 2 22 (b+1)=tower 22 b ∧ W 3 22 (b+1)=b+2) ∧
    [count 6 22 1,count 6 22 2,count 6 22 3,count 6 22 4]=[1,3,4,5] ∧
    [speed 6 22 1,speed 6 22 2,speed 6 22 3,speed 6 22 4]=[1,2,1,1] ∧
    digit 6 22 1=3 := by
  have E := example22.1
  rw [speed,show count 6 22 (1-1)=0 by rfl] at E
  have e : count 6 22 1=1 := by omega
  have f := example22.2.2.1.2.1
  refine ⟨fun b => ⟨w2 _,w3 _⟩,?_,?_,by rw [digit,e];decide⟩
  · rw [e,counts 0,counts 1,counts 2]
  · rw [example22.1,example22.2.1,f 3 le_rfl,f 4 (by decide)];rfl

theorem two_six :
    (∀ b, W 2 2 (b+1)=tower 2 b ∧ W 3 2 (b+1)=b ∧ count 6 2 (b+1)=b) ∧
    Anchor 6 2 2 1 ∧ (multiplier 6 2 2 1).val % 3=1 ∧
    (∀ b ≥ 1, digit 6 2 b=4) ∧ From 6 2 1 1 := by
  have wd (b) : W 2 2 (b+1) = tower 2 b := by
    rw [(shared (by decide : 1<2) Nat.prime_two (by decide) b).1,
      PhaseValuation.self (by decide : 1<2),one_mul]
  have st : stride 3 2=2 := by
    rw [stride,ite_eq_right (by decide : 3 ≠ 2)]
    have he : orderOf (2 : ZMod 3) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
    exact (Nat.dvd_prime Nat.prime_two).mp he |>.resolve_left
      (fun h => (by decide : (2 : ZMod 3)^1 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp (by rw [h])))
  have sl : slope 3 2 = 1 := by rw [slope,st]; decide +kernel
  have dv (b) : 2 ∣ gap 2 (b+1) := by
    induction b with
    | zero => decide
    | succ b ih => exact ih.trans (gap_chain (by decide) _)
  have wt (b) : W 3 2 (b+1)=b := by
    induction b with
    | zero => decide +kernel
    | succ b ih =>
      have h := (stride_dvd (by decide : 1<2) (by decide : Nat.Prime 3) (by decide) (b+1)).mpr
        (by rw [st]; exact dv b)
      rw [(unit_step (by decide) (by decide : Nat.Prime 3) (by decide) h).1,ih,sl]
  have co (b) : count 6 2 (b+1)=b := by
    apply le_antisymm ((count_le (by decide : 1<2) pr3 _).trans_eq (wt b))
    apply le_count (by decide) (by decide) sf (by omega)
    intro p hp
    rcases primes p hp with rfl|rfl
    · rw [wd]; exact (tower_lb (by decide : 1<2) b).le
    · exact (wt b).ge
  have H : Anchor 6 2 2 1 := by
    refine ⟨by decide,?_,?_⟩
    · intro b hb
      obtain ⟨i,rfl⟩ : ∃ i,b=i+1+1 := ⟨b-2,by omega⟩
      rw [speed,Nat.add_sub_cancel,co,co]; omega
    · intro k hk hk'
      by_contra! h
      have e := hk' 1 (by omega)
      rw [speed,co 0,show count 6 2 (1-1)=0 by rfl] at e
      omega
  have S : Slowest 6 2 1 := by
    refine ⟨by decide,?_,3,pr3,by decide,sl⟩
    intro p hp hu
    rcases primes p hp with rfl|rfl
    · exact (hu (dvd_refl _)).elim
    · exact sl.ge
  have first : digit 6 2 1=4 := by rw [digit,co 0];decide
  have second : digit 6 2 2=4 := by rw [digit,co 1];decide
  have third : digit 6 2 3=4 := by rw [digit,co 2];decide
  have step (b) (hb : 2 ≤ b) := advance (by decide) (by decide) sf (by decide) S H hb
  have fixed : 4 * multiplier 6 2 2 1 = 4 := by rw [← second,← step 2 le_rfl,third,second]
  have all (b) (hb : 1 ≤ b) : digit 6 2 b=4 := by
    induction b,hb using Nat.le_induction with
    | base => exact first
    | succ b hb ih =>
      by_cases e : b=1
      · subst b; exact second
      rw [step b (by omega),ih,fixed]
  refine ⟨fun b => ⟨wd _,wt _,co _⟩,H,?_,all,fun b hb => (all _ (by omega)).trans (all _ hb).symm⟩
  exact (by decide +kernel : ∀ x : ZMod 6, 4*x=4 → x.val%3=1) _ fixed

end Phase.FalseHit
