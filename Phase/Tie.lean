module
public import Phase.Classes

@[expose] public section
namespace Decimal

def balancedWord (u : ℕ) : Word :=
  if u%10=1 then [9] else if u%10=3 then [3,9,7,1]
  else if u%10=7 then [7,9,3,1] else [1,9]

theorem balanced_word {s u : ℕ} (hs : 2≤s) (hu : u.Coprime 10) :
    FirstStable (1+10^s*u) 2 ∧ APS (1+10^s*u) (balancedWord u) := by
  have a : ¬2∣u := fun h => (by decide : ¬2∣1)
    ((Nat.dvd_gcd h (show _ ∣ 10 by decide)).trans (dvd_of_eq hu) : 2∣1)
  have b : ¬5∣u := fun h => (by decide : ¬5∣1)
    ((Nat.dvd_gcd h (show _ ∣ 10 by decide)).trans (dvd_of_eq hu) : 5∣1)
  have pos : 0<u := by omega
  have un : u%10=1 ∨ u%10=3 ∨ u%10=7 ∨ u%10=9 := by omega
  have eq : balancedWord u=pack (bf u) := by
    rcases un with h|h|h|h <;> simp only [balancedWord,pack,bf,h] <;> decide
  rw [eq]
  exact ⟨((Phase.decimal_anchor (by
    have := Nat.mul_pos (show 0<10^s by positivity) pos;omega)).mp
    (Phase.family_anchor (by decide) hs hu)).1,(balanced hs rfl a b).1⟩

theorem tied_decimal {a h v : ℕ} (ha : 2≤a) (ho : a%2=1) (hp : ¬5∣a)
    (H : Stable a h v) (tie : val 2 a h=val 5 a h) :
    2≤v ∧ 2≤h ∧ s2 a=v ∧ s5 a=v ∧ start2 a=v ∧ padicValNat 5 (a-1)=v ∧
    ∃ u, u.Coprime 10 ∧ a=1+10^v*u ∧ FirstStable a 2 ∧ APS a (balancedWord u) := by
  have h2 := odd2 ha ho
  have gain := H.2 h (by omega)
  have he (k) (hk : 0<k) : S a k=min (val 2 a k) (val 5 a k) := by
    rw [S,ite_eq_right hk.ne',st_eq]
  have pos := H.1
  have h5 (k) (hk : 1≤k) : val 5 a (k+1)=val 5 a k+s5 a := by
    obtain ⟨i,rfl⟩ : ∃ i,k=i+1 := ⟨k-1,by omega⟩
    exact (next5 ha hp _ (four_delta_odd ha ho i)).1
  have upper : v ≤ s2 a ∧ v ≤ s5 a := by
    rw [he _ (by omega),he h pos,h5 _ pos,← tie,h2.2.2,h2.2.2,Nat.succ_mul] at gain
    omega
  have hh : 2≤h := by
    by_contra! hlt
    obtain rfl : h=1 := by omega
    have a1 := H.2 0 le_rfl
    rw [he 1 (by decide),← tie,h2.2.2,one_mul,show S a 0=0 by rfl] at a1
    have := h2.1
    omega
  obtain ⟨k,rfl⟩ : ∃ k,h=k+1 := ⟨h-1,by omega⟩
  have low := H.2 k le_rfl
  rw [he _ pos,he _ (by omega),← tie] at low
  have m := h2.2.2 k
  have n := h2.2.2 (k+1)
  rw [Nat.succ_mul] at n
  have e := h5 k (by omega)
  have eq : s2 a=v ∧ s5 a=v ∧ val 2 a k=val 5 a k := by omega
  have eq1 : val 2 a 1=val 5 a 1 := by
    have aux (i) (hi : 1 ≤ i) : val 2 a i=val 5 a i → val 2 a 1=val 5 a 1 := by
      induction i,hi using Nat.le_induction with
      | base => exact id
      | succ i hi ih =>
        intro hi'
        apply ih
        rw [h5 i hi,h2.2.2,Nat.succ_mul] at hi'
        rw [h2.2.2]; omega
    exact aux k (by omega) eq.2.2
  rw [h2.2.2,one_mul] at eq1
  have ht := h2.1
  have hv := h2.2.1
  have d : 5∣a-1 := by
    by_contra h
    have HH := init5_le ha hp
    rw [PhaseValuation.zero h] at HH;omega
  obtain ⟨hv5,hw⟩ := init5_one ha d
  have a2 : val 2 a 0=v := by rw [h2.2.2,zero_mul];omega
  have a5 : val 5 a 0=v := by rw [val,delta_zero];omega
  obtain ⟨m0,h0,b2,b5⟩ := tag_data ha 0
  rw [st_eq,a2,a5,min_self,delta_zero] at m0
  have st : stableDigits a 0=v := by rw [st_eq,a2,a5,min_self]
  have n2 : ¬2 ∣ tag a 0 := fun h => ((PhaseValuation.nonzero h0).mp h) (by omega)
  have n5 : ¬5 ∣ tag a 0 := fun h => ((PhaseValuation.nonzero h0).mp h) (by omega)
  have cop : (tag a 0).Coprime 10 := by
    rw [show 10=2*5 by rfl,Nat.coprime_mul_iff_right]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr n2).symm,(Nat.prime_five.coprime_iff_not_dvd.mpr n5).symm⟩
  have repr : a=1+10^v*tag a 0 := by omega
  have w := balanced_word (show 2≤v by omega) cop
  rw [← repr] at w
  exact ⟨by omega,hh,eq.1,eq.2.1,by omega,by omega,tag a 0,cop,repr,w⟩
end Decimal
