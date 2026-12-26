module

public import Decimal.Order

@[expose] public section

namespace Decimal
set_option maxHeartbeats 1500000
theorem exact_suffix {n b : ℕ} (hn : 2≤n) (hb : 1≤b) (j : ℕ) :
    tet n b ≡ tet n (b+1) [MOD 10^j] ↔ j ≤ S n b := by
  rw [Nat.modEq_iff_dvd' (tet_lt hn b).le,S,ite_eq_right (by omega),st_eq]
  change 10^j ∣ delta n b ↔ _
  constructor
  · intro h
    apply le_min
    · exact (PhaseValuation.divIff (dpos hn b).ne').mp ((pow_dvd_pow_of_dvd (by decide : 2∣10) j).trans h)
    · exact (PhaseValuation.divIff (dpos hn b).ne').mp ((pow_dvd_pow_of_dvd (by decide : 5∣10) j).trans h)
  · intro hj
    exact (pow_dvd_pow 10 hj).trans ⟨_,(tag_data hn b).1⟩

def decimalDigit (n j : ℕ) := (n/10^j)%10
theorem signed_digit {n b : ℕ} (hn : 2≤n) (hb : 1≤b) :
    phaseDigit n b =
    (decimalDigit (tet n b) (S n b)+10-decimalDigit (tet n (b+1)) (S n b))%10 := by
  have H := (tag_data hn b).1
  have e : tet n (b+1)=tet n b+10^(stableDigits n b)*tag n b := by
    unfold delta at H; have := tet_lt hn b; omega
  change (10-tag n b%10)%10=_
  unfold decimalDigit
  rw [S,ite_eq_right (by omega),e,Nat.add_mul_div_left _ _ (by positivity)]
  omega

theorem period_four {a h} (ha : Dom a) (hh : FirstStable a h) :
    Period (fun i => phaseDigit a (h+i)) 4 := by
  obtain ⟨w,⟨b,hb,hs⟩,hw,_⟩ := all_base ha
  obtain rfl := hh.unique hb
  have dvd : ∀ u ∈ W21, u.length ∣ 4 := by decide
  obtain ⟨j,hj⟩ := dvd w hw
  intro i
  rw [hs.2.1,hs.2.1 i]
  unfold readAt
  rw [hj,Nat.add_mul_mod_self_left]

theorem multiplier {n s c} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^ord n=1+5^s*c) :
    let h := anchor n s
    (phaseDigit n (h+1) : F) / phaseDigit n h = mu (ord n) s c := by
  obtain ⟨_,hh,_,hr⟩ := pre hn he hp hs hc hb
  have eq (k) (hk : 2≤k) : (phaseDigit n k:F)=z n k := by
    rw [phase_z hn (domination hn he hp k hk)]
    exact (show ∀ x : F, (digit x:F)=x by decide +kernel) _
  dsimp only
  rw [eq _ (by omega),eq _ hh,hr _ le_rfl,mul_comm,mul_div_cancel_right₀ _ (z_ne hn _)]

theorem compressed_exact (v : ℕ) :
    (∃ n h, Dom n ∧ FirstStable n h ∧ compressDigits (phaseDigit n h)
      (phaseDigit n (h+1)) (phaseDigit n (h+2)) (phaseDigit n (h+3))=v) ↔
    v ∈ W21.map code := by
  constructor
  · rintro ⟨n,h,hn,hh,rfl⟩
    obtain ⟨w,hw,hm,_⟩ := all_base hn
    exact List.mem_map.mpr ⟨w,hm,(packed hw hm hh).2.symm⟩
  · intro hv
    obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨n,hn,hw⟩ := (decimal_exact w).mpr hm
    have hw2 := hw
    obtain ⟨h,hh,_⟩ := hw2
    exact ⟨n,h,hn,hh,(packed hw hm hh).2⟩

theorem odd_exact (w) : (∃ a, Dom a ∧ Odd a ∧ APS a w) ↔ w ∈ W21 := by
  constructor
  · rintro ⟨a,hd,_,h⟩; exact (decimal_exact w).mp ⟨a,hd,h⟩
  · intro hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ((order_odd.2.2.1 w).mp hm)
    obtain ⟨hd,hp,h,_⟩ := order_odd.2.2.2 r hr
    exact ⟨_,hd,Nat.odd_iff.mpr hp,h⟩

lemma nonunit_strict {p n k : ℕ} [Fact p.Prime] (hn : 2≤n) (hp : p∣n) (hk : 1≤k) :
    val p n k < val p n (k+1) := by
  have hd := nonunit_double hn hp k hk
  have ht : 0 < val p n k := by
    obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
    rw [valstep_nonunit hn hp]
    exact Nat.mul_pos (tet_pos hn j) (Nat.pos_of_ne_zero ((PhaseValuation.nonzero (by omega : n≠0)).mp hp))
  omega

lemma gains {n k} (hn : Dom n) (hk : 1≤k) :
    S n k ≤ S n (k+1) ∧ (2≤k → S n k < S n (k+1)) := by
  obtain ⟨ha,ht⟩ := hn
  have h2 : val 2 n k < val 2 n (k+1) := by
    by_cases h : 2∣n
    · exact nonunit_strict ha h hk
    obtain ⟨_,hpos,e⟩ := odd2 ha (by omega)
    rw [e,e,Nat.succ_mul]; omega
  have h5 : val 5 n k ≤ val 5 n (k+1) ∧ (2≤k → val 5 n k < val 5 n (k+1)) := by
    by_cases h : 5∣n
    · have hlt := nonunit_strict ha h hk; exact ⟨hlt.le,fun _ => hlt⟩
    have hs := (data5 ha h).1
    by_cases hd : 4∣delta n k
    · have := (next5 ha h k hd).1; omega
    have he : n%2=0 := by
      by_contra he; apply hd
      obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
      exact four_delta_odd (n:=n) ha (by omega) j
    have h1 : k=1 := by
      by_contra h1; apply hd
      obtain ⟨j,rfl⟩ : ∃ j,k=j+2 := ⟨k-2,by omega⟩
      exact four_delta_even ha he j
    subst k
    have hu := init5_le ha h
    have hc := (even_initial ha he h).2
    change val 5 n 1 ≤ val 5 n 2 ∧ (2≤1 → val 5 n 1 < val 5 n 2)
    by_cases hf : 5∣n-1
    · have := (init5_one ha hf).1; omega
    · rw [PhaseValuation.zero hf] at hu; omega
  rw [S,S,ite_eq_right (by omega),ite_eq_right (by omega),st_eq,st_eq]; omega

theorem monotone {n} (hn : Dom n) : Monotone (S n) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : k=0
  · subst k; simp [S]
  exact (gains hn (by omega : 1≤k)).1

theorem positive_speed {n h v} (hn : Dom n) (hs : Stable n h v) : 0<v := by
  have := (gains hn (show 1≤h+2 by omega)).2 (by omega)
  have := hs.2 (h+2) (by omega)
  omega
end Decimal
