module

public import Decimal.Progressions

@[expose] public section

/- Adapted from @cdev9 PR 218026, Apache-2.0. Additive stability, minimal ordered
   words and explicit tail proofs replace the four-digit membership conclusion. -/
namespace Decimal
set_option maxHeartbeats 1500000
def lateBound (w : Word) : ℕ :=
  if w=[9] then 101 else if w=[3,9,7,1] then 301 else
  if w=[7,9,3,1] then 701 else if w=[1,9] then 901 else 0
def good (n : ℕ) := ∃ w, APS n w ∧ w ∈ W21 ∧ lateBound w ≤ n
def bf (u j : ℕ) := (10-(u%10)^(2+j+1)%10)%10
lemma balanced {n s u : ℕ} (hs : 2  ≤  s) (hn : n=1+10^s*u) (hu2 : ¬ 2∣u) (hu5 : ¬ 5∣u) :
    APS n (pack (bf u)) ∧ pack (bf u) ∈ W21 ∧ lateBound (pack (bf u)) ≤ n := by
  have H (k : ℕ) := decimal_unit (k:=k) hs hn hu2 hu5
  have Hs (k : ℕ) : stableDigits n k = (k+1)*s := by
    obtain ⟨w,hw,hm⟩ := H k
    have hlen (p : ℕ) [Fact p.Prime] (hp : p=2 ∨ p=5) (hu : ¬ p∣u) : val p n k = (k+1)*s := by
      have hwp : ¬ p∣w := by
        have hd : p∣10 := by rcases hp with rfl | rfl <;> decide
        have hmod := hm.of_dvd hd
        exact fun h => hu ((Fact.out : p.Prime).dvd_of_dvd_pow ((hmod.dvd_iff (dvd_refl p)).mp h))
      have hwp0 : w ≠ 0 := by rintro rfl; simp at hwp
      have hp' : padicValNat p 10 = 1 := by
        rcases hp with rfl | rfl
        · exact val_of_mul (u:=5) (by decide) (by decide) (by decide)
        · exact val_of_mul (u:=2) (by decide) (by decide) (by decide)
      unfold val
      rw [hw,PhaseValuation.mul (by positivity) hwp0,PhaseValuation.pow,hp',PhaseValuation.zero hwp]; simp
    rw [st_eq,hlen 2 (Or.inl rfl) hu2,hlen 5 (Or.inr rfl) hu5,min_self]
  have hb : FirstStable n 2 := by
    apply first_of (v:=s)
    · refine ⟨by decide,fun k hk => ?_⟩
      simp only [S,ite_eq_right (by omega : k+1 ≠ 0),ite_eq_right (by omega : k≠0),Hs,Nat.add_mul,one_mul]
    · intro k hk; obtain rfl : k=0 := by omega
      simp [S,Hs]; omega
  have dig (k : ℕ) : phaseDigit n k = (10-(u%10)^(k+1)%10)%10 := by
    obtain ⟨w,hw,hm⟩ := H k
    unfold phaseDigit; change (10 - (delta n k / 10 ^ stableDigits n k)%10)%10=_
    rw [Hs,hw,Nat.mul_div_cancel_left _ (by positivity)]
    exact congrArg (fun v => (10-v)%10) (hm.trans ((Nat.mod_modEq u 10).pow (k+1)).symm)
  have hr : u%10=1 ∨ u%10=3 ∨ u%10=7 ∨ u%10=9 := by omega
  have ok : Checked (bf u) (pack (bf u)) ∧ pack (bf u) ∈ W21 ∧ lateBound (pack (bf u)) ≤ 1+100*(u%10) := by
    have e : bf u = bf (u%10) := by funext j; simp [bf]
    rw [e]
    rcases hr with hr|hr|hr|hr <;> rw [hr] <;> decide +kernel
  have le : 100*(u%10) ≤ 10^s*u := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<10) hs) (Nat.mod_le ..)
  refine ⟨certify hb ?_ ok.1,ok.2.1,ok.2.2.trans (by omega)⟩
  intro j
  have eq : (u%10)^4 ≡ 1 [MOD 10] := by
    rcases hr with hr|hr|hr|hr <;> rw [hr] <;> decide
  rw [dig,bf]
  have h : (u%10)^(2+j+1) ≡ (u%10)^(2+j%4+1) [MOD 10] := by
    conv_lhs => rw [show 2+j+1=2+j%4+1+4*(j/4) by omega,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (eq.pow (j/4)).mul_left ((u%10)^(2+j%4+1))
  exact congrArg (fun t => (10-t)%10) h

lemma good2 {n b : ℕ} (hn : 2 ≤ n) (hb : FirstStable n b) (h : ∀ k, b ≤ k → val 2 n k < val 5 n k) : APS n [5] := by
  have H (k : ℕ) (hk : b ≤ k) : phaseDigit n k=5 := by
    obtain ⟨_,ht,h2,h5⟩ := tag_data hn k
    have hh := h k hk
    have he : stableDigits n k=val 2 n k := min_eq_left hh.le
    have hnot : ¬2∣tag n k := fun hd => ((PhaseValuation.nonzero ht).mp hd) (by omega)
    have hdiv : 5∣tag n k := PhaseValuation.positive (by omega)
    change (10-tag n k%10)%10=5; omega
  exact certify (f:=fun _ => 5) hb (fun j => H _ (by omega)) (by decide)

lemma good5 {n b : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) (hb : FirstStable n b)
    (hlt : ∀ k, b ≤ k → val 5 n k < val 2 n k)
    (hfour : ∀ k, b ≤ k → 4∣delta n k)
    (hconst : ∀ k, b ≤ k → n^(tet n k) ≡ n^(tet n b) [MOD 5]) :
    APS n (cycle (z n b) ((tet n (b+1):F)*mu 4 (s5 n) (c5 n))) ∧
    cycle (z n b) ((tet n (b+1):F)*mu 4 (s5 n) (c5 n)) ∈ W21 ∧
    lateBound (cycle (z n b) ((tet n (b+1):F)*mu 4 (s5 n) (c5 n))) ≤ n := by
  obtain ⟨hs,hb',hc⟩ := data5 hn hp
  have hm : (tet n (b+1):F)*mu 4 (s5 n) (c5 n) ≠ 0 := by
    apply mul_ne_zero _ (mu_ne hc (by decide))
    apply (ZMod.natCast_eq_zero_iff _ _).not.mpr
    exact fun h => hp (Nat.prime_five.dvd_of_dvd_pow h)
  refine ⟨by_orbit hn hb hlt hm ?_,general _ _ (z_ne hn b) hm,?_⟩
  case refine_2 =>
    have h : ∀ x m : F, lateBound (cycle x m)=0 := by decide +kernel
    rw [h]; omega
  intro k hk
  have H := (flow hn hp hs hc (by decide : ¬5∣4) hb' k (hfour k hk)).2
  have e : (tet n (k+1):F)=tet n (b+1) := (ZMod.natCast_eq_natCast_iff ..).mpr (hconst k hk)
  rwa [e] at H

lemma lock {n s L : ℕ} (_hs : 0 < s) (V : ℕ → ℕ)
    (hl : ∀ k, L ≤ k → V (k+1)=V k+s) (hev : ∃ T, ∀ k, T ≤ k → stableDigits n k = V k) :
    ∃ b, FirstStable n b ∧ (b=1 → stableDigits n 1=s) ∧
      ∀ k, 1 ≤ k → L ≤ k → b ≤ k+1 → stableDigits n k=V k := by
  classical
  obtain ⟨T,hT⟩ := hev
  let t := max T L + 2
  have hst : Stable n t s := by
    refine ⟨by dsimp [t]; omega,fun k hk => ?_⟩
    dsimp [t] at hk
    simp only [S,ite_eq_right (by omega : k+1≠0),ite_eq_right (by omega : k≠0),hT k (by omega),hT (k+1) (by omega),hl k (by omega)]
  have ex : ∃ b, Stable n b s := ⟨t,hst⟩
  let b := Nat.find ex
  have hb : Stable n b s := Nat.find_spec ex
  have hf : FirstStable n b := by
    refine ⟨⟨_,hb⟩,fun i u hu => ?_⟩
    have e : u=s := by
      have := hu.2 (b+i) (by omega)
      have := hb.2 (b+i) (by omega)
      omega
    subst u; exact Nat.find_min' ex hu
  refine ⟨b,hf,fun e => ?_,?_⟩
  · simpa [S] using hb.2 0 (by omega)
  intro k hk hL hbk
  have H (j : ℕ) : stableDigits n (k+j)+V k=V (k+j)+stableDigits n k := by
    induction j with
    | zero => simp [Nat.add_comm]
    | succ j ih =>
      have hy := hb.2 (k+j) (by omega)
      simp only [S,ite_eq_right (by omega : k+j+1≠0),ite_eq_right (by omega : k+j≠0)] at hy
      have hstep := hl (k+j) (by omega)
      simp only [Nat.add_assoc] at hstep ih hy ⊢
      omega
  have hh := H T
  rw [hT (k+T) (by omega)] at hh; omega
lemma linear_eq (V : ℕ → ℕ) (L s : ℕ) (h : ∀ k, L ≤ k → V (k+1)=V k+s) (k : ℕ) :
    V (L+k)=V L+k*s := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_succ,h _ (by omega),ih,Nat.succ_mul]; omega
lemma win_linear {n s t : ℕ} (V F : ℕ → ℕ)
    (hS : ∀ k, stableDigits n k=min (V k) (F k)) (hV : ∀ k, 1 ≤ k → V (k+1)=V k+s)
    (hF : ∀ k, 1 ≤ k → F (k+1)=F k+t) (hs : 0 < s) (ht : s < t ∨ (s=t ∧ V 1 < F 1))
    (hinit : s < max (V 1) (F 1)) :
    ∃ b, FirstStable n b ∧ ∀ k, b ≤ k → V k < F k := by
  have general (k : ℕ) (hk : 1 ≤ k) (ha : V 1+(k-1)*s < F 1+(k-1)*t) : V k < F k := by
    have hv := linear_eq V 1 s hV (k-1); have hf := linear_eq F 1 t hF (k-1)
    rw [show 1+(k-1)=k by omega] at hv hf; omega
  have ev : ∃ T, ∀ k, T ≤ k → stableDigits n k=V k := by
    refine ⟨V 1+2,fun k hk => ?_⟩
    rw [hS,min_eq_left]; exact (general k (by omega) (by
      rcases ht with ht | ⟨rfl,hle⟩
      · have hh := Nat.mul_le_mul_left (k-1) (show s+1 ≤ t by omega); rw [Nat.mul_add,Nat.mul_one] at hh; omega
      · omega)).le
  obtain ⟨b,hb,hbs,hl⟩ := lock hs V hV ev
  refine ⟨b,hb,?_⟩; intro k hk
  have hbpos := hb.pos
  rcases ht with hlt | ⟨rfl,hlt⟩
  · by_cases he : k=1
    · have : b=1 := by omega
      subst k; subst b; specialize hbs rfl; rw [hS] at hbs
      have := hl 1 le_rfl le_rfl (by omega); rw [hS] at this
      omega
    · have hh : 1 ≤ k-1 := by omega
      have h := hl (k-1) hh hh (by omega); rw [hS] at h
      have h1 := hF (k-1) hh; have h2 := hV (k-1) hh
      rw [show k-1+1=k by omega] at h1 h2; omega
  · exact general k (by omega) (by omega)

lemma odd_good {n : ℕ} (hn : 2 ≤ n) (ho : n%2=1) (hp : ¬5∣n) : good n := by
  obtain ⟨h0,h2,hf2⟩ := odd2 hn ho
  have h5 := (data5 hn hp).1
  have h2' (k : ℕ) (_ : 1 ≤ k) : val 2 n (k+1)=val 2 n k+s2 n := by rw [hf2,hf2,Nat.add_mul,one_mul]; omega
  have hd4 (k : ℕ) (hk : 1 ≤ k) : 4∣delta n k := by obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩; exact four_delta_odd hn ho j
  have h5' (k : ℕ) (hk : 1 ≤ k) := (next5 hn hp k (hd4 k hk)).1
  have hz : val 2 n 1 = start2 n + s2 n := by simpa using hf2 1
  by_cases hlt : s2 n < s5 n ∨ (s2 n=s5 n ∧ val 2 n 1 < val 5 n 1)
  · obtain ⟨b,hb,hmin⟩ := win_linear (val 2 n) (val 5 n) (st_eq n) h2' h5' (by omega) hlt (by omega)
    exact ⟨_,good2 hn hb hmin,by decide,Nat.zero_le _⟩
  by_cases hgt : s5 n < s2 n ∨ (s5 n=s2 n ∧ val 5 n 1 < val 2 n 1)
  · obtain ⟨b,hb,hmin⟩ := win_linear (val 5 n) (val 2 n) (fun k => (st_eq n k).trans (min_comm ..))
      h5' h2' h5 hgt (by omega)
    have hb1 := hb.pos
    refine ⟨_,good5 hn hp hb hmin (fun k hk => hd4 k (by omega)) ?_⟩
    intro k hk; apply pow4mod hn hp
    have H (j : ℕ) (hj : 1 ≤ j) : tet n j ≡ n [MOD 4] := by
      obtain ⟨i,rfl⟩ : ∃ i,j=i+1 := ⟨j-1,by omega⟩; exact tet_four_odd ho i
    exact (H k (by omega)).trans (H b hb1).symm
  have hs : s2 n=s5 n := by omega
  have ha : val 2 n 1=val 5 n 1 := by omega
  have hdiv : 5∣n-1 := by
    by_contra h
    have HH := init5_le hn hp
    rw [PhaseValuation.zero h,add_zero] at HH; omega
  obtain ⟨hv,hw⟩ := init5_one hn hdiv
  have hss : start2 n=s5 n := by omega
  obtain ⟨u,hu,hv2,hv5⟩ := tag_data hn 0
  have h02 : val 2 n 0=s5 n := by simpa [hf2] using hss
  have h05 : val 5 n 0=s5 n := by simpa only [val,delta_zero] using hv.symm
  have hst : stableDigits n 0=s5 n := by rw [st_eq,h02,h05,min_self]
  rw [hst,delta_zero] at u
  refine ⟨_,balanced (u:=tag n 0) (s:=s5 n) (by omega) (by omega) ?_ ?_⟩
  · exact fun h => ((PhaseValuation.nonzero hu).mp h) (by omega)
  · exact fun h => ((PhaseValuation.nonzero hu).mp h) (by omega)
lemma five_good {n : ℕ} (hn : 2 ≤ n) (ho : n%2=1) (hp : 5∣n) : APS n [5] := by
  obtain ⟨ha,hs,hV⟩ := odd2 hn ho
  have hpos : 0 < val 5 n 1 := by
    rw [valstep_nonunit hn hp 0]; simp only [tet,one_mul]
    exact Nat.pos_of_ne_zero ((PhaseValuation.nonzero (by omega)).mp hp)
  have hinc := nonunit_double hn hp
  have H (k : ℕ) (hk : 1 ≤ k) : k ≤ val 5 n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h:k=0
      · subst k; exact hpos
      · have := hinc k (by omega); have := ih (by omega); omega
  let j := s2 n+2
  have H' (l : ℕ) : val 5 n j+l*(s2 n+1) ≤ val 5 n (j+l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hh : s2 n+1 ≤ val 5 n (j+l) := (show s2 n+1 ≤ j+l by dsimp [j]; omega).trans (H _ (by dsimp [j]; omega))
      have := hinc (j+l) (by dsimp [j]; omega)
      change val 5 n j+(l+1)*(s2 n+1) ≤ val 5 n (j+l+1)
      rw [Nat.succ_mul]; omega
  have step (k : ℕ) (_ : 1 ≤ k) : val 2 n (k+1)=val 2 n k+s2 n := by simp only [hV,Nat.add_mul,one_mul]; omega
  have ev : ∃ T, ∀ k, T ≤ k → stableDigits n k=val 2 n k := by
    refine ⟨j+val 2 n j,?_⟩; intro k hk
    obtain ⟨l,rfl⟩ : ∃ l,k=j+l := ⟨k-j,by omega⟩
    have hh := H' l; rw [Nat.mul_add,Nat.mul_one] at hh
    have hj := hV (j+l); rw [Nat.add_mul] at hj
    have hJ := hV j; rw [st_eq,min_eq_left]; omega
  obtain ⟨b,hb,hsp,hlock⟩ := lock (by omega : 0 < s2 n) _ step ev
  have hb1 := hb.pos
  have hb2 : 2 ≤ b := by
    by_contra! hh
    have heqb : b=1 := by omega
    subst b
    have h := hlock 1 le_rfl le_rfl (by decide); specialize hsp rfl; rw [h,hV] at hsp; omega
  apply good2 hn hb; intro k hk
  obtain ⟨l,rfl⟩ : ∃ l,k=l+1 := ⟨k-1,by omega⟩
  have h := hlock l (by omega) (by omega) hk
  rw [st_eq] at h
  have hf := hinc l (by omega)
  have hs' := step l (by omega)
  have hlt : s2 n < val 2 n l := by rw [hV]; have := Nat.mul_le_mul_right (s2 n) (by omega : 1 ≤ l); omega
  omega


theorem all_base {n} (hn : Dom n) : good n := by
  obtain ⟨ha,ht⟩ := hn
  by_cases he : Even n
  · obtain ⟨w,hw,h⟩ := even_all ⟨ha,ht⟩ he
    have hz : ∀ u ∈ E14, lateBound u=0 := by decide
    exact ⟨w,hw,List.mem_append_left _ h,by rw [hz w h]; omega⟩
  rw [Nat.even_iff] at he
  by_cases hp : 5∣n
  · exact ⟨_,five_good ha (by omega) hp,by decide,Nat.zero_le _⟩
  exact odd_good ha (by omega) hp

theorem unique_word {a} (h : Dom a) : ∃! w, APS a w := by
  obtain ⟨w,hw,_⟩ := all_base h
  exact ⟨w,hw,fun _ g => g.unique hw⟩
end Decimal
