module

public import Decimal.Flow

@[expose] public section

namespace Decimal
set_option maxHeartbeats 1500000
/- Domination adapts the initial part of even_good, @cdev9 PR 218026, Apache-2.0. -/
lemma domination {n : ℕ} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n) : ∀ k, 2 ≤ k → val 5 n k < val 2 n k := by
  have hd : 2∣n := Nat.dvd_of_mod_eq_zero he
  have hs := (data5 hn hp).1
  obtain ⟨hi,hcases⟩ := even_initial hn he hp
  have H : n ≤ val 2 n 2 := by
    rw [valstep_nonunit hn hd 1]; simp only [tet,pow_one]
    have hh : 1 ≤ padicValNat 2 n := Nat.pos_of_ne_zero ((PhaseValuation.nonzero (by omega)).mp hd)
    simpa using Nat.mul_le_mul_left n hh
  have hfour (k : ℕ) (hk : 2 ≤ k) : 4∣delta n k := by
    obtain ⟨i,rfl⟩ : ∃i,k=i+2 := ⟨k-2,by omega⟩; exact four_delta_even hn he _
  have hstep (k : ℕ) (hk : 2 ≤ k) := (next5 hn hp k (hfour k hk)).1
  have HH (k : ℕ) (hk : 2 ≤ k) : n ≤ val 2 n k ∧ val 5 n k < val 2 n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : 2 ≤ k
      · obtain ⟨h1,h2⟩ := ih h
        have := nonunit_double hn hd k (by omega); have := hstep k h; have := bound5 hn; omega
      · have heq : k=1 := by omega
        subst k; exact ⟨H,hi.trans_le H⟩
  exact fun k hk => (HH k hk).2

def ord (n : ℕ) := if n%5=1 then 1 else if n%5=4 then 2 else 4
def mid (n : ℕ) := (n%5)^(n%4)%5
def anchor (n s : ℕ) := if n%5=1 then (if 2^(2*s) ∣ n then 2 else 3)
  else if mid n=1 then 2 else 3
def ratio (n s : ℕ) (m : F) : F := if n%5=1 then -m^anchor n s
  else if mid n=1 then (n%5:ℕ)- (1:F) else 3
def prediction (n s c : ℕ) : Word :=
  let m := mu (ord n) s c
  cycle (m*ratio n s m) m

lemma modT {n} (hn : 2 ≤ n) (hp : ¬5∣n) (he : n%2=0) :
    tet n 2 % 5 = mid n ∧ ∀ k, 3 ≤ k → tet n k % 5 = 1 := by
  constructor
  · have e := pow4mod hn hp (Nat.mod_modEq n 4).symm
    simp only [tet,pow_one]
    exact Eq.trans (show n^n%5=n^(n%4)%5 from e) (Nat.pow_mod ..)
  · intro k hk
    obtain ⟨i,rfl⟩ : ∃ i,k=i+3 := ⟨k-3,by omega⟩
    exact pow4mod hn hp (Nat.modEq_zero_iff_dvd.mpr (tet_four_even hn he i))

lemma z_raw {n k} (hn : 2 ≤ n) (h : tet n k%5 ≠ tet n (k+1)%5) :
    val 5 n k=0 ∧ z n k=(tet n k:F)-tet n (k+1) := by
  have hd : ¬5∣delta n k := by unfold delta; have := tet_lt hn k; omega
  have hv : val 5 n k=0 := PhaseValuation.zero hd
  refine ⟨hv,?_⟩
  rw [z,unit,hv,pow_zero,pow_zero,Nat.div_one,div_one,delta,Nat.cast_sub (tet_lt hn k).le]
  ring

lemma cast5 (t : ℕ) : (t:F)=((t%5:ℕ):F) :=
  (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_modEq t 5).symm
lemma cast1 {t : ℕ} (ht : t%5=1) : (t:F)=1 := by rw [cast5 t,ht,Nat.cast_one]

lemma eData {n} (he : n%2=0) (hp : ¬5∣n) :
    ord n ∣ 4 ∧ ¬5∣ord n ∧ n^(ord n)%5=1 ∧
    (n%5≠1 → n%5≠mid n ∧ (mid n=1 → ord n∣n) ∧ (mid n≠1 → mid n=4)) := by
  rw [Nat.pow_mod]; unfold ord mid
  have h : n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
  have g : n%4=0 ∨ n%4=2 := by omega
  rcases h with h|h|h|h <;> rcases g with g|g <;> simp [h,g] <;> omega

lemma pre {n s c} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^ord n=1+5^s*c) :
    let m := mu (ord n) s c
    let h := anchor n s
    FirstStable n h ∧ 2≤h ∧ z n h=m*ratio n s m ∧ ∀ k, h≤k → z n (k+1)=z n k*m := by
  obtain ⟨hd,h5,_,hx⟩ := eData he hp
  obtain ⟨ht2,ht3⟩ := modT hn hp he
  let m := mu (ord n) s c
  have H (k : ℕ) (hk : 2 ≤ k) :
      S n (k+1)=S n k+s ∧ z n (k+1)=z n k*m := by
    obtain ⟨i,rfl⟩ : ∃ i,k=i+2 := ⟨k-2,by omega⟩
    obtain ⟨v,u⟩ := flow hn hp hs hc h5 hb _ (hd.trans (four_delta_even hn he i))
    rw [cast1 (ht3 _ (by omega)),one_mul] at u
    have e (j) (hj : 2 ≤ j) : S n j=val 5 n j := by
      rw [S,ite_eq_right (by omega),st_eq,min_eq_right (domination hn he hp j hj).le]
    exact ⟨by rw [e _ (by omega),e _ (by omega),v],u⟩
  have s2eq : S n 2=val 5 n 2 := min_eq_right (domination hn he hp 2 le_rfl).le
  have s1eq : S n 1=min (padicValNat 2 n) (val 5 n 1) := by
    change min (val 2 n (0+1)) (val 5 n 1) = _
    rw [valstep_nonunit hn (by omega : 2∣n)]; simp [tet]
  have first2 (eq : S n 2=S n 1+s) (bad : S n 1≠s) : FirstStable n 2 := by
    apply first_of (v:=s)
    · refine ⟨by decide,fun k hk => ?_⟩
      by_cases h : k=1
      · subst k; exact eq
      exact (H k (by omega)).1
    · intro k hk; obtain rfl : k=0 := by omega
      simpa [S] using bad
  have first3 (bad : S n 2≠S n 1+s) : FirstStable n 3 := by
    apply first_of (v:=s) ⟨by decide,fun k hk => (H k (by omega)).1⟩
    intro k hk; obtain rfl : k=1 := by omega
    exact bad
  have ht1 : tet n 1=n := by simp [tet]
  have z3 := (H 2 le_rfl).2
  have end2 := fun k hk => (H k hk).2
  have end3 := fun k (hk : 3≤k) => (H k (by omega)).2
  by_cases hx1 : n%5=1
  · have od : ord n=1 := by simp [ord,hx1]
    have hn1 : n=1+5^s*c := by simpa [od] using hb
    have h0 : delta n 0=5^s*c := by rw [delta_zero]; omega
    have v0 : val 5 n 0=s := val_of_mul (dpos hn 0).ne' h0 hc
    have u0 : z n 0 = -m := by
      unfold z unit
      rw [v0,h0,Nat.mul_div_cancel_left _ (by positivity)]
      simp [m,mu,od,neg_div]
    have ht : tet n 2%5=1 := by rw [ht2,mid,hx1,one_pow]; decide
    obtain ⟨v1,u1⟩ := flow hn hp hs hc h5 hb 0 (by rw [od]; simp)
    obtain ⟨v2,u2⟩ := flow hn hp hs hc h5 hb 1 (by rw [od]; simp)
    norm_num at v1 v2
    rw [cast1 (show tet n 1%5=1 by rw [ht1,hx1]),one_mul,u0] at u1
    rw [cast1 ht,one_mul,u1] at u2
    have hh : 2^(2*s)∣n ↔ 2*s≤padicValNat 2 n := PhaseValuation.divIff (by omega)
    by_cases h : 2^(2*s)∣n
    · have := hh.mp h
      simp only [ratio,anchor,ite_eq_left hx1,ite_eq_left h]
      exact ⟨first2 (by omega) (by omega),by decide,by rw [u2]; dsimp [m]; ring,end2⟩
    · have := mt hh.mpr h
      simp only [ratio,anchor,ite_eq_left hx1,ite_eq_right h]
      exact ⟨first3 (by omega),by decide,by rw [z3,u2]; dsimp [m]; ring,end3⟩
  · obtain ⟨hne,hdn,hfour⟩ := hx hx1
    obtain ⟨v1,u1⟩ := z_raw hn (k:=1) (by rw [ht1,ht2]; exact hne)
    by_cases ht : mid n=1
    · have dv : ord n∣delta n 1 := Nat.dvd_sub (hd.trans (tet_four_even hn he 0)) (by rw [ht1]; exact hdn ht)
      obtain ⟨v2,u2⟩ := flow hn hp hs hc h5 hb 1 dv
      norm_num at v2
      rw [cast1 (ht2.trans ht),one_mul,u1,cast1 (ht2.trans ht),ht1,cast5 n] at u2
      simp only [ratio,anchor,ite_eq_right hx1,ite_eq_left ht]
      exact ⟨first2 (by omega) (by omega),by decide,by rw [u2,mul_comm],end2⟩
    · have t4 := ht2.trans (hfour ht)
      obtain ⟨v2,u2⟩ := z_raw hn (k:=2) (by rw [t4,ht3 _ le_rfl]; decide)
      rw [cast5 (tet n 2),t4,cast1 (ht3 _ le_rfl)] at u2
      simp only [ratio,anchor,ite_eq_right hx1,ite_eq_right ht]
      exact ⟨first3 (by omega),by decide,by rw [z3,u2]; dsimp [m]; ring,end3⟩

lemma even_formula {n s c} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^ord n=1+5^s*c) :
    APS n (prediction n s c) ∧ prediction n s c ∈ E14 := by
  obtain ⟨hf,hh,hz,hr⟩ := pre hn he hp hs hc hb
  let m := mu (ord n) s c
  have hm : m≠0 := mu_ne hc (eData he hp).2.1
  have ha := by_orbit hn hf (fun k hk => domination hn he hp k (by omega)) hm hr
  rw [hz] at ha
  refine ⟨ha, permitted m _ hm ?_ ?_⟩
  · intro h
    exact z_ne hn _ (hz.trans (by rw [h,mul_zero]))
  intro h
  unfold ratio
  split
  · have h23 : anchor n s=2 ∨ anchor n s=3 := by unfold anchor; split_ifs <;> omega
    have t : ∀ x : F, x^2 = -1 → -x^2≠4 ∧ -x^3≠4 := by decide +kernel
    rcases h23 with e|e <;> rw [e]
    · exact (t m h).1
    · exact (t m h).2
  · split
    · have t : n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
      rcases t with t|t|t <;> rw [t] <;> decide
    · decide

lemma params {n} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n) :
    ∃ s c, 0<s ∧ ¬5∣c ∧ n^ord n=1+5^s*c := by
  have h : 1 < n^ord n := one_lt_pow₀ (by omega) (by unfold ord; split_ifs <;> decide)
  obtain ⟨c,eq,hc⟩ := split_val (p:=5) (show n^ord n-1≠0 by omega)
  refine ⟨_,c,?_,hc,show n^ord n=1+5^padicValNat 5 (n^ord n-1)*c by omega⟩
  have ht := (eData he hp).2.2.1
  exact Nat.pos_of_ne_zero ((PhaseValuation.nonzero (by omega : n^ord n-1≠0)).mp (by omega))

theorem even_all {n} (hn : Dom n) (he : Even n) : ∃ w, APS n w ∧ w ∈ E14 := by
  obtain ⟨ha,ht⟩ := hn
  have h := Nat.even_iff.mp he
  have hp : ¬5∣n := by omega
  obtain ⟨s,c,hs,hc,hb⟩ := params ha h hp
  exact ⟨_,even_formula ha h hp hs hc hb⟩

theorem excluded {n w} (hn : Dom n) (he : Even n) (ha : APS n w) :
    w≠[2,6,8,4] ∧ w≠[8,6,2,4] := by
  obtain ⟨u,h,g⟩ := even_all hn he
  rw [ha.unique h]
  exact (show ∀ x ∈ E14, x≠[2,6,8,4] ∧ x≠[8,6,2,4] by decide) u g
end Decimal
