module
public import Phase.Parameters

@[expose] public section
namespace Decimal
variable {n s c a : ℕ}

theorem even_class (hn : 2≤n) (he : n%2=0) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^ord n=1+5^s*c)
    (ha : 2≤a) (con : n ≡ a [MOD step s]) :
    Dom a ∧ Even a ∧ FirstStable a (anchor n s) ∧ Stable a (anchor n s) s ∧
    APS a (prediction n s c) := by
  have e2 := con.of_dvd (show 2^(2*s)∣step s from dvd_mul_right ..)
  have e4 : n%4=a%4 := e2.of_dvd (show 2^2∣2^(2*s) from pow_dvd_pow _ (by omega))
  have e5 := con.of_dvd (show 5^(s+1)∣step s from dvd_mul_left ..)
  have e1 : n%5=a%5 := e5.of_dvd (dvd_pow_self _ (by omega))
  have hd : ord n=ord a := by rw [ord,ord,e1]
  have hm : mid n=mid a := by rw [mid,mid,e1,e4]
  have hh : anchor n s=anchor a s := by
    simp only [anchor,e1,hm,e2.dvd_iff (dvd_refl _)]
  have heq : n^ord n-1 ≡ a^ord a-1 [MOD 5^(s+1)] := by
    rw [← hd]
    exact (e5.pow (ord n)).sub_right (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
  rw [show n^ord n-1=5^s*c by omega] at heq
  have dv := (heq.dvd_iff (pow_dvd_pow 5 (Nat.le_succ s))).mp (dvd_mul_right ..)
  obtain ⟨z,hz⟩ := dv
  rw [hz,pow_succ'] at heq
  have cz : c ≡ z [MOD 5] := by
    rw [mul_comm 5] at heq
    exact Nat.ModEq.mul_left_cancel' (by positivity) heq
  have hz' := mt (cz.dvd_iff (dvd_refl _)).mpr hc
  have eq : a^ord a=1+5^s*z := by have := Nat.one_le_pow (ord a) a (by omega);omega
  have ea : a%2=0 := by omega
  have pa : ¬5∣a := by omega
  have st := (Phase.decimal_anchor ha).mp (even_parameters ha ea pa hs hz' eq).2.2.2.2.1
  have eqm : mu (ord a) s z=mu (ord n) s c := by
    rw [mu,mu,hd,(ZMod.natCast_eq_natCast_iff ..).mpr cz]
  have E : prediction a s z=prediction n s c := by
    simp only [prediction,eqm,ratio,e1,hm,hh]
  rw [hh,← E]
  exact ⟨⟨ha,by omega⟩,Nat.even_iff.mpr ea,st.1,st.2,(even_formula ha ea pa hs hz' eq).1⟩

theorem starting_cases (hn : 2≤n) (he : n%2=0) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^ord n=1+5^s*c) :
    (n%5≠1 → anchor n s = (if ord n ∣ n then 2 else 3) ∧
      (∀ j, 1 ≤ j → j < anchor n s → val 5 n j=0) ∧
      (∀ j, val 5 n (anchor n s+j)=(j+1)*s)) ∧
    (n%5=1 → (∀ j, val 5 n j=(j+1)*s) ∧ S n 1=min (padicValNat 2 n) (2*s) ∧
      anchor n s=(if S n 1=2*s then 2 else 3)) := by
  obtain ⟨hd,h5,_,data⟩ := eData he hp
  have inc (k) (hk : 2 ≤ k) : val 5 n (k+1)=val 5 n k+s := by
    obtain ⟨i,rfl⟩ : ∃ i,k=i+2 := ⟨k-2,by omega⟩
    exact (jump hs hc h5 hn hp hb _ (hd.trans (four_delta_even hn he i))).1
  constructor
  · intro h
    obtain ⟨ne,dv,tt⟩ := data h
    have e : mid n=1 ↔ ord n∣n := by
      refine ⟨dv,fun d => ?_⟩
      rw [← order_five hp,orderOf_dvd_iff_pow_eq_one,← Nat.cast_pow] at d
      have z := (ZMod.natCast_eq_natCast_iff (n^n) 1 5).mp (by simpa using d)
      rw [← (modT hn hp he).1,show tet n 2=n^n by simp [tet]]
      exact z
    have k : anchor n s=if ord n∣n then 2 else 3 := by simp [anchor,h,e]
    have v1 : val 5 n 1=0 := (z_raw hn (k:=1) (by rw [(modT hn hp he).1];simpa [tet] using ne)).1
    have v2 (q : ¬ord n∣n) : val 5 n 2=0 :=
      (z_raw hn (k:=2) (by rw [(modT hn hp he).1,(modT hn hp he).2 _ le_rfl,tt (mt e.mp q)];decide)).1
    have first : val 5 n (anchor n s)=s := by
      rw [k]
      split
      next hdiv =>
        have g : ord n ∣ delta n 1 := by
          have m : ord n ∣ tet n 1 := by simpa [tet] using hdiv
          have m' : ord n ∣ tet n 2 := by
            rw [show tet n 2=n^n by simp [tet]]
            exact hdiv.trans (dvd_pow_self _ (by omega))
          exact Nat.dvd_sub m' m
        rw [(jump hs hc h5 hn hp hb 1 g).1,v1,zero_add]
      next q => rw [inc 2 le_rfl,v2 q,zero_add]
    refine ⟨k,?_,?_⟩
    · intro j hj hj'
      rw [k] at hj'
      by_cases d : ord n ∣ n
      · rw [ite_eq_left d] at hj'; rw [show j=1 by omega];exact v1
      · rw [ite_eq_right d] at hj'
        rcases (by omega : j=1 ∨ j=2) with rfl|rfl
        · exact v1
        · exact v2 d
    · intro j
      have := (pre hn he hp hs hc hb).2.1
      induction j with
      | zero => simpa using first
      | succ j ih => rw [← Nat.add_assoc,inc _ (by omega),ih,Nat.succ_mul (j+1)]
  · intro h
    have d : ord n=1 := by simp [ord,h]
    have w (j) : val 5 n j=(j+1)*s := by
      induction j with
      | zero =>
        rw [d,pow_one] at hb
        rw [val,delta_zero,Phase.val_exact (by decide : 1<5) (show n-1=5^s*c by omega) hc]
        simp
      | succ j ih =>
        rw [(jump hs hc h5 hn hp hb _ (by rw [d];exact one_dvd _)).1,ih,Nat.succ_mul (j+1)]
    have t : S n 1=min (padicValNat 2 n) (2*s) := by
      rw [S,ite_eq_right (by decide),st_eq,w 1,
        valstep_nonunit hn (by omega : 2∣n) 0,tet,one_mul]
    refine ⟨w,t,?_⟩
    simp only [anchor,h,ite_true,t,min_eq_right_iff,PhaseValuation.divIff (by omega : n≠0)]
end Decimal
