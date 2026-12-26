module
public import Phase.Table

@[expose] public section
namespace Decimal
set_option maxHeartbeats 2400000
variable {n s c : ℕ}

theorem order_five (hp : ¬5∣n) : orderOf (n:F)=ord n := by
  have E : ∀ i : Fin 5, i.val≠0 →
      (i.val:F)^ord i.val=1 ∧ ∀ j : Fin 4, j.val<ord i.val → 0<j.val → (i.val:F)^j.val≠1 :=
    by decide +kernel
  have e := E ⟨n%5,by omega⟩ (by dsimp;omega)
  have he : ord (n%5)=ord n := by simp [ord]
  dsimp only at e
  rw [he,← cast5] at e
  apply (orderOf_eq_iff (by unfold ord; split_ifs <;> decide : 0<ord n)).mpr
  exact ⟨e.1,fun j hj => e.2 ⟨j,by unfold ord at hj; split_ifs at hj <;> omega⟩ hj⟩

theorem even_parameters (hn : 2≤n) (he : n%2=0) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^ord n=1+5^s*c) :
    let h := anchor n s
    let m := mu (ord n) s c
    s<n ∧ Phase.slope 5 n=s ∧ Phase.coef 5 n=(c:F)/(ord n:F) ∧
    m=Phase.coef 5 n*((2:F)^s)⁻¹ ∧ Phase.Anchor 10 n h s ∧
    (phaseDigit n h:F)/m=ratio n s m ∧
    (∀ k ≥ h, Even (phaseDigit n k) ∧ (phaseDigit n (k+1):F)=(phaseDigit n k:F)*m) ∧
    (∀ w, APS n w → w.length=4 → (phaseDigit n h:F)/m≠4) := by
  obtain ⟨hd,h5,_,_⟩ := eData he hp
  obtain ⟨hf,hh,hz,hr⟩ := pre hn he hp hs hc hb
  have E (k) (hk : 2≤k) : S n k=val 5 n k := by
    rw [S,ite_eq_right (by omega),st_eq,min_eq_right (domination hn he hp k hk).le]
  have F5 (k) (hk : 2≤k) : (phaseDigit n k:F)=z n k := by
    rw [phase_z hn (domination hn he hp k hk)]
    exact (by decide +kernel : ∀ x : F, (digit x:F)=x) _
  have sEq : s5 n=s := by
    have d := four_delta_even hn he 0
    exact Nat.add_left_cancel ((next5 hn hp 2 d).1.symm.trans
      (jump hs hc h5 hn hp hb 2 (hd.trans d)).1)
  have st : Stable n (anchor n s) s := by
    obtain ⟨v,hv⟩ := hf.1
    let k := anchor n s
    have d : 4∣delta n k := by
      obtain ⟨i,ei⟩ : ∃ i,k=i+2 := ⟨k-2,by unfold k;omega⟩
      rw [ei]; exact four_delta_even hn he i
    have inc := hv.2 k (Nat.le_succ _)
    rw [E _ (by unfold k;omega),E k hh,(next5 hn hp k d).1,sEq] at inc
    exact (Nat.add_left_cancel inc).symm ▸ hv
  obtain ⟨sv,cv⟩ := Phase.odd_data hn (by decide : Nat.Prime 5) hp (by decide)
  have ec : n^ord n-1=5^s*c := by omega
  rw [order_five hp,Phase.val_exact (by decide) ec hc] at sv
  rw [order_five hp,Phase.raw_eq (by decide) ec hc,← div_eq_mul_inv] at cv
  have hm := mu_ne (s:=s) hc h5
  refine ⟨sEq ▸ bound5 hn,sv,cv,?_,(Phase.decimal_anchor hn).mpr ⟨hf,st⟩,?_,?_,?_⟩
  · rw [cv,mu,div_eq_mul_inv,div_eq_mul_inv,mul_inv];ring
  · rw [F5 _ hh,hz,mul_comm, mul_div_cancel_right₀ _ hm]
  · intro k hk
    have h := hh.trans hk
    rw [F5 _ (by omega),F5 _ h,hr k hk,phase_z hn (domination hn he hp k h)]
    exact ⟨Nat.even_iff.mpr ((by decide +kernel : ∀ x : F, digit x % 2=0) _),rfl⟩
  · intro w hw hl
    have L := (Section7.spell_at hf hw).2.1
    have e := multiplier hn he hp hs hc hb
    rw [← e,show phaseDigit n (anchor n s+1)=readAt w 1 from L 1,show phaseDigit n (anchor n s)=readAt w 0 from L 0]
    have w14 := (even_exact w).mp ⟨n,⟨hn,by omega⟩,Nat.even_iff.mpr he,hw⟩
    exact (by decide +kernel : ∀ t ∈ E14, t.length=4 →
      (readAt t 0:F)/((readAt t 1:F)/readAt t 0)≠4) w w14 hl

theorem two_origins :
    Phase.coef 5 4=4 ∧ Phase.coef 5 72=4 ∧
    Phase.Anchor 10 4 2 1 ∧ Phase.Anchor 10 72 2 1 ∧
    mu (ord 4) 1 3=2 ∧ mu (ord 72) 1 5374771=2 ∧
    (phaseDigit 4 2:F)/2=3 ∧ (phaseDigit 72 2:F)/2=1 ∧
    APS 4 [6,2,4,8] ∧ APS 72 [2,4,8,6] := by
  have H := even_parameters (n:=4) (s:=1) (c:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have J := even_parameters (n:=72) (s:=1) (c:=5374771) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h := H.2.2.2.2.2.1
  have j := J.2.2.2.2.2.1
  have u : mu (ord 4) 1 3=2 := by decide +kernel
  have v : mu (ord 72) 1 5374771=2 := by decide +kernel
  rw [u] at h
  rw [v] at j
  exact ⟨H.2.2.1.trans (by decide +kernel),J.2.2.1.trans (by decide +kernel),
    H.2.2.2.2.1,J.2.2.2.2.1,u,v,h.trans (by decide +kernel),j.trans (by decide +kernel),
    four_cycle.2.2.2.2.1,(order_even.2.2.2 (72,[2,4,8,6]) (by decide +kernel)).2.2.1⟩
end Decimal
