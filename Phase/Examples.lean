module
public import Phase.Link
public import Phase.Forecast

@[expose] public section

namespace Decimal
open Section7
set_option maxHeartbeats 3000000

theorem five_counts :
    [S 5 1,S 5 2,S 5 3,S 5 4,S 5 5]=[1,5,8,10,12] ∧
    FirstStable 5 4 ∧ Stable 5 4 2 := by
  have two (b) : val 2 5 b=2+b*2 := by
    rw [(odd2 (by decide : 2≤5) (by decide)).2.2,show start2 5=2 by decide +kernel,
      show s2 5=2 by decide +kernel]
  have five (b) : val 5 5 (b+1)=tet 5 b := by
    rw [valstep_nonunit (by decide : 2≤5) (by decide),PhaseValuation.self (by decide : 1<5)]
    simp
  have t (b) (hb : 3≤b) : S 5 b=2+b*2 := by
    have le : 2+b*2 ≤ val 5 5 b := by
      induction b,hb using Nat.le_induction with
      | base => rw [five 2]; decide
      | succ b hb ih =>
        have := nonunit_double (by decide : 2≤5) (by decide : 5∣5) b (by omega)
        omega
    rw [S,ite_eq_right (by omega),st_eq,two,min_eq_left le]
  have c1 : S 5 1=1 := by decide +kernel
  have c2 : S 5 2=5 := by
    have eq (b) : S 5 (b+1) = min (2+(b+1)*2) (tet 5 b) := by
      rw [S,ite_eq_right (by omega),st_eq,two,five]
    rw [eq 1];decide
  have st : Stable 5 4 2 := by
    refine ⟨by decide,fun k hk => ?_⟩
    rw [t _ (by omega),t _ (by omega)]; omega
  refine ⟨by rw [c1,c2,t 3 le_rfl,t 4 (by decide),t 5 (by decide)],first_of st ?_,st⟩
  intro k hk
  obtain rfl : k=2 := by omega
  rw [t _ (by decide),c2];decide

theorem sample_values (b : ℕ) (hb : 1≤b) :
    (val 2 7 b,val 5 7 b)=(1+3*b,2*(b-1)) ∧
    (val 2 77 b,val 5 77 b)=(2+2*b,b) := by
  have aux (a : ℕ) (ha : 2≤a) (ho : a%2=1) (hp : ¬5∣a) (k) :
      val 5 a (k+1)=val 5 a 1+k*s5 a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [(next5 ha hp (k+1) (four_delta_odd ha ho k)).1,ih,Nat.succ_mul,Nat.add_assoc]
  obtain ⟨k,rfl⟩ : ∃ k,b=k+1 := ⟨b-1,by omega⟩
  rw [(odd2 (by decide : 2≤7) (by decide)).2.2,(odd2 (by decide : 2≤77) (by decide)).2.2,
    aux 7 (by decide) (by decide) (by decide),aux 77 (by decide) (by decide) (by decide),
    show start2 7=1 by decide +kernel,show s2 7=3 by decide +kernel,
    show start2 77=2 by decide +kernel,show s2 77=2 by decide +kernel,
    show val 5 7 1=0 by decide +kernel,show val 5 77 1=1 by decide +kernel,
    show s5 7=2 by decide +kernel,show s5 77=1 by decide +kernel]
  simp only [Prod.mk.injEq];omega

theorem extend_word {a : ℕ} {u w : Word} (sp : Spells (fun i => phaseDigit a (2+i)) w)
    (len : u.length=4 ∧ w.length=4)
    (e : phaseDigit a 1=readAt u 0) (rot : ∀ i : Fin 4, readAt w i.val=readAt u (i.val+1)) :
    Spells (fun i => phaseDigit a (1+i)) u := by
  refine ⟨by omega,?_,?_⟩
  · intro j
    cases j with
    | zero => exact e
    | succ i =>
      change phaseDigit a (1+(i+1))=_
      rw [show 1+(i+1)=2+i by omega,show phaseDigit a (2+i)=_ from sp.2.1 i]
      have h := rot ⟨i%4,by omega⟩
      have em : (i%4+1)%4=(i+1)%4 := (Nat.mod_modEq i 4).add_right 1
      simpa only [readAt,len.1,len.2,Nat.mod_mod,em] using h
  · intro p hp hper
    rw [len.1,← len.2]
    apply sp.2.2 p hp
    intro j
    have hh := hper (j+1)
    change phaseDigit a (1+(j+1+p))=phaseDigit a (1+(j+1)) at hh
    rw [show 1+(j+1+p)=2+(j+p) by omega,show 1+(j+1)=2+j by omega] at hh
    exact hh

theorem threeHundredOne :
    S 301 0=0 ∧ (∀ k, S 301 (k+1)=4+k*2) ∧ FirstStable 301 2 ∧ Stable 301 2 2 ∧
    APS 301 [3,9,7,1] ∧
    [phaseDigit 301 1,phaseDigit 301 2,phaseDigit 301 3,phaseDigit 301 4,phaseDigit 301 5]=[1,3,9,7,1] ∧
    stableDigits 301 0=2 ∧ RawStable 301 1 2 ∧ Spells (fun i => phaseDigit 301 (1+i)) [1,3,9,7] := by
  have cnt := odd_counts (a:=301) (r:=4) (v:=2) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have st := start_two (a:=301) (v:=2) (fun k => by rw [cnt,cnt,Nat.succ_mul,Nat.add_assoc])
    (by rw [cnt 0];decide)
  have hw : APS 301 [3,9,7,1] :=
    (order_all.2.2.2 (301,[3,9,7,1]) (by decide +kernel)).2.2.1
  have h0 : stableDigits 301 0=2 := by decide +kernel
  have sp := spell_at st.1 hw
  have e : phaseDigit 301 1=1 := by decide +kernel
  refine ⟨rfl,cnt,st.1,st.2,hw,?_,h0,⟨by decide,?_⟩,
    extend_word sp (by decide) e (by decide +kernel)⟩
  · rw [e,show phaseDigit 301 2=3 from sp.2.1 0,show phaseDigit 301 3=9 from sp.2.1 1,
      show phaseDigit 301 4=7 from sp.2.1 2,show phaseDigit 301 5=1 from sp.2.1 3]
  · have c (k) : stableDigits 301 (k+1)=4+k*2 := cnt k
    rintro (_|k) _
    · rw [c,h0]
    · rw [c,c,Nat.succ_mul,Nat.add_assoc]

theorem four_cycle :
    tet 4 2=256 ∧ S 4 2=1 ∧ phaseDigit 4 2=6 ∧ FirstStable 4 2 ∧
    APS 4 [6,2,4,8] ∧ Spells (fun i => phaseDigit 4 (1+i)) [8,6,2,4] := by
  have hw : APS 4 [6,2,4,8] := initial_correct 4 (by unfold Dom;decide) (by decide)
  have sp := spell_at start_four.1 hw
  exact ⟨by decide,counts_four 1,sp.2.1 0,start_four.1,hw,
    extend_word sp (by decide) (by decide +kernel) (by decide +kernel)⟩
end Decimal

namespace Phase
theorem permanent_four (n : ℕ) (hn : 3≤n) :
    tower 4 n % 100=96 ∧ tower 4 n / 10 % 10=9 := by
  have H := (decimal_anchor (by decide : 1<4)).mpr Decimal.Section7.start_four
  have e := next_congr (by decide) (by decide) (by decide) H (b:=2) le_rfl hn
  rw [decimal_count (by decide),Decimal.Section7.counts_four 1] at e
  have t : tower 4 n % 100=96 := Eq.trans e (by decide +kernel)
  refine ⟨t,?_⟩
  rw [← Nat.mod_mul_right_div_self,show 10*10=100 by rfl,t]

theorem permanent_fifteen (n : ℕ) (hn : 2≤n) :
    tower 5 n % 225 = 200 ∧ tower 5 n / 15 % 15 = 13 := by
  have e := next_congr (by decide) (by decide) (by decide) Sentinel.anchor (b:=1) le_rfl hn
  rw [Sentinel.sentinel_data.2.2.2.2.2.1] at e
  have t : tower 5 n % 225=200 := Eq.trans e (by decide +kernel)
  refine ⟨t,?_⟩
  rw [← Nat.mod_mul_right_div_self,show 15*15=225 by rfl,t]
end Phase
