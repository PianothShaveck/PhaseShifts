module
public import Solution

/- Additional v5 lemmas, separate from the 25 December archive.
The lower bound follows the local argument credited in the manuscript to Camdon Ogle.
Independent Lean implementation using only the unified project and its dependencies. -/
@[expose] public section
namespace PhaseV5
open Phase
variable {p a r k : ℕ}

noncomputable def start (r a : ℕ) : ℕ := by
  classical
  exact if e : ∃ h v, Anchor r a h v then Classical.choose e else 0

theorem dataAt (hr : 1 < r) (sf : Squarefree r) (ha : 1 < a) (hn : ¬r ∣ a) :
    ∃ v, Slowest r a v ∧ Anchor r a (start r a) v ∧ speed r a (start r a) = v := by
  classical
  obtain ⟨v,V⟩ := slowest_exists ha sf hn
  obtain ⟨h,H⟩ := anchor_exists ha hr sf V
  have E : ∃ h v, Anchor r a h v := ⟨h,v,H⟩
  obtain ⟨w,W⟩ := Classical.choose_spec E
  have he : start r a = h := by rw [start,dite_eq_left E]; exact (W.unique H).1
  rw [he]
  exact ⟨v,V,H,H.2.1 h le_rfl⟩

def expAt (p : ℕ) := if p = 2 then 2 else p-1
def extra (p : ℕ) := if p = 2 then 1 else 0

theorem common_power (hp : p.Prime) (ha : 1 < a) (hu : ¬p ∣ a) :
    padicValNat p (a^expAt p-1) = slope p a + extra p := by
  by_cases ho : p = 2
  · subst p
    have := (stride_data ha Nat.prime_two hu).2.1
    have he := (binary_data ha hu).1
    simp only [expAt,extra,ite_true]
    omega
  let d := orderOf (a : ZMod p)
  have he : stride p a = d := ite_eq_right ho
  have hd : 0 < d := he ▸ (stride_data ha hp hu).1
  have hdd : d ∣ p-1 := by
    rw [show d = orderOf (a : ZMod p) from rfl,orderOf_dvd_iff_pow_eq_one,← sub_test ha,
      ← Nat.totient_prime hp,← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))]
    exact (Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hu).symm).symm
  obtain ⟨m,hm⟩ := hdd
  have := hp.one_lt
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hm; omega)
  have hmn : ¬p ∣ m := by
    intro h
    have e : p ∣ p-1 := hm.symm ▸ dvd_mul_of_dvd_right h d
    have := Nat.le_of_dvd (by omega : 0 < p-1) e
    omega
  have hdx : p ∣ a^d-1 := (sub_test ha d).mpr (pow_orderOf_eq_one _)
  have e := (lifting hp (one_lt_pow₀ ha hd.ne') hm0 hdx (fun h => (ho h).elim)).1
  simp only [expAt,extra,ite_eq_right ho,hm,pow_mul,e,PhaseValuation.zero hmn,
    (odd_data ha hp hu ho).1,Nat.add_zero]
  rfl

theorem test_power (hp : p.Prime) (ha : 1 < a) (hu : ¬p ∣ a) :
    k ≤ slope p a ↔ 1 ≡ a^expAt p [MOD p^(k+extra p)] := by
  let : Fact p.Prime := ⟨hp⟩
  have he : 0 < expAt p := by have := hp.one_lt; unfold expAt; split <;> omega
  have hx : 1 < a^expAt p := one_lt_pow₀ ha he.ne'
  rw [Nat.modEq_iff_dvd' hx.le,PhaseValuation.divIff (by omega : a^expAt p-1 ≠ 0),
    common_power hp ha hu]
  omega

theorem product_power {n e : ℕ} (ha : 0 < a)
    (H : ∀ q ∈ a.primeFactors, 1 ≡ q^e [MOD n]) : 1 ≡ a^e [MOD n] := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : a = 1
    · rw [h,one_pow]
    have hq := Nat.minFac_prime h
    have hd := Nat.minFac_dvd a
    have hq' := H a.minFac (Nat.mem_primeFactors.mpr ⟨hq,hd,ha.ne'⟩)
    have hc := Nat.div_mul_cancel hd
    have hu : 0 < a / a.minFac := Nat.div_pos (Nat.le_of_dvd ha hd) hq.pos
    have hh := ih (a/a.minFac) (Nat.div_lt_self ha hq.one_lt) hu (by
      intro q hmem
      obtain ⟨hq1,hq2,_⟩ := Nat.mem_primeFactors.mp hmem
      exact H q (Nat.mem_primeFactors.mpr ⟨hq1,hq2.trans (Nat.div_dvd_of_dvd hd),ha.ne'⟩))
    simpa only [one_mul,← mul_pow,hc] using hh.mul hq'

theorem multiplicative_bound (hr : 1 < r) (hc : ¬r.Prime) (sf : Squarefree r)
    (ha : 1 < a) (hn : ¬r ∣ a) :
    ∃ q ∈ a.primeFactors,
      (∀ t ∈ a.primeFactors, speed r q (start r q) ≤ speed r t (start r t)) ∧
      speed r q (start r q) ≤ speed r a (start r a) := by
  have H (q : ℕ) (hq : q ∈ a.primeFactors) : 1 < q ∧ ¬r ∣ q := by
    have h := Nat.prime_of_mem_primeFactors hq
    refine ⟨h.one_lt,fun e => ?_⟩
    rcases (Nat.dvd_prime h).mp e with e|e
    · omega
    · exact hc (e.symm ▸ h)
  have ne : a.primeFactors.Nonempty :=
    ⟨a.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ha.ne',Nat.minFac_dvd _,by omega⟩⟩
  obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image a.primeFactors
    (fun t => speed r t (start r t)) ne
  refine ⟨q,hq,hmin,?_⟩
  obtain ⟨v,V,_,hv⟩ := dataAt hr sf ha hn
  obtain ⟨u,_,_,hu⟩ := dataAt hr sf (H q hq).1 (H q hq).2
  obtain ⟨p,hp,hnp,he⟩ := V.eq
  have pp := Nat.prime_of_mem_primeFactors hp
  rw [hu,hv,← he,Int.ofNat_le]
  apply (test_power pp ha hnp).mpr
  apply product_power (by omega)
  intro t ht
  have ht' : ¬ p ∣ t := fun e => hnp (e.trans (Nat.dvd_of_mem_primeFactors ht))
  obtain ⟨w,W,_,hw⟩ := dataAt hr sf (H t ht).1 (H t ht).2
  apply (test_power pp (H t ht).1 ht').mp
  have hw' := W.lower p hp ht'
  have hu' : speed r q (start r q) ≤ speed r t (start r t) := hmin t ht
  omega
variable {h v : ℕ}

theorem components (ha : 1 < a) (sf : Squarefree r) (hp : p ∈ r.primeFactors) :
    proj hp (multiplier r a h v) ≠ 0 ↔ Active r a h p := by
  classical
  rw [multiplier,proj_crt]
  refine ⟨fun ne => ?_,fun H => factor_ne ha sf hp H _⟩
  by_contra e
  exact ne (by simp [factor,e])

theorem multiplier_nonzero (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r)
    (hn : ¬r ∣ a) (V : Slowest r a v) (H : Anchor r a h v) :
    multiplier r a h v ≠ 0 := by
  obtain ⟨p,hp,A⟩ := active_exists ha hr sf hn V H
  intro e
  exact ((components (h:=h) (v:=v) ha sf hp).mpr A) (by rw [e,map_zero])

open Decimal
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem four_iff (ha : Dom a) (H : FirstStable a h) (w : Word) :
    pack (fun i => phaseDigit a (h+i)) = w ↔ APS a w := by
  obtain ⟨u,U,_⟩ := unique_word ha
  have E := (packed U ((decimal_exact u).mp ⟨a,ha,U⟩) H).1
  exact ⟨fun hw => (E.symm.trans hw) ▸ U,
    fun W => (packed W ((decimal_exact w).mp ⟨a,ha,W⟩) H).1⟩

theorem code_iff (ha : Dom a) (H : FirstStable a h) {w : Word} (hw : w ∈ W21) :
    let f := fun i => phaseDigit a (h+i)
    compressDigits (f 0) (f 1) (f 2) (f 3) = code w ↔ APS a w := by
  have I : ∀ u ∈ W21, ∀ t ∈ W21, code u = code t → u = t := by decide +kernel
  obtain ⟨u,U,_⟩ := unique_word ha
  have hu := (decimal_exact u).mp ⟨a,ha,U⟩
  exact ⟨fun e => (I u hu w hw ((packed U hu H).2.symm.trans e)) ▸ U,
    fun W => (packed W hw H).2⟩

/-- Zero is a sentinel for the undefined ratio of [5] only. -/
def ratios : List (Word × ℕ) :=
  [([2],1),([4],1),([6],1),([8],1),([2,8],4),([8,2],4),([4,6],4),([6,4],4),
   ([2,4,8,6],2),([6,2,4,8],2),([4,8,6,2],2),([8,6,2,4],2),
   ([4,2,6,8],3),([8,4,2,6],3),([6,8,4,2],3),([2,6,8,4],3),
   ([5],0),([9],1),([3,9,7,1],3),([7,9,3,1],2),([1,9],4)]

theorem ratio_rows :
    (ratios.map Prod.fst).Nodup ∧ (∀ w ∈ W21, w ∈ ratios.map Prod.fst) ∧
    ∀ t ∈ ratios, t.1 ∈ W21 ∧ t.1.length ∣ 4 ∧ (t.2=0 ↔ t.1=[5]) ∧
      ∀ i : Fin 4,
       ((readAt t.1 i : ZMod 5) = 0 ↔ t.2 = 0) ∧
       (t.2 ≠ 0 → (readAt t.1 (i.val+1) : ZMod 5) / readAt t.1 i = t.2) := by
  decide +kernel

theorem tail_ratios {w : Word} {m : ℕ} (ht : (w,m) ∈ ratios) (ha : APS a w)
    (H : FirstStable a h) (i : ℕ) :
    ((phaseDigit a (h+i) : ZMod 5) = 0 ↔ m = 0) ∧
    (m ≠ 0 → (phaseDigit a (h+i+1) : ZMod 5) / phaseDigit a (h+i) = m) := by
  obtain ⟨_,hd,_,E⟩ := ratio_rows.2.2 _ ht
  change w.length ∣ 4 at hd
  have Q := E ⟨i%4,Nat.mod_lt _ (by decide)⟩
  have R : ∀ j, phaseDigit a (h+j) = readAt w j := (Section7.spell_at H ha).2.1
  rw [Nat.add_assoc,R,R]
  have e : readAt w (i%4) = readAt w i := by simp only [readAt,Nat.mod_mod_of_dvd _ hd]
  have f : readAt w (i%4+1) = readAt w (i+1) := by
    unfold readAt
    rw [Nat.add_mod (i%4),Nat.mod_mod_of_dvd _ hd,← Nat.add_mod]
  simpa only [e,f] using Q

def column (r a b k : ℕ) : ZMod r :=
  ((tower a b / r^(count r a b + k - 1) : ℕ) : ZMod r) -
  ((tower a (b+1) / r^(count r a b + k - 1) : ℕ) : ZMod r)

theorem column_one (ha : 1 < a) (hr : 1 < r) {b} (hb : 0 < b) :
    column r a b 1 = digit r a b := by
  simpa [column] using (digit_diff ha hr hb).symm

theorem borrow :
    Anchor 10 3 2 1 ∧ count 10 3 2 = 1 ∧ tower 3 2 = 27 ∧ tower 3 3 % 1000 = 987 ∧
    tower 3 2 / 100 % 10 = 0 ∧ tower 3 3 / 100 % 10 = 9 ∧
    column 10 3 2 2 = 1 ∧ (((tower 3 2 : ℤ) - tower 3 3) / 10) % 100 = 4 ∧
    column 10 3 2 14 = 0 := by
  have hc : count 10 3 2 = 1 := (decimal_count (by decide : 1 < 3) 2).trans
    (Section7.counts_three 1)
  refine ⟨(decimal_anchor (by decide)).mpr Section7.start_three,hc,?_⟩
  unfold column
  rw [hc]
  decide +kernel
/-- Eventual periods of the actual column sequence, restricted to b ≥ h. -/
def colPeriod (r a h k d : ℕ) :=
  ∃ N ≥ h, ∀ b ≥ N, column r a (b+d) k = column r a b k

def colLeast (r a h k d : ℕ) := 0 < d ∧ colPeriod r a h k d ∧
  ∀ n : ℕ, 0 < n → colPeriod r a h k n → d ≤ n

theorem col_iff (hr : 1 < r) (ha : 1 < a) (hh : 0 < h) (d : ℕ) :
    colPeriod r a h 1 d ↔ Phase.Eventually r a d := by
  constructor
  · rintro ⟨N,hN,H⟩
    refine ⟨N,by omega,fun b hb => ?_⟩
    rw [← column_one ha hr (by omega : 0 < b+d),← column_one ha hr (by omega : 0 < b)]
    exact H b hb
  · rintro ⟨N,hN,H⟩
    refine ⟨max h N,le_max_left _ _,fun b hb => ?_⟩
    rw [column_one ha hr (by omega : 0 < b+d),column_one ha hr (by omega : 0 < b)]
    exact H b (by omega)

theorem col_min_iff (hr : 1 < r) (ha : 1 < a) (hh : 0 < h) (d : ℕ) :
    colLeast r a h 1 d ↔ LeastPeriod r a d := by
  simp only [colLeast,LeastPeriod,col_iff hr ha hh]

open ArithmeticFunction
def attainable (r d : ℕ) := ∃ a : ℕ, 1 < a ∧ ¬r ∣ a ∧ colLeast r a (start r a) 1 d

theorem col_spectrum (hr : 1 < r) (sf : Squarefree r) (d : ℕ) :
    attainable r d ↔ d ∣ carmichael r := by
  rw [← spectrum hr sf d]
  unfold attainable
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  apply and_congr_right
  intro hn
  obtain ⟨_,_,H,_⟩ := dataAt hr sf ha hn
  exact col_min_iff hr ha H.1 d

theorem col_extrema (hr : 1 < r) (sf : Squarefree r) :
    attainable r 1 ∧ attainable r (carmichael r) ∧
    ∀ d, attainable r d → 1 ≤ d ∧ d ≤ carmichael r := by
  have E := (col_spectrum hr sf (carmichael r)).mpr dvd_rfl
  refine ⟨(col_spectrum hr sf 1).mpr (one_dvd _),E,?_⟩
  obtain ⟨_,_,_,hc,_⟩ := E
  intro d hd
  have e := (col_spectrum hr sf d).mp hd
  obtain ⟨_,_,_,h,_⟩ := hd
  exact ⟨h,Nat.le_of_dvd hc e⟩

theorem col_all (hr : 1 < r) (sf : Squarefree r) (ha : 1 < a) (hn : ¬r ∣ a) :
    ∃ d, colLeast r a (start r a) 1 d := by
  obtain ⟨v,V,H,_⟩ := dataAt hr sf ha hn
  exact ⟨_,(col_min_iff hr ha H.1 _).mpr (period_least ha hr sf hn V H)⟩

theorem table_v5 :
    ∀ t ∈ witnesses, let a := t.1; let h := t.2.1; let w := t.2.2.1;
      FirstAt (fun n => n%2=a%2) a w ∧ FirstStable a h ∧
      ∃ m, (w,m) ∈ ratios ∧ ∀ i,
        ((phaseDigit a (h+i) : ZMod 5) = 0 ↔ m = 0) ∧
        (m ≠ 0 → (phaseDigit a (h+i+1) : ZMod 5) / phaseDigit a (h+i) = m) := by
  rintro ⟨a,h,w,z⟩ ht
  obtain ⟨F,H,_⟩ := table_one.2.2.2.2.2.2.2 _ ht
  have hw : w ∈ W21 := (table_one.2.2.2.2.2.1 w).mpr ⟨_,ht,rfl⟩
  obtain ⟨⟨w',m⟩,hm,e⟩ := List.mem_map.mp (ratio_rows.2.1 w hw)
  change w' = w at e
  subst w'
  exact ⟨F,H,m,hm,tail_ratios hm F.2.2.1 H⟩
/-- Read from any later offset. The initial word is kept ordered. -/
theorem every_offset (ha : Dom a) (H : FirstStable a h) {w : Word} (U : APS a w)
    (j : ℕ) :
    (∀ i, phaseDigit a (h+j+i) = readAt w (j+i)) ∧
    Decimal.Period (fun i => phaseDigit a (h+j+i)) w.length ∧
    ∀ d, 0 < d → Decimal.Period (fun i => phaseDigit a (h+j+i)) d → w.length ≤ d := by
  obtain ⟨P,L⟩ := decimal_cycle ha.1 H U
  have pos := H.pos
  have E := decimal_period ha.1 (by omega : 0 < h+j)
  refine ⟨fun i => ?_,(E _).mp (fun b hb => P b (by omega)),fun d hd D => ?_⟩
  · rw [Nat.add_assoc]
    exact (Section7.spell_at H U).2.1 _
  · exact L.2.2 d hd ⟨h+j,by omega,(E d).mpr D⟩

theorem even_components (hn : 2 ≤ a) (he : a%2=0) (hp : ¬5∣a) {s c : ℕ}
    (hs : 0<s) (hc : ¬5∣c) (hb : a^ord a=1+5^s*c) :
    let b := anchor a s
    let m := mu (ord a) s c
    Anchor 10 a b s ∧ (tower a b : ZMod 5) = 1 ∧
    Active 10 a b 5 ∧ ¬Active 10 a b 2 ∧
    factor 10 a b s 5 = m ∧ factor 10 a b s 2 = 0 ∧
    (phaseDigit a (b+1) : ZMod 5) / phaseDigit a b = factor 10 a b s 5 := by
  classical
  obtain ⟨_,hh,_,_⟩ := pre hn he hp hs hc hb
  obtain ⟨_,_,_,hm,H,_⟩ := even_parameters hn he hp hs hc hb
  let b := anchor a s
  change 2 ≤ b at hh
  have T : (tower a b : ZMod 5) = 1 := by
    rw [decimal_tower]
    apply cast1
    rcases (show b=2 ∨ 3≤b by omega) with e|e
    · rw [e,(modT hn hp he).1]
      by_cases h : a%5=1
      · simp [mid,h]
      by_contra x
      simp [b,anchor,h,x] at e
    · exact (modT hn hp he).2 b e
  have A : Active 10 a b 5 := by
    refine ⟨hp,?_⟩
    rw [decimal_count hn,S,ite_eq_right (by omega : b≠0),st_eq,
      min_eq_right (domination hn he hp b hh).le,W,gap,decimal_tower,decimal_tower]
    rfl
  have D : ¬Active 10 a b 2 := fun q => q.1 (Nat.dvd_of_mod_eq_zero he)
  have E : factor 10 a b s 5 = mu (ord a) s c := by
    rw [factor,ite_eq_left A,T,one_mul,hm]
    rfl
  exact ⟨H,T,A,D,E,by rw [factor,ite_eq_right D],(Decimal.multiplier hn he hp hs hc hb).trans E.symm⟩
end PhaseV5
