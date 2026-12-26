module
public import Phase.FalseHit
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Filter Topology Finset
namespace Phase
noncomputable section

def visits (g : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, g i

/-- After an arbitrary prefix, one cycle has total mass Lq. -/
theorem prefix_average {g : ℕ → ℝ} {t L : ℕ} (hL : 0<L) (q : ℝ)
    (per : ∀ i ≥ t, g (i+L)=g i)
    (mass : (∑ i ∈ range L, g (t+i)) = L*q) :
    Tendsto (fun n => visits g n / n) atTop (𝓝 q) := by
  let D (n : ℕ) := visits g n - n*q
  have E (n) (hn : t ≤ n) : visits g (n+L) = visits g n + L*q := by
    induction n,hn using Nat.le_induction with
    | base => rw [visits,sum_range_add,mass]; rfl
    | succ n hn ih =>
      rw [show n+1+L=n+L+1 by omega,visits,sum_range_succ,per n hn]
      change visits g (n+L)+_ = _
      rw [ih,visits,visits,sum_range_succ]
      ring
  let C := ∑ i ∈ range (t+L), |D i|
  have bound (n) : |D n| ≤ C := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h : n < t+L
      · exact single_le_sum (f:=fun i => |D i|) (fun _ _ => abs_nonneg _) (mem_range.mpr h)
      have e : D n = D (n-L) := by
        have hn := E (n-L) (by omega)
        rw [Nat.sub_add_cancel (by omega : L≤n)] at hn
        unfold D
        rw [hn,Nat.cast_sub (by omega : L≤n)]
        ring
      rw [e]; exact ih _ (by omega)
  have h := tendsto_const_div_atTop_nhds_zero_nat C
  have lim : Tendsto (fun n : ℕ => D n / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show
      Tendsto (fun n : ℕ => -C / n) atTop (𝓝 0) from tendsto_const_div_atTop_nhds_zero_nat _) h
    · exact Filter.Eventually.of_forall fun n => div_le_div_of_nonneg_right (abs_le.mp (bound n)).1 (by positivity)
    · exact Filter.Eventually.of_forall fun n => div_le_div_of_nonneg_right (abs_le.mp (bound n)).2 (by positivity)
  have add := lim.add (tendsto_const_nhds (x:=q))
  rw [zero_add] at add
  apply add.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold D
  rw [sub_div,mul_comm (n:ℝ),mul_div_cancel_right₀ _ (by positivity),sub_add_cancel]

variable {r a b h v k L len : ℕ}

def block (r a len start : ℕ) : Fin len → ZMod r := fun j => digit r a (start+j.val)

def wordsAt (r a len k L : ℕ) : Finset (Fin len → ZMod r) := by
  classical
  exact (range L).image fun i => block r a len (k+i)

def sampleBlock (a start : ℕ) (w : Fin len → ZMod r) (i : ℕ) : ℝ := by
  classical
  exact if block r a len (start+i) = w then 1 else 0

def massAt (r a len k L : ℕ) (w : Fin len → ZMod r) : ℝ := by
  classical
  exact if w ∈ wordsAt r a len k L then (L:ℝ)⁻¹ else 0

def entropy (r a len k L : ℕ) : ℝ :=
  ∑ w ∈ wordsAt r a len k L,
    -(massAt r a len k L w) * Real.logb ((2 : ℕ) : ℝ) (massAt r a len k L w)

def CycleAt (r a k L : ℕ) :=
  0<L ∧ From r a k L ∧ ∀ i < L, ∀ j < L, digit r a (k+i)=digit r a (k+j) → i=j

theorem cycle_from (ha : 1<a) (hr : 1<r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hk : h ≤ k) (hc : h<k ∨ Clean r a h) :
    CycleAt r a k (period r a h v) := by
  let L := period r a h v
  have P (i j) (hi : i<L) (hj : j<L) (le : i≤j)
      (e : digit r a (k+i)=digit r a (k+j)) : i=j := by
    have d : L ∣ j-i := necessary ha hr sf hn hv H (by omega : h≤k+i)
      (by rw [Nat.add_assoc,Nat.add_sub_of_le le,e])
    by_contra he
    have := Nat.le_of_dvd (by omega) d
    omega
  refine ⟨period_pos ha sf h v,?_,?_⟩
  · intro b hb
    exact sufficient ha hr sf hn hv H (hk.trans hb) (hc.imp_left (fun e => e.trans_le hb)) (dvd_refl _)
  · intro i hi j hj e
    rcases le_total i j with le|le
    · exact P i j hi hj le e
    · exact (P j i hj hi le e.symm).symm

theorem block_inj (C : CycleAt r a k L) (hl : 0<len) :
    Set.InjOn (fun i => block r a len (k+i)) (↑(range L) : Set ℕ) := by
  intro i hi j hj e
  have E := congrFun e ⟨0,hl⟩
  exact C.2.2 i (mem_range.mp hi) j (mem_range.mp hj) E

theorem block_card (C : CycleAt r a k L) (hl : 0<len) :
    (wordsAt r a len k L).card=L := by
  rw [wordsAt,card_image_of_injOn (block_inj C hl),card_range]

theorem block_support (C : CycleAt r a k L) (w : Fin len → ZMod r) :
    w ∈ wordsAt r a len k L ↔ ∃ n ≥ k, block r a len n=w := by
  classical
  rw [wordsAt,mem_image]
  constructor
  · rintro ⟨i,_,e⟩
    exact ⟨_,Nat.le_add_right k i,e⟩
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨j%L,mem_range.mpr (Nat.mod_lt _ C.1),?_⟩
    funext t
    have e := C.2.1.iter (show k ≤ k+j%L+t.val by omega) (j/L)
    have eq : k+j%L+t.val+j/L*L=k+j+t.val := by
      rw [mul_comm (j/L)]
      have := Nat.mod_add_div j L
      omega
    rw [eq] at e
    exact e.symm

theorem block_frequency (C : CycleAt r a k L) (hl : 0<len)
    (w : Fin len → ZMod r) (start : ℕ) :
    Tendsto (fun n => visits (sampleBlock a start w) n / n) atTop (𝓝 (massAt r a len k L w)) := by
  classical
  let g := sampleBlock a 0 w
  have per (i) (hi : k ≤ i) : g (i+L)=g i := by
    have E : block r a len (i+L) = block r a len i := by
      funext j
      unfold block
      rw [show i+L+j.val=i+j.val+L by omega,C.2.1 _ (by omega)]
    simp only [g,sampleBlock,zero_add,E]
  have mass (j) (hj : k≤j) : (∑ i ∈ range L, g (j+i))=L*massAt r a len k L w := by
    induction j,hj using Nat.le_induction with
    | base =>
      unfold massAt
      split
      next hw =>
        rw [mul_inv_cancel₀ (by exact_mod_cast C.1.ne')]
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        rw [sum_eq_single_of_mem i hi]
        · simp [g,sampleBlock]
        · intro j hj ne
          have e : block r a len (k+j) ≠ block r a len (k+i) :=
            fun eq => ne (block_inj C hl hj hi eq)
          simp [g,sampleBlock,e]
      next hw =>
        rw [mul_zero]
        apply sum_eq_zero
        intro i hi
        have ne : block r a len (k+i) ≠ w := fun e => hw (mem_image.mpr ⟨i,hi,e⟩)
        simp [g,sampleBlock,ne]
    | succ j hj ih =>
      have E := sum_range_succ' (fun i => g (j+i)) L
      rw [sum_range_succ,per _ hj,add_zero] at E
      refine Eq.trans ?_ ((add_right_cancel E.symm).trans ih)
      apply sum_congr rfl
      intro i _
      rw [show j+1+i=j+(i+1) by omega]
  apply prefix_average (t:=k) C.1
  · intro i hi
    have e := per (start+i) (by omega)
    simpa only [g,sampleBlock,zero_add,Nat.add_assoc] using e
  · simpa only [g,sampleBlock,zero_add,Nat.add_assoc] using mass (start+k) (by omega)

theorem block_entropy (C : CycleAt r a k L) (hl : 0<len) :
    entropy r a len k L = Real.logb 2 L := by
  classical
  have nl : (L:ℝ)≠0 := by exact_mod_cast C.1.ne'
  unfold entropy
  rw [sum_congr rfl (g:=fun _ => (L:ℝ)⁻¹ * Real.logb 2 L) (by
    intro w hw; simp only [massAt,ite_eq_left hw,Nat.cast_ofNat,Real.logb_inv,neg_mul_neg])]
  rw [sum_const,nsmul_eq_mul,block_card C hl,← mul_assoc,mul_inv_cancel₀ nl,one_mul]

theorem entropy_rate (C : CycleAt r a k L) :
    Tendsto (fun n => entropy r a n k L / (n:ℝ)) atTop (𝓝 0) := by
  apply (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 L)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [block_entropy C hn]
end
end Phase
