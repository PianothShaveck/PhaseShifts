module

public import Phase.Results

@[expose] public section

namespace Phase
variable {r a b p h v k : ℕ}

theorem gap_chain (ha : 1 < a) (b : ℕ) : gap a b ∣ gap a (b+1) := by
  have divpow {m n : ℕ} (h : m ∣ n) : a^m-1 ∣ a^n-1 := by
    obtain ⟨z,rfl⟩ := h
    rw [sub_test ha,pow_mul,(sub_test ha m).mp (dvd_refl _),one_pow]
  induction b with
  | zero =>
    rw [gap_step ha,gap0]
    apply dvd_mul_of_dvd_right
    simpa only [pow_one] using divpow (one_dvd (a-1))
  | succ b ih =>
    rw [gap_step ha (b+1),gap_step ha b]
    have hT : tower a (b+1) ∣ tower a (b+2) :=
      pow_dvd_pow a (grows ha b).le
    apply Nat.mul_dvd_mul hT
    apply divpow
    rwa [gap_step ha b] at ih

theorem shared_double (ha : 1 < a) (hp : p.Prime) (hd : p ∣ a) (hb : 0 < b) :
    2*W p a b ≤ W p a (b+1) := by
  cases b with
  | zero => omega
  | succ b =>
    rw [(shared ha hp hd b).1,(shared ha hp hd (b+1)).1]
    have hm : 2*tower a b ≤ tower a (b+1) := by
      rcases strict_power ha _ (tower_pos ha b) with h|⟨rfl,h⟩
      · exact h.le
      · rw [tower]
        have hp' := tower_pos ha b
        rcases (by omega : tower 2 b = 1 ∨ tower 2 b = 2) with e|e <;> rw [e] <;> decide
    rw [← mul_assoc,mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ hm

def Witness (r a v k : ℕ) :=
  ∃ p ∈ r.primeFactors, Active r a k p ∧ slope p a = v

theorem permanent_step (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r)
    (hv : Slowest r a v) (hb : 0 < b) (hs : v ≤ count r a b) (hw : Witness r a v b) :
    count r a (b+1) = count r a b + v ∧ Witness r a v (b+1) := by
  have step (p : ℕ) (hp : p ∈ r.primeFactors) (hu : ¬ p ∣ a) :
      W p a (b+1) = W p a b + slope p a := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have hd := (val_pos ha pr b).mp (hv.pos.trans_le (hs.trans (count_le ha hp b)))
    exact (unit_step ha pr hu (hd.trans (gap_chain ha b))).1
  have low : count r a b + v ≤ count r a (b+1) := by
    apply le_count ha hr sf (by omega)
    intro p hp
    have ht := count_le ha hp b
    by_cases hd : p ∣ a
    · have := shared_double ha (Nat.prime_of_mem_primeFactors hp) hd hb
      omega
    · rw [step p hp hd]
      exact Nat.add_le_add ht (hv.lower p hp hd)
  obtain ⟨p,hp,hi,he⟩ := hw
  have eq := step p hp hi.1
  rw [hi.2,he] at eq
  have := count_le ha hp (b+1)
  exact ⟨by omega,p,hp,⟨hi.1,by omega⟩,he⟩

/-- The first success of this two-part test is exactly the least speed anchor. -/
theorem first_iff (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hk : 0 < k) :
    h ≤ k ↔ speed r a k = v ∧ Witness r a v k := by
  constructor
  · intro he
    obtain ⟨p,hp,hi⟩ := active_exists ha hr sf hn hv H
    exact ⟨H.2.1 k he,p,hp,⟨hi.1,(tied_iff ha hv H hp hi.1 he).mpr hi.2⟩,
      (tied_slope ha hv H hp hi.1 le_rfl hi.2).1⟩
  · rintro ⟨he,hw⟩
    apply H.2.2 _ hk
    intro b hb
    suffices speed r a b = v ∧ Witness r a v b from this.1
    induction b,hb using Nat.le_induction with
    | base => exact ⟨he,hw⟩
    | succ i hi ih =>
      have h := ih.1
      unfold speed at h
      obtain ⟨eq,h'⟩ := permanent_step ha hr sf hv (b := i) (by omega) (by omega) ih.2
      refine ⟨?_,h'⟩
      rw [speed,Nat.add_sub_cancel,eq]
      omega

/-- No slope or valuation data beyond the known speed and the observed digit. -/
theorem first_product (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hk : 0 < k) :
    h ≤ k ↔ speed r a k = v ∧ (a : ZMod r) * digit r a k ≠ 0 := by
  rw [first_iff ha hr sf hn hv H hk]
  constructor
  · rintro ⟨he,p,hp,hi,_⟩
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    refine ⟨he, fun hz => ?_⟩
    have eq := congrArg (proj hp) hz
    rw [map_mul,map_natCast,map_zero] at eq
    exact (mul_ne_zero (mt (ZMod.natCast_eq_zero_iff _ _).mp hi.1)
      ((visible ha sf hp k).mpr hi.2)) eq
  · rintro ⟨he,hz⟩
    refine ⟨he,?_⟩
    by_contra hw
    apply hz
    apply crt_ext hr sf
    intro p hp
    rw [map_mul,map_natCast,map_zero]
    by_cases hd : p ∣ a
    · rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul]
    by_cases hi : W p a k = count r a k
    · exfalso
      apply hw
      refine ⟨p,hp,⟨hd,hi⟩,?_⟩
      cases k with
      | zero => omega
      | succ k =>
        rw [speed,Nat.add_sub_cancel] at he
        have := hv.pos
        have pr := Nat.prime_of_mem_primeFactors hp
        have ht := (val_pos ha pr (k+1)).mp (by omega)
        have := (unit_step ha pr hd ht).1
        have := count_le ha hp k
        have := hv.lower p hp hd
        omega
    · rw [not_ne_iff.mp (mt (visible ha sf hp k).mp hi),mul_zero]

theorem sharp_anchor (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (hk : 0 < k) :
    Anchor r a k v ↔ speed r a k = v ∧ (a : ZMod r) * digit r a k ≠ 0 ∧
      (k = 1 ∨ speed r a (k-1) ≠ v) := by
  obtain ⟨h,H⟩ := anchor_exists ha hr sf hv
  have test := first_product ha hr sf hn hv H hk
  constructor
  · intro Hk
    have e := (H.unique Hk).1
    obtain ⟨h1,h2⟩ := test.mp e.le
    refine ⟨h1,h2,?_⟩
    by_contra! hbad
    have := Hk.2.2 (k-1) (by omega) (fun b hb =>
      if ht : k ≤ b then Hk.2.1 b ht else by rw [show b=k-1 by omega]; exact hbad.2)
    omega
  · rintro ⟨h1,h2,h3⟩
    have e := test.mpr ⟨h1,h2⟩
    have hh := H.1
    have eq : h = k := by
      by_contra! ne
      exact h3.resolve_left (by omega) (H.2.1 (k-1) (by omega))
    exact eq ▸ H

end Phase
