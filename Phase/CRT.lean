module

public import Phase.Active

@[expose] public section

namespace Phase
variable {r p a b h v : ℕ}

def proj (hp : p ∈ r.primeFactors) : ZMod r →+* ZMod p :=
  ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) _

theorem crt_ext (hr : 1 < r) (sf : Squarefree r) {x y : ZMod r}
    (H : ∀ p (hp : p ∈ r.primeFactors), proj hp x = proj hp y) : x = y := by
  let : NeZero r := ⟨by omega⟩
  wlog h : x.val ≤ y.val generalizing x y
  · exact (this (x := y) (y := x) (fun p hp => (H p hp).symm) (by omega)).symm
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ZMod.natCast_eq_natCast_iff,
    Nat.modEq_iff_dvd' h]
  apply sf_dvd sf
  intro p hp
  rw [← Nat.modEq_iff_dvd' h, ← ZMod.natCast_eq_natCast_iff]
  simpa only [map_natCast] using (show proj hp (x.val : ZMod r) = proj hp (y.val : ZMod r)
    by rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,H p hp])

noncomputable def crt (r : ℕ) (f : ∀ p : ℕ, ZMod p) : ZMod r :=
  ((Nat.chineseRemainderOfFinset (fun p => (f p).val) id r.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ hi _ hj hij => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr hij)).val : ℕ)

theorem proj_crt (hp : p ∈ r.primeFactors) (f : ∀ p : ℕ, ZMod p) :
    proj hp (crt r f) = f p := by
  let : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  unfold crt
  rw [map_natCast]
  apply Eq.trans _ (ZMod.natCast_zmod_val (f p))
  rw [ZMod.natCast_eq_natCast_iff]
  exact (Nat.chineseRemainderOfFinset (fun p => (f p).val) id r.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ hi _ hj hij => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr hij)).property p hp

theorem cf_ne (sf : Squarefree r) (hp : p ∈ r.primeFactors) :
    (↑(r/p) : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (cofactor sf hp)

theorem local_digit (_ha : 1 < a) (sf : Squarefree r) (hp : p ∈ r.primeFactors) (b : ℕ) :
    proj hp (digit r a b) =
      if W p a b = count r a b then -raw p (gap a b) * ((↑(r/p) : ZMod p)^count r a b)⁻¹
      else 0 := by
  have pr := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨pr⟩
  let s := count r a b
  let q := gap a b / r^s
  have hd : r^s ∣ gap a b := by
    unfold s count W
    split
    · simp
    · exact PhaseValuation.powerDivides
  have he : gap a b = p^s*((r/p)^s*q) := by
    rw [← mul_assoc,← mul_pow,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
    exact (Nat.mul_div_cancel' hd).symm
  rw [digit,map_neg,map_natCast]
  change -(q : ZMod p) = _
  split
  next h =>
    unfold W at h
    rw [raw,h,Nat.div_eq_of_eq_mul_right (show 0 < p^s by exact pow_pos pr.pos _) he,
      Nat.cast_mul,Nat.cast_pow]
    have hn := cf_ne sf hp
    change -(q : ZMod p) = -((↑(r/p) : ZMod p)^s * q) * ((↑(r/p) : ZMod p)^s)⁻¹
    field_simp
  next h =>
    have hn : p ∣ q := by
      by_contra hn
      exact h (val_exact pr.one_lt he (pr.not_dvd_mul (mt pr.dvd_of_dvd_pow (cofactor sf hp)) hn))
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hn,neg_zero]

theorem visible (ha : 1 < a) (sf : Squarefree r) (hp : p ∈ r.primeFactors) (b : ℕ) :
    proj hp (digit r a b) ≠ 0 ↔ W p a b = count r a b := by
  have pr := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨pr⟩
  rw [local_digit ha sf hp]
  split
  next h => exact iff_of_true (mul_ne_zero (neg_ne_zero.mpr (raw_ne pr.one_lt (gap_pos ha b)))
    (inv_ne_zero (pow_ne_zero _ (cf_ne sf hp)))) h
  next h => simp [h]

end Phase
