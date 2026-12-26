module
public import Phase.Heads

@[expose] public section
namespace Phase
noncomputable section

variable {p r k : ℕ} {z : ℤ}

theorem expo_le (hz : z≠0) (hp : p ∈ r.primeFactors) :
    expo r z ≤ expo p z := by
  apply (exp_iff (Nat.prime_of_mem_primeFactors hp).one_lt hz).mp
  have h : (p:ℤ) ∣ (r:ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  exact (pow_dvd_pow_of_dvd h _).trans (power_int r z)

theorem expo_min (hr : 1<r) (sf : Squarefree r) (hz : z≠0)
    (low : ∀ p ∈ r.primeFactors, k ≤ expo p z)
    (eq : ∃ p ∈ r.primeFactors, expo p z = k) : expo r z = k := by
  obtain ⟨p,hp,e⟩ := eq
  refine le_antisymm ((expo_le hz hp).trans_eq e) ?_
  apply (exp_iff hr hz).mp
  rw [← Int.natCast_pow,Int.natCast_dvd]
  apply sf_power sf
  intro q hq
  exact (PhaseValuation.divGeneral (Nat.prime_of_mem_primeFactors hq).ne_one
    (by omega : z.natAbs ≠ 0)).mpr (low q hq)

theorem signed_crt (sf : Squarefree r) (hp : p ∈ r.primeFactors) (hz : z≠0) :
    proj hp (leadZ r z) =
      if expo p z = expo r z then leadZ p z * ((↑(r/p):ZMod p)^expo r z)⁻¹ else 0 := by
  have pr := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨pr⟩
  let s := expo r z
  let q := z/(r:ℤ)^s
  let u := ((↑(r/p):ℤ)^s)*q
  have pp : (p:ℤ)≠0 := by exact_mod_cast pr.ne_zero
  have he : z=(p:ℤ)^s*u := by
    unfold u
    rw [← mul_assoc,← mul_pow,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
    exact (Int.mul_ediv_cancel' (power_int r z)).symm
  have hn := cf_ne sf hp
  change proj hp (q : ZMod r) = _
  rw [map_intCast]
  split
  next h =>
    have e : leadZ p z = (u : ZMod p) := by
      unfold leadZ
      rw [h,show z/(p:ℤ)^expo r z=u by
        change z/(p:ℤ)^s=u
        nth_rw 1 [he]
        exact Int.mul_ediv_cancel_left u (pow_ne_zero _ pp)]
    rw [e]
    unfold u
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    change (q:ZMod p)= (↑(r/p):ZMod p)^s * q * ((↑(r/p):ZMod p)^s)⁻¹
    field_simp
  next h =>
    have H := (exp_iff pr.one_lt hz (k:=s+1)).mpr (lt_of_le_of_ne (expo_le hz hp) (Ne.symm h))
    rw [he,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ pp)] at H
    have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr H
    unfold u at hu
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hu
    exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ hn)

end
end Phase
