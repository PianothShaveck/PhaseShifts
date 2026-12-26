module

public import Phase.Heads

@[expose] public section
open Filter Topology
namespace Phase
variable {r a b p h v : ℕ} [hp : Fact p.Prime]

theorem tower_limit (ha : 1<a) (p : ℕ) [pr : Fact p.Prime] :
    ∃ ξ : ℤ_[p], Tendsto (fun n => (tower a n : ℤ_[p])) atTop (𝓝 ξ) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  have pp := pr.out.pos
  have lt : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast pr.out.one_lt)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he lt
  refine ⟨p^k,fun m hm n hn => ?_⟩
  have h (i) (hi : p^k ≤ i) : tower a i ≡ tower a (p^k) [MOD p^k] :=
    later ha (gap_dvd ha (by positivity) le_rfl) hi
  have d := ((h n hn).trans (h m hm).symm).dvd
  rw [Nat.cast_pow] at d
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hk
  rw [inv_pow,← zpow_natCast,← zpow_neg]
  simpa only [Int.cast_sub,Int.cast_natCast] using
    (PadicInt.norm_int_le_pow_iff_dvd (p:=p)).mpr d

theorem leading_error (ha : 1<a) (hv : Slowest r a v) (H : Anchor r a h v)
    (hp' : p ∈ r.primeFactors) (hb : h≤b) {ξ : ℤ_[p]}
    (lim : Tendsto (fun n => (tower a n : ℤ_[p])) atTop (𝓝 ξ)) :
    Head ((tower a b:ℤ_[p])-ξ) (W p a b) (signedUnit p a b) ∧
    ((tower a b:ℤ_[p])-ξ).valuation = W p a b := by
  have init : Head (- (gap a b:ℤ_[p])) (W p a b) (signedUnit p a b) := by
    refine ⟨neg_ne_zero.mpr (raw_ne hp.out.one_lt (gap_pos ha b)),
      -((gap a b / p^W p a b:ℕ):ℤ_[p]),?_,by rw [map_neg,map_natCast];rfl⟩
    rw [mul_neg,neg_inj]
    exact_mod_cast (Nat.mul_div_cancel' (PhaseValuation.powerDivides (p:=p) (n:=gap a b))).symm
  obtain ⟨n,hc,hn⟩ := ((close_power lim (W p a b+1)).and (eventually_gt_atTop b)).exists
  have div := (error_congr ha hv H hp' hb hn).dvd
  rw [Nat.cast_pow] at div
  have d : (p:ℤ_[p])^(W p a b+1) ∣ (tower a (b+1):ℤ_[p])-tower a n := by
    simpa only [Int.cast_sub,Int.cast_natCast] using (PadicInt.pow_p_dvd_int_iff _ _).mpr div
  have result : Head ((tower a b:ℤ_[p])-ξ) (W p a b) (signedUnit p a b) := by
    apply init.transport
    convert dvd_add d hc using 1
    rw [gap,Nat.cast_sub (grows ha b).le]
    ring
  exact ⟨result,result.exactData.2⟩
end Phase
