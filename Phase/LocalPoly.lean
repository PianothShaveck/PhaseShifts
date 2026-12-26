module

public import Phase.Secant

@[expose] public section
open Filter Topology Polynomial
namespace Phase
noncomputable section

variable {p r : ℕ} [hp : Fact p.Prime] {f : ℤ[X]} {x : ℕ → ℤ} {η : ℤ_[p]}

theorem expo_mul {s t : ℤ} (hs : s≠0) (ht : t≠0) :
    expo p (s*t) = expo p s + expo p t := by
  rw [expo,Int.natAbs_mul,PhaseValuation.mul (by omega) (by omega)]
  rfl

theorem leadZ_mul {s t : ℤ} (hs : s≠0) (ht : t≠0) :
    leadZ p (s*t)=leadZ p s * leadZ p t := by
  have e : s*t/((p:ℤ)^expo p (s*t)) =
      (s/(p:ℤ)^expo p s)*(t/(p:ℤ)^expo p t) := by
    apply mul_left_cancel₀ (show (p:ℤ)^expo p (s*t)≠0 by
      exact pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
    rw [Int.mul_ediv_cancel' (power_int p _),expo_mul hs ht,pow_add,mul_mul_mul_comm,
        Int.mul_ediv_cancel' (power_int p _),Int.mul_ediv_cancel' (power_int p _)]
  rw [leadZ,e,Int.cast_mul];rfl

theorem err_large (hx : Tendsto (fun n => (x n : ℤ_[p])) atTop (𝓝 η))
    (nz : ∀ n, err x n≠0) (k : ℕ) :
    ∀ᶠ n in atTop, k ≤ expo p (err x n) := by
  have lim : Tendsto (fun n => (err x n : ℤ_[p])) atTop (𝓝 0) := by
    simpa only [err,Int.cast_sub,sub_self] using hx.sub ((tendsto_add_atTop_iff_nat 1).mpr hx)
  filter_upwards [close_power lim k] with n H
  rw [sub_zero,PadicInt.pow_p_dvd_int_iff] at H
  exact (exp_iff hp.out.one_lt (nz n)).mp H

theorem polynomial_local (it : ∀ n, x (n+1)=f.eval (x n)) (nz : ∀ n, err x n ≠ 0)
    (hx : Tendsto (fun n => (x n : ℤ_[p])) atTop (𝓝 η)) (hd : derivAt f η≠0) :
    ∃ d u, Head (derivAt f η) d u ∧ 0<d ∧
      ∀ᶠ n in atTop, expo p (ratioZ x n)=d ∧ leadZ p (ratioZ x n)=u ∧
        expo p (err x (n+1))=expo p (err x n)+d ∧
        leadZ p (err x (n+1))=leadZ p (err x n)*u := by
  obtain ⟨step,lim⟩ := ratio_limit it nz hx
  have q (n) : ratioZ x n≠0 := by
    intro e
    exact nz (n+1) (by rw [step,e,mul_zero])
  obtain ⟨u,hu,ev⟩ := limits_lead lim hd q
  refine ⟨_,u,hu,?_,?_⟩
  · by_contra! h
    obtain ⟨N,hN⟩ := eventually_atTop.1 ev
    have same (n) (hn : N≤n) : expo p (err x n)=expo p (err x N) := by
      induction n,hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        rw [step,expo_mul (nz _) (q _),ih,(hN n hn).1,Nat.eq_zero_of_le_zero h,add_zero]
    obtain ⟨n,h1,h2⟩ := ((err_large hx nz (expo p (err x N)+1)).and (eventually_ge_atTop N)).exists
    rw [same n h2] at h1
    omega
  · filter_upwards [ev] with n hn
    refine ⟨hn.1,hn.2,?_⟩
    rw [step,expo_mul (nz _) (q _),leadZ_mul (nz _) (q _),hn.1,hn.2]
    exact ⟨rfl,rfl⟩
end
end Phase
