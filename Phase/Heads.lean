module

public import Phase.Forecast
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
open Filter Topology
namespace Phase
noncomputable section

def expo (r : ℕ) (z : ℤ) := padicValNat r z.natAbs
def leadZ (r : ℕ) (z : ℤ) : ZMod r := ((z / (r:ℤ)^expo r z : ℤ) : ZMod r)

variable {r p k : ℕ} {z : ℤ}
theorem power_int (r : ℕ) (z : ℤ) : (r:ℤ)^expo r z ∣ z := by
  rw [← Int.natCast_pow,Int.natCast_dvd]
  exact PhaseValuation.powerDivides

theorem exp_iff (hr : 1<r) (hz : z≠0) : (r:ℤ)^k ∣ z ↔ k ≤ expo r z := by
  rw [← Int.natCast_pow,Int.natCast_dvd]
  exact PhaseValuation.divGeneral (by omega) (by omega)

theorem leadZ_ne (hr : 1<r) (hz : z≠0) : leadZ r z ≠ 0 := by
  rw [leadZ,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hd
  have H := mul_dvd_mul_left ((r:ℤ)^expo r z) hd
  rw [← pow_succ,Int.mul_ediv_cancel' (power_int r z)] at H
  exact Nat.not_succ_le_self _ ((exp_iff hr hz).mp H)

variable [hp : Fact p.Prime] {x y : ℤ_[p]} {u : ZMod p}

/-- Exact leading p-adic data. Nonzero reduction makes the exponent maximal. -/
def Head {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (k : ℕ) (u : ZMod p) :=
  u ≠ 0 ∧ ∃ c : ℤ_[p], x=(p:ℤ_[p])^k*c ∧ PadicInt.toZMod c=u

theorem head_int (hz : z≠0) : Head (z:ℤ_[p]) (expo p z) (leadZ p z) := by
  refine ⟨leadZ_ne hp.out.one_lt hz,↑(z / (p:ℤ)^expo p z),?_,?_⟩
  · exact_mod_cast (Int.mul_ediv_cancel' (power_int p z)).symm
  · rw [map_intCast]; rfl

theorem Head.unique {l : ℕ} {v : ZMod p} (a : Head x k u) (b : Head x l v) :
    k=l ∧ u=v := by
  have pn : (p:ℤ_[p])≠0 := by exact_mod_cast hp.out.ne_zero
  have bound {i j : ℕ} {c d : ℤ_[p]} (hd : PadicInt.toZMod d≠0)
      (e : (p:ℤ_[p])^i*c=(p:ℤ_[p])^j*d) : i ≤ j := by
    by_contra! h
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i from h)
    rw [hm,pow_add,pow_succ,mul_assoc,mul_assoc] at e
    have := congrArg PadicInt.toZMod (mul_left_cancel₀ (pow_ne_zero _ pn) e)
    simp only [map_mul,map_natCast,ZMod.natCast_self,zero_mul] at this
    exact hd this.symm
  obtain ⟨hu,c,e,rfl⟩ := a
  obtain ⟨hv,d,f,rfl⟩ := b
  have kl := le_antisymm (bound hv (e.symm.trans f)) (bound hu (f.symm.trans e))
  subst l
  exact ⟨rfl,congrArg PadicInt.toZMod (mul_left_cancel₀ (pow_ne_zero _ pn) (e.symm.trans f))⟩

theorem Head.transport (a : Head x k u) (e : (p:ℤ_[p])^(k+1) ∣ y-x) :
    Head y k u := by
  obtain ⟨hu,c,ec,rfl⟩ := a
  obtain ⟨d,hd⟩ := e
  refine ⟨hu,c+p*d,?_,?_⟩
  · rw [sub_eq_iff_eq_add.mp hd,ec]; ring
  · simp

theorem Head.exactData (a : Head x k u) :
    x ≠ 0 ∧ x.valuation=k := by
  have pn : (p:ℤ_[p])≠0 := by exact_mod_cast hp.out.ne_zero
  have hx : x≠0 := by
    obtain ⟨hu,c,e,rfl⟩ := a
    rw [e]
    exact mul_ne_zero (pow_ne_zero _ pn) (fun h => hu (by rw [h,map_zero]))
  let q := PadicInt.unitCoeff hx
  have other : Head x x.valuation (PadicInt.toZMod (q : ℤ_[p])) := by
    refine ⟨(q.isUnit.map PadicInt.toZMod).ne_zero,q,?_,rfl⟩
    rw [mul_comm]; exact PadicInt.unitCoeff_spec hx
  exact ⟨hx,(other.unique a).1⟩

theorem close_power {f : ℕ → ℤ_[p]} (h : Tendsto f atTop (𝓝 x)) (k : ℕ) :
    ∀ᶠ n in atTop, (p:ℤ_[p])^k ∣ f n - x := by
  have pp := hp.out.pos
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp h ((p:ℝ)^(-(k:ℤ))) (zpow_pos (by exact_mod_cast pp) _)
  filter_upwards [eventually_ge_atTop n] with i hi
  rw [← Ideal.mem_span_singleton,← PadicInt.norm_le_pow_iff_mem_span_pow,← dist_eq_norm]
  exact (hn i hi).le

theorem limits_lead {f : ℕ → ℤ} (h : Tendsto (fun n => (f n : ℤ_[p])) atTop (𝓝 x))
    (hx : x≠0) (hn : ∀ n, f n≠0) :
    ∃ u, Head x x.valuation u ∧ ∀ᶠ n in atTop,
      expo p (f n)=x.valuation ∧ leadZ p (f n)=u := by
  let c := PadicInt.unitCoeff hx
  have H : Head x x.valuation (PadicInt.toZMod (c:ℤ_[p])) :=
    ⟨(c.isUnit.map PadicInt.toZMod).ne_zero,c,by rw [mul_comm]; exact PadicInt.unitCoeff_spec hx,rfl⟩
  refine ⟨_,H,?_⟩
  filter_upwards [close_power h (x.valuation+1)] with n en
  exact (head_int (hn n)).unique (H.transport en)

end
end Phase
