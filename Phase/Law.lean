module

public import Phase.CRT

@[expose] public section

namespace Phase
variable {r a b p h v : ℕ}

noncomputable def factor (r a h v p : ℕ) : ZMod p := by
  classical
  exact if Active r a h p then
    (tower a h : ZMod p) * coef p a * ((↑(r/p) : ZMod p)^v)⁻¹ else 0

noncomputable def multiplier (r a h v : ℕ) := crt r (factor r a h v)

theorem tower_const (ha : 1 < a) (hv : Slowest r a v) (H : Anchor r a h v)
    (hp : p ∈ r.primeFactors) (hb : h ≤ b) :
    (tower a b : ZMod p) = (tower a h : ZMod p) := by
  induction b,hb using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [← ih,eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' (grows ha b).le]
    exact into ha hv H hp hb

theorem on_tail (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hp : p ∈ r.primeFactors)
    (hb : h < b) : proj hp (digit r a b) ≠ 0 ↔ Active r a h p := by
  rw [visible ha sf hp,Active]
  by_cases hu : p ∣ a
  · cases b with
    | zero => omega
    | succ b => simp [hu,(shared_gone ha hr hn H hp hu (by omega : h ≤ b)).ne']
  · simp [hu,tied_iff ha hv H hp hu hb.le]

theorem factor_ne (ha : 1 < a) (sf : Squarefree r) (hp : p ∈ r.primeFactors)
    (hi : Active r a h p) (v : ℕ) : factor r a h v p ≠ 0 := by
  classical
  have pr := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨pr⟩
  rw [factor,ite_eq_left hi]
  refine mul_ne_zero (mul_ne_zero ?_ (stride_data ha pr hi.1).2.2.2)
    (inv_ne_zero (pow_ne_zero _ (cf_ne sf hp)))
  cases h with
  | zero => simp [tower]
  | succ h =>
    rw [tower,Nat.cast_pow]
    exact pow_ne_zero _ (mt (ZMod.natCast_eq_zero_iff _ _).mp hi.1)

theorem advance (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hb : h ≤ b) :
    digit r a (b+1) = digit r a b * multiplier r a h v := by
  classical
  apply crt_ext hr sf
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [map_mul,multiplier,proj_crt,factor]
  have nxt := on_tail ha hr sf hn hv H hp (by omega : h < b+1)
  split
  next hi =>
    have he := (visible ha sf hp _).mp (nxt.mpr hi)
    have he' := (tied_iff ha hv H hp hi.1 hb).mpr hi.2
    have hu := (unit_step ha (Nat.prime_of_mem_primeFactors hp) hi.1
      (into ha hv H hp (by omega : h ≤ b+1))).2
    rw [local_digit ha sf hp,ite_eq_left he,local_digit ha sf hp,ite_eq_left he',hu,
      tower_const ha hv H hp (by omega : h ≤ b+1),H.inc (by omega),pow_add,mul_inv_rev]
    ring
  next hi =>
    rw [mul_zero]
    exact not_ne_iff.mp (mt nxt.mp hi)

theorem geometric (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hb : h ≤ b) (j : ℕ) :
    digit r a (b+j) = digit r a b * multiplier r a h v ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,advance ha hr sf hn hv H (by omega),ih,pow_succ,mul_assoc]

end Phase
