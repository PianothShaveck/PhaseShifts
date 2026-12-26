module

public import Phase.Basic

@[expose] public section

namespace Phase

private def pairs : ℕ → ℕ
 | 0 => 0
 | m+1 => pairs m + m

private theorem pair_count (m : ℕ) : 2 * pairs m + m = m * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pairs]; nlinarith

private theorem expand (R v m : ℕ) :
    ∃ z : ℕ, (1+R*v)^m = 1+R*(v*m+R*(v^2*pairs m+R*z)) := by
  induction m with
  | zero => exact ⟨0, by simp [pairs]⟩
  | succ m ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z+v*(v^2*pairs m+R*z), ?_⟩
    rw [pow_succ, h, pairs]
    ring

def Lead (r x t : ℕ) (u : ZMod r) :=
  ∃ w : ℕ, x = 1+r^t*w ∧ (w : ZMod r) = u

variable {r x t : ℕ} {u : ZMod r}

theorem Lead.raise (h : Lead r x t u) (ht : 0 < t)
    (hs : 2 ≤ t ∨ (r.Prime ∧ r ≠ 2)) : Lead r (x^r) (t+1) u := by
  obtain ⟨v,rfl,rfl⟩ := h
  obtain ⟨z,hz⟩ := expand (r^t) v r
  have hh : r^2 ∣ r^t * (v^2*pairs r + r^t*z) := by
    rcases hs with ht2 | ⟨hp,hn⟩
    · exact dvd_mul_of_dvd_left (pow_dvd_pow r ht2) _
    · have hrt : r ∣ r^t := dvd_pow_self r ht.ne'
      have hpr : r ∣ pairs r := by
        have h2 : r ∣ 2 * pairs r := by
          apply (Nat.dvd_add_iff_left (dvd_refl r)).mpr
          rw [pair_count]
          exact dvd_mul_right _ _
        exact (hp.dvd_mul.mp h2).resolve_left (fun f => hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp f))
      rw [sq]
      exact Nat.mul_dvd_mul hrt (dvd_add (dvd_mul_of_dvd_right hpr _) (dvd_mul_of_dvd_left hrt _))
  obtain ⟨j,hj⟩ := hh
  refine ⟨v+r*j, ?_, by simp⟩
  rw [hz, hj, pow_succ]
  ring

theorem Lead.power (h : Lead r x t u) (ht : 0 < t)
    (hs : 2 ≤ t ∨ (r.Prime ∧ r ≠ 2)) (k m : ℕ) :
    Lead r (x^(r^k*m)) (t+k) (u*m) := by
  have hl : Lead r (x^(r^k)) (t+k) u := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ, pow_mul, ← Nat.add_assoc]
      exact ih.raise (by omega) (hs.imp_left (by omega))
  obtain ⟨v,hv,hu⟩ := hl
  obtain ⟨z,hz⟩ := expand (r^(t+k)) v m
  rw [pow_mul,hv]
  refine ⟨_,hz,?_⟩
  have e : (r : ZMod r)^(t+k) = 0 := by rw [ZMod.natCast_self, zero_pow (by omega)]
  push_cast
  rw [e,hu]
  ring

end Phase
