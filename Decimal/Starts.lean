module

public import Decimal.TwoSteps

@[expose] public section

namespace Decimal.Section7

/-- Two constant tails meet. The value is independent of the chosen starting point. -/
theorem speed_eq {a h h' v v'} (h1 : Stable a h v) (h2 : Stable a h' v') : v=v' := by
  have := h1.2 (h+h') (by omega)
  have := h2.2 (h+h') (by omega)
  omega

theorem odd_counts {a r v} (ha : 2≤a) (ho : a%2=1) (hp : ¬5∣a)
    (hr : val 5 a 1=r) (hv : s5 a=v) (h0 : r≤start2 a+s2 a) (hs : v≤s2 a) :
    ∀ k, S a (k+1)=r+k*v := by
  have H (k) : val 5 a (k+1)=r+k*v := by
    induction k with
    | zero => simpa using hr
    | succ k ih =>
      rw [(next5 ha hp (k+1) (four_delta_odd ha ho k)).1,ih,hv,Nat.succ_mul,Nat.add_assoc]
  intro k
  have h2 := (odd2 ha ho).2.2 (k+1)
  have le : val 5 a (k+1)≤val 2 a (k+1) := by
    rw [H,h2,Nat.succ_mul]
    have := Nat.mul_le_mul_left k hs
    omega
  rw [S,ite_eq_right (by omega),st_eq,min_eq_right le,H]

theorem counts_three (k) : S 3 (k+1)=k := by
  have e := odd_counts (a:=3) (r:=0) (v:=1) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
  simpa using e

theorem counts_seven (k) : S 7 (k+1)=k*2 := by
  have e := odd_counts (a:=7) (r:=0) (v:=2) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
  simpa using e

theorem counts_twentyOne (k) : S 21 (k+1)=k+2 := by
  have e := odd_counts (a:=21) (r:=2) (v:=1) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
  simpa [Nat.add_comm] using e

theorem counts_four (k) : S 4 (k+1)=k := by
  have ha : 2≤4 := by decide
  have hp : ¬5∣4 := by decide
  have v1 : val 5 4 1=0 := by decide +kernel
  have v2 : val 5 4 2=1 := by
    have H := (jump (d:=2) (s:=1) (c:=3) (by decide) (by decide) (by decide)
      ha hp (by decide) 1 (by decide)).1
    rw [v1] at H
    exact H
  have H (i) : val 5 4 (i+2)=i+1 := by
    induction i with
    | zero => exact v2
    | succ i ih =>
      have hv : s5 4=1 := by decide +kernel
      rw [show i+1+2=i+2+1 by omega,
          (next5 ha hp (i+2) (four_delta_even ha (by decide) i)).1,ih,hv]
  cases k with
  | zero =>
    change min (val 2 4 1) (val 5 4 1)=0
    rw [v1,Nat.min_zero]
  | succ k =>
    have h := domination ha (by decide) hp (k+2) (by omega)
    rw [S,ite_eq_right (by omega),st_eq,min_eq_right h.le,H]

theorem start_two {a v : ℕ} (e : ∀ k, S a (k+1+1)=S a (k+1)+v)
    (bad : S a 1≠v) : FirstStable a 2 ∧ Stable a 2 v := by
  have st : Stable a 2 v := by
    refine ⟨by decide,fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k => exact e k
  refine ⟨first_of st ?_,st⟩
  intro k hk
  obtain rfl : k=0 := by omega
  simpa [S] using bad

theorem start_three : FirstStable 3 2 ∧ Stable 3 2 1 := by
  apply start_two
  · intro k; rw [counts_three,counts_three]
  · rw [show 1=0+1 by rfl,counts_three]; decide

theorem start_four : FirstStable 4 2 ∧ Stable 4 2 1 := by
  apply start_two
  · intro k; rw [counts_four,counts_four]
  · rw [show 1=0+1 by rfl,counts_four]; decide

theorem start_seven : FirstStable 7 2 ∧ Stable 7 2 2 := by
  apply start_two
  · intro k; rw [counts_seven,counts_seven,Nat.succ_mul]
  · rw [show 1=0+1 by rfl,counts_seven]; decide

theorem start_twentyOne : FirstStable 21 2 ∧ Stable 21 2 1 := by
  apply start_two
  · intro k; rw [counts_twentyOne,counts_twentyOne]
  · rw [show 1=0+1 by rfl,counts_twentyOne]; decide
end Decimal.Section7
