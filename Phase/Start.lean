module

public import Phase.Period
public import Phase.Family

@[expose] public section

namespace Phase
open ArithmeticFunction
variable {r a b p h v d k : ℕ}

theorem From.iter (he : From r a k d) (hb : k ≤ b) (j : ℕ) :
    digit r a (b+j*d) = digit r a b := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, he _ (by omega),ih]

theorem start_iff (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (k : ℕ) :
    (∃ d, 0 < d ∧ From r a k d) ↔
      ∀ b ≥ k, b ≤ h → digit r a (b+period r a h v) = digit r a b := by
  constructor
  · rintro ⟨d,hd,he⟩ b hb _
    have hl := Nat.le_mul_of_pos_right (h+1) hd
    have hh := sufficient ha hr sf hn hv H (b := b+(h+1)*d)
      (by omega) (.inl (by omega)) dvd_rfl
    rw [show b+(h+1)*d+period r a h v=b+period r a h v+(h+1)*d by omega,
      he.iter (by omega : k ≤ b+period r a h v),he.iter hb] at hh
    exact hh
  · intro test
    refine ⟨_,period_pos ha sf h v,fun b hb => ?_⟩
    rcases le_or_gt b h with e|e
    · exact test b hb e
    · exact sufficient ha hr sf hn hv H e.le (.inl e) dvd_rfl

theorem drop_exact (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hc : ¬ Clean r a h) (k : ℕ) :
    (∃ d, 0 < d ∧ From r a k d) ↔ h < k := by
  constructor
  · rintro ⟨d,hd,he⟩
    by_contra! hle
    exact hc (((from_anchor ha hr sf hn hv H hd).mp
      (fun b hb => he b (hle.trans hb))).2)
  · intro he
    exact ⟨_,period_pos ha sf h v,fun b hb =>
      sufficient ha hr sf hn hv H (he.trans_le hb).le (.inl (he.trans_le hb)) dvd_rfl⟩

theorem spectrum (hr : 1 < r) (sf : Squarefree r) (d : ℕ) :
    (∃ a : ℕ, 1 < a ∧ ¬r ∣ a ∧ LeastPeriod r a d) ↔ d ∣ carmichael r := by
  constructor
  · rintro ⟨a,ha,hn,hl⟩
    obtain ⟨v,hv⟩ := slowest_exists ha sf hn
    obtain ⟨h,H⟩ := anchor_exists ha hr sf hv
    have he := period_least ha hr sf hn hv H
    have eq := le_antisymm (hl.2.2 _ he.1 he.2.1) (he.2.2 _ hl.1 hl.2.1)
    rw [eq]
    exact period_bound ha sf h v
  · intro hd
    obtain ⟨a,_,ha,hn,_,he⟩ := realize hr hd 0
    exact ⟨a,ha,hn,he⟩

/-- Finite stopping certificate. No knowledge of h is required. -/
def Stop (r a v k : ℕ) :=
  r+v ≤ k ∧ ∃ p ∈ r.primeFactors, Active r a k p ∧ slope p a = v

theorem stop_exists (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) : ∃ k, Stop r a v k := by
  obtain ⟨h,H⟩ := anchor_exists ha hr sf hv
  obtain ⟨p,hp,hi⟩ := active_exists ha hr sf hn hv H
  exact ⟨h+(r+v),by omega,p,hp,⟨hi.1,(tied_iff ha hv H hp hi.1
    (by omega : h ≤ h+(r+v))).mpr hi.2⟩,(tied_slope ha hv H hp hi.1 le_rfl hi.2).1⟩

theorem stop_sound (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r)
    (hv : Slowest r a v) (hk : Stop r a v k) (hb : k < b) : speed r a b = v := by
  obtain ⟨hk,p,hp,hi,he⟩ := hk
  have eq (n : ℕ) (hn : k ≤ n) : W p a n = count r a n := by
    induction n,hn using Nat.le_induction with
    | base => exact hi.2
    | succ n hn ih =>
      apply le_antisymm _ (count_le ha hp _)
      rw [unit_late ha hr hp hi.1 (by omega),ih,he]
      exact growth_lower ha hr sf hv (by omega)
  cases b with
  | zero => omega
  | succ n =>
    rw [speed,Nat.add_sub_cancel,← eq (n+1) (by omega),← eq n (by omega),
      unit_late ha hr hp hi.1 (by omega),he]
    omega

theorem anchor_test (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r)
    (hv : Slowest r a v) (hk : Stop r a v k) :
    Anchor r a h v ↔ 0 < h ∧ (∀ b ≥ h, b ≤ k → speed r a b = v) ∧
      (h = 1 ∨ speed r a (h-1) ≠ v) := by
  constructor
  · intro H
    refine ⟨H.1,fun b hb _ => H.2.1 b hb,?_⟩
    have := H.1
    by_contra! bad
    have e := H.2.2 (h-1) (by omega) (fun b hb =>
      if ht : h ≤ b then H.2.1 b ht else by rw [show b=h-1 by omega]; exact bad.2)
    omega
  · rintro ⟨hh,test,prev⟩
    refine ⟨hh,fun b hb => ?_,fun j hj he => ?_⟩
    · exact if ht : b ≤ k then test b hb ht else stop_sound ha hr sf hv hk (by omega)
    · by_contra! hl
      exact prev.resolve_left (by omega) (he _ (by omega))

end Phase
