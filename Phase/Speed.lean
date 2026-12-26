module

public import Phase.Minimum

@[expose] public section

namespace Phase
variable {a r p b v h : ℕ}

structure Slowest (r a v : ℕ) : Prop where
  pos : 0 < v
  lower : ∀ p ∈ r.primeFactors, ¬p ∣ a → v ≤ slope p a
  eq : ∃ p ∈ r.primeFactors, ¬p ∣ a ∧ slope p a = v

theorem slowest_exists (ha : 1 < a) (sf : Squarefree r) (hn : ¬r ∣ a) :
    ∃ v, Slowest r a v := by
  classical
  have E : ∃ v, ∃ p ∈ r.primeFactors, ¬p ∣ a ∧ slope p a = v := by
    by_contra! h
    exact hn (sf_dvd sf fun p hp => by by_contra hu; exact h (slope p a) p hp hu rfl)
  obtain ⟨p,hp,hu,he⟩ := Nat.find_spec E
  refine ⟨Nat.find E, ?_, ?_, Nat.find_spec E⟩
  · rw [← he]
    exact (stride_data ha (Nat.prime_of_mem_primeFactors hp) hu).2.1
  · intro q hq h
    exact Nat.find_min' E ⟨q,hq,h,rfl⟩

theorem unit_late (ha : 1 < a) (hr : 1 < r) (hp : p ∈ r.primeFactors)
    (hu : ¬ p ∣ a) (hb : r ≤ b) :
    W p a (b+1) = W p a b + slope p a :=
  (unit_step ha (Nat.prime_of_mem_primeFactors hp) hu
    ((Nat.dvd_of_mem_primeFactors hp).trans (gap_dvd ha (by omega : 0 < r) (by omega)))).1

theorem growth_lower (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r)
    (hv : Slowest r a v) (hb : r+v ≤ b) :
    count r a b + v ≤ count r a (b+1) := by
  apply le_count ha hr sf (by omega)
  intro p hp
  have hc := count_le ha hp b
  by_cases hu : p ∣ a
  · cases b with
    | zero => omega
    | succ k =>
      have := shared_inc ha (Nat.prime_of_mem_primeFactors hp) hu k
      change count r a (k+1) + v ≤ W p a (k+2)
      omega
  · rw [unit_late ha hr hp hu (by omega)]
    exact Nat.add_le_add hc (hv.lower p hp hu)

theorem eventual_speed (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r)
    (hv : Slowest r a v) : ∃ k, 0 < k ∧ ∀ b ≥ k, speed r a b = v := by
  classical
  obtain ⟨p,hp,hu,he⟩ := hv.eq
  let f := fun n => W p a n - count r a n
  have E : ∃ w, ∃ n ≥ r+v, f n = w := ⟨_,r+v,le_rfl,rfl⟩
  obtain ⟨n,hn,hen⟩ := Nat.find_spec E
  have eq (m : ℕ) (hm : n ≤ m) : f m = Nat.find E := by
    induction m, hm using Nat.le_induction with
    | base => exact hen
    | succ i hi ih =>
      have hmin : Nat.find E ≤ f (i+1) := Nat.find_min' E ⟨i+1,by omega,rfl⟩
      have := growth_lower ha hr sf hv (b := i) (by omega)
      have := unit_late ha hr hp hu (b := i) (by omega)
      unfold f at *
      omega
  refine ⟨n+1,by omega,?_⟩
  rintro (_|m) hmb
  · omega
  have h1 := eq m (by omega)
  have h2 := eq (m+1) (by omega)
  have h3 := unit_late ha hr hp hu (b := m) (by omega)
  have h4 := count_le ha hp m
  have h5 := count_le ha hp (m+1)
  unfold f at h1 h2
  rw [speed,Nat.add_sub_cancel]
  omega

theorem anchor_exists (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hv : Slowest r a v) :
    ∃ h, Anchor r a h v := by
  classical
  have E := eventual_speed ha hr sf hv
  exact ⟨Nat.find E,(Nat.find_spec E).1,(Nat.find_spec E).2,fun j hj he => Nat.find_min' E ⟨hj,he⟩⟩

theorem Anchor.inc (H : Anchor r a h v) (hb : h ≤ b+1) :
    count r a (b+1) = count r a b + v := by
  have := H.2.1 (b+1) hb
  rw [speed,Nat.add_sub_cancel] at this
  omega

theorem Anchor.lb (H : Anchor r a h v) (hb : h ≤ b) : v ≤ count r a b := by
  have := H.2.1 b hb
  unfold speed at this
  omega

theorem Anchor.unique (H : Anchor r a h v) {j w} (J : Anchor r a j w) : h = j ∧ v = w := by
  have hv : v = w := by
    have := H.2.1 (max h j) (le_max_left _ _)
    have := J.2.1 (max h j) (le_max_right _ _)
    omega
  subst w
  exact ⟨le_antisymm (H.2.2 _ J.1 J.2.1) (J.2.2 _ H.1 H.2.1),rfl⟩

end Phase
