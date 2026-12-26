module

public import Phase.Speed

@[expose] public section

namespace Phase
variable {a r p b v h : ℕ}

theorem into (ha : 1 < a) (hv : Slowest r a v) (H : Anchor r a h v)
    (hp : p ∈ r.primeFactors) (hb : h ≤ b) : p ∣ gap a b :=
  (val_pos ha (Nat.prime_of_mem_primeFactors hp) b).mp
    (hv.pos.trans_le ((H.lb hb).trans (count_le ha hp b)))

theorem tied_slope (ha : 1 < a) (hv : Slowest r a v) (H : Anchor r a h v)
    (hp : p ∈ r.primeFactors) (hu : ¬ p ∣ a) (hb : h ≤ b)
    (he : W p a b = count r a b) :
    slope p a = v ∧ W p a (b-1) = count r a (b-1) := by
  have hh := H.1
  cases b with
  | zero => omega
  | succ n =>
    have := (unit_step ha (Nat.prime_of_mem_primeFactors hp) hu (into ha hv H hp hb)).1
    have := hv.lower p hp hu
    have := count_le ha hp n
    have := H.inc hb
    rw [Nat.add_sub_cancel]
    omega

theorem tied_iff (ha : 1 < a) (hv : Slowest r a v) (H : Anchor r a h v)
    (hp : p ∈ r.primeFactors) (hu : ¬ p ∣ a) (hb : h ≤ b) :
    W p a b = count r a b ↔ W p a h = count r a h := by
  induction b,hb using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [← ih]
    constructor
    · exact fun he => (tied_slope ha hv H hp hu (by omega : h ≤ b+1) he).2
    · intro he
      rw [(unit_step ha (Nat.prime_of_mem_primeFactors hp) hu
        (into ha hv H hp (by omega : h ≤ b+1))).1,H.inc (by omega),he,
        (tied_slope ha hv H hp hu hb he).1]

theorem strict_power (ha : 1 < a) (m : ℕ) (hm : 0 < m) :
    2*m < a^m ∨ (a = 2 ∧ m ≤ 2) := by
  by_cases sm : m ≤ 2
  · by_cases eq : a = 2
    · exact Or.inr ⟨eq,sm⟩
    left
    have hh := Nat.pow_le_pow_left (by omega : 3 ≤ a) m
    rcases (by omega : m = 1 ∨ m = 2) with rfl|rfl <;> norm_num at * <;> omega
  left
  have mm : 3 ≤ m := by omega
  clear sm hm
  induction m,mm using Nat.le_induction with
  | base =>
    have := Nat.pow_le_pow_left (by omega : 2 ≤ a) 3
    omega
  | succ m hm ih =>
    rw [pow_succ]
    have := Nat.mul_le_mul_left (a^m) (show 2 ≤ a by omega)
    omega

theorem shared_gone (ha : 1 < a) (hr : 1 < r) (hn : ¬r ∣ a)
    (H : Anchor r a h v) (hp : p ∈ r.primeFactors) (hd : p ∣ a) (hb : h ≤ b) :
    count r a (b+1) < W p a (b+1) := by
  have hh := H.1
  have pr := Nat.prime_of_mem_primeFactors hp
  have h1 := H.lb hb
  have h2 := count_le ha hp b
  rw [H.inc (by omega)]
  cases b with
  | zero => omega
  | succ n =>
    rcases strict_power ha _ (tower_pos ha n) with hs|⟨rfl,hs⟩
    · have he : 0 < padicValNat p a := by
        rw [Nat.pos_iff_ne_zero,← Nat.one_le_iff_ne_zero,← PhaseValuation.divGeneral
          pr.ne_one (by omega : a ≠ 0),pow_one]
        exact hd
      rw [(shared ha pr hd n).1] at h2
      rw [(shared ha pr hd (n+1)).1, show tower a (n+1) = a^tower a n from rfl]
      have := Nat.mul_lt_mul_of_pos_left hs he
      rw [← mul_assoc, mul_comm _ 2, mul_assoc] at this
      omega
    · have t := tower_lb ha n
      have hh' := shared_inc ha pr hd n
      change count r 2 (n+1) + v < W p 2 (n+2)
      rcases (by omega : n = 0 ∨ n = 1) with rfl|rfl
      · have ht : count r 2 (0+1) = 0 := PhaseValuation.zero
          (show ¬r ∣ gap 2 1 from hn)
        omega
      · have ht : count r 2 (1+1) < 2 := by
          by_contra! h2'
          have hd2 : r^2 ∣ 12 := (PhaseValuation.divGeneral
            (by omega : r ≠ 1) (by decide : 12 ≠ 0)).mpr h2'
          have hle := Nat.le_of_dvd (by decide : 0 < 12) hd2
          have hr3 : r ≤ 3 := by by_contra! h; have : 4 ≤ r := h; nlinarith
          have hr2 : r ≠ 2 := by rintro rfl; exact hn (dvd_refl _)
          have : r = 3 := by omega
          subst r
          exact (by decide : ¬3^2 ∣ 12) hd2
        omega

def Active (r a h p : ℕ) := ¬ p ∣ a ∧ W p a h = count r a h

theorem active_exists (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r)
    (hn : ¬ r ∣ a) (hv : Slowest r a v) (H : Anchor r a h v) :
    ∃ p ∈ r.primeFactors, Active r a h p := by
  obtain ⟨p,hp,he⟩ := attains ha hr sf (by omega : 0 < h+1)
  have hu : ¬p ∣ a := fun hd => (shared_gone ha hr hn H hp hd le_rfl).ne he.symm
  exact ⟨p,hp,hu,(tied_iff ha hv H hp hu (by omega : h ≤ h+1)).mp he⟩

end Phase
