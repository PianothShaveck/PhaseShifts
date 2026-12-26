module

public import Phase.Lift

@[expose] public section

namespace Phase
variable {r u t : ℕ}

theorem family_gap (hr : 1 < r) (ht : 2 ≤ t) (hu : 0 < u) (b : ℕ) :
    ∃ w : ℕ, gap (1+r^t*u) b = r^(t*(b+1))*w ∧
      (w : ZMod r) = (u : ZMod r)^(b+1) := by
  let a := 1+r^t*u
  have ha : 1 < a := by unfold a; exact lt_add_of_pos_right _ (by positivity)
  have h : Lead r a t u := ⟨u,rfl,rfl⟩
  induction b with
  | zero => exact ⟨u, by simp [gap0], by simp⟩
  | succ b ih =>
    obtain ⟨w,hw,hw'⟩ := ih
    obtain ⟨v,hv,hv'⟩ := h.power (by omega) (.inl ht) (t*(b+1)) w
    refine ⟨tower a (b+1)*v, ?_, ?_⟩
    · change gap a (b+1) = _
      rw [gap_step ha, hw,hv, Nat.add_sub_cancel_left,show t*(b+1+1) = t+t*(b+1) by ring]
      ring
    · have he : (tower a (b+1) : ZMod r) = 1 := by rw [tower]; simp [a,zero_pow (by omega : t ≠ 0)]
      rw [Nat.cast_mul,he,one_mul,hv',hw',pow_succ _ (b+1)]
      exact mul_comm _ _

theorem family_formula (hr : 1 < r) (ht : 2 ≤ t) (hu : u.Coprime r) (b : ℕ) (hb : 0 < b) :
    count r (1+r^t*u) b = t*(b+1) ∧ digit r (1+r^t*u) b = -(u : ZMod r)^(b+1) := by
  have hu0 : 0 < u := by
    by_contra! h
    have := show u = 0 by omega
    rw [this,Nat.coprime_zero_left] at hu
    omega
  obtain ⟨w,hw,he⟩ := family_gap hr ht hu0 b
  have hc : w.Coprime r := (ZMod.isUnit_iff_coprime _ _).mp
    (he.symm ▸ ((ZMod.isUnit_iff_coprime _ _).mpr hu).pow (b+1))
  have hd : ¬r ∣ w := fun dvd => by
    have H := hc.symm.dvd_of_dvd_mul_right (m := 1) (by simpa using dvd)
    exact (by omega : r ≠ 1) (Nat.eq_one_of_dvd_one H)
  have hc' : count r (1+r^t*u) b = t*(b+1) := by
    rw [count, ite_eq_right hb.ne', W, val_exact hr hw hd]
  refine ⟨hc',?_⟩
  rw [digit,hc',Nat.div_eq_of_eq_mul_right (by positivity) hw,he]

theorem family_anchor (hr : 1 < r) (ht : 2 ≤ t) (hu : u.Coprime r) : Anchor r (1+r^t*u) 2 t := by
  refine ⟨by decide, ?_, ?_⟩
  · intro b hb
    rw [speed, (family_formula hr ht hu b (by omega)).1, (family_formula hr ht hu (b-1) (by omega)).1]
    rw [show b-1+1=b by omega, Nat.mul_add, Nat.mul_one]
    omega
  · intro k hk h
    by_contra! e
    have ht1 := h 1 (by omega)
    rw [speed, (family_formula hr ht hu 1 (by decide)).1] at ht1
    norm_num [count] at ht1
    omega

theorem family_from (hr : 1 < r) (ht : 2 ≤ t) (hu : u.Coprime r) (b d : ℕ) (hb : 0 < b) :
    digit r (1+r^t*u) (b+d) = digit r (1+r^t*u) b ↔ (u : ZMod r)^d = 1 := by
  rw [(family_formula hr ht hu (b+d) (by omega)).2, (family_formula hr ht hu b hb).2, neg_inj,
    show b+d+1=b+1+d by omega, pow_add]
  constructor
  · intro h
    apply (((ZMod.isUnit_iff_coprime _ _).mpr hu).pow (b+1)).mul_left_cancel
    simpa using h
  · intro h
    rw [h, mul_one]

theorem family_least (hr : 1 < r) (ht : 2 ≤ t) (hu : u.Coprime r) :
    LeastPeriod r (1+r^t*u) (orderOf (ZMod.unitOfCoprime u hu)) := by
  let : NeZero r := ⟨by omega⟩
  let v := ZMod.unitOfCoprime u hu
  have eq (b d : ℕ) (hb : 0 < b) :
      digit r (1+r^t*u) (b+d) = digit r (1+r^t*u) b ↔ orderOf v ∣ d := by
    rw [family_from hr ht hu _ _ hb, ← orderOf_units (y := v), orderOf_dvd_iff_pow_eq_one]
    rfl
  refine ⟨orderOf_pos v, ⟨1,by decide, fun b hb => (eq b _ hb).mpr (dvd_refl _)⟩, ?_⟩
  rintro d hd ⟨b,hb,h⟩
  exact Nat.le_of_dvd hd ((eq b d hb).mp (h b le_rfl))

open ArithmeticFunction

theorem realize (hr : 1 < r) {d : ℕ} (hd : d ∣ carmichael r) (B : ℕ) :
    ∃ a : ℕ, B < a ∧ 1 < a ∧ ¬ r ∣ a ∧ Anchor r a 2 2 ∧ LeastPeriod r a d := by
  let : NeZero r := ⟨by omega⟩
  rw [carmichael_eq_exponent' r] at hd
  obtain ⟨g,hg⟩ := Monoid.exists_orderOf_eq_exponent
    (Monoid.ExponentExists.of_finite (G := (ZMod r)ˣ))
  rw [← hg] at hd
  let v := g ^ (orderOf g / d)
  have ho : orderOf v = d := orderOf_pow_orderOf_div (orderOf_pos g).ne' hd
  let u := (v : ZMod r).val + r*(B+1)
  have he : (u : ZMod r) = (v : ZMod r) := by simp [u]
  have hu : u.Coprime r := (ZMod.isUnit_iff_coprime u r).mp (he.symm ▸ v.isUnit)
  have hv : ZMod.unitOfCoprime u hu = v := Units.ext he
  have h1 : B < u := by unfold u; nlinarith
  have h2 : u ≤ r^2*u := Nat.le_mul_of_pos_left u (by positivity)
  refine ⟨1+r^2*u,by omega,by omega,?_,family_anchor hr (t := 2) le_rfl hu,?_⟩
  · intro t
    have H := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_pow_self r (by decide : 2 ≠ 0)) u)).mpr t
    exact (by omega : r ≠ 1) (Nat.eq_one_of_dvd_one H)
  · rw [← ho, ← hv]
    exact family_least hr (t := 2) le_rfl hu

end Phase
