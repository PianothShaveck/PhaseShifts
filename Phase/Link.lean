module

public import Phase.FalseHit
public import Decimal

@[expose] public section

namespace Phase
variable {a b h v : ℕ}

theorem decimal_tower (a b : ℕ) : tower a b = Decimal.tet a b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [tower,Decimal.tet,ih]

theorem decimal_count (ha : 1 < a) (b : ℕ) : count 10 a b = Decimal.S a b := by
  by_cases hb : b=0
  · simp [hb,count,Decimal.S]
  have e (j) := suffix ha (show 1 < 10 by decide) (Nat.pos_of_ne_zero hb) j
  simp only [decimal_tower,Decimal.exact_suffix ha (Nat.pos_of_ne_zero hb)] at e
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

/-- At zero the counts agree by convention. Phase digits are compared at positive heights. -/
theorem decimal_digit (ha : 1 < a) (hb : 0 < b) :
    digit 10 a b = (Decimal.phaseDigit a b : ZMod 10) := by
  rw [digit_diff ha (by decide) hb,decimal_tower,decimal_tower,decimal_count ha,
    Decimal.signed_digit ha hb]
  have E (x y : ℕ) :
      (x : ZMod 10) - y = (((x%10+10-y%10)%10 : ℕ) : ZMod 10) := by
    have H (z : ℕ) : ((z%10:ℕ) : ZMod 10) = (z : ZMod 10) :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_modEq z 10)
    rw [H,Nat.cast_sub (by omega),Nat.cast_add,H,H,show ((10:ℕ):ZMod 10)=0 by decide,add_zero]
  exact E _ _

theorem decimal_stable (ha : 1 < a) : Decimal.Stable a h v ↔
    0<h ∧ ∀ b ≥ h, speed 10 a b = v := by
  constructor
  · rintro ⟨hp,H⟩
    refine ⟨hp,?_⟩
    rintro (_|b) hb
    · omega
    rw [speed,Nat.add_sub_cancel,decimal_count ha,decimal_count ha,H b hb]
    omega
  · rintro ⟨hp,H⟩
    refine ⟨hp,fun k hk => ?_⟩
    specialize H (k+1) hk
    rw [speed,Nat.add_sub_cancel,decimal_count ha,decimal_count ha] at H
    omega

theorem decimal_anchor (ha : 1 < a) :
    Anchor 10 a h v ↔ Decimal.FirstStable a h ∧ Decimal.Stable a h v := by
  constructor
  · intro H
    have st := (decimal_stable ha).mpr ⟨H.1,H.2.1⟩
    refine ⟨⟨⟨v,st⟩,fun i w hw => ?_⟩,st⟩
    obtain rfl := Decimal.Section7.speed_eq st hw
    exact H.2.2 i hw.1 ((decimal_stable ha).mp hw).2
  · rintro ⟨hh,st⟩
    exact ⟨st.1,((decimal_stable ha).mp st).2,fun i hi e =>
      hh.2 i v ((decimal_stable ha).mpr ⟨hi,e⟩)⟩

theorem decimal_period (ha : 1 < a) (hh : 0 < h) (d : ℕ) :
    From 10 a h d ↔ Decimal.Period (fun i => Decimal.phaseDigit a (h+i)) d := by
  have E (b) (hb : h ≤ b) : digit 10 a (b+d) = digit 10 a b ↔
      Decimal.phaseDigit a (b+d) = Decimal.phaseDigit a b := by
    rw [decimal_digit ha (by omega),decimal_digit ha (by omega),ZMod.natCast_eq_natCast_iff]
    have lt (i) : Decimal.phaseDigit a i < 10 := Nat.mod_lt _ (by decide)
    simp only [Nat.ModEq,Nat.mod_eq_of_lt (lt _)]
  constructor
  · intro H i
    dsimp
    rw [← Nat.add_assoc]
    exact (E _ (by omega)).mp (H _ (by omega))
  · intro H b hb
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hb
    apply (E _ hb).mpr
    rw [Nat.add_assoc]
    exact H i

theorem decimal_cycle (ha : 1 < a) (hh : Decimal.FirstStable a h)
    {w : Decimal.Word} (hw : Decimal.APS a w) :
    From 10 a h w.length ∧ LeastPeriod 10 a w.length := by
  have sp := Decimal.Section7.spell_at hh hw
  have hf := (decimal_period ha hh.pos _).mpr sp.period
  refine ⟨hf,sp.1,⟨h,hh.pos,hf⟩,?_⟩
  rintro d hd ⟨k,_,H⟩
  apply sp.2.2 d hd
  apply (decimal_period ha hh.pos d).mp
  intro b hb
  have aux (k n) (hn : h ≤ n) : digit 10 a (n+k*w.length)=digit 10 a n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,hf _ (by omega)]
      exact ih
  rw [← aux k (b+d) (by omega),show b+d+k*w.length=b+k*w.length+d by omega,
    H _ (by have := Nat.mul_le_mul_left k sp.1; omega),aux k b hb]

end Phase
