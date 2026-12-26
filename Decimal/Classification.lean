module

public import Decimal.Odd

@[expose] public section

namespace Decimal
set_option maxHeartbeats 1500000

lemma oddTail {n s c t u : ℕ} (hn : 2 ≤ n) (ho : n%2=1) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^4=1+5^s*c)
    (ht : start2 n=t) (hu : s2 n=u) (hle : s≤u) (hv : val 5 n 1<t+u) :
    let b := if val 5 n 1≠s then 2 else 1
    let m := (tet n 2:F)*mu 4 s c
    APS n (cycle (z n 1*m^(b-1)) m) := by
  obtain ⟨htp,_,h2⟩ := odd2 hn ho
  have H (k) (hk : 1≤k) :
      val 5 n (k+1)=val 5 n k+s ∧ z n (k+1)=z n k*((tet n 2:F)*mu 4 s c) := by
    obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
    have e : (tet n (j+1+1):F)=(tet n 2:F) := by
      apply (ZMod.natCast_eq_natCast_iff ..).mpr
      exact pow4mod hn hp ((tet_four_odd ho j).trans (show tet n 1 ≡ n [MOD 4] by simp [tet,Nat.ModEq]).symm)
    have h := flow hn hp hs hc (by decide : ¬5∣4) hb (j+1) (four_delta_odd hn ho j)
    rwa [e] at h
  have hl (k) (hk : 1≤k) : val 5 n k < val 2 n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k=0
      · subst k; rw [h2,zero_add,one_mul]; omega
      have := ih (by omega)
      have := (H k (by omega)).1
      rw [h2] at *
      rw [Nat.succ_mul]; omega
  have es (k) (hk : 1≤k) : S n k=val 5 n k := by
    rw [S,ite_eq_right (by omega),st_eq,min_eq_right (hl k hk).le]
  have st (k) (hk : 1≤k) : S n (k+1)=S n k+s := by rw [es _ (by omega),es k hk,(H k hk).1]
  have hm : (tet n 2:F)*mu 4 s c ≠ 0 := by
    apply mul_ne_zero _ (mu_ne hc (by decide))
    apply (ZMod.natCast_eq_zero_iff _ _).not.mpr
    exact fun h => hp (Nat.prime_five.dvd_of_dvd_pow h)
  by_cases h : val 5 n 1≠s
  · have hf : FirstStable n 2 := by
      apply first_of (v:=s) ⟨by decide,fun k hk => st k (by omega)⟩
      intro k hk; obtain rfl : k=0 := by omega
      rw [show 0+1=1 by rfl,es _ le_rfl]; simpa [S] using h
    have A := by_orbit hn hf (fun k hk => hl k (by omega)) hm (fun k hk => (H k (by omega)).2)
    simp only [ite_eq_left h,show 2-1=1 by rfl,pow_one]
    rw [← (H 1 le_rfl).2]; exact A
  · have hf : FirstStable n 1 := by
      apply first_of (v:=s) _ (by intros; omega)
      refine ⟨le_rfl,fun k hk => ?_⟩
      by_cases h0 : k=0
      · subst k; rw [show 0+1=1 by rfl,es _ le_rfl,not_not.mp h]; simp [S]
      exact st k (by omega)
    simp only [ite_eq_right h,Nat.sub_self,pow_zero,mul_one]
    exact by_orbit hn hf hl hm (fun k hk => (H k hk).2)

theorem seven : APS 7 [2,6,8,4] := by
  have ht : tet 7 2%5=3 := by decide
  obtain ⟨v,z1⟩ := z_raw (n:=7) (k:=1) (by decide) (by decide)
  have h := oddTail (n:=7) (s:=2) (c:=96) (t:=1) (u:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by omega)
  simp only [v,z1,cast5 (tet 7 2),ht] at h
  convert h using 1; decide +kernel

theorem seventySeven : APS 77 [8,6,2,4] := by
  have ht : tet 77 2%5=2 := by
    have e : 77^77 ≡ 77^1 [MOD 5] := pow4mod (by decide) (by decide) (by decide)
    simp only [tet,pow_one]; exact e
  obtain ⟨v,z0⟩ := z_raw (n:=77) (k:=0) (by decide) (by decide)
  obtain ⟨v1,z1⟩ := flow (n:=77) (s:=1) (c:=7030608) (d:=4) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) 0 (by decide)
  rw [v] at v1
  change val 5 77 1=1 at v1
  have h := oddTail (n:=77) (s:=1) (c:=7030608) (t:=2) (u:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by omega)
  simp only [v1,z1,z0,cast5 (tet 77 2),ht,ite_false,ne_eq,not_true_eq_false] at h
  convert h using 1; decide +kernel

theorem decimal_exact (w) : (∃ n, Dom n ∧ APS n w) ↔ w ∈ W21 := by
  constructor
  · rintro ⟨n,hn,hw⟩
    obtain ⟨u,hu,h⟩ := all_base hn
    rw [hw.unique hu]; exact h.1
  · intro h
    rcases List.mem_append.mp h with he|ho
    · obtain ⟨n,hn,_,ha⟩ := (even_exact w).mpr he
      exact ⟨_,hn,ha⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨7,by unfold Dom; decide,seven⟩
    · exact ⟨77,by unfold Dom; decide,seventySeven⟩
    · exact ⟨5,by unfold Dom; decide,five_good (by decide) (by decide) (by decide)⟩
    · exact ⟨101,by unfold Dom; decide,(balanced (s:=2) (u:=1) (by decide) (by decide) (by decide) (by decide)).1⟩
    · exact ⟨901,by unfold Dom; decide,(balanced (s:=2) (u:=9) (by decide) (by decide) (by decide) (by decide)).1⟩
    · exact ⟨301,by unfold Dom; decide,(balanced (s:=2) (u:=3) (by decide) (by decide) (by decide) (by decide)).1⟩
    · exact ⟨701,by unfold Dom; decide,(balanced (s:=2) (u:=7) (by decide) (by decide) (by decide) (by decide)).1⟩
end Decimal
