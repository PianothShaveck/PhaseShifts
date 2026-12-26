module
public import Phase.Tie

@[expose] public section

namespace Phase

theorem family_congruence {r t u j m : ℕ} (ht : 2 ≤ t) (hd : r^j ∣ m) :
    (1+r^t*u)^m-1 ≡ m*r^t*u [MOD r^(j+t+1)] := by
  obtain ⟨l,rfl⟩ := hd
  have H : Lead r (1+r^t*u) t (u:ZMod r) := ⟨u,rfl,rfl⟩
  obtain ⟨w,hw,eq⟩ := H.power (by omega) (.inl ht) j l
  have he : w ≡ u*l [MOD r] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by rw [Nat.cast_mul,eq])
  rw [hw,Nat.add_sub_cancel_left,add_comm j t,pow_succ,
    show r^j*l*r^t*u = r^(t+j)*(u*l) by rw [pow_add];ring]
  exact he.mul_left' _

end Phase

namespace Decimal

theorem odd_five {a : ℕ} (ha : 2≤a) (ho : a%2=1) (hp : 5∣a) :
    APS a [5] ∧ ∃ h, FirstStable a h ∧ 2≤h ∧ Stable a h (s2 a) ∧
      ∀ k ≥ h, val 2 a k < val 5 a k := by
  have F := five_good ha ho hp
  obtain ⟨h,H,_,sp,_⟩ := F
  have only (k) (hk : h≤k) : val 2 a k < val 5 a k := by
    obtain ⟨i,rfl⟩ : ∃ i,k=h+i := ⟨k-h,by omega⟩
    have e := sp i
    have l : readAt [5] i=5 := by unfold readAt; rw [show i % [5].length=0 by change i%1=0;omega];rfl
    rw [l] at e
    change (10-tag a (h+i)%10)%10=5 at e
    obtain ⟨_,ht,h2,h5⟩ := tag_data ha (h+i)
    have d := (PhaseValuation.nonzero ht).mp (show 5 ∣ tag a (h+i) by omega)
    have g := mt (PhaseValuation.nonzero ht).mpr (show ¬2 ∣ tag a (h+i) by omega)
    omega
  have hv := odd2 ha ho
  have hs (k) (hk : h≤k) : S a k=start2 a + k*s2 a := by
    have := H.pos
    rw [S,ite_eq_right (by omega),st_eq,min_eq_left (only k hk).le,hv.2.2]
  obtain ⟨v,V⟩ := H.1
  have e := V.2 h (by omega)
  rw [hs _ (by omega),hs h le_rfl,Nat.succ_mul] at e
  have eq : v=s2 a := by omega
  subst v
  refine ⟨five_good ha ho hp,h,H,?_,V,only⟩
  have := H.pos
  by_contra! hh
  have g := V.2 0 (by omega)
  rw [hs _ (by omega),show S a 0=0 by rfl,zero_add,one_mul] at g
  have := hv.1
  omega

end Decimal
