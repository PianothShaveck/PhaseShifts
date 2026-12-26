module
public import Phase.Lines

@[expose] public section
open Polynomial ArithmeticFunction
namespace Phase
noncomputable section

def weight (r w : ℕ) (I : Finset ℕ) (u : ∀ p, ZMod p) (p : ℕ) : ZMod p :=
  if p ∈ I then u p * ((↑(r/p):ZMod p)^w)⁻¹ else 0

def errPeriod (r : ℕ) (x : ℕ → ℤ) (l : ℕ) :=
  ∃ K : ℕ, ∀ n ≥ K, leadZ r (err x (n+l))=leadZ r (err x n)

variable {r N w : ℕ} {I : Finset ℕ} {f : ℤ[X]} {x : ℕ → ℤ}
  {d : ℕ → ℕ} {u : ∀ p, ZMod p}

theorem poly_step (hr : 1<r) (sf : Squarefree r) (nz : ∀ n, err x n≠0)
    (L : Lines r x d u N w I) (j : ℕ) :
    leadZ r (err x (N+j+1))=leadZ r (err x (N+j))*crt r (weight r w I u) := by
  obtain ⟨_,_,_,_,_,L⟩ := L
  apply crt_ext hr sf
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have E := (L j).2 p hp
  have F := (L (j+1)).2 p hp
  rw [map_mul,proj_crt,signed_crt sf hp (nz _),signed_crt sf hp (nz _),
    Nat.add_assoc N j,weight]
  by_cases h : p ∈ I
  · rw [ite_eq_left (F.2.1.mpr h),ite_eq_left (E.2.1.mpr h),ite_eq_left h,← Nat.add_assoc N j,E.2.2,
      Nat.add_assoc N j,(L (j+1)).1,(L j).1,Nat.succ_mul,← Nat.add_assoc,
      pow_add _ _ w,mul_inv]
    ring
  · simp [F.2.1,E.2.1,h]

theorem poly_geometric (hr : 1<r) (sf : Squarefree r) (nz : ∀ n, err x n≠0)
    (L : Lines r x d u N w I) (j l : ℕ) :
    leadZ r (err x (N+j+l))=leadZ r (err x (N+j))*crt r (weight r w I u)^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc (N+j),Nat.add_assoc N j l,poly_step hr sf nz L,
        ← Nat.add_assoc N j l,ih,pow_succ,mul_assoc]

theorem period_criterion (hr : 1<r) (sf : Squarefree r) (nz : ∀ n, err x n≠0)
    (L : Lines r x d u N w I) (l : ℕ) :
    errPeriod r x l ↔ (I.lcm fun p => orderOf (weight r w I u p)) ∣ l := by
  rw [Finset.lcm_dvd_iff]
  constructor
  · rintro ⟨K,hK⟩ p hp
    have pr := L.2.2.1 hp
    have H := hK (N+K) (by omega)
    rw [poly_geometric hr sf nz L] at H
    have H' := congrArg (proj pr) H
    rw [map_mul,map_pow,proj_crt] at H'
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors pr⟩
    have hn : proj pr (leadZ r (err x (N+K)))≠0 := by
      rw [signed_crt sf pr (nz _),ite_eq_left (((L.2.2.2.2.2 K).2 p pr).2.1.mpr hp)]
      exact mul_ne_zero (leadZ_ne (Nat.prime_of_mem_primeFactors pr).one_lt (nz _))
        (inv_ne_zero (pow_ne_zero _ (cf_ne sf pr)))
    exact orderOf_dvd_iff_pow_eq_one.mpr (mul_left_cancel₀ hn (H'.trans (mul_one _).symm))
  · intro h
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [poly_geometric hr sf nz L]
    apply crt_ext hr sf
    intro p hp
    rw [map_mul,map_pow,proj_crt]
    by_cases hI : p ∈ I
    · rw [orderOf_dvd_iff_pow_eq_one.mp (h p hI),mul_one]
    · rw [signed_crt sf hp (nz _),ite_eq_right (mt (((L.2.2.2.2.2 j).2 p hp).2.1.mp) hI),zero_mul]

theorem polynomial_law (hr : 1<r) (sf : Squarefree r) (H : PolyHyp r f x) :
    ∃ d u N w I, DerivativeData r f x d u ∧ Lines r x d u N w I ∧
      (∀ j, leadZ r (err x (N+j)) = leadZ r (err x N) * (crt r (weight r w I u))^j) ∧
      ∃ L : ℕ, 0<L ∧ L ∣ carmichael r ∧ errPeriod r x L ∧
        ∀ l, errPeriod r x l ↔ L ∣ l := by
  obtain ⟨d,u,N,w,I,D,A⟩ := poly_lines hr sf H
  let L := I.lcm fun p => orderOf (weight r w I u p)
  have ep (l) : errPeriod r x l ↔ L ∣ l := period_criterion hr sf H.2.1 A l
  have dvd : L ∣ carmichael r := by
    apply Finset.lcm_dvd_iff.mpr
    intro p hp
    have pr := A.2.2.1 hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors pr⟩
    obtain ⟨_,_,hu,_⟩ := D p pr
    have hne : weight r w I u p ≠ 0 := by
      rw [weight,ite_eq_left hp]
      exact mul_ne_zero hu.1 (inv_ne_zero (pow_ne_zero _ (cf_ne sf pr)))
    obtain ⟨a,ha⟩ := isUnit_iff_ne_zero.mpr hne
    rw [← ha,orderOf_units]
    exact (orderOf_dvd_of_pow_eq_one (pow_carmichael a)).trans
      (carmichael_dvd (Nat.dvd_of_mem_primeFactors pr))
  have pos : 0<L := Nat.pos_of_dvd_of_pos (dvd.trans (carmichael_dvd_totient r))
    (Nat.totient_pos.mpr (by omega))
  exact ⟨d,u,N,w,I,D,A,fun j => poly_geometric hr sf H.2.1 A 0 j,L,pos,dvd,
    (ep L).mpr (dvd_refl _),ep⟩
end
end Phase
