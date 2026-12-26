module
public import Phase.LocalPoly
public import Phase.SignedCRT

@[expose] public section
open Filter Topology Polynomial
namespace Phase
noncomputable section

def PolyHyp (r : ℕ) (f : ℤ[X]) (x : ℕ → ℤ) :=
  (∀ n, x (n+1)=f.eval (x n)) ∧ (∀ n, err x n ≠ 0) ∧
  ∀ p : ℕ, ∀ hp : p ∈ r.primeFactors,
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    ∃ η : ℤ_[p], Tendsto (fun n => (x n : ℤ_[p])) atTop (𝓝 η) ∧ derivAt f η≠0

def DerivativeData (r : ℕ) (f : ℤ[X]) (x : ℕ → ℤ) (d : ℕ → ℕ) (u : ∀ p, ZMod p) :=
  ∀ p : ℕ, ∀ hp : p ∈ r.primeFactors,
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    ∃ η : ℤ_[p], Tendsto (fun n => (x n : ℤ_[p])) atTop (𝓝 η) ∧
      Head (derivAt f η) (d p) (u p) ∧ 0 < d p

variable {r : ℕ} {f : ℤ[X]} {x : ℕ → ℤ}

theorem simultaneous (H : PolyHyp r f x) :
    ∃ (d : ℕ → ℕ) (u : ∀ p, ZMod p) (N : ℕ), DerivativeData r f x d u ∧
      ∀ n ≥ N, ∀ p ∈ r.primeFactors,
        expo p (err x (n+1)) = expo p (err x n)+d p ∧
        leadZ p (err x (n+1)) = leadZ p (err x n)*u p := by
  classical
  have E (p : ℕ) : ∃ (d : ℕ) (u : ZMod p), ∀ hp : p ∈ r.primeFactors,
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      (∃ η : ℤ_[p], Tendsto (fun n => (x n : ℤ_[p])) atTop (𝓝 η) ∧
        Head (derivAt f η) d u ∧ 0 < d) ∧
      ∀ᶠ n in atTop, expo p (err x (n+1))=expo p (err x n)+d ∧
        leadZ p (err x (n+1))=leadZ p (err x n)*u := by
    by_cases h : p ∈ r.primeFactors
    · let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors h⟩
      obtain ⟨η,hx,he⟩ := H.2.2 p h
      obtain ⟨d,u,hd,hp,ev⟩ := polynomial_local H.1 H.2.1 hx he
      exact ⟨d,u,fun _ => ⟨⟨η,hx,hd,hp⟩,ev.mono fun _ e => e.2.2⟩⟩
    · exact ⟨0,0,fun hp => (h hp).elim⟩
  choose d u h using E
  have ev : ∀ᶠ n in atTop, ∀ p ∈ r.primeFactors,
      expo p (err x (n+1)) = expo p (err x n)+d p ∧
      leadZ p (err x (n+1)) = leadZ p (err x n)*u p :=
    r.primeFactors.eventually_all.mpr fun p hp => (h p hp).2
  obtain ⟨N,eN⟩ := eventually_atTop.1 ev
  exact ⟨d,u,N,fun p hp => (h p hp).1,eN⟩

/-- Select a slowest line, breaking ties by height at the common origin.
    After c(q)+1 more steps, no steeper line can touch it. -/
theorem affine_min (s : Finset ℕ) (hs : s.Nonempty) (d c : ℕ → ℕ) :
    ∃ q ∈ s, (∀ p ∈ s, d q ≤ d p) ∧
      ∀ j > c q, ∀ p ∈ s, c q+j*d q ≤ c p+j*d p ∧
      (c p+j*d p=c q+j*d q ↔ d p=d q ∧ c p=c q) := by
  obtain ⟨m,hm,em⟩ := s.exists_min_image d hs
  obtain ⟨q,hq,eq⟩ := (s.filter fun p => d p=d m).exists_min_image c
    ⟨m,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  obtain ⟨hq,he⟩ := Finset.mem_filter.mp hq
  refine ⟨q,hq,fun p hp => he.le.trans (em p hp),?_⟩
  intro j hj p hp
  rcases (he.le.trans (em p hp)).eq_or_lt with e|e
  · have := eq p (Finset.mem_filter.mpr ⟨hp,e.symm.trans he⟩)
    rw [e]; omega
  · have := Nat.mul_le_mul_left j (show d q+1 ≤ d p from e)
    rw [Nat.mul_succ] at this
    omega

def Lines (r : ℕ) (x : ℕ → ℤ) (d : ℕ → ℕ) (u : ∀ p, ZMod p)
    (N w : ℕ) (I : Finset ℕ) :=
  0<w ∧ I.Nonempty ∧ I ⊆ r.primeFactors ∧
  (∀ p ∈ I, d p=w) ∧ (∀ p ∈ r.primeFactors, w ≤ d p) ∧
  ∀ j, expo r (err x (N+j)) = expo r (err x N) + j*w ∧
    ∀ p ∈ r.primeFactors,
      expo p (err x (N+j)) = expo p (err x N)+j*d p ∧
      (expo p (err x (N+j))=expo r (err x (N+j)) ↔ p ∈ I) ∧
      leadZ p (err x (N+j+1))=leadZ p (err x (N+j))*u p

theorem poly_lines (hr : 1<r) (sf : Squarefree r) (H : PolyHyp r f x) :
    ∃ d u N w I, DerivativeData r f x d u ∧ Lines r x d u N w I := by
  obtain ⟨d,u,B,D,E⟩ := simultaneous H
  let c (p) := expo p (err x B)
  have A (p) (hp : p ∈ r.primeFactors) (j : ℕ) :
      expo p (err x (B+j))=c p+j*d p := by
    induction j with
    | zero => simp [c]
    | succ j ih => rw [← Nat.add_assoc,(E _ (by omega) p hp).1,ih,Nat.succ_mul,Nat.add_assoc]
  have hs : r.primeFactors.Nonempty := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show r≠1 by omega)
    exact ⟨p,hp.mem_primeFactors hd (by omega)⟩
  obtain ⟨q,hq,lo,F⟩ := affine_min _ hs d c
  obtain ⟨_,_,_,pos⟩ := D q hq
  let t := c q+1
  let I := r.primeFactors.filter fun p => d p=d q ∧ c p=c q
  have Bmin (j) : expo r (err x (B+t+j))=c q+(t+j)*d q := by
    rw [Nat.add_assoc]
    apply expo_min hr sf (H.2.1 _)
    · intro p hp; rw [A p hp]; exact (F _ (by unfold t; omega) p hp).1
    · exact ⟨q,hq,A q hq _⟩
  have init : expo r (err x (B+t))=c q+t*d q := Bmin 0
  refine ⟨d,u,B+t,d q,I,D,pos,⟨q,Finset.mem_filter.mpr ⟨hq,rfl,rfl⟩⟩,
    Finset.filter_subset _ _,fun p hp => (Finset.mem_filter.mp hp).2.1,lo,?_⟩
  intro j
  refine ⟨by rw [Bmin,init,Nat.add_mul,Nat.add_assoc],?_⟩
  intro p hp
  refine ⟨?_,?_,(E _ (by omega) p hp).2⟩
  · rw [Nat.add_assoc,A p hp,A p hp,Nat.add_mul,Nat.add_assoc]
  · rw [Bmin,Nat.add_assoc B,A p hp]
    exact (F _ (by unfold t; omega) p hp).2.trans
      ⟨fun h => Finset.mem_filter.mpr ⟨hp,h⟩,fun h => (Finset.mem_filter.mp h).2⟩
end
end Phase
