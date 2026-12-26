module
public import Phase.Table

@[expose] public section
open ArithmeticFunction Finset
namespace Phase
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def lambdaCalc (r : ℕ) :=
  r.primeFactors.lcm fun p =>
    let e := r.factorization p
    if p=2 then (if e=2 then 2 else 2^(e-2)) else (p^e).totient

theorem lambda_calc (r : ℕ) (hr : 1<r) : carmichael r = lambdaCalc r := by
  let : NeZero r := ⟨by omega⟩
  rw [carmichael_factorization,lambdaCalc]
  apply lcm_congr rfl
  intro p hp
  dsimp only
  split
  next h =>
    subst p
    split
    next he => rw [he,carmichael_two_pow_of_le_two le_rfl];rfl
    next he => exact carmichael_two_pow_of_ne_two he
  next h => exact carmichael_pow_of_prime_ne_two _ (Nat.prime_of_mem_primeFactors hp) h

def evenSample := (Icc 2 10000).filter fun a : ℕ => a%2=0 ∧ ¬5∣a
def forecastSample := ((Icc 2 30) ×ˢ (Icc 2 50)).filter fun t : ℕ × ℕ =>
  Squarefree t.1 ∧ ¬t.1 ∣ t.2

theorem even_size : evenSample.card=4000 := by decide +kernel
theorem forecast_size : forecastSample.card=785 := by decide +kernel

theorem order_size :
    (∑ r ∈ Icc 2 60, (carmichael r).divisors.card) = 270 := by
  calc
    _ = ∑ r ∈ Icc 2 60, (lambdaCalc r).divisors.card := by
        apply sum_congr rfl
        intro r hr
        rw [lambda_calc r (mem_Icc.mp hr).1]
    _ = 270 := by decide +kernel

theorem finite_even (a : ℕ) (ha : a ∈ evenSample) :
    ∃ s c, 0<s ∧ ¬5∣c ∧ a^Decimal.ord a=1+5^s*c ∧
      Decimal.FirstStable a (Decimal.anchor a s) ∧ Decimal.APS a (Decimal.prediction a s c) := by
  obtain ⟨h,he,hp⟩ := mem_filter.mp ha
  have hn := (mem_Icc.mp h).1
  obtain ⟨s,c,hs,hc,eq⟩ := Decimal.params hn he hp
  exact ⟨s,c,hs,hc,eq,(Decimal.pre hn he hp hs hc eq).1,
    (Decimal.even_formula hn he hp hs hc eq).1⟩

theorem finite_forecast (r a : ℕ) (h : (r,a) ∈ forecastSample) :
    ∃ k v, Anchor r a k v ∧ ∀ j ≤ 2, ∀ n > k+j,
      tower a n + r^count r a (k+j)*(digit r a (k+j)).val ≡ tower a (k+j)
        [MOD r^(count r a (k+j)+1)] := by
  obtain ⟨hh,sf,hn⟩ := mem_filter.mp h
  obtain ⟨rr,aa⟩ := mem_product.mp hh
  have hr := (mem_Icc.mp rr).1
  have ha := (mem_Icc.mp aa).1
  obtain ⟨k,v,hv,H,_⟩ := squarefree_law ha hr sf hn
  exact ⟨k,v,H,fun j _ n en => (forecast ha hr hv.pos H (Nat.le_add_right k j) en).1⟩

theorem construction_orders {r d : ℕ} (hr : 1<r) (hd : d ∣ carmichael r) :
    ∃ u : ℕ, 0<u ∧ u<r ∧ u.Coprime r ∧ ∀ t ≥ 2,
      Anchor r (1+r^t*u) 2 t ∧ LeastPeriod r (1+r^t*u) d ∧
      ∀ b ≥ 1, count r (1+r^t*u) b=t*(b+1) ∧ digit r (1+r^t*u) b = -(u : ZMod r)^(b+1) := by
  let : NeZero r := ⟨by omega⟩
  rw [carmichael_eq_exponent' r] at hd
  obtain ⟨g,hg⟩ := Monoid.exists_orderOf_eq_exponent
    (Monoid.ExponentExists.of_finite (G := (ZMod r)ˣ))
  rw [← hg] at hd
  let v := g ^ (orderOf g / d)
  have ho : orderOf v = d := orderOf_pow_orderOf_div (orderOf_pos g).ne' hd
  let u := (v : ZMod r).val
  have he : (u:ZMod r)=(v:ZMod r) := ZMod.natCast_zmod_val _
  have hu := (ZMod.isUnit_iff_coprime u r).mp (he.symm ▸ v.isUnit)
  have hv : ZMod.unitOfCoprime u hu = v := Units.ext he
  have pos : 0<u := by
    by_contra! h
    rw [show u=0 by omega,Nat.coprime_zero_left] at hu
    omega
  refine ⟨u,pos,ZMod.val_lt _,hu,fun t ht => ⟨family_anchor hr ht hu,?_,family_formula hr ht hu⟩⟩
  rw [← ho,← hv]
  exact family_least hr ht hu
end
end Phase
