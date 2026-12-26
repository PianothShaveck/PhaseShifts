module

public import Decimal.Even

@[expose] public section

namespace Decimal
set_option maxHeartbeats 1500000
def step (s : ℕ) := 2^(2*s)*5^(s+1)
theorem progression {n s c} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^ord n=1+5^s*c) (j : ℕ) :
    let a := n+step s*j
    Dom a ∧ Even a ∧ APS a (prediction n s c) := by
  let a := n+step s*j
  have ha : n≤a := Nat.le_add_right ..
  have e : n ≡ a [MOD step s] := Nat.left_modEq_add_iff.mpr (dvd_mul_right ..)
  have e2 := e.of_dvd (show 2^(2*s)∣step s from dvd_mul_right ..)
  have e4 : n%4=a%4 := e2.of_dvd (show 2^2∣2^(2*s) from pow_dvd_pow _ (by omega))
  have e5 := e.of_dvd (show 5^(s+1)∣step s from dvd_mul_left ..)
  have e1 : n%5=a%5 := e5.of_dvd (dvd_pow_self _ (by omega))
  have hd : ord n=ord a := by rw [ord,ord,e1]
  have hm : mid n=mid a := by rw [mid,mid,e1,e4]
  have hh : anchor n s=anchor a s := by
    simp only [anchor,e1,hm,e2.dvd_iff (dvd_refl _)]
  have heq := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left ha (ord n))).mp (e5.pow (ord n))
  obtain ⟨q,hq⟩ := heq
  have h' : a^ord a=1+5^s*(c+5*q) := by
    rw [← hd,show a^ord n=n^ord n+5^(s+1)*q by have := Nat.pow_le_pow_left ha (ord n); omega,hb]
    ring
  have H := (even_formula (n:=a) (by omega) (by omega) (by omega) hs (by omega) h').1
  have eq : mu (ord a) s (c+5*q)=mu (ord n) s c := by
    rw [hd,mu,mu,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show (5:F)=0 by decide,zero_mul,add_zero]
  have E : prediction a s (c+5*q)=prediction n s c := by
    simp only [prediction,eq,ratio,e1,hm,hh]
  rw [E] at H
  exact ⟨⟨by omega,by omega⟩,Nat.even_iff.mpr (by omega),H⟩

def Family (w : Word) := ∃ n p : ℕ, 0<p ∧ ∀ j, Dom (n+p*j) ∧ Even (n+p*j) ∧ APS (n+p*j) w

lemma exhibit (n s c : ℕ) {w} (h : 2 ≤ n ∧ n%2=0 ∧ ¬5∣n ∧ 0<s ∧ ¬5∣c ∧
    n^ord n=1+5^s*c ∧ prediction n s c=w) : Family w := by
  obtain ⟨hn,he,hp,hs,hc,hb,rfl⟩ := h
  exact ⟨n,step s,by unfold step; positivity,progression hn he hp hs hc hb⟩

theorem families {w} (hw : w ∈ E14) : Family w := by
  simp only [E14,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exhibit 48 1 1061683 (by decide +kernel)
  · exact exhibit 36 1 7 (by decide +kernel)
  · exact exhibit 52 1 1462323 (by decide +kernel)
  · exact exhibit 2 1 3 (by decide +kernel)
  · exact exhibit 18 2 4199 (by decide +kernel)
  · exact exhibit 88 1 11993907 (by decide +kernel)
  · exact exhibit 12 1 4147 (by decide +kernel)
  · exact exhibit 16 1 3 (by decide +kernel)
  · exact exhibit 6 1 1 (by decide +kernel)
  · exact exhibit 32 2 41943 (by decide +kernel)
  · exact exhibit 8 1 819 (by decide +kernel)
  · exact exhibit 72 1 5374771 (by decide +kernel)
  · exact exhibit 4 1 3 (by decide +kernel)
  · exact exhibit 28 1 122931 (by decide +kernel)

theorem even_exact (w) : (∃ a, Dom a ∧ Even a ∧ APS a w) ↔ w ∈ E14 := by
  constructor
  · rintro ⟨a,ha,he,hw⟩
    obtain ⟨u,hu,h⟩ := even_all ha he
    rwa [hw.unique hu]
  · intro h
    obtain ⟨n,p,_,g⟩ := families h
    exact ⟨_,g 0⟩
end Decimal
