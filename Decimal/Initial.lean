module

public import Decimal.Classification

@[expose] public section

namespace Decimal
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
def initial : List Word := [[],[],[8],[4,6],[6,2,4,8],[5],[4,2,6,8],[2,6,8,4],[6,8,4,2],[2],[],[4],[4,6],[6,2,4,8],[8],[5],[6,4],[4],[2,8],[4,8,6,2],[],[2,4,8,6],[6,2,4,8],[2,4,8,6],[8],[5],[4,6],[2,6,8,4],[4,8,6,2],[6,8,4,2],[],[8,4,2,6],[8,4,2,6],[2,8],[2,8],[5],[4],[2,6,8,4],[2,8],[8,2],[],[6,4],[4,2,6,8],[4,6],[4,2,6,8],[5],[4,8,6,2],[4],[2],[6,8,4,2],[],[5],[6],[8],[6,2,4,8],[5],[8,4,2,6],[2,6,8,4],[4,2,6,8],[2],[],[4],[2,8],[8,4,2,6],[8],[5],[4,6],[6,4],[6,8,4,2],[4,8,6,2],[],[2,4,8,6],[2,4,8,6],[4,2,6,8],[4,2,6,8],[5],[4,8,6,2],[8,6,2,4],[6,2,4,8],[6,8,4,2],[],[8,4,2,6],[6,2,4,8],[6],[2,8],[5],[4],[8,6,2,4],[8,2]]
def entry (a : ℕ) := initial[a]?.getD []
def firstBase : Word → ℕ
  | [8] => 2
  | [4,6] => 3
  | [6,2,4,8] => 4
  | [5] => 5
  | [4,2,6,8] => 6
  | [2,6,8,4] => 7
  | [6,8,4,2] => 8
  | [2] => 9
  | [4] => 11
  | [6,4] => 16
  | [2,8] => 18
  | [4,8,6,2] => 19
  | [2,4,8,6] => 21
  | [8,4,2,6] => 31
  | [8,2] => 39
  | [6] => 52
  | [8,6,2,4] => 77
  | [9] => 101
  | [3,9,7,1] => 301
  | [7,9,3,1] => 701
  | [1,9] => 901
  | _ => 0
lemma evenAt (n s c : ℕ) (h : 2≤n ∧ n%2=0 ∧ ¬5∣n ∧ 0<s ∧ ¬5∣c ∧
    n^ord n=1+5^s*c ∧ prediction n s c=entry n) : APS n (entry n) := by
  obtain ⟨hn,he,hp,hs,hc,hb,e⟩ := h
  rw [← e]; exact (even_formula hn he hp hs hc hb).1
lemma oddAt (n s c : ℕ) (h : 2≤n ∧ n%2=1 ∧ ¬5∣n ∧ 0<s ∧ ¬5∣c ∧
    n^4=1+5^s*c ∧ s≤s2 n ∧ val 5 n 1<start2 n+s2 n ∧
    (let b := if val 5 n 1≠s then 2 else 1
     let m := (tet n 2:F)*mu 4 s c
     cycle (z n 1*m^(b-1)) m=entry n)) : APS n (entry n) := by
  obtain ⟨hn,ho,hp,hs,hc,hb,hl,hv,e⟩ := h
  rw [← e]; exact oddTail hn ho hp hs hc hb rfl rfl hl hv
lemma fiftyOne : APS 51 [5] := by
  have hn : 2≤51 := by decide
  have ho : 51%2=1 := by decide
  have hp : ¬5∣51 := by decide
  have h2 := (odd2 hn ho).2.2
  have h2s : s2 51=2 := by decide +kernel
  have h5s : s5 51=2 := by decide +kernel
  have h2i : start2 51=1 := by decide +kernel
  have h5i := (init5_one hn (by decide)).2
  have step5 (k : ℕ) (hk : 1≤k) : val 5 51 (k+1)=val 5 51 k+2 := by
    obtain ⟨i,rfl⟩ : ∃ i,k=i+1 := ⟨k-1,by omega⟩
    rw [(next5 hn hp _ (four_delta_odd hn ho i)).1,h5s]
  obtain ⟨b,hb,h⟩ := win_linear (n:=51) (s:=2) (t:=2) (val 2 51) (val 5 51) (st_eq 51)
    (by intro k _; rw [h2,h2,h2s,Nat.succ_mul]; omega) step5 (by decide)
    (by rw [h2,h2s,h2i,h5i,h5s]; decide) (by rw [h2,h2s,h2i,h5i,h5s]; decide)
  exact good2 hn hb h

theorem initial_correct (n : ℕ) (hn : Dom n) (hlt : n<89) : APS n (entry n) := by
  have h := List.mem_range.mpr hlt
  rw [show List.range 89=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88] by decide] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exfalso; unfold Dom at hn; omega
  · exfalso; unfold Dom at hn; omega
  · exact evenAt 2 1 3 (by decide +kernel)
  · exact oddAt 3 1 16 (by decide +kernel)
  · exact evenAt 4 1 3 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 6 1 1 (by decide +kernel)
  · exact seven
  · exact evenAt 8 1 819 (by decide +kernel)
  · exact oddAt 9 1 1312 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 11 1 2928 (by decide +kernel)
  · exact evenAt 12 1 4147 (by decide +kernel)
  · exact oddAt 13 1 5712 (by decide +kernel)
  · exact evenAt 14 1 39 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 16 1 3 (by decide +kernel)
  · exact oddAt 17 1 16704 (by decide +kernel)
  · exact evenAt 18 2 4199 (by decide +kernel)
  · exact oddAt 19 1 26064 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 21 1 38896 (by decide +kernel)
  · exact evenAt 22 1 46851 (by decide +kernel)
  · exact oddAt 23 1 55968 (by decide +kernel)
  · exact evenAt 24 2 23 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 26 2 1 (by decide +kernel)
  · exact oddAt 27 1 106288 (by decide +kernel)
  · exact evenAt 28 1 122931 (by decide +kernel)
  · exact oddAt 29 1 141456 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 31 1 184704 (by decide +kernel)
  · exact evenAt 32 2 41943 (by decide +kernel)
  · exact oddAt 33 1 237184 (by decide +kernel)
  · exact evenAt 34 1 231 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 36 1 7 (by decide +kernel)
  · exact oddAt 37 1 374832 (by decide +kernel)
  · exact evenAt 38 1 417027 (by decide +kernel)
  · exact oddAt 39 1 462688 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 41 1 565152 (by decide +kernel)
  · exact evenAt 42 1 622339 (by decide +kernel)
  · exact oddAt 43 2 136752 (by decide +kernel)
  · exact evenAt 44 1 387 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 46 1 9 (by decide +kernel)
  · exact oddAt 47 1 975936 (by decide +kernel)
  · exact evenAt 48 1 1061683 (by decide +kernel)
  · exact oddAt 49 2 230592 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact fiftyOne
  · exact evenAt 52 1 1462323 (by decide +kernel)
  · exact oddAt 53 1 1578096 (by decide +kernel)
  · exact evenAt 54 1 583 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 56 1 11 (by decide +kernel)
  · exact oddAt 57 3 84448 (by decide +kernel)
  · exact evenAt 58 1 2263299 (by decide +kernel)
  · exact oddAt 59 1 2423472 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 61 1 2769168 (by decide +kernel)
  · exact evenAt 62 1 2955267 (by decide +kernel)
  · exact oddAt 63 1 3150592 (by decide +kernel)
  · exact evenAt 64 1 819 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 66 1 13 (by decide +kernel)
  · exact oddAt 67 1 4030224 (by decide +kernel)
  · exact evenAt 68 3 171051 (by decide +kernel)
  · exact oddAt 69 1 4533424 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 71 1 5082336 (by decide +kernel)
  · exact evenAt 72 1 5374771 (by decide +kernel)
  · exact oddAt 73 1 5679648 (by decide +kernel)
  · exact evenAt 74 2 219 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 76 2 3 (by decide +kernel)
  · exact seventySeven
  · exact evenAt 78 1 7403011 (by decide +kernel)
  · exact oddAt 79 1 7790016 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 81 1 8609344 (by decide +kernel)
  · exact evenAt 82 2 1808487 (by decide +kernel)
  · exact oddAt 83 1 9491664 (by decide +kernel)
  · exact evenAt 84 1 1411 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 86 1 17 (by decide +kernel)
  · exact oddAt 87 1 11457952 (by decide +kernel)
  · exact evenAt 88 1 11993907 (by decide +kernel)
end Decimal
