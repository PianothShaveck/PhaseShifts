module
public import Phase.Examples

@[expose] public section
namespace Decimal
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Table 1 in order. A zero in this legacy fourth field omits the ratio test here.
PhaseV5.table_v5 checks every cyclic pair. Only the word 5 has undefined ratio. -/
def witnesses : List (ℕ × ℕ × Word × ℕ) :=
  [(48,2,[2],1),
   (9,1,[2],1),
   (36,2,[4],1),
   (11,2,[4],1),
   (52,2,[6],1),
   (83,2,[6],1),
   (2,3,[8],1),
   (53,1,[8],1),
   (18,3,[2,8],4),
   (33,1,[2,8],4),
   (88,2,[8,2],4),
   (39,1,[8,2],4),
   (12,2,[4,6],4),
   (3,2,[4,6],4),
   (16,2,[6,4],4),
   (41,2,[6,4],4),
   (72,2,[2,4,8,6],2),
   (21,2,[2,4,8,6],2),
   (4,2,[6,2,4,8],2),
   (13,1,[6,2,4,8],2),
   (28,2,[4,8,6,2],2),
   (19,1,[4,8,6,2],2),
   (77,1,[8,6,2,4],2),
   (6,3,[4,2,6,8],3),
   (73,1,[4,2,6,8],3),
   (32,2,[8,4,2,6],3),
   (31,2,[8,4,2,6],3),
   (8,2,[6,8,4,2],3),
   (29,1,[6,8,4,2],3),
   (7,2,[2,6,8,4],3),
   (5,4,[5],0),
   (101,2,[9],0),
   (301,2,[3,9,7,1],0),
   (701,2,[7,9,3,1],0),
   (901,2,[1,9],0)]

theorem odd_height (n h : ℕ) (e : 2≤n ∧ n%2=1 ∧ ¬5∣n ∧ val 5 n 1 ≤ start2 n+s2 n ∧
    s5 n ≤ s2 n ∧ (if val 5 n 1=s5 n then 1 else 2) = h) : FirstStable n h := by
  obtain ⟨hn,ho,hp,h1,h2,rfl⟩ := e
  have E := Section7.odd_counts hn ho hp rfl rfl h1 h2
  split
  next he =>
    have st : Stable n 1 (s5 n) := by
      refine ⟨le_rfl,?_⟩
      rintro (_|k) _
      · rw [E,he,show S n 0=0 by rfl,zero_mul,add_zero,zero_add]
      · rw [E,E,Nat.succ_mul,Nat.add_assoc]
    exact ⟨⟨_,st⟩,fun _ _ h => h.1⟩
  next he =>
    exact (Section7.start_two (a:=n) (v:=s5 n) (fun k => by rw [E,E,Nat.succ_mul,Nat.add_assoc])
      (by rw [E 0,zero_mul,add_zero];exact he)).1

theorem even_height (n h : ℕ) (e : 2≤n ∧ n%2=0 ∧ ¬5∣n ∧
    anchor n (padicValNat 5 (n^ord n-1))=h) : FirstStable n h := by
  obtain ⟨hn,he,hp,rfl⟩ := e
  obtain ⟨s,c,hs,hc,hb⟩ := params hn he hp
  rw [Phase.val_exact (by decide : 1<5) (show n^ord n-1=5^s*c by omega) hc]
  exact (pre hn he hp hs hc hb).1

theorem table_heights : ∀ t ∈ witnesses, FirstStable t.1 t.2.1 := by
  intro t ht
  simp only [witnesses,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact even_height 48 2 (by decide +kernel)
  · exact odd_height 9 1 (by decide +kernel)
  · exact even_height 36 2 (by decide +kernel)
  · exact odd_height 11 2 (by decide +kernel)
  · exact even_height 52 2 (by decide +kernel)
  · exact odd_height 83 2 (by decide +kernel)
  · exact even_height 2 3 (by decide +kernel)
  · exact odd_height 53 1 (by decide +kernel)
  · exact even_height 18 3 (by decide +kernel)
  · exact odd_height 33 1 (by decide +kernel)
  · exact even_height 88 2 (by decide +kernel)
  · exact odd_height 39 1 (by decide +kernel)
  · exact even_height 12 2 (by decide +kernel)
  · exact odd_height 3 2 (by decide +kernel)
  · exact even_height 16 2 (by decide +kernel)
  · exact odd_height 41 2 (by decide +kernel)
  · exact even_height 72 2 (by decide +kernel)
  · exact odd_height 21 2 (by decide +kernel)
  · exact even_height 4 2 (by decide +kernel)
  · exact odd_height 13 1 (by decide +kernel)
  · exact even_height 28 2 (by decide +kernel)
  · exact odd_height 19 1 (by decide +kernel)
  · exact odd_height 77 1 (by decide +kernel)
  · exact even_height 6 3 (by decide +kernel)
  · exact odd_height 73 1 (by decide +kernel)
  · exact even_height 32 2 (by decide +kernel)
  · exact odd_height 31 2 (by decide +kernel)
  · exact even_height 8 2 (by decide +kernel)
  · exact odd_height 29 1 (by decide +kernel)
  · exact odd_height 7 2 (by decide +kernel)
  · exact five_counts.2.1
  · exact odd_height 101 2 (by decide +kernel)
  · exact odd_height 301 2 (by decide +kernel)
  · exact odd_height 701 2 (by decide +kernel)
  · exact odd_height 901 2 (by decide +kernel)

/-- Heights, parity-specific first occurrences and the actual quotient of two consecutive shifts. -/
theorem table_one :
    W21.length=21 ∧ W21.Nodup ∧ E14.length=14 ∧ E14.Nodup ∧ witnesses.length=35 ∧
    (∀ w, w ∈ W21 ↔ ∃ t ∈ witnesses, t.2.2.1=w) ∧
    (∀ w, w ∈ E14 ↔ ∃ t ∈ witnesses, t.1%2=0 ∧ t.2.2.1=w) ∧
    ∀ t ∈ witnesses, let (a,h,w,m) := t;
      FirstAt (fun n => n%2=a%2) a w ∧ FirstStable a h ∧
      (m≠0 → (phaseDigit a h : ZMod 5) ≠ 0 ∧
        (phaseDigit a (h+1) : ZMod 5) / phaseDigit a h = m) := by
  have all : ∀ w ∈ W21, ∃ t ∈ witnesses, t.2.2.1=w := by decide +kernel
  have ev : ∀ w ∈ E14, ∃ t ∈ witnesses, t.1%2=0 ∧ t.2.2.1=w := by decide +kernel
  have check : ∀ t ∈ witnesses, let (a,_,w,m) := t;
      w ∈ W21 ∧ (a%2=0 → w ∈ E14) ∧
      ((a%2=0 ∧ (a,w) ∈ evenRows) ∨ (a%2=1 ∧ (a,w) ∈ oddRows)) ∧
      (m≠0 → (readAt w 0:ZMod 5)≠0 ∧ (readAt w 1:ZMod 5) / readAt w 0=m) := by decide +kernel
  refine ⟨rfl,by decide +kernel,rfl,by decide +kernel,rfl,?_,?_,?_⟩
  · intro w
    refine ⟨all w,?_⟩
    rintro ⟨⟨a,h,w,m⟩,ht,rfl⟩
    exact (check _ ht).1
  · intro w
    refine ⟨ev w,?_⟩
    rintro ⟨⟨a,h,w,m⟩,ht,he,rfl⟩
    exact (check _ ht).2.1 he
  · rintro ⟨a,h,w,m⟩ ht
    dsimp only
    obtain ⟨_,_,par,rat⟩ := check _ ht
    have H := table_heights _ ht
    have F : FirstAt (fun n => n%2=a%2) a w := by
      rcases par with ⟨e,q⟩|⟨e,q⟩
      · rw [e]; exact order_even.2.2.2 _ q
      · rw [e]; exact order_odd.2.2.2 _ q
    refine ⟨F,H,?_⟩
    have R := (Section7.spell_at H F.2.2.1).2.1
    rw [show phaseDigit a (h+1)=readAt w 1 from R 1,show phaseDigit a h=readAt w 0 from R 0]
    exact rat
end Decimal
