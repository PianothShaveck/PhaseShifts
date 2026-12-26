module

public import Decimal.Initial

@[expose] public section

namespace Decimal
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
def evenBase : Word → ℕ
  | [8] => 2
  | [6,2,4,8] => 4
  | [4,2,6,8] => 6
  | [6,8,4,2] => 8
  | [4,6] => 12
  | [6,4] => 16
  | [2,8] => 18
  | [4,8,6,2] => 28
  | [8,4,2,6] => 32
  | [4] => 36
  | [2] => 48
  | [6] => 52
  | [2,4,8,6] => 72
  | [8,2] => 88
  | _ => 0
def oddBase : Word → ℕ
  | [4,6] => 3
  | [5] => 5
  | [2,6,8,4] => 7
  | [2] => 9
  | [4] => 11
  | [6,2,4,8] => 13
  | [4,8,6,2] => 19
  | [2,4,8,6] => 21
  | [6,8,4,2] => 29
  | [8,4,2,6] => 31
  | [2,8] => 33
  | [8,2] => 39
  | [6,4] => 41
  | [8] => 53
  | [4,2,6,8] => 73
  | [8,6,2,4] => 77
  | [6] => 83
  | [9] => 101
  | [3,9,7,1] => 301
  | [7,9,3,1] => 701
  | [1,9] => 901
  | _ => 0
def rows : List (ℕ × Word) := [(2,[8]),(3,[4,6]),(4,[6,2,4,8]),(5,[5]),(6,[4,2,6,8]),(7,[2,6,8,4]),(8,[6,8,4,2]),(9,[2]),(11,[4]),(16,[6,4]),(18,[2,8]),(19,[4,8,6,2]),(21,[2,4,8,6]),(31,[8,4,2,6]),(39,[8,2]),(52,[6]),(77,[8,6,2,4]),(101,[9]),(301,[3,9,7,1]),(701,[7,9,3,1]),(901,[1,9])]
def evenRows : List (ℕ × Word) := [(2,[8]),(4,[6,2,4,8]),(6,[4,2,6,8]),(8,[6,8,4,2]),(12,[4,6]),(16,[6,4]),(18,[2,8]),(28,[4,8,6,2]),(32,[8,4,2,6]),(36,[4]),(48,[2]),(52,[6]),(72,[2,4,8,6]),(88,[8,2])]
def oddRows : List (ℕ × Word) := [(3,[4,6]),(5,[5]),(7,[2,6,8,4]),(9,[2]),(11,[4]),(13,[6,2,4,8]),(19,[4,8,6,2]),(21,[2,4,8,6]),(29,[6,8,4,2]),(31,[8,4,2,6]),(33,[2,8]),(39,[8,2]),(41,[6,4]),(53,[8]),(73,[4,2,6,8]),(77,[8,6,2,4]),(83,[6]),(101,[9]),(301,[3,9,7,1]),(701,[7,9,3,1]),(901,[1,9])]

def FirstAt (P : ℕ → Prop) (n : ℕ) (w : Word) :=
  Dom n ∧ P n ∧ APS n w ∧ ∀ a, Dom a → P a → APS a w → n ≤ a

def Ordered (P : ℕ → Prop) (ws : List Word) (xs : List (ℕ × Word)) :=
  (xs.map Prod.fst).Pairwise (· < ·) ∧ (xs.map Prod.snd).Nodup ∧
  (∀ w, w ∈ ws ↔ w ∈ xs.map Prod.snd) ∧
  ∀ r ∈ xs, FirstAt P r.1 r.2

def Early (n : ℕ) (w : Word) := 2≤n ∧ ¬10∣n ∧
  ((n<89 ∧ entry n=w) ∨ (n=101 ∧ w=[9]) ∨ (n=301 ∧ w=[3,9,7,1]) ∨
    (n=701 ∧ w=[7,9,3,1]) ∨ (n=901 ∧ w=[1,9]))
instance (n w) : Decidable (Early n w) := by unfold Early; infer_instance

lemma hit {n w} (h : Early n w) : Dom n ∧ APS n w := by
  obtain ⟨hl,ht,h⟩ := h
  refine ⟨⟨hl,ht⟩,?_⟩
  rcases h with ⟨h,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact initial_correct n ⟨hl,ht⟩ h
  · exact (balanced (s:=2) (u:=1) (by decide) (by decide) (by decide) (by decide)).1
  · exact (balanced (s:=2) (u:=3) (by decide) (by decide) (by decide) (by decide)).1
  · exact (balanced (s:=2) (u:=7) (by decide) (by decide) (by decide) (by decide)).1
  · exact (balanced (s:=2) (u:=9) (by decide) (by decide) (by decide) (by decide)).1

lemma ordered_by (P : ℕ → Prop) (ws : List Word) (xs : List (ℕ × Word)) (rank : Word → ℕ)
    (sorting : (xs.map Prod.fst).Pairwise (· < ·) ∧ (xs.map Prod.snd).Nodup)
    (sets : (∀ w ∈ ws, w ∈ xs.map Prod.snd) ∧ (∀ w ∈ xs.map Prod.snd, w ∈ ws))
    (ok : ∀ r ∈ xs, Early r.1 r.2 ∧ P r.1 ∧ rank r.2=r.1 ∧ (r.1<89 ∨ r.1≤lateBound r.2))
    (bound : ∀ a : Fin 89, P a → rank (entry a) ≤ a.val) : Ordered P ws xs := by
  refine ⟨sorting.1,sorting.2,fun w => ⟨sets.1 w,sets.2 w⟩,?_⟩
  intro r hr
  obtain ⟨h,hp,he,hb⟩ := ok r hr
  obtain ⟨hd,ha⟩ := hit h
  refine ⟨hd,hp,ha,?_⟩
  intro a d p hw
  by_cases hx : a<89
  · have e := (initial_correct a d hx).unique hw
    have H := bound ⟨a,hx⟩ p
    change rank (entry a) ≤ a at H
    rwa [e,he] at H
  obtain ⟨u,hu,_,g⟩ := all_base d
  rw [hu.unique hw] at g
  omega

theorem order_all : Ordered (fun _ => True) W21 rows := by
  apply ordered_by _ _ _ firstBase <;> decide +kernel

theorem order_even : Ordered (fun n => n%2=0) E14 evenRows := by
  apply ordered_by _ _ _ evenBase <;> decide +kernel

theorem order_odd : Ordered (fun n => n%2=1) W21 oddRows := by
  apply ordered_by _ _ _ oddBase <;> decide +kernel

theorem order_codes : rows.map (fun r => code r.2) =
    [8,46,6248,5,4268,2684,6842,2,4,64,28,4862,2486,8426,82,6,8624,9,3971,7931,19] := by
  decide +kernel
end Decimal
