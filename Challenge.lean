module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Phase shifts of integer tetration in squarefree radices

The shorter tower comes first in every signed difference. A word begins
at the first height of permanent speed. Rotations can therefore differ.
The decimal and general-radix formulations each define their own towers.
-/

namespace Decimal

/-- Tower of height k with value one at height zero. -/
def tet (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => n ^ tet n k
/-- Decimal valuation of the gap between consecutive towers. -/
noncomputable def stableDigits (n k : ℕ) : ℕ :=
  let diff := tet n (k + 1) - tet n k
  min (padicValNat 2 diff) (padicValNat 5 diff)
/-- Signed residue of the gap after removing its trailing zeroes. -/
noncomputable def phaseDigit (n k : ℕ) : ℕ :=
  let diff := tet n (k + 1) - tet n k
  (10 - (diff / 10 ^ stableDigits n k) % 10) % 10
/-- Admissible tower bases, at least two and not divisible by ten. -/
def Dom (a : ℕ) := 2 ≤ a ∧ ¬10 ∣ a
/-- Length of the shared suffix, normalized to zero at height zero. -/
noncomputable def S (a b : ℕ) := if b=0 then 0 else stableDigits a b
/-- All gains from height h onwards are equal to v. -/
def Stable (a h v : ℕ) := 1 ≤ h ∧ ∀ k, h ≤ k+1 → S a (k+1) = S a k + v
/-- Least positive height of permanent speed. -/
def FirstStable (a h : ℕ) := (∃ v, Stable a h v) ∧ ∀ i v, Stable a i v → h ≤ i
/-- Ordered list of decimal shifts. -/
abbrev Word := List ℕ
/-- Cyclic reading of a nonempty word, indexed from zero. -/
def readAt (w : Word) (j : ℕ) := w[j % w.length]?.getD 0
/-- A period of a sequence starting at index zero. -/
def Period (f : ℕ → ℕ) (p : ℕ) := ∀ j, f (j+p) = f j
/-- The sequence repeats this word and the word has least positive length. -/
def Spells (f : ℕ → ℕ) (w : Word) := 0 < w.length ∧ (∀ j, f j = readAt w j) ∧
  ∀ p, 0 < p → Period f p → w.length ≤ p
/-- The word read starting at the first stable height of base a. -/
def APS (a : ℕ) (w : Word) := ∃ h, FirstStable a h ∧ Spells (fun j => phaseDigit a (h+j)) w
/-- The fourteen words for even bases. -/
def E14 : List Word := [[2],[4],[6],[8],[2,8],[8,2],[4,6],[6,4],[4,2,6,8],
  [8,4,2,6],[6,8,4,2],[2,4,8,6],[6,2,4,8],[4,8,6,2]]
/-- The full list of twenty-one words. -/
def W21 : List Word := E14 ++ [[2,6,8,4],[8,6,2,4],[5],[9],[1,9],[3,9,7,1],[7,9,3,1]]
/-- Digit at zero-based position j from the units column. -/
def decimalDigit (n j : ℕ) := (n/10^j)%10
/-- An infinite arithmetic progression of even bases realizing w. -/
def Family (w : Word) := ∃ n p : ℕ, 0<p ∧ ∀ j, Dom (n+p*j) ∧ Even (n+p*j) ∧ APS (n+p*j) w
/-- First occurrence of w among admissible bases satisfying P. -/
def FirstAt (P : ℕ → Prop) (n : ℕ) (w : Word) :=
  Dom n ∧ P n ∧ APS n w ∧ ∀ a, Dom a → P a → APS a w → n ≤ a
/-- Increasing table of first occurrences, one per word. -/
def Ordered (P : ℕ → Prop) (ws : List Word) (xs : List (ℕ × Word)) :=
  (xs.map Prod.fst).Pairwise (· < ·) ∧ (xs.map Prod.snd).Nodup ∧
  (∀ w, w ∈ ws ↔ w ∈ xs.map Prod.snd) ∧
  ∀ r ∈ xs, FirstAt P r.1 r.2
/-- First occurrences across all admissible bases. -/
def rows : List (ℕ × Word) := [(2,[8]),(3,[4,6]),(4,[6,2,4,8]),(5,[5]),(6,[4,2,6,8]),(7,[2,6,8,4]),(8,[6,8,4,2]),(9,[2]),(11,[4]),(16,[6,4]),(18,[2,8]),(19,[4,8,6,2]),(21,[2,4,8,6]),(31,[8,4,2,6]),(39,[8,2]),(52,[6]),(77,[8,6,2,4]),(101,[9]),(301,[3,9,7,1]),(701,[7,9,3,1]),(901,[1,9])]
/-- First occurrences among even bases. -/
def evenRows : List (ℕ × Word) := [(2,[8]),(4,[6,2,4,8]),(6,[4,2,6,8]),(8,[6,8,4,2]),(12,[4,6]),(16,[6,4]),(18,[2,8]),(28,[4,8,6,2]),(32,[8,4,2,6]),(36,[4]),(48,[2]),(52,[6]),(72,[2,4,8,6]),(88,[8,2])]
/-- First occurrences among odd bases. -/
def oddRows : List (ℕ × Word) := [(3,[4,6]),(5,[5]),(7,[2,6,8,4]),(9,[2]),(11,[4]),(13,[6,2,4,8]),(19,[4,8,6,2]),(21,[2,4,8,6]),(29,[6,8,4,2]),(31,[8,4,2,6]),(33,[2,8]),(39,[8,2]),(41,[6,4]),(53,[8]),(73,[4,2,6,8]),(77,[8,6,2,4]),(83,[6]),(101,[9]),(301,[3,9,7,1]),(701,[7,9,3,1]),(901,[1,9])]
theorem exact_suffix {n b : ℕ} (hn : 2≤n) (hb : 1≤b) (j : ℕ) :
    tet n b ≡ tet n (b+1) [MOD 10^j] ↔ j ≤ S n b := by sorry
theorem signed_digit {n b : ℕ} (hn : 2≤n) (hb : 1≤b) :
    phaseDigit n b =
    (decimalDigit (tet n b) (S n b)+10-decimalDigit (tet n (b+1)) (S n b))%10 := by sorry
theorem positive_speed {n h v} (hn : Dom n) (hs : Stable n h v) : 0<v := by sorry
theorem unique_word {a} (h : Dom a) : ∃! w, APS a w := by sorry
theorem period_four {a h} (ha : Dom a) (hh : FirstStable a h) :
    Period (fun i => phaseDigit a (h+i)) 4 := by sorry
theorem excluded {n w} (hn : Dom n) (he : Even n) (ha : APS n w) :
    w≠[2,6,8,4] ∧ w≠[8,6,2,4] := by sorry
theorem decimal_exact (w) : (∃ n, Dom n ∧ APS n w) ↔ w ∈ W21 := by sorry
theorem even_exact (w) : (∃ a, Dom a ∧ Even a ∧ APS a w) ↔ w ∈ E14 := by sorry
theorem odd_exact (w) : (∃ a, Dom a ∧ Odd a ∧ APS a w) ↔ w ∈ W21 := by sorry
theorem families {w} (hw : w ∈ E14) : Family w := by sorry
theorem order_all : Ordered (fun _ => True) W21 rows := by sorry
theorem order_even : Ordered (fun n => n%2=0) E14 evenRows := by sorry
theorem order_odd : Ordered (fun n => n%2=1) W21 oddRows := by sorry
end Decimal

namespace Decimal.Section7

/-- Digits of the two consecutive towers at column j, shorter tower first. -/
def pairAt (a b j : ℕ) : ℕ × ℕ :=
  (decimalDigit (tet a b) j, decimalDigit (tet a (b+1)) j)
/-- Absolute value of their difference in the integers. -/
def ordinary (p : ℕ × ℕ) : ℕ := ((p.1 : ℤ) - (p.2 : ℤ)).natAbs
/-- Distance from a residue in the range 0 to 9 to zero on the ten-cycle. -/
def fold10 (d : ℕ) : ℕ := min d (10-d)
/-- Shorter distance on the ten-cycle between the two digits. -/
def circular (p : ℕ × ℕ) : ℕ := fold10 (ordinary p)
/-- Uniform sign for the two-step law, negative for length four only. -/
def epsilon (L : ℕ) : ZMod 10 := if L=4 then -1 else 1
/-- Equality of ordinary distances after advancing l steps at speed v. -/
def AbsoluteLaw (a b l v : ℕ) : Prop :=
  ordinary (pairAt a b (S a b)) = ordinary (pairAt a (b+l) (S a b+l*v))
/-- One-step assertion for odd bases in the formulation of Section 7. -/
def Conjecture2Odd : Prop :=
  ∀ a b h v, Dom a → Odd a → a≤b → 0<S a b → b≠1 →
    FirstStable a h → Stable a h v → AbsoluteLaw a b 1 v
/-- Two-step assertion for even bases in the formulation of Section 7. -/
def Conjecture2Even : Prop :=
  ∀ a b h v, Dom a → Even a → a≤b → 0<S a b → b≠2 →
    FirstStable a h → Stable a h v → AbsoluteLaw a b 2 v
/-- Values of the columns, pairs and distances before and after the advance. -/
def Row (a b l v b' j j' : ℕ) (p q : ℕ × ℕ) : Prop :=
  b+l=b' ∧ S a b=j ∧ S a b+l*v=j' ∧ S a (b+l)=j' ∧
  pairAt a b (S a b)=p ∧ pairAt a (b+l) (S a b+l*v)=q ∧
  ordinary (pairAt a b (S a b))=6 ∧ ordinary (pairAt a (b+l) (S a b+l*v))=4 ∧
  circular (pairAt a b (S a b))=4 ∧ circular (pairAt a (b+l) (S a b+l*v))=4
/-- Equality up to sign modulo ten. -/
def EitherSign (x y : ℕ) :=
  (y : ZMod 10)=(x : ZMod 10) ∨ (y : ZMod 10) = -(x : ZMod 10)
/-- Constant gains starting with the unmodified gap valuation at height zero. -/
def RawStable (a h v : ℕ) := 1≤h ∧ ∀ k, h≤k+1 →
    stableDigits a (k+1)=stableDigits a k+v
/-- Assignment obtained by replacing the word at 21 only. -/
def replace21 (a : ℕ) (w : Word) : Prop :=
  if a=21 then w=[6,2,4,8] else APS a w
/-- Least admissible base for a word under that single replacement. -/
def firstReplaced (n : ℕ) (w : Word) :=
  Dom n ∧ replace21 n w ∧ ∀ a, Dom a → replace21 a w → n≤a
theorem circular_at {a b} (ha : 2≤a) (hb : 1≤b) :
    circular (pairAt a b (S a b)) = fold10 (phaseDigit a b) := by sorry
theorem circular_advanced {a h v b} (ha : 2≤a) (hs : Stable a h v) (hb : h≤b) (l : ℕ) :
    circular (pairAt a (b+l) (S a b+l*v)) = fold10 (phaseDigit a (b+l)) := by sorry
theorem corollary6 (a : ℕ) (ha : Dom a) :
    ∃ h v w, FirstStable a h ∧ Stable a h v ∧ 0<v ∧ APS a w ∧
      (w.length=1 ∨ w.length=2 ∨ w.length=4) ∧
      ∀ b, h≤b →
        (phaseDigit a (b+2) : ZMod 10) = epsilon w.length * (phaseDigit a b : ZMod 10) ∧
        fold10 (phaseDigit a (b+2)) = fold10 (phaseDigit a b) ∧
        circular (pairAt a (b+2) (S a b+2*v)) = circular (pairAt a b (S a b)) := by sorry
theorem table2_odd :
    Dom 3 ∧ Odd 3 ∧ 3≤(3:ℕ) ∧ 0<S 3 3 ∧ (3:ℕ)≠1 ∧
    FirstStable 3 2 ∧ Stable 3 2 1 ∧
    Row 3 3 1 1 4 2 3 (9,3) (9,5) ∧ ¬AbsoluteLaw 3 3 1 1 := by sorry
theorem table2_even :
    Dom 4 ∧ Even 4 ∧ 4≤(4:ℕ) ∧ 0<S 4 4 ∧ (4:ℕ)≠2 ∧
    FirstStable 4 2 ∧ Stable 4 2 1 ∧
    Row 4 4 2 1 6 3 5 (2,8) (3,7) ∧ ¬AbsoluteLaw 4 4 2 1 := by sorry
theorem refute_odd : ¬Conjecture2Odd := by sorry
theorem refute_even : ¬Conjecture2Even := by sorry
theorem seven_shifts :
    Dom 7 ∧ Odd 7 ∧ FirstStable 7 2 ∧ Stable 7 2 2 ∧ APS 7 [2,6,8,4] ∧
    2≤(7:ℕ) ∧ phaseDigit 7 7=6 ∧ phaseDigit 7 8=8 ∧
    ¬EitherSign (phaseDigit 7 7) (phaseDigit 7 8) := by sorry
theorem no_signed_one_step :
    ¬(∀ a h, Dom a → Odd a → FirstStable a h →
      ∀ b, h≤b → EitherSign (phaseDigit a b) (phaseDigit a (b+1))) := by sorry
theorem twentyOne :
    S 21 0=0 ∧ (∀ b, 1≤b → S 21 b=b+1) ∧
    FirstStable 21 2 ∧ Stable 21 2 1 ∧ APS 21 [2,4,8,6] ∧
    [phaseDigit 21 1,phaseDigit 21 2,phaseDigit 21 3,phaseDigit 21 4,phaseDigit 21 5]=[6,2,4,8,6] := by sorry
theorem alternate_twentyOne :
    stableDigits 21 0=1 ∧ (∀ b, 1≤b → stableDigits 21 b=S 21 b) ∧
    RawStable 21 1 1 ∧ (∀ h v, RawStable 21 h v → 1≤h) ∧
    Spells (fun j => phaseDigit 21 (1+j)) [6,2,4,8] := by sorry
theorem order_with_replacement :
    firstReplaced 19 [4,8,6,2] ∧ firstReplaced 23 [2,4,8,6] := by sorry
end Decimal.Section7

namespace Phase
open ArithmeticFunction
variable {r a b p h v d k u t : ℕ}
/-- Tower of height b with value one at height zero. -/
def tower (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | b+1 => a ^ tower a b
/-- Positive increment of consecutive towers for bases above one. -/
def gap (a b : ℕ) := tower a (b+1) - tower a b
/-- Greatest power exponent dividing the gap for a nonzero gap and radix above one. -/
def W (p a b : ℕ) := padicValNat p (gap a b)
/-- Shared suffix length in radix r, normalized to zero at height zero. -/
def count (r a b : ℕ) := if b = 0 then 0 else W r a b
/-- Signed gain in shared suffix length. -/
def speed (r a b : ℕ) : ℤ := (count r a b : ℤ) - count r a (b-1)
/-- Signed shift modulo r after division by the common suffix power. -/
def digit (r a b : ℕ) : ZMod r := -((gap a b / r ^ count r a b : ℕ) : ZMod r)
/-- First positive height h from which the speed stays at v. -/
def Anchor (r a h v : ℕ) : Prop :=
  0 < h ∧ (∀ b ≥ h, speed r a b = v) ∧
  ∀ k : ℕ, 0 < k → (∀ b ≥ k, speed r a b = v) → h ≤ k
/-- Period d beginning at height k. -/
def From (r a k d : ℕ) := ∀ b ≥ k, digit r a (b+d) = digit r a b
/-- Period d beginning at some positive height. -/
def Eventually (r a d : ℕ) := ∃ k, 0 < k ∧ From r a k d
/-- Least positive eventual period of the shifts. -/
def LeastPeriod (r a d : ℕ) :=
  0 < d ∧ Eventually r a d ∧ ∀ n : ℕ, 0 < n → Eventually r a n → d ≤ n
/-- Residue after dividing out the maximal power of p. -/
def raw (p x : ℕ) : ZMod p := ((x / p^padicValNat p x : ℕ) : ZMod p)
/-- Exponent two at the binary place and multiplicative order elsewhere. -/
noncomputable def stride (p a : ℕ) := if p = 2 then 2 else orderOf (a : ZMod p)
/-- Local gain predicted by the stride. -/
noncomputable def slope (p a : ℕ) := padicValNat p (a^stride p a-1) - padicValNat p (stride p a)
/-- Local unit coefficient for a step. -/
noncomputable def coef (p a : ℕ) := raw p (a^stride p a-1) * (raw p (stride p a))⁻¹
/-- Positive minimum of slopes over prime divisors of r not dividing a. -/
structure Slowest (r a v : ℕ) : Prop where
  pos : 0 < v
  lower : ∀ p ∈ r.primeFactors, ¬p ∣ a → v ≤ slope p a
  eq : ∃ p ∈ r.primeFactors, ¬p ∣ a ∧ slope p a = v
/-- A unit place whose valuation attains the common count at h. -/
def Active (r a h p : ℕ) := ¬ p ∣ a ∧ W p a h = count r a h
/-- Chinese remainder representative for residues at the distinct primes of r. -/
noncomputable def crt (r : ℕ) (f : ∀ p : ℕ, ZMod p) : ZMod r :=
  ((Nat.chineseRemainderOfFinset (fun p => (f p).val) id r.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ hi _ hj hij => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr hij)).val : ℕ)
/-- Local multiplier at an active place, zero elsewhere. -/
noncomputable def factor (r a h v p : ℕ) : ZMod p := by
  classical
  exact if Active r a h p then
    (tower a h : ZMod p) * coef p a * ((↑(r/p) : ZMod p)^v)⁻¹ else 0
/-- Multiplier assembled from the local factors by Chinese remaindering. -/
noncomputable def multiplier (r a h v : ℕ) := crt r (factor r a h v)
/-- Least common multiple of the orders at the active places. -/
noncomputable def period (r a h v : ℕ) : ℕ := by
  classical
  exact r.primeFactors.lcm fun p => if Active r a h p then orderOf (factor r a h v p) else 1
/-- No prime common to the base and radix attains the minimum at h. -/
def Clean (r a h : ℕ) :=
  ∀ p ∈ r.primeFactors, p ∣ a → W p a h ≠ count r a h
/-- Negative of the unit residue of the gap at p. -/
def signedUnit (p a b : ℕ) : ZMod p := -raw p (gap a b)
theorem suffix (ha : 1 < a) (hr : 1 < r) (hb : 0 < b) (j : ℕ) :
    tower a b ≡ tower a (b+1) [MOD r^j] ↔ j ≤ count r a b := by sorry
theorem digit_diff (ha : 1 < a) (hr : 1 < r) (hb : 0 < b) :
    digit r a b = ((tower a b / r^count r a b : ℕ) : ZMod r) -
      ((tower a (b+1) / r^count r a b : ℕ) : ZMod r) := by sorry
theorem signed_step (ha : 1 < a) (hp : p.Prime) (hu : ¬p ∣ a) (b : ℕ) :
    if stride p a ∣ gap a b then
      W p a (b+1) = W p a b + slope p a ∧
      signedUnit p a (b+1) = (tower a (b+1) : ZMod p) * coef p a * signedUnit p a b
    else W p a (b+1) = 0 ∧
      signedUnit p a (b+1) = (tower a b.succ : ZMod p) - tower a (b+2) := by sorry
theorem odd_data (ha : 1 < a) (hp : p.Prime) (hu : ¬ p ∣ a) (ho : p ≠ 2) :
    let d := orderOf (a : ZMod p)
    slope p a = padicValNat p (a^d-1) ∧ coef p a = raw p (a^d-1) * (d : ZMod p)⁻¹ := by sorry
theorem binary_data (ha : 1 < a) (hu : ¬ 2 ∣ a) :
    slope 2 a = padicValNat 2 (a^2-1)-1 ∧ coef 2 a = 1 ∧ ∀ b, 2 ∣ gap a b := by sorry
theorem squarefree_law (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a) :
    ∃ h v, Slowest r a v ∧ Anchor r a h v ∧
      (∃ p ∈ r.primeFactors, Active r a h p) ∧
      (∀ j, digit r a (h+j) = digit r a h * multiplier r a h v ^ j) ∧
      LeastPeriod r a (period r a h v) ∧
      period r a h v ∣ ArithmeticFunction.carmichael r ∧
      (∀ d, 0 < d → (From r a h d ↔ period r a h v ∣ d ∧ Clean r a h)) ∧
      From r a (h+1) (period r a h v) := by sorry
theorem drop_exact (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hc : ¬ Clean r a h) (k : ℕ) :
    (∃ d, 0 < d ∧ From r a k d) ↔ h < k := by sorry
theorem first_product (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hk : 0 < k) :
    h ≤ k ↔ speed r a k = v ∧ (a : ZMod r) * digit r a k ≠ 0 := by sorry
theorem sharp_anchor (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (hk : 0 < k) :
    Anchor r a k v ↔ speed r a k = v ∧ (a : ZMod r) * digit r a k ≠ 0 ∧
      (k = 1 ∨ speed r a (k-1) ≠ v) := by sorry
theorem spectrum (hr : 1 < r) (sf : Squarefree r) (d : ℕ) :
    (∃ a : ℕ, 1 < a ∧ ¬r ∣ a ∧ LeastPeriod r a d) ↔ d ∣ carmichael r := by sorry
theorem family_formula (hr : 1 < r) (ht : 2 ≤ t) (hu : u.Coprime r) (b : ℕ) (hb : 0 < b) :
    count r (1+r^t*u) b = t*(b+1) ∧ digit r (1+r^t*u) b = -(u : ZMod r)^(b+1) := by sorry
theorem realize (hr : 1 < r) {d : ℕ} (hd : d ∣ carmichael r) (B : ℕ) :
    ∃ a : ℕ, B < a ∧ 1 < a ∧ ¬ r ∣ a ∧ Anchor r a 2 2 ∧ LeastPeriod r a d := by sorry
theorem multiple (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hd : r ∣ a) (b : ℕ) :
    count r a (b+1) = padicValNat r a * tower a b ∧
    digit r a (b+1) = raw r a ^ tower a b ∧ digit r a (b+1) ≠ 0 := by sorry
theorem diverges (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hd : r ∣ a) (b : ℕ) :
    (b+1 : ℤ) ≤ speed r a (b+2) := by sorry
theorem constant_multiple (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hd : r ∣ a) :
    LeastPeriod r a 1 := by sorry
end Phase

namespace Phase.Sentinel
open Phase
theorem anchor : Anchor 15 5 1 1 := by sorry
theorem digits : digit 15 5 1 = 2 ∧ ∀ b ≥ 2, digit 15 5 b = 5 := by sorry
end Phase.Sentinel
namespace Phase.FalseHit
open Phase
theorem example22 : speed 6 22 1 = 1 ∧ speed 6 22 2 = 2 ∧ Anchor 6 22 3 1 ∧
    (22 : ZMod 6) * digit 6 22 1 = 0 := by sorry
end Phase.FalseHit

/- Sentinel -/
namespace Phase.Sentinel
open Phase
theorem sentinel_data :
    (∀ b, W 3 5 (b+1)=b+1 ∧ W 5 5 (b+1)=tower 5 b) ∧
    coef 3 5=1 ∧ -raw 3 (gap 5 1)=1 ∧ -raw 5 (gap 5 1)=1 ∧
    multiplier 15 5 1 1=10 ∧ count 15 5 1=1 ∧
    ¬ (∃ d, 0<d ∧ From 15 5 1 d) ∧ From 15 5 2 1 := by sorry
end Phase.Sentinel

/- Decimal parameters for the explicit formulas and the table. -/
namespace Decimal
instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
def delta (n k : ℕ) := tet n (k+1) - tet n k
def val (p n k : ℕ) := padicValNat p (delta n k)
def s5 (n : ℕ) := padicValNat 5 (n^4-1)
def start2 (n : ℕ) := padicValNat 2 (n-1)
def s2 (n : ℕ) := padicValNat 2 (n^2-1)-1
def pack (f : ℕ → ℕ) : Word :=
  if f 0=f 2 ∧ f 1=f 3 then
    if f 0=f 1 then [f 0] else [f 0,f 1]
  else [f 0,f 1,f 2,f 3]
abbrev F := ZMod 5
def mu (d s c : ℕ) : F := c / ((2:F)^s*d)
def digit (x : F) : ℕ := 6*x.val%10
def orbit (x m : F) (i : ℕ) : ℕ := digit (x*m^i)
def cycle (x m : F) : Word := pack (orbit x m)
def ord (n : ℕ) := if n%5=1 then 1 else if n%5=4 then 2 else 4
def mid (n : ℕ) := (n%5)^(n%4)%5
def anchor (n s : ℕ) := if n%5=1 then (if 2^(2*s) ∣ n then 2 else 3)
  else if mid n=1 then 2 else 3
def ratio (n s : ℕ) (m : F) : F := if n%5=1 then -m^anchor n s
  else if mid n=1 then (n%5:ℕ)- (1:F) else 3
def prediction (n s c : ℕ) : Word :=
  let m := mu (ord n) s c
  cycle (m*ratio n s m) m
def step (s : ℕ) := 2^(2*s)*5^(s+1)
end Decimal

namespace Phase
variable {r p : ℕ}
def proj (hp : p ∈ r.primeFactors) : ZMod r →+* ZMod p :=
  ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) _
end Phase

/- Link -/
namespace Phase
variable {a b h v : ℕ}
theorem decimal_tower (a b : ℕ) : tower a b = Decimal.tet a b := by sorry
theorem decimal_count (ha : 1 < a) (b : ℕ) : count 10 a b = Decimal.S a b := by sorry
theorem decimal_digit (ha : 1 < a) (hb : 0 < b) :
    digit 10 a b = (Decimal.phaseDigit a b : ZMod 10) := by sorry
theorem decimal_stable (ha : 1 < a) : Decimal.Stable a h v ↔
    0<h ∧ ∀ b ≥ h, speed 10 a b = v := by sorry
theorem decimal_anchor (ha : 1 < a) :
    Anchor 10 a h v ↔ Decimal.FirstStable a h ∧ Decimal.Stable a h v := by sorry
theorem decimal_period (ha : 1 < a) (hh : 0 < h) (d : ℕ) :
    From 10 a h d ↔ Decimal.Period (fun i => Decimal.phaseDigit a (h+i)) d := by sorry
theorem decimal_cycle (ha : 1 < a) (hh : Decimal.FirstStable a h)
    {w : Decimal.Word} (hw : Decimal.APS a w) :
    From 10 a h w.length ∧ LeastPeriod 10 a w.length := by sorry
end Phase

/- CRT -/
namespace Phase
variable {r p a b h v : ℕ}
theorem local_digit (_ha : 1 < a) (sf : Squarefree r) (hp : p ∈ r.primeFactors) (b : ℕ) :
    proj hp (digit r a b) =
      if W p a b = count r a b then -raw p (gap a b) * ((↑(r/p) : ZMod p)^count r a b)⁻¹
      else 0 := by sorry
end Phase

/- Converge -/
namespace Phase
variable {a m p b : ℕ}
theorem stabilizes (ha : 1 < a) (hm : 0 < m) (hb : m ≤ b) (j : ℕ) :
    tower a (b+j) ≡ tower a b [MOD m] := by sorry
theorem shared (ha : 1 < a) (hp : p.Prime) (hd : p ∣ a) (b : ℕ) :
    W p a (b+1) = padicValNat p a * tower a b ∧
    raw p (gap a (b+1)) = -(raw p a ^ tower a b) := by sorry
end Phase

/- Forecast -/
namespace Phase
variable {r a b p m h v n : ℕ}
theorem lifting {x : ℕ} (hp : p.Prime) (hx : 1<x) (hm : 0<m)
    (hd : p ∣ x-1) (h2 : p=2 → 4 ∣ x-1) :
    padicValNat p (x^m-1) = padicValNat p (x-1) + padicValNat p m ∧
    raw p (x^m-1) = raw p (x-1) * raw p m := by sorry
theorem forecast (ha : 1<a) (hr : 1<r) (hv : 0<v) (H : Anchor r a h v)
    (hb : h≤b) (hn : b<n) :
    tower a n + r^count r a b * (digit r a b).val ≡ tower a b [MOD r^(count r a b+1)] ∧
    ((tower a n / r^count r a b : ℕ) : ZMod r) =
      ((tower a b / r^count r a b : ℕ) : ZMod r) - digit r a b := by sorry
theorem local_growth (ha : 1<a) (hv : Slowest r a v) (H : Anchor r a h v)
    (hp : p ∈ r.primeFactors) (hb : h≤b) :
    W p a b < W p a (b+1) := by sorry
end Phase

/- Heads -/
namespace Phase
open Filter Topology
noncomputable section
def expo (r : ℕ) (z : ℤ) := padicValNat r z.natAbs
def leadZ (r : ℕ) (z : ℤ) : ZMod r := ((z / (r:ℤ)^expo r z : ℤ) : ZMod r)
variable {r p k : ℕ} {z : ℤ}
variable [hp : Fact p.Prime] {x y : ℤ_[p]} {u : ZMod p}
def Head {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (k : ℕ) (u : ZMod p) :=
  u ≠ 0 ∧ ∃ c : ℤ_[p], x=(p:ℤ_[p])^k*c ∧ PadicInt.toZMod c=u
theorem Head.exactData (a : Head x k u) :
    x ≠ 0 ∧ x.valuation=k := by sorry
end
end Phase

/- Limit -/
namespace Phase
open Filter Topology
variable {r a b p h v : ℕ} [hp : Fact p.Prime]
theorem tower_limit (ha : 1<a) (p : ℕ) [pr : Fact p.Prime] :
    ∃ ξ : ℤ_[p], Tendsto (fun n => (tower a n : ℤ_[p])) atTop (𝓝 ξ) := by sorry
theorem leading_error (ha : 1<a) (hv : Slowest r a v) (H : Anchor r a h v)
    (hp' : p ∈ r.primeFactors) (hb : h≤b) {ξ : ℤ_[p]}
    (lim : Tendsto (fun n => (tower a n : ℤ_[p])) atTop (𝓝 ξ)) :
    Head ((tower a b:ℤ_[p])-ξ) (W p a b) (signedUnit p a b) ∧
    ((tower a b:ℤ_[p])-ξ).valuation = W p a b := by sorry
end Phase

/- FalseHit -/
namespace Phase.FalseHit
open Phase
theorem false_data :
    (∀ b, W 2 22 (b+1)=tower 22 b ∧ W 3 22 (b+1)=b+2) ∧
    [count 6 22 1,count 6 22 2,count 6 22 3,count 6 22 4]=[1,3,4,5] ∧
    [speed 6 22 1,speed 6 22 2,speed 6 22 3,speed 6 22 4]=[1,2,1,1] ∧
    digit 6 22 1=3 := by sorry
theorem two_six :
    (∀ b, W 2 2 (b+1)=tower 2 b ∧ W 3 2 (b+1)=b ∧ count 6 2 (b+1)=b) ∧
    Anchor 6 2 2 1 ∧ (multiplier 6 2 2 1).val % 3=1 ∧
    (∀ b ≥ 1, digit 6 2 b=4) ∧ From 6 2 1 1 := by sorry
end Phase.FalseHit

/- Period -/
namespace Phase
open ArithmeticFunction
variable {r a b p h v d k : ℕ}
theorem lambda_sf (sf : Squarefree r) :
    carmichael r = r.primeFactors.lcm (fun p => p-1) := by sorry
theorem necessary (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hb : h ≤ b)
    (he : digit r a (b+d) = digit r a b) : period r a h v ∣ d := by sorry
end Phase

/- Frequency -/
namespace Phase
open Filter Topology Finset
noncomputable section
def visits (g : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, g i
variable {r a b h v k L len : ℕ}
def block (r a len start : ℕ) : Fin len → ZMod r := fun j => digit r a (start+j.val)
def wordsAt (r a len k L : ℕ) : Finset (Fin len → ZMod r) := by
  classical
  exact (range L).image fun i => block r a len (k+i)
def sampleBlock (a start : ℕ) (w : Fin len → ZMod r) (i : ℕ) : ℝ := by
  classical
  exact if block r a len (start+i) = w then 1 else 0
def massAt (r a len k L : ℕ) (w : Fin len → ZMod r) : ℝ := by
  classical
  exact if w ∈ wordsAt r a len k L then (L:ℝ)⁻¹ else 0
def entropy (r a len k L : ℕ) : ℝ :=
  ∑ w ∈ wordsAt r a len k L,
    -(massAt r a len k L w) * Real.logb ((2 : ℕ) : ℝ) (massAt r a len k L w)
def CycleAt (r a k L : ℕ) :=
  0<L ∧ From r a k L ∧ ∀ i < L, ∀ j < L, digit r a (k+i)=digit r a (k+j) → i=j
theorem cycle_from (ha : 1<a) (hr : 1<r) (sf : Squarefree r) (hn : ¬r ∣ a)
    (hv : Slowest r a v) (H : Anchor r a h v) (hk : h ≤ k) (hc : h<k ∨ Clean r a h) :
    CycleAt r a k (period r a h v) := by sorry
theorem block_card (C : CycleAt r a k L) (hl : 0<len) :
    (wordsAt r a len k L).card=L := by sorry
theorem block_support (C : CycleAt r a k L) (w : Fin len → ZMod r) :
    w ∈ wordsAt r a len k L ↔ ∃ n ≥ k, block r a len n=w := by sorry
theorem block_frequency (C : CycleAt r a k L) (hl : 0<len)
    (w : Fin len → ZMod r) (start : ℕ) :
    Tendsto (fun n => visits (sampleBlock a start w) n / n) atTop (𝓝 (massAt r a len k L w)) := by sorry
theorem block_entropy (C : CycleAt r a k L) (hl : 0<len) :
    entropy r a len k L = Real.logb 2 L := by sorry
theorem entropy_rate (C : CycleAt r a k L) :
    Tendsto (fun n => entropy r a n k L / (n:ℝ)) atTop (𝓝 0) := by sorry
end
end Phase

/- Family -/
namespace Phase
open ArithmeticFunction
variable {r u t : ℕ}
theorem family_anchor (hr : 1 < r) (ht : 2 ≤ t) (hu : u.Coprime r) : Anchor r (1+r^t*u) 2 t := by sorry
theorem family_least (hr : 1 < r) (ht : 2 ≤ t) (hu : u.Coprime r) :
    LeastPeriod r (1+r^t*u) (orderOf (ZMod.unitOfCoprime u hu)) := by sorry
end Phase

/- Examples -/
namespace Decimal
open Section7
theorem five_counts :
    [S 5 1,S 5 2,S 5 3,S 5 4,S 5 5]=[1,5,8,10,12] ∧
    FirstStable 5 4 ∧ Stable 5 4 2 := by sorry
theorem sample_values (b : ℕ) (hb : 1≤b) :
    (val 2 7 b,val 5 7 b)=(1+3*b,2*(b-1)) ∧
    (val 2 77 b,val 5 77 b)=(2+2*b,b) := by sorry
theorem threeHundredOne :
    S 301 0=0 ∧ (∀ k, S 301 (k+1)=4+k*2) ∧ FirstStable 301 2 ∧ Stable 301 2 2 ∧
    APS 301 [3,9,7,1] ∧
    [phaseDigit 301 1,phaseDigit 301 2,phaseDigit 301 3,phaseDigit 301 4,phaseDigit 301 5]=[1,3,9,7,1] ∧
    stableDigits 301 0=2 ∧ RawStable 301 1 2 ∧ Spells (fun i => phaseDigit 301 (1+i)) [1,3,9,7] := by sorry
theorem four_cycle :
    tet 4 2=256 ∧ S 4 2=1 ∧ phaseDigit 4 2=6 ∧ FirstStable 4 2 ∧
    APS 4 [6,2,4,8] ∧ Spells (fun i => phaseDigit 4 (1+i)) [8,6,2,4] := by sorry
end Decimal

/- Examples -/
namespace Phase
theorem permanent_four (n : ℕ) (hn : 3≤n) :
    tower 4 n % 100=96 ∧ tower 4 n / 10 % 10=9 := by sorry
theorem permanent_fifteen (n : ℕ) (hn : 2≤n) :
    tower 5 n % 225 = 200 ∧ tower 5 n / 15 % 15 = 13 := by sorry
end Phase

/- Table 1. In this original list, a zero fourth field means no ratio was
checked by table_one. PhaseV5.ratios and table_v5 below cover all rows,
with the ratio undefined only for the one-letter word 5. -/
namespace Decimal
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
theorem table_one :
    W21.length=21 ∧ W21.Nodup ∧ E14.length=14 ∧ E14.Nodup ∧ witnesses.length=35 ∧
    (∀ w, w ∈ W21 ↔ ∃ t ∈ witnesses, t.2.2.1=w) ∧
    (∀ w, w ∈ E14 ↔ ∃ t ∈ witnesses, t.1%2=0 ∧ t.2.2.1=w) ∧
    ∀ t ∈ witnesses, let (a,h,w,m) := t;
      FirstAt (fun n => n%2=a%2) a w ∧ FirstStable a h ∧
      (m≠0 → (phaseDigit a h : ZMod 5) ≠ 0 ∧
        (phaseDigit a (h+1) : ZMod 5) / phaseDigit a h = m) := by sorry
end Decimal

/- Parameters -/
namespace Decimal
variable {n s c : ℕ}
theorem order_five (hp : ¬5∣n) : orderOf (n:F)=ord n := by sorry
theorem even_parameters (hn : 2≤n) (he : n%2=0) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^ord n=1+5^s*c) :
    let h := anchor n s
    let m := mu (ord n) s c
    s<n ∧ Phase.slope 5 n=s ∧ Phase.coef 5 n=(c:F)/(ord n:F) ∧
    m=Phase.coef 5 n*((2:F)^s)⁻¹ ∧ Phase.Anchor 10 n h s ∧
    (phaseDigit n h:F)/m=ratio n s m ∧
    (∀ k ≥ h, Even (phaseDigit n k) ∧ (phaseDigit n (k+1):F)=(phaseDigit n k:F)*m) ∧
    (∀ w, APS n w → w.length=4 → (phaseDigit n h:F)/m≠4) := by sorry
theorem two_origins :
    Phase.coef 5 4=4 ∧ Phase.coef 5 72=4 ∧
    Phase.Anchor 10 4 2 1 ∧ Phase.Anchor 10 72 2 1 ∧
    mu (ord 4) 1 3=2 ∧ mu (ord 72) 1 5374771=2 ∧
    (phaseDigit 4 2:F)/2=3 ∧ (phaseDigit 72 2:F)/2=1 ∧
    APS 4 [6,2,4,8] ∧ APS 72 [2,4,8,6] := by sorry
end Decimal

/- Classes -/
namespace Decimal
variable {n s c a : ℕ}
theorem even_class (hn : 2≤n) (he : n%2=0) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^ord n=1+5^s*c)
    (ha : 2≤a) (con : n ≡ a [MOD step s]) :
    Dom a ∧ Even a ∧ FirstStable a (anchor n s) ∧ Stable a (anchor n s) s ∧
    APS a (prediction n s c) := by sorry
theorem starting_cases (hn : 2≤n) (he : n%2=0) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^ord n=1+5^s*c) :
    (n%5≠1 → anchor n s = (if ord n ∣ n then 2 else 3) ∧
      (∀ j, 1 ≤ j → j < anchor n s → val 5 n j=0) ∧
      (∀ j, val 5 n (anchor n s+j)=(j+1)*s)) ∧
    (n%5=1 → (∀ j, val 5 n j=(j+1)*s) ∧ S n 1=min (padicValNat 2 n) (2*s) ∧
      anchor n s=(if S n 1=2*s then 2 else 3)) := by sorry
end Decimal

/- Tie -/
namespace Decimal
def balancedWord (u : ℕ) : Word :=
  if u%10=1 then [9] else if u%10=3 then [3,9,7,1]
  else if u%10=7 then [7,9,3,1] else [1,9]
theorem balanced_word {s u : ℕ} (hs : 2≤s) (hu : u.Coprime 10) :
    FirstStable (1+10^s*u) 2 ∧ APS (1+10^s*u) (balancedWord u) := by sorry
theorem tied_decimal {a h v : ℕ} (ha : 2≤a) (ho : a%2=1) (hp : ¬5∣a)
    (H : Stable a h v) (tie : val 2 a h=val 5 a h) :
    2≤v ∧ 2≤h ∧ s2 a=v ∧ s5 a=v ∧ start2 a=v ∧ padicValNat 5 (a-1)=v ∧
    ∃ u, u.Coprime 10 ∧ a=1+10^v*u ∧ FirstStable a 2 ∧ APS a (balancedWord u) := by sorry
end Decimal

/- Details -/
namespace Phase
theorem family_congruence {r t u j m : ℕ} (ht : 2 ≤ t) (hd : r^j ∣ m) :
    (1+r^t*u)^m-1 ≡ m*r^t*u [MOD r^(j+t+1)] := by sorry
end Phase

/- Details -/
namespace Decimal
theorem odd_five {a : ℕ} (ha : 2≤a) (ho : a%2=1) (hp : 5∣a) :
    APS a [5] ∧ ∃ h, FirstStable a h ∧ 2≤h ∧ Stable a h (s2 a) ∧
      ∀ k ≥ h, val 2 a k < val 5 a k := by sorry
end Decimal

/- EndFacts -/
namespace Decimal
theorem sixteen :
    (W21.take 16).Nodup ∧ (W21.take 16).length=16 ∧
    (∀ x m : F, x≠0 → m≠0 → cycle x m ∈ W21.take 16 ∧
      (cycle x m ∈ E14 ↔ ¬ (m^2 = -1 ∧ x/m=4)) ∧
      ((cycle x m).length=4 ↔ m=2 ∨ m=3)) ∧
    (∀ w ∈ W21.take 16, ∃ x m : F, x≠0 ∧ m≠0 ∧ cycle x m=w) ∧
    (8:F)/2=4 ∧ (2:F)/3=4 ∧ cycle 1 2=[6,2,4,8] := by sorry
theorem odd_bound {a : ℕ} (ha : 5 ≤ a) (ho : a%2=1) :
    2^s2 a ≤ a+1 ∧ a+1 < 2^(a-1) ∧ s2 a < a-1 := by sorry
theorem odd_shared_increment {a b : ℕ} (ha : 2≤a) (ho : a%2=1) (hp : 5∣a)
    (hb : 2≤b) :
    s2 a<a-1 ∧ val 5 a b+(a-1) ≤ val 5 a (b+1) := by sorry
end Decimal

/- Counts -/
namespace Phase
open ArithmeticFunction Finset
noncomputable section
def lambdaCalc (r : ℕ) :=
  r.primeFactors.lcm fun p =>
    let e := r.factorization p
    if p=2 then (if e=2 then 2 else 2^(e-2)) else (p^e).totient
def evenSample := (Icc 2 10000).filter fun a : ℕ => a%2=0 ∧ ¬5∣a
def forecastSample := ((Icc 2 30) ×ˢ (Icc 2 50)).filter fun t : ℕ × ℕ =>
  Squarefree t.1 ∧ ¬t.1 ∣ t.2
theorem even_size : evenSample.card=4000 := by sorry
theorem forecast_size : forecastSample.card=785 := by sorry
theorem order_size :
    (∑ r ∈ Icc 2 60, (carmichael r).divisors.card) = 270 := by sorry
theorem finite_even (a : ℕ) (ha : a ∈ evenSample) :
    ∃ s c, 0<s ∧ ¬5∣c ∧ a^Decimal.ord a=1+5^s*c ∧
      Decimal.FirstStable a (Decimal.anchor a s) ∧ Decimal.APS a (Decimal.prediction a s c) := by sorry
theorem finite_forecast (r a : ℕ) (h : (r,a) ∈ forecastSample) :
    ∃ k v, Anchor r a k v ∧ ∀ j ≤ 2, ∀ n > k+j,
      tower a n + r^count r a (k+j)*(digit r a (k+j)).val ≡ tower a (k+j)
        [MOD r^(count r a (k+j)+1)] := by sorry
theorem construction_orders {r d : ℕ} (hr : 1<r) (hd : d ∣ carmichael r) :
    ∃ u : ℕ, 0<u ∧ u<r ∧ u.Coprime r ∧ ∀ t ≥ 2,
      Anchor r (1+r^t*u) 2 t ∧ LeastPeriod r (1+r^t*u) d ∧
      ∀ b ≥ 1, count r (1+r^t*u) b=t*(b+1) ∧ digit r (1+r^t*u) b = -(u : ZMod r)^(b+1) := by sorry
end
end Phase

/- Secant -/
namespace Phase
open Filter Topology Polynomial
noncomputable section
def err (x : ℕ → ℤ) (n : ℕ) := x n - x (n+1)
def ratioZ (x : ℕ → ℤ) (n : ℕ) := err x (n+1) / err x n
def derivAt {p : ℕ} [Fact p.Prime] (f : ℤ[X]) (η : ℤ_[p]) :=
  (derivative f).eval₂ (Int.castRingHom ℤ_[p]) η
variable {p : ℕ} [hp : Fact p.Prime] {f : ℤ[X]} {x : ℕ → ℤ} {η : ℤ_[p]}
def biEval (g : Polynomial (Polynomial ℤ)) (s t : ℤ) : ℤ :=
  g.eval₂ (evalRingHom t) s
theorem secant_polynomial (f : ℤ[X]) :
    ∃ g : Polynomial (Polynomial ℤ),
      (∀ s t : ℤ, f.eval s - f.eval t = (s-t)*biEval g s t) ∧
      ∀ (p : ℕ) [Fact p.Prime] (η : ℤ_[p]) (x y : ℕ → ℤ),
        Tendsto (fun n => (x n : ℤ_[p])) atTop (𝓝 η) →
        Tendsto (fun n => (y n : ℤ_[p])) atTop (𝓝 η) →
        Tendsto (fun n => (biEval g (x n) (y n) : ℤ_[p])) atTop (𝓝 (derivAt f η)) := by sorry
theorem ratio_limit (it : ∀ n, x (n+1)=f.eval (x n)) (nz : ∀ n, err x n ≠ 0)
    (hx : Tendsto (fun n => (x n : ℤ_[p])) atTop (𝓝 η)) :
    (∀ n, err x (n+1)=err x n * ratioZ x n) ∧
    Tendsto (fun n => (ratioZ x n : ℤ_[p])) atTop (𝓝 (derivAt f η)) := by sorry
end
end Phase

/- LocalPoly -/
namespace Phase
open Filter Topology Polynomial
noncomputable section
variable {p r : ℕ} [hp : Fact p.Prime] {f : ℤ[X]} {x : ℕ → ℤ} {η : ℤ_[p]}
theorem polynomial_local (it : ∀ n, x (n+1)=f.eval (x n)) (nz : ∀ n, err x n ≠ 0)
    (hx : Tendsto (fun n => (x n : ℤ_[p])) atTop (𝓝 η)) (hd : derivAt f η≠0) :
    ∃ d u, Head (derivAt f η) d u ∧ 0<d ∧
      ∀ᶠ n in atTop, expo p (ratioZ x n)=d ∧ leadZ p (ratioZ x n)=u ∧
        expo p (err x (n+1))=expo p (err x n)+d ∧
        leadZ p (err x (n+1))=leadZ p (err x n)*u := by sorry
end
end Phase

/- Lines -/
namespace Phase
open Filter Topology Polynomial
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
    ∃ d u N w I, DerivativeData r f x d u ∧ Lines r x d u N w I := by sorry
end
end Phase

/- Polynomial -/
namespace Phase
open Polynomial ArithmeticFunction
noncomputable section
def weight (r w : ℕ) (I : Finset ℕ) (u : ∀ p, ZMod p) (p : ℕ) : ZMod p :=
  if p ∈ I then u p * ((↑(r/p):ZMod p)^w)⁻¹ else 0
def errPeriod (r : ℕ) (x : ℕ → ℤ) (l : ℕ) :=
  ∃ K : ℕ, ∀ n ≥ K, leadZ r (err x (n+l))=leadZ r (err x n)
variable {r N w : ℕ} {I : Finset ℕ} {f : ℤ[X]} {x : ℕ → ℤ}
  {d : ℕ → ℕ} {u : ∀ p, ZMod p}
theorem period_criterion (hr : 1<r) (sf : Squarefree r) (nz : ∀ n, err x n≠0)
    (L : Lines r x d u N w I) (l : ℕ) :
    errPeriod r x l ↔ (I.lcm fun p => orderOf (weight r w I u p)) ∣ l := by sorry
theorem polynomial_law (hr : 1<r) (sf : Squarefree r) (H : PolyHyp r f x) :
    ∃ d u N w I, DerivativeData r f x d u ∧ Lines r x d u N w I ∧
      (∀ j, leadZ r (err x (N+j)) = leadZ r (err x N) * (crt r (weight r w I u))^j) ∧
      ∃ L : ℕ, 0<L ∧ L ∣ carmichael r ∧ errPeriod r x L ∧
        ∀ l, errPeriod r x l ↔ L ∣ l := by sorry
end
end Phase

/- Section 1. Four observations and their decimal encoding. -/
namespace Decimal
def compressDigits (s1 s2 s3 s4 : ℕ) : ℕ :=
  if s1 = s3 ∧ s2 = s4 then
    if s1 = s2 then s1 else 10 * s1 + s2
  else 1000 * s1 + 100 * s2 + 10 * s3 + s4
def code (w : Word) := w.foldl (fun x y => 10*x+y) 0
end Decimal

/- Section 2, equation (4). The default 0 of start is outside the domain
of dataAt. The minimum over prime factors is exhibited by a minimizer q. -/
namespace PhaseV5
open Phase
variable {p a r k : ℕ}

noncomputable def start (r a : ℕ) : ℕ := by
  classical
  exact if e : ∃ h v, Anchor r a h v then Classical.choose e else 0

theorem dataAt (hr : 1 < r) (sf : Squarefree r) (ha : 1 < a) (hn : ¬r ∣ a) :
    ∃ v, Slowest r a v ∧ Anchor r a (start r a) v ∧ speed r a (start r a) = v := by sorry
def expAt (p : ℕ) := if p = 2 then 2 else p-1
def extra (p : ℕ) := if p = 2 then 1 else 0

theorem common_power (hp : p.Prime) (ha : 1 < a) (hu : ¬p ∣ a) :
    padicValNat p (a^expAt p-1) = slope p a + extra p := by sorry
theorem test_power (hp : p.Prime) (ha : 1 < a) (hu : ¬p ∣ a) :
    k ≤ slope p a ↔ 1 ≡ a^expAt p [MOD p^(k+extra p)] := by sorry
theorem product_power {n e : ℕ} (ha : 0 < a)
    (H : ∀ q ∈ a.primeFactors, 1 ≡ q^e [MOD n]) : 1 ≡ a^e [MOD n] := by sorry
theorem multiplicative_bound (hr : 1 < r) (hc : ¬r.Prime) (sf : Squarefree r)
    (ha : 1 < a) (hn : ¬r ∣ a) :
    ∃ q ∈ a.primeFactors,
      (∀ t ∈ a.primeFactors, speed r q (start r q) ≤ speed r t (start r t)) ∧
      speed r q (start r q) ≤ speed r a (start r a) := by sorry
variable {h v : ℕ}


/- Section 3. CRT coordinates of the multiplier in (6). -/
theorem components (ha : 1 < a) (sf : Squarefree r) (hp : p ∈ r.primeFactors) :
    proj hp (multiplier r a h v) ≠ 0 ↔ Active r a h p := by sorry
theorem multiplier_nonzero (ha : 1 < a) (hr : 1 < r) (sf : Squarefree r)
    (hn : ¬r ∣ a) (V : Slowest r a v) (H : Anchor r a h v) :
    multiplier r a h v ≠ 0 := by sorry
open Decimal


/- Ordered words, the four-shift test and Table 1. -/
theorem four_iff (ha : Dom a) (H : FirstStable a h) (w : Word) :
    pack (fun i => phaseDigit a (h+i)) = w ↔ APS a w := by sorry
theorem code_iff (ha : Dom a) (H : FirstStable a h) {w : Word} (hw : w ∈ W21) :
    let f := fun i => phaseDigit a (h+i)
    compressDigits (f 0) (f 1) (f 2) (f 3) = code w ↔ APS a w := by sorry
/-- Zero is a sentinel for the undefined ratio of [5] only. -/
def ratios : List (Word × ℕ) :=
  [([2],1),([4],1),([6],1),([8],1),([2,8],4),([8,2],4),([4,6],4),([6,4],4),
   ([2,4,8,6],2),([6,2,4,8],2),([4,8,6,2],2),([8,6,2,4],2),
   ([4,2,6,8],3),([8,4,2,6],3),([6,8,4,2],3),([2,6,8,4],3),
   ([5],0),([9],1),([3,9,7,1],3),([7,9,3,1],2),([1,9],4)]

theorem ratio_rows :
    (ratios.map Prod.fst).Nodup ∧ (∀ w ∈ W21, w ∈ ratios.map Prod.fst) ∧
    ∀ t ∈ ratios, t.1 ∈ W21 ∧ t.1.length ∣ 4 ∧ (t.2=0 ↔ t.1=[5]) ∧
      ∀ i : Fin 4,
       ((readAt t.1 i : ZMod 5) = 0 ↔ t.2 = 0) ∧
       (t.2 ≠ 0 → (readAt t.1 (i.val+1) : ZMod 5) / readAt t.1 i = t.2) := by sorry
theorem tail_ratios {w : Word} {m : ℕ} (ht : (w,m) ∈ ratios) (ha : APS a w)
    (H : FirstStable a h) (i : ℕ) :
    ((phaseDigit a (h+i) : ZMod 5) = 0 ↔ m = 0) ∧
    (m ≠ 0 → (phaseDigit a (h+i+1) : ZMod 5) / phaseDigit a (h+i) = m) := by sorry

/- Section 7. Positions are counted from zero. Use k ≥ 1 and b ≥ h. -/
def column (r a b k : ℕ) : ZMod r :=
  ((tower a b / r^(count r a b + k - 1) : ℕ) : ZMod r) -
  ((tower a (b+1) / r^(count r a b + k - 1) : ℕ) : ZMod r)

theorem column_one (ha : 1 < a) (hr : 1 < r) {b} (hb : 0 < b) :
    column r a b 1 = digit r a b := by sorry
theorem borrow :
    Anchor 10 3 2 1 ∧ count 10 3 2 = 1 ∧ tower 3 2 = 27 ∧ tower 3 3 % 1000 = 987 ∧
    tower 3 2 / 100 % 10 = 0 ∧ tower 3 3 / 100 % 10 = 9 ∧
    column 10 3 2 2 = 1 ∧ (((tower 3 2 : ℤ) - tower 3 3) / 10) % 100 = 4 ∧
    column 10 3 2 14 = 0 := by sorry
/-- Eventual periods of the actual column sequence, restricted to b ≥ h. -/
def colPeriod (r a h k d : ℕ) :=
  ∃ N ≥ h, ∀ b ≥ N, column r a (b+d) k = column r a b k

def colLeast (r a h k d : ℕ) := 0 < d ∧ colPeriod r a h k d ∧
  ∀ n : ℕ, 0 < n → colPeriod r a h k n → d ≤ n

theorem col_iff (hr : 1 < r) (ha : 1 < a) (hh : 0 < h) (d : ℕ) :
    colPeriod r a h 1 d ↔ Phase.Eventually r a d := by sorry
theorem col_min_iff (hr : 1 < r) (ha : 1 < a) (hh : 0 < h) (d : ℕ) :
    colLeast r a h 1 d ↔ LeastPeriod r a d := by sorry
open ArithmeticFunction
def attainable (r d : ℕ) := ∃ a : ℕ, 1 < a ∧ ¬r ∣ a ∧ colLeast r a (start r a) 1 d

theorem col_spectrum (hr : 1 < r) (sf : Squarefree r) (d : ℕ) :
    attainable r d ↔ d ∣ carmichael r := by sorry
theorem col_extrema (hr : 1 < r) (sf : Squarefree r) :
    attainable r 1 ∧ attainable r (carmichael r) ∧
    ∀ d, attainable r d → 1 ≤ d ∧ d ≤ carmichael r := by sorry
theorem col_all (hr : 1 < r) (sf : Squarefree r) (ha : 1 < a) (hn : ¬r ∣ a) :
    ∃ d, colLeast r a (start r a) 1 d := by sorry

/- Table 1, all offsets and the identification in Proposition 4. -/
theorem table_v5 :
    ∀ t ∈ witnesses, let a := t.1; let h := t.2.1; let w := t.2.2.1;
      FirstAt (fun n => n%2=a%2) a w ∧ FirstStable a h ∧
      ∃ m, (w,m) ∈ ratios ∧ ∀ i,
        ((phaseDigit a (h+i) : ZMod 5) = 0 ↔ m = 0) ∧
        (m ≠ 0 → (phaseDigit a (h+i+1) : ZMod 5) / phaseDigit a (h+i) = m) := by sorry
/-- Read from any later offset. The initial word is kept ordered. -/
theorem every_offset (ha : Dom a) (H : FirstStable a h) {w : Word} (U : APS a w)
    (j : ℕ) :
    (∀ i, phaseDigit a (h+j+i) = readAt w (j+i)) ∧
    Decimal.Period (fun i => phaseDigit a (h+j+i)) w.length ∧
    ∀ d, 0 < d → Decimal.Period (fun i => phaseDigit a (h+j+i)) d → w.length ≤ d := by sorry
theorem even_components (hn : 2 ≤ a) (he : a%2=0) (hp : ¬5∣a) {s c : ℕ}
    (hs : 0<s) (hc : ¬5∣c) (hb : a^ord a=1+5^s*c) :
    let b := anchor a s
    let m := mu (ord a) s c
    Anchor 10 a b s ∧ (tower a b : ZMod 5) = 1 ∧
    Active 10 a b 5 ∧ ¬Active 10 a b 2 ∧
    factor 10 a b s 5 = m ∧ factor 10 a b s 2 = 0 ∧
    (phaseDigit a (b+1) : ZMod 5) / phaseDigit a b = factor 10 a b s 5 := by sorry
end PhaseV5
