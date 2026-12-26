module

public import Decimal.Local

@[expose] public section

namespace Decimal
set_option maxHeartbeats 1500000
def Dom (a : ℕ) := 2 ≤ a ∧ ¬10 ∣ a
noncomputable def S (a b : ℕ) := if b=0 then 0 else stableDigits a b
def Stable (a h v : ℕ) := 1 ≤ h ∧ ∀ k, h ≤ k+1 → S a (k+1) = S a k + v
def FirstStable (a h : ℕ) := (∃ v, Stable a h v) ∧ ∀ i v, Stable a i v → h ≤ i
lemma first_of {a h v : ℕ} (st : Stable a h v)
    (bad : ∀ k, h=k+2 → S a (k+1) ≠ S a k + v) : FirstStable a h := by
  refine ⟨⟨v,st⟩,?_⟩
  intro i u hi
  by_contra! hlt
  have := hi.1
  have hu := hi.2 h (by omega)
  have hv := st.2 h (by omega)
  exact bad (h-2) (by omega) (by have := hi.2 (h-2) (by omega); omega)
lemma FirstStable.pos {a b} (h : FirstStable a b) : 1 ≤ b := by
  obtain ⟨v,hv⟩ := h.1
  exact hv.1
lemma FirstStable.unique {a b c} (h : FirstStable a b) (g : FirstStable a c) : b=c := by
  obtain ⟨v,hv⟩ := h.1
  obtain ⟨u,hu⟩ := g.1
  exact le_antisymm (h.2 c u hu) (g.2 b v hv)
abbrev Word := List ℕ
def readAt (w : Word) (j : ℕ) := w[j % w.length]?.getD 0
def Period (f : ℕ → ℕ) (p : ℕ) := ∀ j, f (j+p) = f j
def Spells (f : ℕ → ℕ) (w : Word) := 0 < w.length ∧ (∀ j, f j = readAt w j) ∧
  ∀ p, 0 < p → Period f p → w.length ≤ p
def APS (a : ℕ) (w : Word) := ∃ h, FirstStable a h ∧ Spells (fun j => phaseDigit a (h+j)) w
def E14 : List Word := [[2],[4],[6],[8],[2,8],[8,2],[4,6],[6,4],[4,2,6,8],
  [8,4,2,6],[6,8,4,2],[2,4,8,6],[6,2,4,8],[4,8,6,2]]
def W21 : List Word := E14 ++ [[2,6,8,4],[8,6,2,4],[5],[9],[1,9],[3,9,7,1],[7,9,3,1]]
lemma Spells.period {f w} (h : Spells f w) : Period f w.length := by
  intro j
  rw [h.2.1,h.2.1 j]; simp [readAt]
lemma APS.unique {a w u} (h : APS a w) (g : APS a u) : w=u := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨c,hc,g⟩ := g
  obtain rfl := hb.unique hc
  have e := le_antisymm (h.2.2 _ g.1 g.period) (g.2.2 _ h.1 h.period)
  apply List.ext_getElem e
  intro i hi hj
  have eq := (h.2.1 i).symm.trans (g.2.1 i)
  simpa [readAt,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,hi,hj] using eq

def pack (f : ℕ → ℕ) : Word :=
  if f 0=f 2 ∧ f 1=f 3 then
    if f 0=f 1 then [f 0] else [f 0,f 1]
  else [f 0,f 1,f 2,f 3]
def code (w : Word) := w.foldl (fun x y => 10*x+y) 0
def Checked (f : ℕ → ℕ) (w : Word) : Prop :=
  0 < w.length ∧ w.length ∣ 4 ∧
  (∀ i : Fin 4, f i = readAt w i ∧ (0 < i.val → i.val < w.length → f i ≠ f 0)) ∧
  pack f = w ∧ compressDigits (f 0) (f 1) (f 2) (f 3) = code w
instance (f w) : Decidable (Checked f w) := by unfold Checked; infer_instance

lemma certify {a b f w} (hb : FirstStable a b) (hf : ∀ j, phaseDigit a (b+j)=f (j%4))
    (ok : Checked f w) : APS a w := by
  obtain ⟨hp,hd,hi,_⟩ := ok
  refine ⟨b,hb,hp,?_,?_⟩
  · intro j
    change phaseDigit a (b+j) = _
    rw [hf,(hi ⟨j%4,by omega⟩).1]
    simp [readAt,Nat.mod_mod_of_dvd j hd]
  · intro p hpos hper
    by_contra! hlt
    have := Nat.le_of_dvd (by decide : 0 < 4) hd
    apply (hi ⟨p,by omega⟩).2 hpos hlt
    have eq := hper 0
    simp only [zero_add,hf,Nat.mod_eq_of_lt (by omega : p<4)] at eq
    exact eq

theorem packed {a w} (hw : APS a w) (hm : w ∈ W21) {h} (hh : FirstStable a h) :
    let f := fun j => phaseDigit a (h+j)
    pack f = w ∧ compressDigits (f 0) (f 1) (f 2) (f 3) = code w := by
  obtain ⟨b,hb,hs⟩ := hw
  obtain rfl := hb.unique hh
  have hx : ∀ u ∈ W21, Checked (readAt u) u := by decide +kernel
  have e : (fun j => phaseDigit a (b+j)) = readAt w := funext hs.2.1
  change _ ∧ _
  simpa only [e,hs.2.1] using (show pack (readAt w) = w ∧ _ from (hx w hm).2.2.2)
end Decimal
