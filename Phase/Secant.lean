module

public import Phase.Heads
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section
open Filter Topology Polynomial
namespace Phase
noncomputable section

def err (x : ℕ → ℤ) (n : ℕ) := x n - x (n+1)
def ratioZ (x : ℕ → ℤ) (n : ℕ) := err x (n+1) / err x n
def derivAt {p : ℕ} [Fact p.Prime] (f : ℤ[X]) (η : ℤ_[p]) :=
  (derivative f).eval₂ (Int.castRingHom ℤ_[p]) η

variable {p : ℕ} [hp : Fact p.Prime] {f : ℤ[X]} {x : ℕ → ℤ} {η : ℤ_[p]}

theorem eval_limit (f : ℤ[X]) (h : Tendsto (fun n => (x n : ℤ_[p])) atTop (𝓝 η)) :
    Tendsto (fun n => ((f.eval (x n) : ℤ) : ℤ_[p])) atTop
      (𝓝 (f.eval₂ (Int.castRingHom ℤ_[p]) η)) := by
  induction f using Polynomial.induction_on with
  | C a => simp only [eval_C,eval₂_C,Int.coe_castRingHom]; exact tendsto_const_nhds
  | add f g hf hg =>
    simp only [eval_add,Int.cast_add,eval₂_add]
    exact hf.add hg
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [eval_mul_X,Int.cast_mul,eval₂_mul_X]
    exact ih.mul h

/-- Bivariate polynomial, outer variable s and coefficient variable t. -/
def biEval (g : Polynomial (Polynomial ℤ)) (s t : ℤ) : ℤ :=
  g.eval₂ (evalRingHom t) s

theorem secant_polynomial (f : ℤ[X]) :
    ∃ g : Polynomial (Polynomial ℤ),
      (∀ s t : ℤ, f.eval s - f.eval t = (s-t)*biEval g s t) ∧
      ∀ (p : ℕ) [Fact p.Prime] (η : ℤ_[p]) (x y : ℕ → ℤ),
        Tendsto (fun n => (x n : ℤ_[p])) atTop (𝓝 η) →
        Tendsto (fun n => (y n : ℤ_[p])) atTop (𝓝 η) →
        Tendsto (fun n => (biEval g (x n) (y n) : ℤ_[p])) atTop (𝓝 (derivAt f η)) := by
  induction f using Polynomial.induction_on with
  | C a =>
    refine ⟨0,by simp [biEval],?_⟩
    intro p hp η x y hx hy
    simp [biEval,derivAt]
  | add f g hf hg =>
    obtain ⟨u,eu,hu⟩ := hf
    obtain ⟨v,ev,hv⟩ := hg
    refine ⟨u+v,?_,?_⟩
    · intro s t
      have A := eu s t; have B := ev s t
      simp only [eval_add,biEval,eval₂_add,mul_add] at *
      rw [← A,← B]
      ring
    · intro p hp η x y hx hy
      simpa only [derivAt,map_add,eval₂_add,biEval,Int.cast_add] using
        (hu p η x y hx hy).add (hv p η x y hx hy)
  | monomial n a ih =>
    obtain ⟨u,eu,hu⟩ := ih
    rw [pow_succ,← mul_assoc]
    let q := C a * X^n
    refine ⟨u*X + C q,?_,?_⟩
    · intro s t
      have E : q.eval s-q.eval t=(s-t)*biEval u s t := eu s t
      change (q*X).eval s - (q*X).eval t = _
      simp only [eval_mul_X,biEval,eval₂_add,eval₂_mul_X,eval₂_C,coe_evalRingHom]
      unfold biEval at E
      linear_combination s * E
    · intro p hp η x y hx hy
      have L := ((hu p η x y hx hy).mul hx).add (eval_limit q hy)
      change Tendsto _ _ (𝓝 (derivAt (q*X) η))
      simpa only [derivAt,derivative_mul,derivative_X,mul_one,eval₂_add,eval₂_mul_X,
        biEval,eval₂_C,coe_evalRingHom,Int.cast_add,Int.cast_mul,q] using L

theorem ratio_limit (it : ∀ n, x (n+1)=f.eval (x n)) (nz : ∀ n, err x n ≠ 0)
    (hx : Tendsto (fun n => (x n : ℤ_[p])) atTop (𝓝 η)) :
    (∀ n, err x (n+1)=err x n * ratioZ x n) ∧
    Tendsto (fun n => (ratioZ x n : ℤ_[p])) atTop (𝓝 (derivAt f η)) := by
  obtain ⟨g,eg,hg⟩ := secant_polynomial f
  have E (n) : err x (n+1)=err x n*biEval g (x n) (x (n+1)) := by
    change x (n+1)-x (n+1+1) = _
    rw [it (n+1),it n,eg]
    rw [err,it n]
  have Q (n) : ratioZ x n = biEval g (x n) (x (n+1)) := by
    rw [ratioZ,E,Int.mul_ediv_cancel_left _ (nz n)]
  refine ⟨fun n => by rw [Q]; exact E n,?_⟩
  simp only [Q]
  exact hg p η x (fun n => x (n+1)) hx ((tendsto_add_atTop_iff_nat 1).mpr hx)

end
end Phase
