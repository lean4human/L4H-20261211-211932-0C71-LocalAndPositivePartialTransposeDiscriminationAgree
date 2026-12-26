import Protocol
import EffectLinear

open Matrix
open scoped Kronecker ComplexConjugate

namespace Gap071

private theorem alice_mulVec (K : LocalOperator) (v : State) :
    (K ⊗ₖ (1 : LocalOperator)) *ᵥ v = actAlice K v := by
  funext x
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [actAlice, kroneckerMap, Matrix.one_apply]

private theorem bob_mulVec (K : LocalOperator) (v : State) :
    ((1 : LocalOperator) ⊗ₖ K) *ᵥ v = actBob K v := by
  funext x
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [actBob, kroneckerMap, Matrix.one_apply]

theorem cumulative_state {w rounds : ℕ} (P : Protocol w)
    (state : List (Fin w) → Label → State) (h₀ : state [] = basis)
    (hstep : ∀ h : List (Fin w), h.length < rounds →
      ∀ a l, state (a :: h) l =
        if P.alice h = true then actAlice (P.kraus h a) (state h l)
        else actBob (P.kraus h a) (state h l))
    (h : List (Fin w)) (hl : h.length ≤ rounds) (l : Label) :
    state h l = ((cumulative P h).1 ⊗ₖ (cumulative P h).2) *ᵥ basis l := by
  induction h with
  | nil => simp [h₀, cumulative]
  | cons a h ih =>
    have hlen : h.length < rounds := by simpa using hl
    rw [hstep h hlen a l, ih hlen.le]
    by_cases hp : P.alice h = true
    · simp only [hp, ite_true, cumulative]
      rw [← alice_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, one_mul]
    · simp only [hp, ite_false, cumulative, Bool.false_eq_true]
      rw [← bob_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, one_mul]

theorem gram_born (K : Effect) (v : State) :
    expectation (K.conjTranspose * K) v = ∑ x, Complex.normSq ((K *ᵥ v) x) := by
  have he : expectation (K.conjTranspose * K) v =
      (star v ⬝ᵥ ((K.conjTranspose * K) *ᵥ v)).re := by
    simp only [expectation, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  rw [he, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp [dotProduct, Pi.star_apply, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum]

theorem node_born {w : ℕ} (P : Protocol w) (h : List (Fin w)) (v : State) :
    expectation (nodeEffect P h) v =
      ∑ x, Complex.normSq ((((cumulative P h).1 ⊗ₖ (cumulative P h).2) *ᵥ v) x) := by
  simpa only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, nodeEffect, gram]
    using gram_born ((cumulative P h).1 ⊗ₖ (cumulative P h).2) v

private theorem sum_paths_succ {w d : ℕ} (f : (Fin (d+1) → Fin w) → ℝ) :
    (∑ p, f p) = ∑ a : Fin w, ∑ p : Fin d → Fin w, f (Fin.snoc p a) := by
  rw [← Fintype.sum_prod_type (f := fun t : Fin w × (Fin d → Fin w) => f (Fin.snoc t.2 t.1))]
  exact (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (d+1) => Fin w))
    (fun t => f (Fin.snoc t.2 t.1)) f (fun _ => rfl)).symm

theorem label_born_sum {w : ℕ} (P : Protocol w) (d : ℕ)
    (h : List (Fin w)) (l : Label) :
    expectation (labelEffect P d h l) (basis l) =
      ∑ path : Fin d → Fin w, let t := List.ofFn path ++ h
        if P.guess t = l then expectation (nodeEffect P t) (basis l) else 0 := by
  induction d generalizing h with
  | zero =>
    by_cases hg : P.guess h = l
    · simp [labelEffect, hg]
    · simp [labelEffect, hg, expectation]
  | succ d ih =>
    simp only [labelEffect, expectation_sum, ih, sum_paths_succ, Fin.snoc, List.ofFn_succ']
    simp [List.concat_eq_append, List.append_assoc]

end Gap071
