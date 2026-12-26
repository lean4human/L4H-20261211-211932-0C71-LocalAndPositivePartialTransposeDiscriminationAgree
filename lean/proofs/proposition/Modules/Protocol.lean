import FrozenConsumer

open Matrix
open scoped Kronecker

namespace Gap071

structure Protocol (w : ℕ) where
  alice : List (Fin w) → Bool
  kraus : List (Fin w) → Fin w → LocalOperator
  guess : List (Fin w) → Label

def cumulative {w : ℕ} (P : Protocol w) : List (Fin w) → LocalOperator × LocalOperator
  | [] => (1,1)
  | a :: h =>
    let (A,B) := cumulative P h
    if P.alice h = true then (P.kraus h a * A,B) else (A,P.kraus h a * B)

def gram (A : LocalOperator) : LocalOperator := A.conjTranspose * A

def nodeEffect {w : ℕ} (P : Protocol w) (h : List (Fin w)) : Effect :=
  gram (cumulative P h).1 ⊗ₖ gram (cumulative P h).2

theorem node_nil {w : ℕ} (P : Protocol w) : nodeEffect P [] = 1 := by
  simp [nodeEffect, cumulative, gram]

theorem gram_sum {w : ℕ} (K : Fin w → LocalOperator) (A : LocalOperator)
    (hK : (∑ a, gram (K a)) = 1) : (∑ a, gram (K a * A)) = gram A := by
  simp only [gram, Matrix.conjTranspose_mul, Matrix.mul_assoc] at *
  have h : (∑ a, (K a).conjTranspose * (K a * A)) = A := by
    simp_rw [← Matrix.mul_assoc]
    rw [← Matrix.sum_mul, hK, one_mul]
  rw [← Matrix.mul_sum, h]

theorem effect_sum_left {ι : Type*} [Fintype ι] (A : ι → LocalOperator) (B : LocalOperator) :
    ((∑ a, A a) ⊗ₖ B) = ∑ a, A a ⊗ₖ B := by
  ext x y
  simp [kroneckerMap, Matrix.sum_apply, Finset.sum_mul]

theorem effect_sum_right {ι : Type*} [Fintype ι] (A : LocalOperator) (B : ι → LocalOperator) :
    (A ⊗ₖ (∑ a, B a)) = ∑ a, A ⊗ₖ B a := by
  ext x y
  simp [kroneckerMap, Matrix.sum_apply, Finset.mul_sum]

theorem node_children {w : ℕ} (P : Protocol w) (h : List (Fin w))
    (hK : (∑ a, gram (P.kraus h a)) = 1) :
    (∑ a, nodeEffect P (a :: h)) = nodeEffect P h := by
  by_cases hp : P.alice h = true
  · simp only [nodeEffect, cumulative, hp, ite_true]
    rw [← effect_sum_left, gram_sum _ _ hK]
  · simp only [nodeEffect, cumulative, hp, Bool.false_eq_true, ite_false]
    rw [← effect_sum_right, gram_sum _ _ hK]

def labelEffect {w : ℕ} (P : Protocol w) : ℕ → List (Fin w) → Label → Effect
  | 0, h, l => if P.guess h = l then nodeEffect P h else 0
  | d+1, h, l => ∑ a, labelEffect P d (a :: h) l

theorem label_complete {w : ℕ} (P : Protocol w) (rounds : ℕ)
    (hK : ∀ h : List (Fin w), h.length < rounds → (∑ a, gram (P.kraus h a)) = 1)
    (d : ℕ) (h : List (Fin w)) (hh : h.length+d = rounds) :
    (∑ l, labelEffect P d h l) = nodeEffect P h := by
  induction d generalizing h with
  | zero => simp [labelEffect]
  | succ d ih =>
    simp only [labelEffect, Finset.sum_comm (s := (Finset.univ : Finset Label))]
    calc
      (∑ a : Fin w, ∑ l, labelEffect P d (a :: h) l) = ∑ a, nodeEffect P (a :: h) :=
        Finset.sum_congr rfl fun a _ => ih _ (by simp only [List.length_cons]; omega)
      _ = _ := node_children P h (hK h (by omega))

end Gap071
