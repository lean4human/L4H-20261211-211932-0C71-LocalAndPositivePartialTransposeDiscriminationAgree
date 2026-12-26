import ArrayResidual
import FrozenConsumer

open Matrix
open scoped Kronecker ComplexOrder

namespace Gap071

noncomputable def localTrace (A : LocalOperator) : ℝ := ∑ i, (A i i).re
noncomputable def normalizedDiag (A : LocalOperator) (i : Q) : ℝ := (A i i).re / localTrace A
noncomputable def normalizedProduct (A B : LocalOperator) : Effect :=
  (effectTrace (A ⊗ₖ B))⁻¹ • (A ⊗ₖ B)

theorem product_ppt {A B : LocalOperator} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    positive (A ⊗ₖ B) ∧ positive (pt (A ⊗ₖ B)) := by
  refine ⟨positive_of_psd (hA.kronecker hB), ?_⟩
  change positive (A.transpose ⊗ₖ B)
  exact positive_of_psd (hA.transpose.kronecker hB)

theorem product_mass {A B : LocalOperator} (hA : A.PosSemidef) (_hB : B.PosSemidef)
    (i j : Q) : mass (A ⊗ₖ B) (i,j) = (A i i).re * (B j j).re := by
  change (A i i * B j j).re = _
  have ha := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).2
  simp [Complex.mul_re, ← ha]

theorem product_trace {A B : LocalOperator} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    effectTrace (A ⊗ₖ B) = localTrace A * localTrace B := by
  unfold effectTrace localTrace
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [product_mass hA hB, Finset.mul_sum]

theorem normalized_product_mass {A B : LocalOperator}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (i j : Q) :
    mass (normalizedProduct A B) (i,j) = normalizedDiag A i * normalizedDiag B j := by
  rw [normalizedProduct, mass_smul, product_mass hA hB, product_trace hA hB]
  simp only [normalizedDiag, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem normalized_diag_sum {A : LocalOperator} (hA : localTrace A ≠ 0) :
    (∑ i, normalizedDiag A i) = 1 := by
  simp_rw [normalizedDiag, ← Finset.sum_div]
  exact div_self hA

theorem normalized_diag_one (i : Q) : normalizedDiag 1 i = 1/3 := by
  norm_num [normalizedDiag, localTrace, Matrix.one_apply]

theorem normalized_product_defect {A B : LocalOperator}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : 0 < effectTrace (A ⊗ₖ B)) (i : Q) :
    diagonalDefect (normalizedProduct A B) i = residual (normalizedDiag A i) (normalizedDiag B i) := by
  have ha : localTrace A ≠ 0 := by intro h; rw [product_trace hA hB, h, zero_mul] at htr; exact (lt_irrefl _) htr
  have hb : localTrace B ≠ 0 := by intro h; rw [product_trace hA hB, h, mul_zero] at htr; exact (lt_irrefl _) htr
  have hsum (v : Q → ℝ) (h : ∑ j, v j = 1) : ∑ j : Q with j ≠ i, v j = 1 - v i := by
    have he : Finset.univ.filter (· ≠ i) = (Finset.univ : Finset Q).erase i := by ext j; simp
    rw [he, ← h, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  unfold diagonalDefect residual
  simp_rw [normalized_product_mass hA hB, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hsum _ (normalized_diag_sum ha), hsum _ (normalized_diag_sum hb)]
  ring

end Gap071
