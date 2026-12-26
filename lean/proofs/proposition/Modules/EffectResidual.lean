import CrossResidual
import BranchArithmetic

namespace Gap071

noncomputable def diagonalDefect (M : Effect) (i : Q) : ℝ :=
  mass M (i,i) - (∑ j : Q with j ≠ i, (mass M (i,j) + mass M (j,i))) / 4

private def active {l : Label} (x : Label) : Prop :=
  x = l ∨ x = l.swap ∨ x = (l.1,l.1) ∨ x = (l.2,l.2)

private instance {l : Label} (x : Label) : Decidable (active (l := l) x) := by
  unfold active
  infer_instance

private theorem four_mass_le {M : Effect} (hM : positive M) {l : Label} (h : l.1 ≠ l.2)
    (H : (∑ x, mass M x) ≤ 1) :
    mass M l + mass M l.swap ≤ 1 ∧ mass M (l.1,l.1) + mass M (l.2,l.2) ≤ 1 := by
  have hf (x y : Label) (hne : x ≠ y) : mass M x + mass M y ≤ 1 := by
    have hs : ({x,y} : Finset Label) ⊆ Finset.univ := Finset.subset_univ _
    have ht := Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => mass_nonneg hM j)
    simpa [Finset.sum_insert, hne] using ht.trans H
  exact ⟨hf _ _ (fun he => h (congrArg Prod.fst he)),
    hf _ _ (fun he => h (congrArg Prod.fst he))⟩

private theorem four_defect (M : Effect) (i : Q) {l : Label} (h : l.1 ≠ l.2) :
    let r := (mass M l + mass M l.swap)/4
    |diagonalDefect M i| ≤
      |mass M (l.1,l.1)-r| + |mass M (l.2,l.2)-r| +
      ∑ x : Label with ¬ active (l := l) x, |mass M x| := by
  dsimp only
  let shift (x : Label) := (mass M x + mass M x.swap)/4
  have ha₁ := neg_abs_le (mass M (l.1,l.1) - shift l)
  have ha₂ := le_abs_self (mass M (l.1,l.1) - shift l)
  have hb₁ := neg_abs_le (mass M (l.2,l.2) - shift l)
  have hb₂ := le_abs_self (mass M (l.2,l.2) - shift l)
  have ha₀ := abs_nonneg (mass M (l.1,l.1) - shift l)
  have hb₀ := abs_nonneg (mass M (l.2,l.2) - shift l)
  rcases l with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> (first | exact (h rfl).elim |
    (fin_cases i <;>
      norm_num [diagonalDefect, active, Finset.sum_filter, Fintype.sum_prod_type,
        Fin.sum_univ_three, Prod.ext_iff] <;>
      (norm_num [shift, Prod.swap] at ha₁ ha₂ hb₁ hb₂ ha₀ hb₀) <;>
      (rw [abs_le]; constructor <;>
          linarith [neg_abs_le (mass M (0,0)), le_abs_self (mass M (0,0)),
            neg_abs_le (mass M (0,1)), le_abs_self (mass M (0,1)),
            neg_abs_le (mass M (0,2)), le_abs_self (mass M (0,2)),
            neg_abs_le (mass M (1,0)), le_abs_self (mass M (1,0)),
            neg_abs_le (mass M (1,1)), le_abs_self (mass M (1,1)),
            neg_abs_le (mass M (1,2)), le_abs_self (mass M (1,2)),
            neg_abs_le (mass M (2,0)), le_abs_self (mass M (2,0)),
            neg_abs_le (mass M (2,1)), le_abs_self (mass M (2,1)),
            neg_abs_le (mass M (2,2)), le_abs_self (mass M (2,2))])))

theorem cross_effect_residual (M : Effect) (hM : positive M) (hP : positive (pt M))
    (l : Label) (hl : l.1 ≠ l.2) (H : (∑ x, mass M x) ≤ 1) (i : Q) :
    |diagonalDefect M i| ≤ 7*Real.sqrt (slack l M) + 23*slack l M := by
  have hc : 0 < c := by linarith only [c_gt]
  have he : 0 < e := by linarith only [e_gt]
  have hk : 0 ≤ 4*coupling := by linarith only [coupling_gt]
  have h₁ : signedCoherence M l ^ 2 ≤ mass M l * mass M l.swap := by
    unfold signedCoherence
    split <;> simpa using positive_minor hM l l.swap
  have h₂ : signedCoherence M l ^ 2 ≤ mass M (l.1,l.1) * mass M (l.2,l.2) := by
    unfold signedCoherence
    split <;> simpa using ppt_cross_minor hP l
  have h₃ := four_mass_le hM hl H
  have hD := slack_cross_decompose M hM l hl
  let E := ∑ x : Label with ¬ active (l := l) x, weight x * mass M x
  have hE : E = ∑ x : Label with
      x ≠ l ∧ x ≠ l.swap ∧ x ≠ (l.1,l.1) ∧ x ≠ (l.2,l.2), weight x * mass M x := by
    unfold E active
    simp only [not_or]
  rw [← hE] at hD
  have hu : 0 ≤ E := Finset.sum_nonneg fun x _ =>
    mul_nonneg (by unfold weight; split <;> positivity) (mass_nonneg hM x)
  have hdiag : 0 ≤ mass M (l.1,l.1) + mass M (l.2,l.2) - 2*signedCoherence M l := by
    by_cases ht : signedCoherence M l ≤ 0
    · linarith only [ht,mass_nonneg hM (l.1,l.1),mass_nonneg hM (l.2,l.2)]
    · have hs : (2*signedCoherence M l)^2 ≤
          (mass M (l.1,l.1) + mass M (l.2,l.2))^2 := by
        nlinarith only [h₂, sq_nonneg (mass M (l.1,l.1)-mass M (l.2,l.2))]
      exact sub_nonneg.mpr ((sq_le_sq₀ (by linarith)
        (add_nonneg (mass_nonneg hM _) (mass_nonneg hM _))).mp hs)
  have htop := cross_top_nonneg _ _ _ (mass_nonneg hM l) (mass_nonneg hM l.swap) h₁
  have hE' : E ≤ slack l M := by
    linarith only [hD,mul_nonneg hc.le hdiag,mul_nonneg hk htop]
  have hres := cross_scalar_residual _ _ _ _ _ (slack l M) (mass_nonneg hM (l.1,l.1))
    (mass_nonneg hM (l.2,l.2)) (mass_nonneg hM l) (mass_nonneg hM l.swap) h₂ h₁ h₃.2 h₃.1
    (slack_nonneg l M hM hP) (by linarith only [hD,hu])
  have hun : (∑ x : Label with ¬ active (l := l) x, |mass M x|) ≤ 16*slack l M := by
    rw [← div_le_iff₀' (show (0 : ℝ) < 16 by norm_num)]
    calc
      _ = ∑ x : Label with ¬ active (l := l) x, mass M x / 16 := by
        simp_rw [abs_of_nonneg (mass_nonneg hM _), Finset.sum_div]
      _ ≤ E := by
        apply Finset.sum_le_sum
        intro x _
        have hw : 1/16 ≤ weight x := by unfold weight; split <;> linarith [c_gt,e_gt]
        nlinarith only [mul_le_mul_of_nonneg_right hw (mass_nonneg hM x)]
      _ ≤ _ := hE'
  have hbound := four_defect M i hl
  dsimp at hbound
  linarith only [hbound,hres,hun]

end Gap071
