import DiagonalSlack

open scoped BigOperators

namespace Gap071

theorem slack_nonneg (l : Label) (M : Effect) (hM : positive M) (hP : positive (pt M)) :
    0 ≤ slack l M := by
  rcases l with ⟨i,j⟩
  by_cases h : i = j
  · subst j
    exact (div_nonneg (Finset.sum_nonneg fun x _ => mass_nonneg hM x) (by norm_num :
      (0 : ℝ) ≤ 16)).trans (slack_diag_margin M hM hP i)
  · exact slack_cross_nonneg M hM hP (i,j) h

theorem sum_charge (M : Label → Effect) (h : (∑ l, M l) = 1) :
    (∑ l, charge (M l)) = 3*c + 6*e := by
  unfold charge
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have he (x : Label) : (∑ l, mass (M l) x) = 1 := by
    unfold mass
    rw [← Complex.re_sum, ← Matrix.sum_apply, h]
    simp
  simp_rw [he]
  norm_num [weight, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

theorem ppt_score_le {s : ℝ} (hs : PPTScore s) : s ≤ value := by
  obtain ⟨M,hM,hcomplete,rfl⟩ := hs
  rw [value_dual]
  have h : (∑ l, expectation (M l) (basis l)) ≤ ∑ l, charge (M l) :=
    Finset.sum_le_sum fun l _ => sub_nonneg.mp (slack_nonneg l (M l) (hM l).1 (hM l).2)
  rw [sum_charge M hcomplete] at h
  linarith only [h]

theorem ppt_greatest : IsGreatest {s : ℝ | PPTScore s} value :=
  ⟨ppt_witness_value, fun _ h => ppt_score_le h⟩

theorem ppt_sup : sSup {s : ℝ | PPTScore s} = value := ppt_greatest.csSup_eq

end Gap071
