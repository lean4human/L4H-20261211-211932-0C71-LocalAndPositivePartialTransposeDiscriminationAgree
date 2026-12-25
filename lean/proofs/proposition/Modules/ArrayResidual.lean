import EffectLinear

namespace Gap071

theorem diagonal_effect_residual (M : Effect) (hM : positive M) (hP : positive (pt M))
    (j i : Q) : |diagonalDefect M i| ≤ 16 * slack (j,j) M := by
  have hm := slack_diag_margin M hM hP j
  change effectTrace M / 16 ≤ _ at hm
  apply le_trans (b := effectTrace M) ?_ (by linarith only [hm])
  change |diagonalDefect M i| ≤ effectTrace M
  have h (x : Label) := mass_nonneg hM x
  fin_cases i <;>
    norm_num [diagonalDefect, effectTrace, Fintype.sum_prod_type, Finset.sum_filter,
      Fin.sum_univ_three] <;>
    rw [abs_le] <;> constructor <;> linarith only
      [h (0,0),h (0,1),h (0,2),h (1,0),h (1,1),h (1,2),h (2,0),h (2,1),h (2,2)]

theorem slack_array_nonneg (M : Label → Effect)
    (hM : ∀ l, positive (M l)) (hP : ∀ l, positive (pt (M l))) :
    0 ≤ totalSlack M :=
  Finset.sum_nonneg fun _ _ => slack_nonneg _ _ (hM _) (hP _)

theorem normalized_array_residual (M : Label → Effect)
    (hM : ∀ l, positive (M l)) (hP : ∀ l, positive (pt (M l)))
    (hn : effectTrace (∑ l, M l) = 1) (i : Q) :
    |diagonalDefect (∑ l, M l) i| ≤ 63 * Real.sqrt (totalSlack M) + 23 * totalSlack M := by
  have ht (l : Label) : effectTrace (M l) ≤ 1 := by
    have hs := Finset.single_le_sum (fun j _ => effectTrace_nonneg (hM j)) (Finset.mem_univ l)
    rw [trace_sum] at hn
    exact hn ▸ hs
  have hs (l : Label) : slack l (M l) ≤ totalSlack M :=
    Finset.single_le_sum (fun j _ => slack_nonneg j (M j) (hM j) (hP j)) (Finset.mem_univ l)
  have hl (l : Label) :
      |diagonalDefect (M l) i| ≤ 7 * Real.sqrt (totalSlack M) + 23 * slack l (M l) := by
    by_cases he : l.1 = l.2
    · rcases l with ⟨x,y⟩
      cases he
      linarith only [diagonal_effect_residual (M (x,x)) (hM _) (hP _) x i,
        Real.sqrt_nonneg (totalSlack M), slack_nonneg (x,x) (M (x,x)) (hM (x,x)) (hP (x,x))]
    · have hh := cross_effect_residual (M l) (hM l) (hP l) l he (ht l) i
      linarith only [hh, Real.sqrt_le_sqrt (hs l)]
  rw [defect_sum]
  calc
    _ ≤ ∑ l, |diagonalDefect (M l) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, (7 * Real.sqrt (totalSlack M) + 23 * slack l (M l)) :=
      Finset.sum_le_sum fun l _ => hl l
    _ = _ := by
      have hsum : (∑ l, 23 * slack l (M l)) = 23 * totalSlack M := (Finset.mul_sum ..).symm
      rw [Finset.sum_add_distrib, hsum]
      norm_num [Fintype.card_prod]
      ring

noncomputable def slackCutoff : ℝ := 1 / 16777216

theorem normalized_array_small (M : Label → Effect)
    (hM : ∀ l, positive (M l)) (hP : ∀ l, positive (pt (M l)))
    (hn : effectTrace (∑ l, M l) = 1) (hδ : totalSlack M ≤ slackCutoff) (i : Q) :
    |diagonalDefect (∑ l, M l) i| < 1/24 := by
  have hs : Real.sqrt (totalSlack M) ≤ 1/4096 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (slack_array_nonneg M hM hP)]
    exact hδ.trans (by norm_num [slackCutoff])
  unfold slackCutoff at hδ
  linarith only [normalized_array_residual M hM hP hn i, hs, hδ]

theorem cross_unused_charge (M : Effect) (hM : positive M) (hP : positive (pt M))
    (l : Label) (hl : l.1 ≠ l.2) (i : Q) (ha : i ≠ l.1) (hb : i ≠ l.2) :
    c * mass M (i,i) ≤ slack l M := by
  have hc : 0 ≤ c := by linarith only [c_gt]
  have hpt : signedCoherence M l ^ 2 ≤ mass M (l.1,l.1) * mass M (l.2,l.2) := by
    unfold signedCoherence
    split <;> simpa using ppt_cross_minor hP l
  have hpos : signedCoherence M l ^ 2 ≤ mass M l * mass M l.swap := by
    unfold signedCoherence
    split <;> simpa using positive_minor hM l l.swap
  have hcore : 0 ≤ mass M (l.1,l.1) + mass M (l.2,l.2) - 2*signedCoherence M l := by
    by_cases hz : 2*signedCoherence M l ≤ 0
    · linarith only [hz,mass_nonneg hM (l.1,l.1),mass_nonneg hM (l.2,l.2)]
    · have hsq : (2*signedCoherence M l)^2 ≤ (mass M (l.1,l.1)+mass M (l.2,l.2))^2 := by
        nlinarith only [hpt, sq_nonneg (mass M (l.1,l.1)-mass M (l.2,l.2))]
      exact sub_nonneg.mpr ((sq_le_sq₀ (le_of_not_ge hz)
        (add_nonneg (mass_nonneg hM _) (mass_nonneg hM _))).mp hsq)
  let s := Finset.univ.filter fun x : Label =>
    x ≠ l ∧ x ≠ l.swap ∧ x ≠ (l.1,l.1) ∧ x ≠ (l.2,l.2)
  have hi : (i,i) ∈ s := by
    rcases l with ⟨a,b⟩
    simp [s, Prod.swap, Prod.ext_iff, ha, hb]
  have hz : weight (i,i) * mass M (i,i) ≤ ∑ x ∈ s, weight x * mass M x :=
    Finset.single_le_sum (fun x _ => mul_nonneg (by unfold weight; split <;> linarith [c_gt,e_gt])
      (mass_nonneg hM x)) hi
  rw [show weight (i,i) = c by simp [weight]] at hz
  rw [slack_cross_decompose M hM l hl]
  exact hz.trans (by
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by unfold coupling; positivity [rt_pos])
      (cross_top_nonneg _ _ _ (mass_nonneg hM _) (mass_nonneg hM _) hpos))
    exact le_add_of_nonneg_right (mul_nonneg hc hcore))

theorem no_small_slack_leaf (l : Label) (M : Effect) (hM : positive M)
    (hP : positive (pt M)) (ht : effectTrace M = 1) (hm : ∀ i : Q, 1/36 < mass M (i,i)) :
    slackCutoff < slack l M := by
  by_cases he : l.1 = l.2
  · rcases l with ⟨x,y⟩
    cases he
    have h := slack_diag_margin M hM hP x
    change effectTrace M / 16 ≤ _ at h
    rw [ht] at h
    linarith only [h, show slackCutoff < 1/16 by norm_num [slackCutoff]]
  · have hthird : ∀ a b : Q, a ≠ b → ∃ i : Q, i ≠ a ∧ i ≠ b := by decide
    obtain ⟨i,ha,hb⟩ := hthird _ _ he
    have h := cross_unused_charge M hM hP l he i ha hb
    have h' : 1/108 < c * mass M (i,i) := by
      have hc : 1/3 < c := by linarith only [c_gt]
      exact (show (1:ℝ)/108 = 1/3 * (1/36) by norm_num) ▸
        mul_lt_mul hc (hm i).le (by norm_num) (by linarith only [c_gt])
    exact (show slackCutoff < 1/108 by norm_num [slackCutoff]).trans (h'.trans_le h)

end Gap071
