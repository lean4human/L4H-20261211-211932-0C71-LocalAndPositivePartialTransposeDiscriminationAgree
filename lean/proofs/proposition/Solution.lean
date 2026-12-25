import Target
import BranchDescent
import HistoryScore

open Gap071

theorem Gap071.frozen_specialization (h : wishpool_target_prop) :
    sSup {p : ℝ | LOCCScore p} = sSup {p : ℝ | PPTScore p} := by
  exact h 3 (by decide) basis basis_orthonormal basis_ldoi

theorem Gap071.disproof_of_uniform_gap (gap : ℝ) (hg : 0 < gap)
    (h : ∀ p, LOCCScore p → p ≤ value-gap) : ¬ wishpool_target_prop := by
  intro eq
  have hb : sSup {p : ℝ | LOCCScore p} ≤ value-gap :=
    csSup_le loccScore_nonempty (fun p hp => h p hp)
  rw [frozen_specialization eq, ppt_sup] at hb
  linarith

theorem Gap071.locc_score_gap (p : ℝ) (hp : LOCCScore p) : p ≤ value - slackCutoff := by
  obtain ⟨rounds,w,_,alice,kraus,guess,state,h₀,hstep,hp⟩ := hp
  let P : Protocol w := ⟨alice,kraus,guess⟩
  have hK (h : List (Fin w)) (hh : h.length < rounds) :
      (∑ a, gram (P.kraus h a)) = 1 := (hstep h hh).1
  have hb (l : Label) : expectation (labelEffect P rounds [] l) (basis l) =
      ∑ path : Fin rounds → Fin w, let h := List.ofFn path
        if guess h = l then ∑ x, Complex.normSq (state h l x) else 0 := by
    rw [label_born_sum]
    simp only [List.append_nil]
    apply Finset.sum_congr rfl
    intro path _
    dsimp only [P]
    rw [node_born, cumulative_state P state h₀ (fun h hh => (hstep h hh).2) _ (by simp) l]
  have he : (∑ l, labelEffect P rounds [] l) = 1 :=
    (label_complete P rounds hK rounds [] (by simp)).trans (node_nil P)
  have hs : nodeSlack P rounds [] = 9 * (value - p) := by
    unfold nodeSlack totalSlack
    simp only [slack, Finset.sum_sub_distrib, sum_charge _ he]
    rw [value_dual, hp]
    simp_rw [hb]
    ring
  have h := root_slack_bound P rounds hK
  rw [hs] at h
  linarith only [h]

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  Gap071.disproof_of_uniform_gap Gap071.slackCutoff
    (by norm_num [Gap071.slackCutoff]) Gap071.locc_score_gap
