import NodeArrays

open Matrix
open scoped Kronecker ComplexOrder

namespace Gap071

private theorem leaf_slack {w : ℕ} (P : Protocol w) (h : List (Fin w)) :
    nodeSlack P 0 h = slack (P.guess h) (nodeEffect P h) := by
  classical
  unfold nodeSlack totalSlack
  rw [Finset.sum_eq_single (P.guess h)]
  · simp [labelEffect]
  · intro l _ hl
    simp [labelEffect, Ne.symm hl, slack_zero]
  · simp

private theorem leaf_contradiction {w : ℕ} (P : Protocol w) (h : List (Fin w))
    (ht : 0 < effectTrace (nodeEffect P h))
    (hs : nodeSlack P 0 h ≤ slackCutoff * effectTrace (nodeEffect P h))
    (hx : ∀ i, 1/6 < normalizedDiag (gram (cumulative P h).1) i)
    (hy : ∀ i, 1/6 < normalizedDiag (gram (cumulative P h).2) i) : False := by
  let A := gram (cumulative P h).1
  let B := gram (cumulative P h).2
  let M := normalizedProduct A B
  let t := effectTrace (nodeEffect P h)
  have hM : M = t⁻¹ • nodeEffect P h := rfl
  have hp := node_psd P h
  have ht' : effectTrace M = 1 := by rw [hM, trace_smul]; exact inv_mul_cancel₀ ht.ne'
  have hd (i : Q) : 1/36 < mass M (i,i) := by
    change 1/36 < mass (normalizedProduct A B) (i,i)
    have hA : A.PosSemidef := posSemidef_conjTranspose_mul_self _
    have hB : B.PosSemidef := posSemidef_conjTranspose_mul_self _
    rw [normalized_product_mass hA hB]
    have hi := mul_lt_mul (hx i) (hy i).le (by norm_num) (by linarith only [hx i])
    norm_num at hi ⊢
    exact hi
  have hbad := no_small_slack_leaf (P.guess h) M (positive_smul _ (inv_nonneg.mpr ht.le) hp.1)
    (by rw [hM, pt_smul]; exact positive_smul _ (inv_nonneg.mpr ht.le) hp.2) ht' hd
  rw [hM, slack_smul, ← div_eq_inv_mul, ← leaf_slack] at hbad
  exact (not_lt_of_ge ((div_le_iff₀ ht).mpr hs)) hbad

theorem no_small_slack_node {w : ℕ} (P : Protocol w) (rounds : ℕ)
    (hK : ∀ h : List (Fin w), h.length < rounds → (∑ a, gram (P.kraus h a)) = 1)
    (d : ℕ) (h : List (Fin w)) (hh : h.length+d = rounds)
    (ht : 0 < effectTrace (nodeEffect P h))
    (hx : ∀ i, 1/6 < normalizedDiag (gram (cumulative P h).1) i)
    (hy : ∀ i, 1/6 < normalizedDiag (gram (cumulative P h).2) i) :
    slackCutoff * effectTrace (nodeEffect P h) < nodeSlack P d h := by
  induction d generalizing h with
  | zero =>
    exact lt_of_not_ge fun hs => leaf_contradiction P h ht hs hx hy
  | succ d ih =>
    apply lt_of_not_ge
    intro hs
    have htrace : (∑ a : Fin w, effectTrace (nodeEffect P (a :: h))) = effectTrace (nodeEffect P h) := by
      rw [← trace_sum, node_children P h (hK h (by omega))]
    have hlen (a : Fin w) : (a :: h).length + d = rounds := by simp only [List.length_cons]; omega
    obtain ⟨a,ha,ha'⟩ := select_child (fun a : Fin w => effectTrace (nodeEffect P (a :: h)))
      (fun a => nodeSlack P d (a :: h))
      (fun a => effectTrace_nonneg (node_psd P (a :: h)).1)
      (fun a hz => node_slack_zero P rounds hK d (a :: h) (hlen a) hz)
      (by rw [htrace]; exact ht)
      (by rw [htrace, ← node_slack_sum]; exact hs)
    have hbound := node_residual_small P rounds hK d (a :: h) (hlen a) ha ha'
    have hd : (∀ i, 1/6 < normalizedDiag (gram (cumulative P (a :: h)).1) i) ∧
        (∀ i, 1/6 < normalizedDiag (gram (cumulative P (a :: h)).2) i) := by
      by_cases hp : P.alice h = true
      · have he : (cumulative P (a :: h)).2 = (cumulative P h).2 := by simp [cumulative,hp]
        rw [he] at hbound ⊢
        exact ⟨fun i => threshold_left (hy i) (hbound i), hy⟩
      · have he : (cumulative P (a :: h)).1 = (cumulative P h).1 := by simp [cumulative,hp]
        rw [he] at hbound ⊢
        exact ⟨hx, fun i => threshold_right (hx i) (hbound i)⟩
    exact (not_lt_of_ge ha') (ih (a :: h) (hlen a) ha hd.1 hd.2)

theorem root_slack_bound {w : ℕ} (P : Protocol w) (rounds : ℕ)
    (hK : ∀ h : List (Fin w), h.length < rounds → (∑ a, gram (P.kraus h a)) = 1) :
    9 * slackCutoff < nodeSlack P rounds [] := by
  have ht : effectTrace (nodeEffect P []) = 9 := by
    rw [node_nil]
    simp [effectTrace, mass, Fintype.card_prod]
  have hx : ∀ i, 1/6 < normalizedDiag (gram (cumulative P []).1) i := by
    intro i
    simp only [cumulative,gram,Matrix.conjTranspose_one,one_mul,normalized_diag_one]
    norm_num
  have hy : ∀ i, 1/6 < normalizedDiag (gram (cumulative P []).2) i := by
    intro i
    simp only [cumulative,gram,Matrix.conjTranspose_one,one_mul,normalized_diag_one]
    norm_num
  have hs := no_small_slack_node P rounds hK rounds [] (by simp)
    (by rw [ht]; norm_num) hx hy
  rwa [ht, mul_comm slackCutoff] at hs

end Gap071
