import Protocol
import ProductNode

open Matrix
open scoped Kronecker ComplexOrder

namespace Gap071

theorem node_psd {w : ℕ} (P : Protocol w) (h : List (Fin w)) :
    positive (nodeEffect P h) ∧ positive (pt (nodeEffect P h)) :=
  product_ppt (posSemidef_conjTranspose_mul_self _) (posSemidef_conjTranspose_mul_self _)

theorem label_ppt {w : ℕ} (P : Protocol w) (d : ℕ) (h : List (Fin w)) (l : Label) :
    positive (labelEffect P d h l) ∧ positive (pt (labelEffect P d h l)) := by
  induction d generalizing h with
  | zero =>
    by_cases hgl : P.guess h = l
    · simpa [labelEffect, hgl] using node_psd P h
    · have hp : positive (0 : Effect) := positive_of_psd Matrix.PosSemidef.zero
      have he : pt (0 : Effect) = 0 := rfl
      simp [labelEffect, hgl, he, hp]
  | succ d ih =>
    simp only [labelEffect, pt_sum]
    exact ⟨positive_sum _ (fun a _ => (ih (a :: h)).1),
      positive_sum _ (fun a _ => (ih (a :: h)).2)⟩

noncomputable def nodeSlack {w : ℕ} (P : Protocol w) (d : ℕ) (h : List (Fin w)) : ℝ :=
  totalSlack (labelEffect P d h)

theorem node_slack_sum {w : ℕ} (P : Protocol w) (d : ℕ) (h : List (Fin w)) :
    nodeSlack P (d+1) h = ∑ a, nodeSlack P d (a :: h) := by
  simp_rw [nodeSlack, totalSlack, labelEffect, slack_sum]
  exact Finset.sum_comm

theorem node_slack_zero {w : ℕ} (P : Protocol w) (rounds : ℕ)
    (hK : ∀ h : List (Fin w), h.length < rounds → (∑ a, gram (P.kraus h a)) = 1)
    (d : ℕ) (h : List (Fin w)) (hh : h.length+d = rounds)
    (hz : effectTrace (nodeEffect P h) = 0) : nodeSlack P d h = 0 := by
  have hsum := trace_sum (labelEffect P d h)
  rw [label_complete P rounds hK d h hh, hz] at hsum
  have hzero (l : Label) : labelEffect P d h l = 0 := by
    have hp := (label_ppt P d h l).1
    have hle := Finset.single_le_sum
      (fun j _ => effectTrace_nonneg (label_ppt P d h j).1) (Finset.mem_univ l)
    rw [← hsum] at hle
    exact effect_eq_zero_of_trace hp (le_antisymm hle (effectTrace_nonneg hp))
  simp only [nodeSlack, totalSlack, hzero, slack_zero, Finset.sum_const_zero]

theorem node_residual_small {w : ℕ} (P : Protocol w) (rounds : ℕ)
    (hK : ∀ h : List (Fin w), h.length < rounds → (∑ a, gram (P.kraus h a)) = 1)
    (d : ℕ) (h : List (Fin w)) (hh : h.length+d = rounds)
    (hm : 0 < effectTrace (nodeEffect P h))
    (hs : nodeSlack P d h ≤ slackCutoff * effectTrace (nodeEffect P h)) (i : Q) :
    |residual (normalizedDiag (gram (cumulative P h).1) i)
      (normalizedDiag (gram (cumulative P h).2) i)| < 1/24 := by
  let t := effectTrace (nodeEffect P h)
  let N (l : Label) := t⁻¹ • labelEffect P d h l
  have htn : 0 ≤ t⁻¹ := inv_nonneg.mpr hm.le
  have hsum : (∑ l, N l) = normalizedProduct (gram (cumulative P h).1) (gram (cumulative P h).2) := by
    unfold N normalizedProduct
    rw [← Finset.smul_sum, label_complete P rounds hK d h hh]
    rfl
  have htr : effectTrace (∑ l, N l) = 1 := by
    rw [show (∑ l, N l) = t⁻¹ • nodeEffect P h by
      unfold N; rw [← Finset.smul_sum, label_complete P rounds hK d h hh], trace_smul]
    exact inv_mul_cancel₀ hm.ne'
  have hδ : totalSlack N ≤ slackCutoff := by
    simp_rw [totalSlack, N, slack_smul, ← Finset.mul_sum]
    change t⁻¹ * nodeSlack P d h ≤ slackCutoff
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hm).mpr hs
  have hb := normalized_array_small N
    (fun l => positive_smul _ htn (label_ppt P d h l).1)
    (fun l => by change positive (pt (t⁻¹ • labelEffect P d h l)); rw [pt_smul]
                 exact positive_smul _ htn (label_ppt P d h l).2)
    htr hδ i
  have hA : (gram (cumulative P h).1).PosSemidef := posSemidef_conjTranspose_mul_self _
  have hB : (gram (cumulative P h).2).PosSemidef := posSemidef_conjTranspose_mul_self _
  rw [hsum, normalized_product_defect hA hB hm i] at hb
  exact hb

end Gap071
