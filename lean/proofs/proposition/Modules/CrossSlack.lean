import PositiveEntries
import WitnessScore

open scoped ComplexConjugate

namespace Gap071

noncomputable def weight (x : Label) : ℝ := if x.1 = x.2 then c else e

noncomputable def charge (M : Effect) : ℝ := ∑ x, weight x * mass M x

noncomputable def slack (l : Label) (M : Effect) : ℝ :=
  charge M - expectation M (basis l)

noncomputable def coupling : ℝ := 7 / (50*rt)

def signedCoherence (M : Effect) (l : Label) : ℝ :=
  if l.1 < l.2 then coherence M l l.swap else -coherence M l l.swap

private theorem mass_tuple (M : Effect) (l : Label) (h : l.1 ≠ l.2) :
    charge M = (e * mass M l + e * mass M l.swap +
        c * mass M (l.1,l.1) + c * mass M (l.2,l.2)) +
      ∑ x : Label with x ≠ l ∧ x ≠ l.swap ∧ x ≠ (l.1,l.1) ∧ x ≠ (l.2,l.2),
        weight x * mass M x := by
  rcases l with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    (first | exact (h rfl).elim |
      (simp [charge, weight, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three, Prod.ext_iff]; ring))

theorem basis_cross_expectation (M : Effect) (hM : positive M) (l : Label) (h : l.1 ≠ l.2) :
    expectation M (basis l) =
      16/25 * mass M l + 9/25 * mass M l.swap + 24/25 * signedCoherence M l := by
  have off : l ≠ l.swap := fun hh => h (congrArg Prod.fst hh)
  have offs := off.symm
  have hs : ∀ x, basis l x =
      (if x = l then (if l.1 < l.2 then (4/5 : ℂ) else -(4/5)) else 0) +
      (if x = l.swap then (3/5 : ℂ) else 0) := by
    intro x
    by_cases hl : l.1 < l.2 <;> by_cases hx : x = l <;> by_cases hy : x = l.swap <;>
      simp_all [basis, ket]
  rw [test_two M (basis l) l l.swap _ _ hs]
  have he := coherence_swap hM l l.swap
  by_cases hl : l.1 < l.2 <;>
    simp [hl, signedCoherence, mass, coherence, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im] <;>
    (unfold coherence at he; rw [he]; ring)

theorem cross_top_identity (m k t : ℝ) :
    e*(m+k) - (16/25*m + 9/25*k + 2*coupling*t) =
      (4*coupling) * (minor*m + major*k - t/2) := by
  unfold e major minor coupling
  field_simp [rt_pos.ne']
  ring_nf

theorem cross_top_nonneg (m k t : ℝ) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (ht : t^2 ≤ m*k) : 0 ≤ minor*m + major*k - t/2 := by
  have hh : major*minor = 1/16 := by unfold major minor; nlinarith only [rt_sq]
  have hp : 0 ≤ minor*m + major*k :=
    add_nonneg (mul_nonneg minor_pos.le hm) (mul_nonneg major_pos.le hk)
  have hx : (t/2)^2 ≤ (minor*m + major*k)^2 := by
    have h1 : t^2/4 ≤ m*k/4 := by linarith
    have h2 : 4*(minor*m)*(major*k) = m*k/4 := by
      calc
        _ = 4*(major*minor)*(m*k) := by ring
        _ = _ := by rw [hh]; ring
    nlinarith only [h1, h2, sq_nonneg (minor*m-major*k)]
  by_cases htr : t/2 ≤ 0
  · linarith
  · have hle := (sq_le_sq₀ (le_of_not_ge htr) hp).mp hx
    linarith

theorem slack_cross_decompose (M : Effect) (hM : positive M) (l : Label) (hl : l.1 ≠ l.2) :
    slack l M =
      (∑ x : Label with x ≠ l ∧ x ≠ l.swap ∧ x ≠ (l.1,l.1) ∧ x ≠ (l.2,l.2),
        weight x * mass M x) +
      c*(mass M (l.1,l.1) + mass M (l.2,l.2) - 2*signedCoherence M l) +
      (4*coupling)*(minor*mass M l + major*mass M l.swap - signedCoherence M l/2) := by
  unfold slack
  rw [mass_tuple M l hl, basis_cross_expectation M hM l hl]
  have h := cross_top_identity (mass M l) (mass M l.swap) (signedCoherence M l)
  have hc : c + coupling = 12/25 := by unfold c coupling; ring
  linear_combination h + 2 * signedCoherence M l * hc

theorem slack_cross_nonneg (M : Effect) (hM : positive M) (hP : positive (pt M))
    (l : Label) (hl : l.1 ≠ l.2) : 0 ≤ slack l M := by
  have hcp : 0 ≤ c := by linarith only [c_gt]
  have hep : 0 ≤ e := by linarith only [e_gt]
  have hgp : 0 ≤ coupling := by unfold coupling; positivity [rt_pos]
  have ht (z w : ℝ) : (if l.1 < l.2 then z else -z)^2 ≤ w ↔ z^2 ≤ w := by
    split <;> simp
  have hc₁ : signedCoherence M l ^ 2 ≤ mass M l * mass M l.swap :=
    (ht _ _).mpr (positive_minor hM l l.swap)
  have hc₂ : signedCoherence M l ^ 2 ≤ mass M (l.1,l.1) * mass M (l.2,l.2) :=
    (ht _ _).mpr (ppt_cross_minor hP l)
  have hb : 0 ≤ mass M (l.1,l.1) + mass M (l.2,l.2) - 2*signedCoherence M l := by
    have hn := add_nonneg (mass_nonneg hM (l.1,l.1)) (mass_nonneg hM (l.2,l.2))
    have hi : (2*signedCoherence M l)^2 ≤
        (mass M (l.1,l.1) + mass M (l.2,l.2))^2 := by
      nlinarith only [hc₂,sq_nonneg (mass M (l.1,l.1)-mass M (l.2,l.2))]
    by_cases hs : 2*signedCoherence M l ≤ 0
    · linarith
    · exact sub_nonneg.mpr ((sq_le_sq₀ (le_of_not_ge hs) hn).mp hi)
  rw [slack_cross_decompose M hM l hl]
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (by unfold weight; split <;> assumption) (mass_nonneg hM i))
    (mul_nonneg hcp hb))
    (mul_nonneg (by positivity) (cross_top_nonneg _ _ _ (mass_nonneg hM _) (mass_nonneg hM _) hc₁))

end Gap071
