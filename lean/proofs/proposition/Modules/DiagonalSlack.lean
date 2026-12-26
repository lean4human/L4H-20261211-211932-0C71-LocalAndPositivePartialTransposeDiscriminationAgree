import CrossSlack

open scoped ComplexConjugate ComplexOrder MatrixOrder
open Matrix

namespace Gap071

theorem positive_norm_minor {M : Effect} (h : positive M) (x y : Label) :
    ‖M x y‖ ^2 ≤ mass M x * mass M y := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (psd_of_positive h).nonneg
  have he (i j : Label) : M i j = ∑ k, conj (B k i) * B k j := by
    rw [hB]
    rfl
  have hm (i : Label) : mass M i = ∑ k, ‖B k i‖ ^ 2 := by
    simp only [mass, he, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.sq_norm]
  rw [he, hm, hm]
  have htri : ‖∑ k, conj (B k x) * B k y‖ ≤ ∑ k, ‖B k x‖ * ‖B k y‖ := by
    simpa only [norm_mul, Complex.norm_conj] using
      norm_sum_le (Finset.univ : Finset Label) (fun k => conj (B k x) * B k y)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Label)
    (fun k => ‖B k x‖) (fun k => ‖B k y‖)
  exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans htri)).mpr htri).trans hcs

theorem entry_norm_le_mean {M : Effect} (h : positive M) (x y : Label) :
    ‖M x y‖ ≤ (mass M x + mass M y) / 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity [mass_nonneg h x, mass_nonneg h y])).mp
  nlinarith only [positive_norm_minor h x y, sq_nonneg (mass M x - mass M y)]

theorem fourier_normSq (i j : Q) : Complex.normSq (fourier i j) = 1/3 := by
  have h : (1 / rt)^2 = 1/3 := by rw [div_pow, rt_sq]; norm_num
  fin_cases i <;> fin_cases j <;>
    norm_num [fourier, uScale, omega, Complex.normSq_mul, Complex.normSq_conj,
      Complex.normSq_ofReal, Complex.normSq_apply] <;>
    field_simp [rt_pos.ne'] <;> nlinarith only [rt_sq]

theorem fourier_norm_product (i j k : Q) :
    ‖fourier i j‖ * ‖fourier i k‖ = 1/3 := by
  have hj : ‖fourier i j‖ ^ 2 = 1/3 := (Complex.sq_norm _).trans (fourier_normSq i j)
  have hk : ‖fourier i k‖ ^ 2 = 1/3 := (Complex.sq_norm _).trans (fourier_normSq i k)
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hj.trans hk.symm), ← pow_two, hk]

theorem diagonal_expectation_bound (M : Effect) (hP : positive (pt M)) (i : Q) :
    expectation M (basis (i,i)) ≤ (∑ x, mass M x) / 3 := by
  have hb (x : Label) : basis (i,i) x = if x.1 = x.2 then fourier i x.1 else 0 := by simp [basis]
  have hs (x : Label) :
      (∑ y : Label, star (basis (i,i) x) * M x y * basis (i,i) y) =
      if x.1 = x.2 then ∑ b : Q, conj (fourier i x.1) * M x (b,b) * fourier i b else 0 := by
    by_cases h : x.1 = x.2
    · simp only [hb, h, ite_true]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [mul_ite]
    · simp [hb, h]
  have he :
      expectation M (basis (i,i)) =
      ∑ a : Q, ∑ b : Q, (conj (fourier i a) * M (a,a) (b,b) * fourier i b).re := by
    unfold expectation
    simp only [hs]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.re_sum]
  rw [he]
  have ht (a b : Q) : (conj (fourier i a) * M (a,a) (b,b) * fourier i b).re ≤
      (mass M (a,b) + mass M (b,a)) / 2 / 3 := by
    let z := conj (fourier i a) * M (a,a) (b,b) * fourier i b
    have hz : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hc : ‖M (a,a) (b,b)‖ ≤ (mass M (a,b) + mass M (b,a)) / 2 :=
      entry_norm_le_mean hP (b,a) (a,b) |>.trans_eq (by simp only [mass, pt]; ring)
    have hn : ‖z‖ = ‖M (a,a) (b,b)‖ / 3 := by
      simp only [z, norm_mul, Complex.norm_conj]
      rw [mul_right_comm, fourier_norm_product, div_eq_mul_inv, mul_comm]
      ring
    exact hz.trans (hn ▸ div_le_div_of_nonneg_right hc (by norm_num))
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset Q)) =>
    Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset Q)) => ht a b))
  refine hsum.trans_eq ?_
  rw [Fintype.sum_prod_type]
  have hswap : (∑ a : Q, ∑ b : Q, mass M (b,a)) = ∑ a : Q, ∑ b : Q, mass M (a,b) :=
    Finset.sum_comm
  simp only [← Finset.sum_div, Finset.sum_add_distrib, hswap]
  ring

theorem slack_diag_margin (M : Effect) (hM : positive M) (hP : positive (pt M)) (i : Q) :
    (∑ x, mass M x) / 16 ≤ slack (i,i) M := by
  have hw (x : Label) : 1/3 + 1/16 ≤ weight x := by
    unfold weight
    split
    · exact c_gt.le
    · linarith only [e_gt]
  have ht := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset Label)) =>
    mul_le_mul_of_nonneg_right (hw x) (mass_nonneg hM x))
  rw [← Finset.mul_sum] at ht
  unfold slack charge
  nlinarith only [ht, diagonal_expectation_bound M hP i]

end Gap071
