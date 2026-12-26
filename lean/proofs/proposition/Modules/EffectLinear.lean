import EffectResidual

namespace Gap071

open scoped BigOperators ComplexOrder

noncomputable def effectTrace (M : Effect) : ℝ := ∑ x, mass M x

noncomputable def totalSlack (M : Label → Effect) : ℝ := ∑ l, slack l (M l)

theorem mass_sum {ι : Type*} (s : Finset ι) (M : ι → Effect) (x : Label) :
    mass (∑ i ∈ s, M i) x = ∑ i ∈ s, mass (M i) x := by
  simp [mass, Matrix.sum_apply, Complex.re_sum]

theorem mass_smul (r : ℝ) (M : Effect) (x : Label) :
    mass (r • M) x = r * mass M x := by
  simp [mass, Matrix.smul_apply, Complex.real_smul]

theorem trace_sum {ι : Type*} [Fintype ι] (M : ι → Effect) :
    effectTrace (∑ i, M i) = ∑ i, effectTrace (M i) := by
  simp_rw [effectTrace,mass_sum]
  exact Finset.sum_comm

theorem trace_smul (r : ℝ) (M : Effect) : effectTrace (r • M) = r * effectTrace M := by
  simp_rw [effectTrace,mass_smul,Finset.mul_sum]

theorem expectation_sum {ι : Type*} [Fintype ι] (M : ι → Effect) (v : State) :
    expectation (∑ i, M i) v = ∑ i, expectation (M i) v := by
  simp_rw [expectation, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  calc
    (∑ x : Label, ∑ y : Label, ∑ i : ι, (star (v x) * M i x y * v y).re) =
        ∑ x : Label, ∑ i : ι, ∑ y : Label, (star (v x) * M i x y * v y).re :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ x : Label, ∑ y : Label, (star (v x) * M i x y * v y).re :=
      Finset.sum_comm

theorem expectation_smul (r : ℝ) (M : Effect) (v : State) :
    expectation (r • M) v = r * expectation M v := by
  simp only [expectation, Matrix.smul_apply, Complex.real_smul]
  have h (x y : Label) :
      star (v x) * ((r : ℂ)*M x y) * v y = (r : ℂ)*(star (v x)*M x y*v y) := by ring
  simp_rw [h, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Finset.mul_sum]

theorem slack_sum {ι : Type*} [Fintype ι] (M : ι → Effect) (l : Label) :
    slack l (∑ i, M i) = ∑ i, slack l (M i) := by
  simp_rw [slack, charge, expectation_sum, mass_sum, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]

theorem slack_smul (r : ℝ) (M : Effect) (l : Label) :
    slack l (r • M) = r * slack l M := by
  simp_rw [slack, charge, expectation_smul, mass_smul, mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem defect_sum {ι : Type*} [Fintype ι] (M : ι → Effect) (i : Q) :
    diagonalDefect (∑ j, M j) i = ∑ j, diagonalDefect (M j) i := by
  simp_rw [diagonalDefect, mass_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ.filter (· ≠ i)), Finset.sum_div,
    ← Finset.sum_sub_distrib]

theorem pt_sum {ι : Type*} [Fintype ι] (M : ι → Effect) :
    pt (∑ i, M i) = ∑ i, pt (M i) := by
  ext x y
  simp [pt, Matrix.sum_apply]

theorem pt_smul (r : ℝ) (M : Effect) : pt (r • M) = r • pt M := rfl

theorem positive_sum {ι : Type*} (s : Finset ι) {M : ι → Effect}
    (h : ∀ i ∈ s, positive (M i)) : positive (∑ i ∈ s, M i) :=
  positive_of_psd (Matrix.posSemidef_sum s fun i hi => psd_of_positive (h i hi))

theorem positive_smul (r : ℝ) (hr : 0 ≤ r) {M : Effect} (h : positive M) :
    positive (r • M) := positive_of_psd ((psd_of_positive h).smul hr)

theorem effectTrace_nonneg {M : Effect} (h : positive M) : 0 ≤ effectTrace M :=
  Finset.sum_nonneg fun x _ => mass_nonneg h x

theorem effect_eq_zero_of_trace {M : Effect} (h : positive M) (hz : effectTrace M = 0) :
    M = 0 := by
  have hm (x : Label) : mass M x = 0 := by
    have hx := Finset.single_le_sum (fun y _ => mass_nonneg h y) (Finset.mem_univ x)
    change mass M x ≤ effectTrace M at hx
    exact le_antisymm (hz ▸ hx) (mass_nonneg h x)
  ext x y
  have hh := positive_norm_minor h x y
  rw [hm, hm, mul_zero] at hh
  have hz' : ‖M x y‖ = 0 := by nlinarith [norm_nonneg (M x y)]
  simpa using norm_eq_zero.mp hz'

theorem slack_zero (l : Label) : slack l 0 = 0 := by
  simp [slack, charge, mass, expectation]

end Gap071
