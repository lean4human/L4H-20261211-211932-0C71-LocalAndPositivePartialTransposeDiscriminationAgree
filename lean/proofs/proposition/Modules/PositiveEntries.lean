import Fixture

open scoped ComplexConjugate ComplexOrder
open Matrix

namespace Gap071

def mass (M : Effect) (x : Label) : ℝ := (M x x).re

def coherence (M : Effect) (x y : Label) : ℝ := (M x y).re

theorem psd_of_positive {M : Effect} (h : positive M) : M.PosSemidef := by
  have hh : M.IsHermitian := h.1
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro v
  rw [Complex.nonneg_iff]
  constructor
  · simpa only [expectation, dotProduct, mulVec, Finset.mul_sum, mul_assoc, Pi.star_apply]
      using h.2 v
  · exact (hh.im_star_dotProduct_mulVec_self v).symm

theorem mass_nonneg {M : Effect} (h : positive M) (x : Label) : 0 ≤ mass M x :=
  (Complex.nonneg_iff.mp ((psd_of_positive h).diag_nonneg (i := x))).1

theorem component_adjoint {M : Effect} (h : positive M) (x y : Label) :
    conj (M y x) = M x y := congrArg (fun T : Effect => T x y) h.1

theorem coherence_swap {M : Effect} (h : positive M) (x y : Label) :
    coherence M y x = coherence M x y := by
  simpa only [coherence, Complex.conj_re] using congrArg Complex.re (component_adjoint h x y)

theorem test_two (M : Effect) (v : State) (x y : Label) (a b : ℂ)
    (hv : ∀ i, v i = (if i = x then a else 0) + (if i = y then b else 0)) :
    expectation M v = (conj a * M x x * a + conj a * M x y * b +
      (conj b * M y x * a + conj b * M y y * b)).re := by
  unfold expectation
  simp only [hv, star_add, add_mul, mul_add, Finset.sum_add_distrib]
  simp [ite_mul, apply_ite, add_assoc, add_left_comm]

theorem positive_real_form {M : Effect} (h : positive M) (x y : Label) (s t : ℝ) :
    0 ≤ s^2 * mass M x + 2*s*t * coherence M x y + t^2 * mass M y := by
  let v : State := fun i => (if i = x then (s : ℂ) else 0) + (if i = y then (t : ℂ) else 0)
  have hh := h.2 v
  rw [test_two M v x y s t (fun _ => rfl)] at hh
  simp only [Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero] at hh
  unfold coherence mass
  have hc : (M y x).re = (M x y).re := coherence_swap h x y
  rw [hc] at hh
  linarith only [hh]

theorem positive_discr {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : ∀ s r : ℝ, 0 ≤ s^2*a + 2*s*r*t + r^2*b) : t^2 ≤ a*b := by
  rcases ha.eq_or_lt with h | h
  · subst a
    have hf := ht (-(b+1)) t
    by_contra hn
    nlinarith only [hf, mul_nonneg (sq_nonneg t) hb, show 0* b < t^2 by exact lt_of_not_ge hn]
  · have hp := ht (-t) a
    apply le_of_mul_le_mul_left _ h
    linarith only [hp]

theorem positive_minor {M : Effect} (h : positive M) (x y : Label) :
    coherence M x y ^ 2 ≤ mass M x * mass M y :=
  positive_discr (mass_nonneg h x) (mass_nonneg h y) (positive_real_form h x y)

theorem ppt_cross_minor {M : Effect} (h : positive (pt M)) (l : Label) :
    coherence M l l.swap ^ 2 ≤ mass M (l.1,l.1) * mass M (l.2,l.2) :=
  positive_minor h (l.2,l.2) (l.1,l.1) |>.trans_eq (mul_comm _ _)

end Gap071
