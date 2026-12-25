import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Gap071

noncomputable def residual (x y : ℝ) : ℝ := (6*x*y-x-y)/4

theorem residual_at_cutoff (y : ℝ) : residual (1/6) y = -1/24 := by
  unfold residual
  ring

theorem threshold_left {x y : ℝ} (hy : 1/6 < y) (h : |residual x y| < 1/24) :
    1/6 < x := by
  by_contra hn
  have hx : x ≤ 1/6 := le_of_not_gt hn
  have hh := mul_le_mul_of_nonneg_left hx (show 0 ≤ 6*y-1 by linarith)
  have hl := (abs_lt.mp h).1
  unfold residual at hl
  linarith only [hh, hl]

theorem threshold_right {x y : ℝ} (hx : 1/6 < x) (h : |residual x y| < 1/24) :
    1/6 < y := by
  apply threshold_left hx
  rw [show residual y x = residual x y by unfold residual; ring]
  exact h

theorem select_child {ι : Type*} [Fintype ι] (mass slack : ι → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hz : ∀ i, mass i = 0 → slack i = 0)
    (ht : 0 < ∑ i, mass i) {bound : ℝ}
    (hs : (∑ i, slack i) ≤ bound * ∑ i, mass i) :
    ∃ i, 0 < mass i ∧ slack i ≤ bound * mass i := by
  classical
  by_contra hn
  push Not at hn
  have hle (i : ι) : bound * mass i ≤ slack i := by
    by_cases h : mass i = 0
    · simp [h, hz i h]
    · exact (hn i (lt_of_le_of_ne (hm i) (Ne.symm h))).le
  have hi : ∃ i, 0 < mass i := by
    by_contra h
    push Not at h
    exact (not_lt_of_ge (Finset.sum_nonpos fun i _ => h i)) ht
  obtain ⟨i, hi⟩ := hi
  have hsum := Finset.sum_lt_sum (s := (Finset.univ : Finset ι)) (fun j _ => hle j)
    ⟨i, Finset.mem_univ _, hn i hi⟩
  rw [← Finset.mul_sum] at hsum
  exact (not_lt_of_ge hs) hsum

theorem small_slack_residual {δ : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ 1/32768) :
    23*δ + 7*Real.sqrt δ < 1/24 := by
  have hs : Real.sqrt δ < 1/180 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt hδ]
    exact h.trans_lt (by norm_num)
  linarith only [h, hs]

/-- The two-party diagonal threshold invariant along a finite chosen path. -/
theorem path_invariant {k : ℕ} (x y : ℕ → Fin 3 → ℝ)
    (hx : ∀ i, x 0 i = 1/3) (hy : ∀ i, y 0 i = 1/3)
    (hstep : ∀ j < k, y (j+1) = y j ∨ x (j+1) = x j)
    (hres : ∀ j ≤ k, ∀ i, |residual (x j i) (y j i)| < 1/24) :
    ∀ j ≤ k, ∀ i, 1/6 < x j i ∧ 1/6 < y j i := by
  intro j
  induction j with
  | zero => intro _ i; rw [hx,hy]; norm_num
  | succ j ih =>
    intro hj i
    have hp := ih (by omega) i
    have hr := hres (j+1) hj i
    rcases hstep j (by omega) with h | h
    · have he := congrFun h i
      rw [he] at hr ⊢
      exact ⟨threshold_left hp.2 hr,hp.2⟩
    · have he := congrFun h i
      rw [he] at hr ⊢
      exact ⟨hp.1,threshold_right hp.1 hr⟩

end Gap071
