import Fixture

open scoped ComplexConjugate ComplexOrder
open Matrix

namespace Gap071

noncomputable def major : ℝ := (2 + rt)/4
noncomputable def minor : ℝ := (2 - rt)/4
noncomputable def alpha : ℝ := Real.sqrt major
noncomputable def beta : ℝ := Real.sqrt minor

theorem major_pos : 0 < major := by unfold major; linarith [rt_pos]
theorem minor_pos : 0 < minor := by unfold minor; linarith [rt_bounds.2]
theorem alpha_sq : alpha^2 = major := Real.sq_sqrt major_pos.le
theorem beta_sq : beta^2 = minor := Real.sq_sqrt minor_pos.le
theorem alpha_beta : alpha*beta = 1/4 := by
  have hprod : major*minor = 1/16 := by
    unfold major minor
    nlinarith only [rt_sq]
  have hp : (alpha*beta)^2 = (1/4 : ℝ)^2 := by
    rw [mul_pow, alpha_sq, beta_sq, hprod]
    norm_num
  have hn : 0 ≤ alpha*beta := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (sq_eq_sq₀ hn (by norm_num)).mp hp

noncomputable def diagPart (l : Label) : Effect :=
  Matrix.diagonal (fun x => if x = (l.1,l.1) ∨ x = (l.2,l.2) then 1/4 else 0)

noncomputable def witness (l : Label) : Effect := fun x y =>
  if l.1 = l.2 then 0 else
    (if x = y then
      if x = l then (major : ℂ)
      else if x = l.swap then (minor : ℂ)
      else diagPart l x x
     else if (x = l ∧ y = l.swap) ∨ (x = l.swap ∧ y = l) then
       (if l.1 < l.2 then 1/4 else -1/4)
     else 0)

noncomputable def crossKet (l : Label) : State := fun x =>
  if x = l then (alpha : ℂ)
  else if x = l.swap then (if l.1 < l.2 then (beta : ℂ) else - (beta : ℂ))
  else 0

noncomputable def diagKet (l : Label) : State := fun x =>
  if x = (l.1,l.1) then (1/2 : ℂ)
  else if x = (l.2,l.2) then (if l.1 < l.2 then 1/2 else -1/2)
  else 0

def crossDiag (l : Label) (d f : ℂ) : Effect :=
  Matrix.diagonal (fun x => if x = l then d else if x = l.swap then f else 0)

theorem nonneg_of_diag {d : Label → ℂ} (h : ∀ x, 0 ≤ d x) :
    (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal h

theorem positive_of_psd {M : Effect} (h : M.PosSemidef) : positive M := by
  refine ⟨h.isHermitian, fun x => ?_⟩
  have he := Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)
  simpa only [expectation, dotProduct, mulVec, Finset.mul_sum, mul_assoc, Pi.star_apply] using he.1

private theorem off_eq {l : Label} (h : l.1 ≠ l.2) :
    l ≠ l.swap := fun e => h (congrArg Prod.fst e)

private theorem ca : ((alpha : ℂ) * (alpha : ℂ)) = (major : ℂ) := by
  exact_mod_cast (show alpha*alpha = major by rw [← pow_two, alpha_sq])
private theorem cb : ((beta : ℂ) * (beta : ℂ)) = (minor : ℂ) := by
  exact_mod_cast (show beta*beta = minor by rw [← pow_two, beta_sq])
private theorem cab : ((alpha : ℂ) * (beta : ℂ)) = (1/4 : ℂ) := by
  rw [← Complex.ofReal_mul, alpha_beta]
  norm_num

theorem witness_rank {l : Label} (h : l.1 ≠ l.2) :
    witness l = Matrix.vecMulVec (crossKet l) (star (crossKet l)) + diagPart l := by
  ext x y
  have off := off_eq h
  have hs : l.swap ≠ l := off.symm
  by_cases hl : l.1 < l.2 <;>
    by_cases hx : x = l <;> by_cases hx' : x = l.swap <;>
    by_cases hy : y = l <;> by_cases hy' : y = l.swap <;>
    by_cases he : x = y <;>
    simp_all [witness, crossKet, diagPart, Matrix.vecMulVec,
      ca, cb, cab, not_lt.mpr, mul_comm (beta : ℂ) (alpha : ℂ)]
  all_goals first | (rcases l with ⟨i,j⟩; simp_all [Prod.ext_iff, Ne.symm]; done) | ring

private theorem transposed_pair_iff (x y l : Label) :
    ((y.1,x.2) = l ∧ (x.1,y.2) = l.swap) ↔
      x = (l.2,l.2) ∧ y = (l.1,l.1) := by
  simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]
  tauto

private theorem transposed_swap_iff (x y l : Label) :
    ((y.1,x.2) = l.swap ∧ (x.1,y.2) = l) ↔
      x = (l.1,l.1) ∧ y = (l.2,l.2) := by
  simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]
  tauto

theorem witness_pt_rank {l : Label} (h : l.1 ≠ l.2) :
    pt (witness l) = Matrix.vecMulVec (diagKet l) (star (diagKet l)) +
      crossDiag l (major : ℂ) (minor : ℂ) := by
  have h₀ : (l.1,l.1) ≠ (l.2,l.2) := fun e => h (congrArg Prod.fst e)
  have hl₀ : l ≠ (l.1,l.1) := fun e => h (congrArg Prod.snd e).symm
  have hl₁ : l ≠ (l.2,l.2) := fun e => h (congrArg Prod.fst e)
  have hs₀ : l.swap ≠ (l.1,l.1) := fun e => h (congrArg Prod.fst e).symm
  have hs₁ : l.swap ≠ (l.2,l.2) := fun e => h (congrArg Prod.snd e)
  ext x y
  by_cases he : x = y
  · subst y
    change witness l x x = _
    by_cases hx : x = l
    · subst x
      simp [witness, h, vecMulVec_apply, diagKet, hl₀, hl₁, crossDiag]
    by_cases hs : x = l.swap
    · subst x
      simp [witness, h, hx, vecMulVec_apply, diagKet, hs₀, hs₁, crossDiag]
    by_cases hxl : x = (l.1,l.1)
    · subst x
      simp [witness, h, hl₀.symm, hs₀.symm, vecMulVec_apply, diagKet, diagPart, crossDiag]
      norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
    by_cases hxr : x = (l.2,l.2)
    · subst x
      by_cases ht : l.1 < l.2 <;>
        simp [witness, h, hl₁.symm, hs₁.symm, h.symm, vecMulVec_apply, diagKet, ht, diagPart, crossDiag] <;>
        norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
    · simp [witness, h, hx, hs, vecMulVec_apply, diagKet, hxl, hxr, diagPart, crossDiag]
  · have ht : (y.1,x.2) ≠ (x.1,y.2) :=
      fun e => by
        have hfst : y.1 = x.1 := Prod.ext_iff.mp e |>.1
        have hsnd : x.2 = y.2 := Prod.ext_iff.mp e |>.2
        exact he (Prod.ext hfst.symm hsnd)
    simp only [pt, witness, h, ht, ite_false, transposed_pair_iff, transposed_swap_iff,
      Matrix.add_apply, vecMulVec_apply, Pi.star_apply, crossDiag, diagonal_apply_ne _ he,
      add_zero, diagKet]
    by_cases hx : x = (l.1,l.1) <;> by_cases hx' : x = (l.2,l.2) <;>
      by_cases hy : y = (l.1,l.1) <;> by_cases hy' : y = (l.2,l.2) <;>
      by_cases ht' : l.1 < l.2 <;> simp only [ht', ite_false, ite_true] <;>
      simp_all <;>
      norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

theorem witness_ppt (l : Label) : positive (witness l) ∧ positive (pt (witness l)) := by
  by_cases h : l.1 = l.2
  · have hz : witness l = 0 := by ext i j; simp [witness, h]
    have ht : pt (0 : Effect) = 0 := rfl
    simp only [hz, ht]
    exact ⟨positive_of_psd Matrix.PosSemidef.zero, positive_of_psd Matrix.PosSemidef.zero⟩
  · rw [witness_pt_rank h, witness_rank h]
    constructor <;> apply positive_of_psd <;>
      refine (Matrix.posSemidef_vecMulVec_self_star _).add (nonneg_of_diag ?_)
    · intro x
      split <;> norm_num [Complex.nonneg_iff, Complex.div_re, Complex.div_im]
    · intro x
      split
      · exact by simp [Complex.nonneg_iff, major_pos.le]
      · split
        · exact by simp [Complex.nonneg_iff, minor_pos.le]
        · exact le_rfl

end Gap071
