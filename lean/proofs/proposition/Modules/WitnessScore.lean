import Basis
import PPTWitness

open scoped ComplexConjugate

namespace Gap071

theorem major_minor : major + minor = 1 := by unfold major minor; ring

theorem witness_complete : (∑ l, witness l) = (1 : Effect) := by
  ext x y
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Finset.sum_apply, Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      witness, Matrix.one_apply, diagPart, Matrix.diagonal_apply, Prod.ext_iff,
      Complex.ext_iff, Complex.div_re, Complex.div_im, major, minor] <;> ring

theorem witness_expectation (l : Label) : expectation (witness l) (basis l) =
    if l.1 = l.2 then 0 else 37/50 + 7*rt/100 := by
  rcases l with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [expectation, witness, basis, ket, Fintype.sum_prod_type, Fin.sum_univ_three,
      Prod.ext_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      major, minor] <;> ring

theorem ppt_witness_value : PPTScore value := by
  refine ⟨witness, witness_ppt, witness_complete, ?_⟩
  simp only [witness_expectation]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, value]
  ring

end Gap071
