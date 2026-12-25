import Fixture

open scoped ComplexConjugate

namespace Gap071

theorem fourier_inner (i j : Q) :
    (∑ k, conj (fourier i k) * fourier j k) = if i = j then 1 else 0 := by
  have hs : (1 / rt)^2 = 1/3 := by rw [div_pow, rt_sq]; norm_num
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [Fin.sum_univ_three, fourier, uScale, omega, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.conj_re, Complex.conj_im] <;>
    field_simp [rt_pos.ne'] <;> nlinarith only [rt_sq]

private theorem sum_diag (f : Q → ℂ) :
    (∑ x : Label, if x.1 = x.2 then f x.1 else 0) = ∑ x : Q, f x := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem basis_orthonormal (l k : Label) : inner (basis l) (basis k) =
    if l = k then 1 else 0 := by
  rcases l with ⟨a,b⟩
  rcases k with ⟨c,d⟩
  by_cases h₁ : a = b
  · subst b
    by_cases h₂ : c = d
    · subst d
      unfold inner
      have h (x : Label) : star (basis (a,a) x) * basis (c,c) x =
          if x.1 = x.2 then conj (fourier a x.1) * fourier c x.1 else 0 := by
        by_cases hx : x.1 = x.2 <;> simp [basis, hx]
      simp only [h, Prod.mk.injEq, and_self]
      rw [sum_diag (fun i => conj (fourier a i) * fourier c i), fourier_inner]
    · fin_cases a <;> fin_cases c <;> fin_cases d <;>
        simp_all [inner, basis, ket, Fintype.sum_prod_type, Fin.sum_univ_three, Prod.ext_iff]
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      (first | exact (h₁ rfl).elim |
        norm_num [inner, basis, ket, Fintype.sum_prod_type, Fin.sum_univ_three, Prod.ext_iff,
          Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im])

theorem basis_ldoi (l : Label) : LDOI (basis l) := by
  intro x y hxy
  by_cases hl : l.1 = l.2
  · by_cases hx : x.1 = x.2
    · have hy : y.1 ≠ y.2 := fun hy => hxy (Or.inr (Or.inl ⟨hx,hy⟩))
      simp [basis, hl, hy]
    · simp [basis, hl, hx]
  · have hf : ∀ z, z ≠ l → z ≠ l.swap → basis l z = 0 := by
      intro z hz hzs
      simp [basis, hl, ket, hz, hzs]
    by_cases hx : x = l
    · subst x
      rw [hf y (fun h => hxy (Or.inl h.symm)) (by
        intro h
        subst y
        exact hxy (Or.inr (Or.inr rfl)))]
      simp
    · by_cases hxs : x = l.swap
      · subst x
        rw [hf y (by intro h; subst y; exact hxy (Or.inr (Or.inr rfl)))
          (fun h => hxy (Or.inl h.symm))]
        simp
      · rw [hf x hx hxs, zero_mul]

end Gap071
