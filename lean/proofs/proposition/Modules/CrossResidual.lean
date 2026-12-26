import PPTOptimum

namespace Gap071

theorem coupling_gt : 1/16 < coupling := by
  unfold coupling
  apply (lt_div_iff₀ (show 0 < 50*rt by positivity [rt_pos])).2
  linarith only [rt_bounds.2]

theorem cross_scalar_residual
    (a b m k t δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (ht : t^2 ≤ a*b) (ht' : t^2 ≤ m*k)
    (hab : a+b ≤ 1) (hmk : m+k ≤ 1)
    (hδ : 0 ≤ δ)
    (hbudget : c*(a+b-2*t) + (4*coupling)*(minor*m + major*k - t/2) ≤ δ) :
    |a-(m+k)/4| + |b-(m+k)/4| ≤ 7*Real.sqrt δ + 7*δ := by
  let g := a+b-2*t
  let B := minor*m + major*k - t/2
  have hg : 0 ≤ g := by
    dsimp [g]
    by_cases ht0 : t ≤ 0
    · linarith
    · have h : (2*t)^2 ≤ (a+b)^2 := by nlinarith only [ht, sq_nonneg (a-b)]
      linarith only [(sq_le_sq₀ (show 0 ≤ 2*t by linarith) (add_nonneg ha hb)).mp h]
  have hB : 0 ≤ B := cross_top_nonneg _ _ _ hm hk ht'
  have hc : 1/3 ≤ c := by linarith only [c_gt]
  have hgap : 1/4 ≤ 4*coupling := by linarith only [coupling_gt]
  have hb' : g ≤ 3*δ := by
    have h₁ := mul_le_mul_of_nonneg_right hc hg
    have h₂ : 0 ≤ (4*coupling)*B := mul_nonneg (by linarith) hB
    change c*g + (4*coupling)*B ≤ δ at hbudget
    linarith
  have hB' : B ≤ 4*δ := by
    have h₁ := mul_le_mul_of_nonneg_right hgap hB
    have h₂ : 0 ≤ c*g := mul_nonneg (by linarith) hg
    change c*g + (4*coupling)*B ≤ δ at hbudget
    linarith
  have hdiff : |a-b| ≤ 3*Real.sqrt δ := by
    have h₁ : (a-b)^2 ≤ g*(a+b+2*t) := by
      dsimp [g]
      nlinarith only [ht]
    have h₂ : g*(a+b+2*t) ≤ g*2 :=
      mul_le_mul_of_nonneg_left (by dsimp [g] at hg; linarith) hg
    have h₃ : (a-b)^2 ≤ 9*δ := by linarith only [h₁,h₂,hb',hδ]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt hδ]
    nlinarith only [h₃]
  let d := rt/2
  let off := (m-k)/4 - d*t
  have hh : (m+k-B)*B - off^2 = m*k-t^2 := by
    dsimp [B,off,d,minor,major]
    ring_nf
    rw [rt_sq]
    ring
  have hof : |off| ≤ 2*Real.sqrt δ := by
    have h₁ : off^2 ≤ (m+k-B)*B := by linarith only [hh,ht']
    have h₂ : (m+k-B)*B ≤ B := by
      exact (mul_le_mul_of_nonneg_right (show m+k-B ≤ 1 by linarith) hB).trans_eq (one_mul B)
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt hδ]
    nlinarith only [h₁,h₂,hB']
  have hre : t-(m+k)/4 = -B/2-d*off := by
    dsimp [B,off,d,minor,major]
    ring_nf
    rw [rt_sq]
    ring
  have hd : 0 ≤ d ∧ d ≤ 1 := by dsimp [d]; constructor <;> linarith only [rt_pos,rt_bounds.2]
  have hut : |t-(m+k)/4| ≤ 2*δ + 2*Real.sqrt δ := by
    rw [hre]
    rw [show -B/2-d*off = -(B/2) + -(d*off) by ring]
    calc
      |-(B/2) + -(d*off)| ≤ |-(B/2)| + |-(d*off)| := abs_add_le _ _
      _ = B/2 + d*|off| := by
        rw [abs_neg, abs_neg, abs_of_nonneg (show 0 ≤ B/2 by positivity), abs_mul, abs_of_nonneg hd.1]
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_right hd.2 (abs_nonneg off)
        linarith only [h₁,hof,hB']
  have hdiag : |a-t| + |b-t| ≤ g + |a-b| := by
    have h₁ : a-t = (g+(a-b))/2 := by dsimp [g]; ring
    have h₂ : b-t = (g+(b-a))/2 := by dsimp [g]; ring
    rw [h₁,h₂,abs_div,abs_div,show |(2 : ℝ)| = 2 by norm_num]
    have q₁ := abs_add_le g (a-b)
    have q₂ := abs_add_le g (b-a)
    rw [abs_of_nonneg hg] at q₁ q₂
    have he : |b-a| = |a-b| := abs_sub_comm _ _
    linarith only [q₁,q₂,he]
  have h₁ := abs_add_le (a-t) (t-(m+k)/4)
  have h₂ := abs_add_le (b-t) (t-(m+k)/4)
  rw [show a-t+(t-(m+k)/4) = a-(m+k)/4 by ring] at h₁
  rw [show b-t+(t-(m+k)/4) = b-(m+k)/4 by ring] at h₂
  linarith only [h₁,h₂,hdiag,hb',hdiff,hut]

end Gap071
