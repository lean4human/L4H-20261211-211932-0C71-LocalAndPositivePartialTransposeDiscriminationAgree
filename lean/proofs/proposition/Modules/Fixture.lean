import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

open scoped ComplexConjugate

namespace Gap071

abbrev Q := Fin 3
abbrev Label := Q × Q
abbrev State := Label → ℂ
abbrev Effect := Matrix Label Label ℂ

noncomputable def rt : ℝ := Real.sqrt 3

theorem rt_sq : rt ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem rt_pos : 0 < rt := Real.sqrt_pos.2 (by norm_num)
theorem rt_bounds : (5 : ℝ) / 3 < rt ∧ rt < 2 := by
  constructor <;> nlinarith only [rt_sq, rt_pos]

noncomputable def omega : ℂ := ⟨-1/2, rt/2⟩
noncomputable def uScale : ℂ := ((1 / rt : ℝ) : ℂ)

noncomputable def fourier (i j : Q) : ℂ :=
  uScale * (!![1,1,1; 1,omega,conj omega; 1,conj omega,omega] : Matrix Q Q ℂ) i j

def ket (i : Label) : State := fun j => if j = i then 1 else 0

noncomputable def basis (l : Label) : State := fun x =>
  if l.1 = l.2 then (if x.1 = x.2 then fourier l.1 x.1 else 0)
  else if l.1 < l.2 then (4/5 : ℂ) * ket l x + (3/5 : ℂ) * ket l.swap x
  else (3/5 : ℂ) * ket l.swap x - (4/5 : ℂ) * ket l x

def inner (v w : State) : ℂ := ∑ x, star (v x) * w x

def LDOI (v : State) : Prop :=
  ∀ x y : Label, ¬ (x = y ∨ (x.1 = x.2 ∧ y.1 = y.2) ∨ x = (y.2,y.1)) →
    v x * star (v y) = 0

def expectation (M : Effect) (v : State) : ℝ :=
  (∑ x, ∑ y, star (v x) * M x y * v y).re

def positive (M : Effect) : Prop :=
  M.conjTranspose = M ∧ ∀ v, 0 ≤ expectation M v

def pt (M : Effect) : Effect := fun x y => M (y.1,x.2) (x.1,y.2)

def PPTScore (s : ℝ) : Prop :=
  ∃ M : Label → Effect, (∀ l, positive (M l) ∧ positive (pt (M l))) ∧
    (∑ l, M l) = 1 ∧ s = (1 / (3 : ℝ)^2) * ∑ l, expectation (M l) (basis l)

noncomputable def c : ℝ := 12/25 - 7/(50*rt)
noncomputable def e : ℝ := 1/2 + 7/(25*rt)
noncomputable def value : ℝ := 37/75 + 7*rt/150

theorem c_gt : 1/3 + 1/16 < c := by
  unfold c
  have h : 7 / (50*rt) < (12/25 - (1/3 + 1/16) : ℝ) := by
    apply (div_lt_iff₀ (show 0 < 50*rt by positivity [rt_pos])).2
    linarith only [rt_bounds.1]
  linarith

theorem e_gt : 1/2 < e := by
  unfold e
  have h : 0 < 7 / (25*rt) := by positivity [rt_pos]
  linarith

theorem rt_inv : 1/rt = rt/3 := by
  field_simp [rt_pos.ne']
  nlinarith only [rt_sq]

theorem value_dual : value = (3*c + 6*e)/9 := by
  unfold value c e
  field_simp [rt_pos.ne']
  nlinarith only [rt_sq]

end Gap071
