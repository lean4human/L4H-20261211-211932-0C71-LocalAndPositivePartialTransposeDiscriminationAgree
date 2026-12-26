import PPTOptimum

namespace Gap071

abbrev LocalOperator := Matrix Q Q ℂ

def actAlice (K : LocalOperator) (v : State) (x : Label) : ℂ := ∑ a : Q, K x.1 a * v (a,x.2)
def actBob (K : LocalOperator) (v : State) (x : Label) : ℂ := ∑ b : Q, K x.2 b * v (x.1,b)

def LOCCScore (p : ℝ) : Prop :=
  ∃ rounds width : ℕ, 0 < width ∧
    ∃ (alice : List (Fin width) → Bool)
      (kraus : List (Fin width) → Fin width → LocalOperator)
      (guess : List (Fin width) → Label)
      (state : List (Fin width) → Label → State),
      state [] = basis ∧
      (∀ h : List (Fin width), h.length < rounds →
        (∑ a : Fin width, (kraus h a).conjTranspose * kraus h a) = 1 ∧
        (∀ (a : Fin width) (l : Label),
          state (a :: h) l =
            if alice h = true then actAlice (kraus h a) (state h l)
            else actBob (kraus h a) (state h l))) ∧
      p = (1 / (3 : ℝ) ^ 2) * (∑ l : Label,
        ∑ path : Fin rounds → Fin width, let h := List.ofFn path
          if guess h = l then ∑ x : Label, Complex.normSq (state h l x) else 0)

theorem loccScore_nonempty : Set.Nonempty {p : ℝ | LOCCScore p} := by
  let g : Label := (0,0)
  let s : ℝ := (1 / (3 : ℝ)^2) * ∑ l : Label,
    ∑ path : Fin 0 → Fin 1, if g = l then ∑ x : Label, Complex.normSq (basis l x) else 0
  refine ⟨s,0,1,by decide,fun _ => true,fun _ _ => 1,fun _ => g,fun _ => basis,rfl,?_,rfl⟩
  intro h hh
  omega

end Gap071
