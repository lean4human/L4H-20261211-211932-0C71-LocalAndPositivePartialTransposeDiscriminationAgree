import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let Label := Fin n × Fin n
    let State := Label → ℂ
    let Operator := Matrix Label Label ℂ
    let LocalOperator := Matrix (Fin n) (Fin n) ℂ
    let inner := fun (v w : State) =>
      Finset.univ.sum fun x : Label => star (v x) * w x
    let orthonormal := fun (basis : Label → State) =>
      ∀ i j : Label, inner (basis i) (basis j) = (if i = j then 1 else 0)
    let ldoi := fun (v : State) =>
      ∀ x y : Label,
        ¬ (x = y ∨ (x.1 = x.2 ∧ y.1 = y.2) ∨ x = (y.2, y.1)) →
          v x * star (v y) = 0
    let expectation := fun (M : Operator) (v : State) =>
      (Finset.univ.sum fun x : Label =>
        Finset.univ.sum fun y : Label => star (v x) * M x y * v y).re
    let positive := fun (M : Operator) =>
      M.conjTranspose = M ∧ ∀ v : State, 0 ≤ expectation M v
    let partialTranspose := fun (M : Operator) (x y : Label) =>
      M (y.1, x.2) (x.1, y.2)
    let actAlice := fun (K : LocalOperator) (v : State) (x : Label) =>
      Finset.univ.sum fun a : Fin n => K x.1 a * v (a, x.2)
    let actBob := fun (K : LocalOperator) (v : State) (x : Label) =>
      Finset.univ.sum fun b : Fin n => K x.2 b * v (x.1, b)
    ∀ basis : Label → State, orthonormal basis → (∀ l : Label, ldoi (basis l)) →
      let weight : ℝ := 1 / (n : ℝ) ^ 2
      let pptScores : Set ℝ := {p : ℝ |
        ∃ M : Label → Operator,
          (∀ l : Label, positive (M l) ∧ positive (partialTranspose (M l))) ∧
          Finset.univ.sum M = 1 ∧
          p = weight * Finset.univ.sum (fun l : Label => expectation (M l) (basis l))}
      let loccScores : Set ℝ := {p : ℝ |
        ∃ rounds width : ℕ, 0 < width ∧
          ∃ (alice : List (Fin width) → Bool)
            (kraus : List (Fin width) → Fin width → LocalOperator)
            (guess : List (Fin width) → Label)
            (state : List (Fin width) → Label → State),
            state [] = basis ∧
            (∀ h : List (Fin width), h.length < rounds →
              (Finset.univ.sum (fun a : Fin width => (kraus h a).conjTranspose * kraus h a) = 1) ∧
              (∀ (a : Fin width) (l : Label),
                state (a :: h) l =
                  if alice h = true then actAlice (kraus h a) (state h l)
                  else actBob (kraus h a) (state h l))) ∧
            p = weight * (Finset.univ.sum fun l : Label =>
              Finset.univ.sum fun (path : Fin rounds → Fin width) =>
                let h := List.ofFn path
                if guess h = l then
                  Finset.univ.sum fun x : Label => Complex.normSq (state h l x)
                else 0)}
      sSup loccScores = sSup pptScores
