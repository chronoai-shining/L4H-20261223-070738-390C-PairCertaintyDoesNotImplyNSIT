import Mathlib

open scoped BigOperators

def probabilityTable {Ω : Type} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def certainPair (p : Bool × Bool → ℝ) : Prop :=
  ∀ x, p x = 0 ∨ p x = 1

/-- Certainty in all measured pairs is compatible with induction and a
failure of no-signaling-in-time for an omitted earlier measurement. -/
def wishpool_target_prop : Prop :=
  ∃ (p1 p2 p3 : Bool → ℝ) (p12 p13 p23 : Bool × Bool → ℝ)
    (P : Bool × Bool × Bool → ℝ),
    probabilityTable p1 ∧ probabilityTable p2 ∧ probabilityTable p3 ∧
    probabilityTable p12 ∧ probabilityTable p13 ∧ probabilityTable p23 ∧
    probabilityTable P ∧
    certainPair p12 ∧ certainPair p13 ∧ certainPair p23 ∧
    (∀ a, (∑ b : Bool, p12 (a,b)) = p1 a) ∧
    (∀ a, (∑ c : Bool, p13 (a,c)) = p1 a) ∧
    (∀ b, (∑ c : Bool, p23 (b,c)) = p2 b) ∧
    (∀ a b, (∑ c : Bool, P (a,b,c)) = p12 (a,b)) ∧
    ∃ c : Bool, (∑ b : Bool, p23 (b,c)) ≠ p3 c
