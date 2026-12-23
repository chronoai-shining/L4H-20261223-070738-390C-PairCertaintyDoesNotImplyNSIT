import Mathlib
import Target

open scoped BigOperators

def certaintyAt {A : Type} [DecidableEq A] (a : A) (b : A) : ℝ :=
  if b=a then 1 else 0

theorem certaintyAt_probability {A : Type} [Fintype A] [DecidableEq A] (a : A) :
    probabilityTable (certaintyAt a) := by
  refine ⟨fun x => ?_,?_⟩
  · by_cases h : x=a <;> simp [certaintyAt,h]
  · simp [certaintyAt]

theorem certaintyAt_pair (a : Bool × Bool) : certainPair (certaintyAt a) := by
  intro x
  by_cases h : x=a <;> simp [certaintyAt,h]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨certaintyAt false,certaintyAt false,certaintyAt true,
    certaintyAt (false,false),certaintyAt (false,true),certaintyAt (false,false),
    certaintyAt (false,false,false),certaintyAt_probability _,certaintyAt_probability _,
    certaintyAt_probability _,certaintyAt_probability _,certaintyAt_probability _,
    certaintyAt_probability _,certaintyAt_probability _,certaintyAt_pair _,certaintyAt_pair _,
    certaintyAt_pair _,?_,?_,?_,?_,?_⟩
  · intro a
    cases a <;> simp [certaintyAt]
  · intro a
    cases a <;> simp [certaintyAt]
  · intro b
    cases b <;> simp [certaintyAt]
  · intro a b
    cases a <;> cases b <;> simp [certaintyAt]
  · exact ⟨false,by norm_num [certaintyAt]⟩
