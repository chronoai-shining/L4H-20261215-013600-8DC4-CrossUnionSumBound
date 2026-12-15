import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F G : Family n, F.Nonempty → G.Nonempty →
    (∀ A ∈ F, ∀ B ∈ G, A ∪ B ≠ Finset.univ) →
    F.card + G.card ≤ 2 ^ n ∧
      (F.card + G.card = 2 ^ n →
        ∃ A ∈ F, ∃ B ∈ G, (A ∪ B).card + 1 = n)
