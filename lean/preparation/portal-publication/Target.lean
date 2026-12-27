import Mathlib

open scoped BigOperators
def routColumnStochastic (s : Fin 5 → Fin 3 → ℝ) : Prop :=
  (∀ a i, 0 ≤ s a i) ∧ ∀ i, (∑ a : Fin 5, s a i) = 1

def routLatentLaw (l : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i j, 0 ≤ l i j) ∧ (∑ i : Fin 3, ∑ j : Fin 3, l i j) = 1

def routSameMapProbability (s : Fin 5 → Fin 3 → ℝ)
    (l : Fin 3 → Fin 3 → ℝ) (a b : Fin 5) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, s a i * l i j * s b j

/-- The nonnegative diagonal summands and latent diagonal in v2 Eq. (42). -/
def wishpool_target_prop : Prop :=
  ∀ (s : Fin 5 → Fin 3 → ℝ) (l : Fin 3 → Fin 3 → ℝ),
    routColumnStochastic s →
    routLatentLaw l →
    (∀ a, routSameMapProbability s l a a = 0) →
      (∀ a i j, s a i * l i j * s a j = 0) ∧ (∀ i, l i i = 0)
