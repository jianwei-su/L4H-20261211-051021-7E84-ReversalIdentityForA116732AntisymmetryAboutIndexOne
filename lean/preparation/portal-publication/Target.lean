import Mathlib

-- u_0 = u_1 = u_2 = 0, u_3 = 1, u_n = u_{n-1} + u_{n-2} + u_{n-3} - u_{n-4} (A116732),
-- extended to all integer indices by the same recurrence (invertible last coefficient)
def IsExtU (u : ℤ → ℤ) : Prop :=
  u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 1 ∧
    ∀ n : ℤ, u n = u (n - 1) + u (n - 2) + u (n - 3) - u (n - 4)

def wishpool_target_prop : Prop :=
  (∃! u : ℤ → ℤ, IsExtU u) ∧ ∀ u : ℤ → ℤ, IsExtU u → ∀ n : ℤ, u n = - u (2 - n)
