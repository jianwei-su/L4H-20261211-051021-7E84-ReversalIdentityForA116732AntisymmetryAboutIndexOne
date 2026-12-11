import Target

/-!
A116732 extended to all integers: existence, uniqueness and the reversal
identity `u n = - u (2 - n)`.

* Existence: run the recurrence forward from `u 0, …, u 3` (`fwd`) and backward
  from `u 3, u 2, u 1, u 0` (`bwd k = u (3 - k)`). The characteristic polynomial
  `x^4 - x^3 - x^2 - x + 1` is palindromic, so the backward sequence obeys the
  same recurrence.
* Uniqueness: two solutions agree on `0, 1, 2, 3`, hence on every index by
  strong induction upward and downward.
* Reversal: `n ↦ - u (2 - n)` is again a solution (the recurrence at `6 - n`),
  with the same initial values because `u (-1) = -1`; uniqueness finishes.
-/

namespace A116732Solution

/-- The recurrence run forward on `ℕ`. -/
def fwd : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | n + 4 => fwd (n + 3) + fwd (n + 2) + fwd (n + 1) - fwd n

/-- The recurrence run backward: `bwd k` is the value at index `3 - k`. -/
def bwd : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | n + 4 => bwd (n + 3) + bwd (n + 2) + bwd (n + 1) - bwd n

/-- The two-sided sequence. -/
def U (n : ℤ) : ℤ := if 0 ≤ n then fwd n.toNat else bwd (3 - n).toNat

lemma U_nat (k : ℕ) : U k = fwd k := by
  simp [U]

lemma U_three_sub (k : ℕ) : U (3 - k) = bwd k := by
  unfold U
  split_ifs with hk
  · have hk' : k ≤ 3 := by omega
    interval_cases k <;> rfl
  · rw [show (3 : ℤ) - (3 - (k : ℤ)) = (k : ℤ) by ring]
    simp

lemma U_rec (n : ℤ) : U n = U (n - 1) + U (n - 2) + U (n - 3) - U (n - 4) := by
  by_cases hn : 4 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 4 :=
      ⟨(n - 4).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    rw [show (m : ℤ) + 4 - 1 = ((m + 3 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 4 - 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 4 - 3 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 4 - 4 = ((m : ℕ) : ℤ) by ring,
      show (m : ℤ) + 4 = ((m + 4 : ℕ) : ℤ) by push_cast; ring]
    simp only [U_nat]
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 3 - (k : ℤ) :=
      ⟨(3 - n).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    rw [show (3 : ℤ) - k - 1 = 3 - ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      show (3 : ℤ) - k - 2 = 3 - ((k + 2 : ℕ) : ℤ) by push_cast; ring,
      show (3 : ℤ) - k - 3 = 3 - ((k + 3 : ℕ) : ℤ) by push_cast; ring,
      show (3 : ℤ) - k - 4 = 3 - ((k + 4 : ℕ) : ℤ) by push_cast; ring]
    simp only [U_three_sub]
    have h4 : bwd (k + 4) = bwd (k + 3) + bwd (k + 2) + bwd (k + 1) - bwd k := rfl
    linarith

lemma U_isExt : IsExtU U :=
  ⟨by decide, by decide, by decide, by decide, U_rec⟩

/-- Two solutions of the recurrence with the same four initial values coincide. -/
lemma uniq {u v : ℤ → ℤ} (hu : IsExtU u) (hv : IsExtU v) : u = v := by
  obtain ⟨hu0, hu1, hu2, hu3, hur⟩ := hu
  obtain ⟨hv0, hv1, hv2, hv3, hvr⟩ := hv
  have hnat : ∀ k : ℕ, u k = v k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | _ | _ | _ | j
      · simp [hu0, hv0]
      · simp [hu1, hv1]
      · norm_num [hu2, hv2]
      · norm_num [hu3, hv3]
      · show u ((j + 4 : ℕ) : ℤ) = v ((j + 4 : ℕ) : ℤ)
        have e := hur ((j + 4 : ℕ) : ℤ)
        have e' := hvr ((j + 4 : ℕ) : ℤ)
        rw [show ((j + 4 : ℕ) : ℤ) - 1 = ((j + 3 : ℕ) : ℤ) by push_cast; ring,
          show ((j + 4 : ℕ) : ℤ) - 2 = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
          show ((j + 4 : ℕ) : ℤ) - 3 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
          show ((j + 4 : ℕ) : ℤ) - 4 = ((j : ℕ) : ℤ) by push_cast; ring] at e e'
        have i0 := ih j (by omega)
        have i1 := ih (j + 1) (by omega)
        have i2 := ih (j + 2) (by omega)
        have i3 := ih (j + 3) (by omega)
        linarith
  have hneg : ∀ k : ℕ, u (3 - k) = v (3 - k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | _ | _ | _ | j
      · simp [hu3, hv3]
      · norm_num [hu2, hv2]
      · norm_num [hu1, hv1]
      · norm_num [hu0, hv0]
      · show u (3 - ((j + 4 : ℕ) : ℤ)) = v (3 - ((j + 4 : ℕ) : ℤ))
        have e := hur (3 - (j : ℤ))
        have e' := hvr (3 - (j : ℤ))
        rw [show (3 : ℤ) - j - 1 = 3 - ((j + 1 : ℕ) : ℤ) by push_cast; ring,
          show (3 : ℤ) - j - 2 = 3 - ((j + 2 : ℕ) : ℤ) by push_cast; ring,
          show (3 : ℤ) - j - 3 = 3 - ((j + 3 : ℕ) : ℤ) by push_cast; ring,
          show (3 : ℤ) - j - 4 = 3 - ((j + 4 : ℕ) : ℤ) by push_cast; ring] at e e'
        have i0 := ih j (by omega)
        have i1 := ih (j + 1) (by omega)
        have i2 := ih (j + 2) (by omega)
        have i3 := ih (j + 3) (by omega)
        linarith
  funext n
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    exact hnat k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 3 - (k : ℤ) :=
      ⟨(3 - n).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    exact hneg k

/-- The reflected sequence `n ↦ - u (2 - n)` is again an extended A116732. -/
lemma reflect_isExt {u : ℤ → ℤ} (hu : IsExtU u) : IsExtU (fun n => - u (2 - n)) := by
  obtain ⟨h0, h1, h2, h3, hr⟩ := hu
  have hm1 : u (-1) = -1 := by
    have e := hr 3
    norm_num [h0, h1, h2, h3] at e
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h2]
  · norm_num [h1]
  · norm_num [h0]
  · norm_num [hm1]
  · intro n
    show -u (2 - n) = -u (2 - (n - 1)) + -u (2 - (n - 2)) + -u (2 - (n - 3)) - -u (2 - (n - 4))
    have e := hr (2 - (n - 4))
    rw [show (2 : ℤ) - (n - 4) - 1 = 2 - (n - 3) by ring,
      show (2 : ℤ) - (n - 4) - 2 = 2 - (n - 2) by ring,
      show (2 : ℤ) - (n - 4) - 3 = 2 - (n - 1) by ring,
      show (2 : ℤ) - (n - 4) - 4 = 2 - n by ring] at e
    linarith

end A116732Solution

open A116732Solution in
theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨U, U_isExt, fun v hv => uniq hv U_isExt⟩, ?_⟩
  intro u hu n
  exact congrFun (uniq hu (reflect_isExt hu)) n
