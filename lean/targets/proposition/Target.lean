import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (w : Fin (n + 1) → Bool),
    -- The initial epsilon is implicit, with true for L and false for R.
    let d := 2 * (n + 1) + 4
    let covers : List (ℕ × ℕ) :=
      [(1, 0), (2, 0), (3, 1), (3, 2)] ++
        (List.finRange (n + 1)).flatMap fun i =>
          let step := i.val + 1
          let previous : Fin (n + 1) :=
            ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
          let useLeft := if i.val = 0 then w i else decide (w previous ≠ w i)
          let upper := if useLeft then 2 * step - 1 else 2 * step
          [(2 * step + 3, 2 * step + 1), (2 * step + 3, 2 * step + 2),
            (2 * step + 2, upper)]
    let latticeCount (t : ℕ) : ℕ :=
      Nat.card {f : Fin d → Fin (t + 1) //
        ∀ a b : Fin d, (a.val, b.val) ∈ covers → f a ≤ f b}
    -- Multiplication of the Ehrhart series by the denominator gives these coefficients.
    let numerator : Polynomial ℂ :=
      (Finset.range (d + 1)).sum fun k =>
        let coefficient : ℂ := (Finset.range (k + 1)).sum fun j =>
          (-1 : ℂ) ^ j * (Nat.choose (d + 1) j : ℂ) * (latticeCount (k - j) : ℂ)
        Polynomial.C coefficient * Polynomial.X ^ k
    ∀ z : ℂ, numerator.eval z = 0 → z.im = 0 ∧ z.re < 0
