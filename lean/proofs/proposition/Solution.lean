import Target
import FrozenTransfer
import SnakeWordPolynomial

open SnakeOrderCounting

open Polynomial

theorem frozen_main_of_interior_recurrence (p : List Bool → ℝ[X])
    (hp : SnakePolynomialRecurrence p)
    (hbridge : ∀ (n : ℕ) (w : Fin (n + 1) → Bool),
      (1 - PowerSeries.X : PowerSeries ℂ) ^ (2 * (n + 1) + 3) *
        PowerSeries.mk (fun t => (Nat.card (BoundedRelLabels (interiorSnakeRelation w) t) : ℂ)) =
      ((p (List.ofFn w)).map Complex.ofRealHom : PowerSeries ℂ)) :
    wishpool_target_prop := by
  intro n w
  let d := 2 * (n + 1) + 4
  let f (t : ℕ) := (Nat.card (BoundedRelLabels
    (fun a b : Fin d => (a.val,b.val) ∈ frozenSnakeCovers w) t) : ℂ)
  change ∀ z : ℂ,
    (∑ k ∈ Finset.range (d + 1),
      Polynomial.C (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j *
        (Nat.choose (d + 1) j : ℂ) * f (k - j)) * X ^ k).eval z = 0 →
      z.im = 0 ∧ z.re < 0
  rw [← truncated_ehrhart_polynomial_eq_sum, frozen_ehrhart_series_of_interior,
    hbridge, trunc_polynomial_of_natDegree_lt]
  · exact snake_real_negative_of_recurrence p hp (List.ofFn w)
  · rw [natDegree_map_eq_of_injective Complex.ofReal_injective, (hp.monic _).natDegree_eq,
      List.length_ofFn]
    dsimp [d]
    omega

theorem wishpool_solution : wishpool_target_prop := by
  apply frozen_main_of_interior_recurrence snakeWordPolynomial snakeWordPolynomial_recurrence
  intro n w
  rw [rookPolynomial_ofFn]
  exact snake_interior_series_eq_rook_polynomial w
