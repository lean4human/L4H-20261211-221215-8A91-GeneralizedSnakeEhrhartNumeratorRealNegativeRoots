import Target
import FrozenCovers
import SnakeRecurrence

open Polynomial

theorem frozen_ehrhart_series_of_interior {n : ℕ} (w : Fin (n + 1) → Bool) :
    (1 - PowerSeries.X : PowerSeries ℂ) ^ (2 * (n + 1) + 4 + 1) *
      PowerSeries.mk (fun t => (Nat.card (BoundedRelLabels
        (fun a b : Fin (2 * (n + 1) + 4) => (a.val,b.val) ∈ frozenSnakeCovers w) t) : ℂ)) =
    (1 - PowerSeries.X : PowerSeries ℂ) ^ (2 * (n + 1) + 3) *
      PowerSeries.mk (fun t => (Nat.card (BoundedRelLabels (interiorSnakeRelation w) t) : ℂ)) := by
  simp_rw [Nat.card_congr (frozenSnakeLabelEquiv w _)]
  simpa only [Nat.add_assoc] using order_count_ehrhart_extremes (interiorSnakeRelation w)
    (2 * (n + 1) + 3)

theorem trunc_polynomial_of_natDegree_lt {p : ℂ[X]} {d : ℕ} (hd : p.natDegree < d) :
    PowerSeries.trunc d (p : PowerSeries ℂ) = p := by
  ext k
  rw [PowerSeries.coeff_trunc, Polynomial.coeff_coe]
  split_ifs with hk
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
