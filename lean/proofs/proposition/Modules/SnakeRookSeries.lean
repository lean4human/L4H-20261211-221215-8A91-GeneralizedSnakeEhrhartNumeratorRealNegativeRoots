import SnakeRookInverse
import RookBoards
import DescentSeries

open scoped BigOperators
open Polynomial SnakeOrderCounting

noncomputable section

open Classical

def snakeRookBoard {n : ℕ} (w : Fin (n + 1) → Bool) : Finset (Cell (n + 2)) :=
  Finset.univ.filter (fun p => snakeIncomparableCell w p.1 p.2)

theorem mem_snakeRookBoard {n : ℕ} (w : Fin (n + 1) → Bool) (p : Cell (n + 2)) :
    p ∈ snakeRookBoard w ↔ snakeIncomparableCell w p.1 p.2 := by
  simp [snakeRookBoard]

def snakeRookBoardEquiv {n : ℕ} (w : Fin (n + 1) → Bool) :
    {S // SnakeRookSet w S} ≃ IncreasingRooks (snakeRookBoard w) where
  toFun S := ⟨S.val, fun p hp => (mem_snakeRookBoard w p).mpr (S.property.1 p hp), S.property.2⟩
  invFun S := ⟨S.val, fun p hp => (mem_snakeRookBoard w p).mp (S.property.1 hp), S.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem snake_interior_series_eq_rook_polynomial {n : ℕ} (w : Fin (n + 1) → Bool) :
    (1 - PowerSeries.X : PowerSeries ℂ) ^ (2 * (n + 1) + 3) *
      PowerSeries.mk (fun t => (Nat.card (BoundedRelLabels (interiorSnakeRelation w) t) : ℂ)) =
      ((rookPolynomial (snakeRookBoard w)).map Complex.ofRealHom : PowerSeries ℂ) := by
  simp_rw [Nat.card_congr (naturalSnakeLabelEquiv w _)]
  rw [show 2 * (n + 1) + 3 = (2 * (n + 1) + 1) + 2 by rfl,
    order_count_descent_series (naturallyLabeledSnakeRelation w) (naturallyLabeledSnakeRelation_le w)]
  rw [rookPolynomial, Polynomial.map_sum, ← coeToPowerSeries.ringHom_apply, map_sum]
  let E := (snakeExtensionsEquivRooks w).trans (snakeRookBoardEquiv w)
  apply Fintype.sum_equiv E
  intro σ
  rw [coeToPowerSeries.ringHom_apply, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.coe_pow, Polynomial.coe_X]
  change (PowerSeries.X : PowerSeries ℂ) ^ descentCount σ.val =
    PowerSeries.X ^ (snakeExtensionCells σ).card
  rw [snakeExtensionCells_card]
