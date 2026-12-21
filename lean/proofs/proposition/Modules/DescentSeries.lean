import DescentFibers
import Mathlib.RingTheory.PowerSeries.WellKnown

open scoped BigOperators
open PowerSeries

namespace SnakeOrderCounting

theorem shifted_choose_series {K : Type*} [CommRing K] (v d : ℕ) (hv : 0 < v) :
    (mk (fun t => ((t+v-d).choose v : K))) =
      X ^ d * (invOneSubPow K (v+1)).val := by
  ext t
  rw [coeff_mk, coeff_X_pow_mul', invOneSubPow_val_succ_eq_mk_add_choose]
  split_ifs with h
  · rw [coeff_mk]
    congr 1
    congr 1
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : t+v-d < v), Nat.cast_zero]

theorem order_count_descent_series {K : Type*} [CommRing K]
    {n : ℕ} (R : Fin (n+1) → Fin (n+1) → Prop)
    (naturalLabel : ∀ a b, R a b → a ≤ b) :
    (1-X : PowerSeries K) ^ (n+2) *
      mk (fun t => (Nat.card (BoundedRelLabels R t) : K)) =
      ∑ σ : LinearExtensions R, (X : PowerSeries K) ^ descentCount σ.val := by
  classical
  have hsum : (mk (fun t => (Nat.card (BoundedRelLabels R t) : K))) =
      ∑ σ : LinearExtensions R, mk (fun t => ((t+(n+1)-descentCount σ.val).choose (n+1) : K)) := by
    ext t
    simp only [coeff_mk, map_sum, order_count_binomial R t naturalLabel, Nat.cast_sum]
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [shifted_choose_series _ _ (by omega)]
  calc
    (1-X : PowerSeries K) ^ (n+2) * (X ^ descentCount σ.val * (invOneSubPow K (n+1+1)).val) =
        X ^ descentCount σ.val * ((1-X) ^ (n+2) * (invOneSubPow K (n+2)).val) := by ring
    _ = _ := by
      have hcancel : (1-X : PowerSeries K) ^ (n+2) *
          (invOneSubPow K (n+2)).val = 1 := by
        simpa only [Nat.zero_add, invOneSubPow_zero, Units.val_one] using
          (one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val (S := K) (d := 0) (n+2))
      rw [hcancel, mul_one]

end SnakeOrderCounting
