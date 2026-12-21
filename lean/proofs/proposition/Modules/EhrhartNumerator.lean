import OrderCount

open scoped BigOperators

theorem cumulative_labels_series {K : Type*} [CommRing K] (f : ℕ → K) :
    PowerSeries.mk (fun t => ∑ s : Fin (t + 1), f s.val) =
      (PowerSeries.mk 1 : PowerSeries K) * PowerSeries.mk f := by
  ext t
  rw [mul_comm, PowerSeries.coeff_mul, PowerSeries.coeff_mk, Fin.sum_univ_eq_sum_range]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (PowerSeries.mk f) *
      PowerSeries.coeff j (PowerSeries.mk 1 : PowerSeries K))]
  simp only [PowerSeries.coeff_mk, Pi.one_apply, mul_one]

theorem bottom_cumulative_labels_series {K : Type*} [CommRing K] (f : ℕ → K) :
    PowerSeries.mk (fun t => ∑ s : Fin (t + 1), f (t - s.val)) =
      (PowerSeries.mk 1 : PowerSeries K) * PowerSeries.mk f := by
  rw [← cumulative_labels_series f]
  ext t
  simp only [PowerSeries.coeff_mk]
  rw [Fin.sum_univ_eq_sum_range (fun s : ℕ => f (t - s)),
    Fin.sum_univ_eq_sum_range f]
  exact Finset.sum_range_reflect f (t + 1)

theorem cumulative_cancels_extra_denominator {K : Type*} [CommRing K]
    (e : ℕ) (F : PowerSeries K) :
    ((1 - PowerSeries.X) ^ (e + 1)) * ((PowerSeries.mk 1 : PowerSeries K) * F) =
      (1 - PowerSeries.X) ^ e * F := by
  rw [pow_succ]
  calc
    _ = (1 - PowerSeries.X) ^ e *
        (((PowerSeries.mk 1 : PowerSeries K) * (1 - PowerSeries.X)) * F) := by ring
    _ = _ := by rw [PowerSeries.mk_one_mul_one_sub_eq_one, one_mul]

theorem series_coeff_one_sub_X_pow {K : Type*} [CommRing K] (d k : ℕ) :
    PowerSeries.coeff k ((1 - PowerSeries.X : PowerSeries K) ^ d) =
      (-1 : K) ^ k * (d.choose k : K) := by
  rw [sub_eq_add_neg, add_comm, add_pow, map_sum]
  simp only [one_pow, mul_one, PowerSeries.coeff_mul_natCast]
  have he (j : ℕ) : (-(PowerSeries.X : PowerSeries K)) ^ j =
      PowerSeries.C ((-1 : K) ^ j) * PowerSeries.X ^ j := by
    rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
  simp only [he, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hk : k < d + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hk'
      exact (hk' (Finset.mem_range.mpr hk)).elim
  · rw [Nat.choose_eq_zero_of_lt (by omega : d < k), Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : k ≠ j := by
      have := Finset.mem_range.mp hj
      omega
    simp [hjk]

theorem coeff_ehrhart_product (d k : ℕ) (f : ℕ → ℂ) :
    PowerSeries.coeff k ((1 - PowerSeries.X) ^ d * PowerSeries.mk f) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j * (d.choose j : ℂ) * f (k - j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i ((1 - PowerSeries.X) ^ d : PowerSeries ℂ) *
      PowerSeries.coeff j (PowerSeries.mk f))]
  simp only [series_coeff_one_sub_X_pow, PowerSeries.coeff_mk]

theorem truncated_ehrhart_polynomial_eq_sum (d cutoff : ℕ) (f : ℕ → ℂ) :
    PowerSeries.trunc cutoff ((1 - PowerSeries.X) ^ d * PowerSeries.mk f) =
      ∑ k ∈ Finset.range cutoff,
        Polynomial.C (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j * (d.choose j : ℂ) * f (k - j)) *
          Polynomial.X ^ k := by
  ext k
  rw [PowerSeries.coeff_trunc, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hk
  · rw [coeff_ehrhart_product]
    symm
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hj
      exact (hj (Finset.mem_range.mpr hk)).elim
  · apply Eq.symm
    apply Finset.sum_eq_zero
    intro j hj
    have hn : k ≠ j := by
      have := Finset.mem_range.mp hj
      omega
    simp [hn]

theorem order_count_ehrhart_extremes {A : Type*} [Finite A] (R : A → A → Prop) (d : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℂ) ^ (d + 2) *
      PowerSeries.mk (fun t => (Nat.card (BoundedRelLabels (addRelBottom (addRelTop R)) t) : ℂ)) =
    (1 - PowerSeries.X : PowerSeries ℂ) ^ d *
      PowerSeries.mk (fun t => (Nat.card (BoundedRelLabels R t) : ℂ)) := by
  simp_rw [card_labels_with_bottom, Nat.cast_sum]
  rw [bottom_cumulative_labels_series
      (fun t => (Nat.card (BoundedRelLabels (addRelTop R) t) : ℂ)),
    show d + 2 = (d + 1) + 1 by rfl,
    cumulative_cancels_extra_denominator]
  simp_rw [card_labels_with_top, Nat.cast_sum]
  rw [cumulative_labels_series (fun t => (Nat.card (BoundedRelLabels R t) : ℂ)),
    cumulative_cancels_extra_denominator]
