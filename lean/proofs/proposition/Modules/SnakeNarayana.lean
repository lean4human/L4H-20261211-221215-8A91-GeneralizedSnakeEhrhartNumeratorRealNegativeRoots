import RecursionMatrix

open Polynomial

noncomputable def narayanaG (n : ℕ) : ℝ[X] :=
  (narayanaRec (n + 1) - (1 + X) * narayanaRec n).divX

theorem narayanaG_relation (n : ℕ) :
    narayanaRec (n + 1) = (1 + X) * narayanaRec n + X * narayanaG n := by
  have h := X_mul_divX_add (narayanaRec (n + 1) - (1 + X) * narayanaRec n)
  have he : (narayanaRec (n + 1) - (1 + X) * narayanaRec n).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [narayanaRec_const]
  rw [he, C_0, add_zero] at h
  unfold narayanaG
  linear_combination -h

theorem narayanaG_degree (n : ℕ) : (narayanaG n).degree < n := by
  have hM := narayanaRec_monic (n + 1)
  have hMm : IsMonicOfDegree ((1 + X) * narayanaRec n) (n + 1) := by
    simpa only [Nat.add_comm 1] using one_add_X_monic_degree.mul (narayanaRec_monic n)
  have hD : (narayanaRec (n + 1) - (1 + X) * narayanaRec n).degree <
      ((n + 1 : ℕ) : WithBot ℕ) := by
    have ha := (degree_eq_natDegree hM.monic.ne_zero).trans (congrArg Nat.cast hM.natDegree_eq)
    have hb := (degree_eq_natDegree hMm.monic.ne_zero).trans (congrArg Nat.cast hMm.natDegree_eq)
    rw [← ha]
    exact degree_sub_lt_left (ha.trans hb.symm) hM.monic.ne_zero
      (hM.leadingCoeff_eq.trans hMm.leadingCoeff_eq.symm)
  rw [degree_lt_iff_coeff_zero] at hD ⊢
  intro j hj
  rw [narayanaG, coeff_divX]
  exact hD (j + 1) (Nat.add_le_add_right hj 1)

theorem narayanaG_zero : narayanaG 0 = 0 := by simp [narayanaG, narayanaRec]

theorem narayanaG_one : narayanaG 1 = 1 := by
  unfold narayanaG
  have he : narayanaRec 2 - (1 + X) * narayanaRec 1 = X := by
    rw [show 2 = 0 + 2 by rfl, narayanaRec_succ_succ]
    simp [narayanaRec]
    have hC5 : (C (5 / 4) : ℝ[X]) = 1 + C (1 / 4) := by
      rw [← C_1, ← C_add]
      norm_num
    have hC4 : (C (1 / 4) : ℝ[X]) * 4 = 1 := by
      rw [show (4 : ℝ[X]) = C 4 from (map_ofNat C 4).symm, ← C_mul]
      norm_num
    rw [hC5, ← one_div]
    linear_combination X * hC4
  rw [he]
  simpa using (divX_X_pow (R := ℝ) (n := 1))

theorem narayanaG_det (n : ℕ) {x : ℝ} (hx : x < 0) :
    (narayanaRec n).eval x * (narayanaG (n + 1)).eval x -
      (narayanaG n).eval x * (narayanaRec (n + 1)).eval x ≠ 0 := by
  intro hzero
  have h := (narayanaRec_turan_strict n hx).ne'
  apply h
  have h1 := congrArg (Polynomial.eval x) (narayanaG_relation n)
  have h2 := congrArg (Polynomial.eval x) (narayanaG_relation (n + 1))
  simp only [eval_add, eval_mul, eval_one, eval_X] at h1 h2
  linear_combination (narayanaRec (n + 1)).eval x * h1 -
    (narayanaRec n).eval x * h2 - x * hzero

theorem narayanaG_columns (n : ℕ) {z : ℂ} (hz : 0 < z.im)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((((a : ℂ) * z + b) * ((narayanaG n).map Complex.ofRealHom).eval z +
      ((narayanaG (n + 1)).map Complex.ofRealHom).eval z) /
      (((a : ℂ) * z + b) * ((narayanaRec n).map Complex.ofRealHom).eval z +
      ((narayanaRec (n + 1)).map Complex.ofRealHom).eval z)).im < 0 := by
  let W : ℝ[X] := C a * X + C b
  let v := W * narayanaG n + narayanaG (n + 1)
  have hv : v.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    have hj0 : j ≠ 0 := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hk : n ≤ k := by omega
    have hg₁ := (degree_lt_iff_coeff_zero _ n).mp (narayanaG_degree n)
    have hg₂ := (degree_lt_iff_coeff_zero _ (n + 1)).mp (narayanaG_degree (n + 1))
    simp only [v, W, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul,
      hg₁ k hk, hg₁ (k + 1) (by omega : n ≤ k + 1), hg₂ _ hj, mul_zero, add_zero]
  have hrel : weightedNarayana a b (n + 1) =
      (1 + X) * weightedNarayana a b n + X * v := by
    unfold weightedNarayana
    dsimp [v, W]
    linear_combination narayanaG_relation (n + 1) +
      (C a * X + C b) * narayanaG_relation n
  have h := weighted_narayana_quotient_im_neg a b ha.le (by linarith) n v hv hrel hz
  rw [show weightedNarayana a b n = W * narayanaRec n + narayanaRec (n + 1) by
      unfold weightedNarayana W
      exact add_comm _ _] at h
  simp only [v, W, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, eval_add, eval_mul, eval_C, eval_X] at h
  exact h
