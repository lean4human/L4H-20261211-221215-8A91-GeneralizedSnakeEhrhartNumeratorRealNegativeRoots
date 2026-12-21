import RootStep

open Polynomial

theorem next_roots_of_recursion_matrix {k m : ℕ} (f g u p A B C D : ℝ[X])
    (hfDegree : f.natDegree = k + 1) (hgDegree : g.natDegree = k)
    (hfLead : 0 < f.leadingCoeff) (hgLead : 0 < g.leadingCoeff)
    (t : Fin (k + 1) → ℝ) (ht : StrictMono t) (htneg : ∀ i, t i < 0)
    (htroot : ∀ i, f.eval (t i) = 0)
    (s : Fin k → ℝ) (hs : StrictMono s) (hsroot : ∀ i, g.eval (s i) = 0)
    (hinter : ∀ i : Fin k, t i.castSucc < s i ∧ s i < t i.succ)
    (hu : u = A * f + B * (X * g)) (hp : p = C * f + D * (X * g))
    (hdet : ∀ x : ℝ, x < 0 → A.eval x * D.eval x - B.eval x * C.eval x ≠ 0)
    (hcols : ∀ z : ℂ, 0 < z.im → ∀ a b : ℝ, 0 < a → 0 < b →
      ((((a : ℂ) * z + b) * (B.map Complex.ofRealHom).eval z + (D.map Complex.ofRealHom).eval z) /
        (((a : ℂ) * z + b) * (A.map Complex.ofRealHom).eval z + (C.map Complex.ofRealHom).eval z)).im < 0)
    (huDegree : u.natDegree = m) (hpDegree : p.natDegree = m + 1)
    (huLead : 0 < u.leadingCoeff) (hpLead : 0 < p.leadingCoeff) (hconst : 0 < p.eval 0)
    (r : Fin m → ℝ) (hr : StrictMono r) (hrneg : ∀ i, r i < 0)
    (hrroot : ∀ i, u.eval (r i) = 0) :
    ∃ v : Fin (m + 1) → ℝ, StrictMono v ∧ (∀ i, p.eval (v i) = 0) ∧
      (∀ i, v i < 0) ∧ (∀ i : Fin m, v i.castSucc < r i ∧ r i < v i.succ) := by
  have hgSign := smaller_poly_sign_on_interlacing g k hgDegree hgLead s hs hsroot t ht hinter
  apply next_roots_of_upper_half_plane u p huDegree huLead hpDegree hpLead hconst r hr hrneg hrroot
  · intro i hpr
    have hur := hrroot i
    rw [hu] at hur
    rw [hp] at hpr
    simp only [eval_add, eval_mul, eval_X] at hur hpr
    let δ := A.eval (r i) * D.eval (r i) - B.eval (r i) * C.eval (r i)
    have hδ : δ ≠ 0 := hdet (r i) (hrneg i)
    have hfr : f.eval (r i) = 0 := by
      apply (mul_eq_zero.mp (show δ * f.eval (r i) = 0 by
        dsimp [δ]
        linear_combination D.eval (r i) * hur - B.eval (r i) * hpr)).resolve_left hδ
    have hgr : g.eval (r i) = 0 := by
      apply (mul_eq_zero.mp (show (δ * r i) * g.eval (r i) = 0 by
        dsimp [δ]
        linear_combination A.eval (r i) * hpr - C.eval (r i) * hur)).resolve_left
      exact mul_ne_zero hδ (hrneg i).ne
    have he := eval_factorized_of_root_enumeration f (leadingCoeff_ne_zero.mp hfLead.ne')
      (fun j => t (Fin.cast hfDegree j)) (ht.injective.comp (Fin.cast_injective hfDegree))
      (fun j => htroot (Fin.cast hfDegree j)) (r i)
    rw [hfr] at he
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp
      ((mul_eq_zero.mp he.symm).resolve_left hfLead.ne')
    have hz := hgSign (Fin.cast hfDegree j)
    rw [← sub_eq_zero.mp hj, hgr, mul_zero] at hz
    exact lt_irrefl _ hz
  · intro z hz a b ha hb
    let ef : ℂ := (f.map Complex.ofRealHom).eval z
    let eg : ℂ := (g.map Complex.ofRealHom).eval z
    have hef : ef ≠ 0 := by
      dsimp [ef]
      rw [complex_factorization_of_real_roots f (leadingCoeff_ne_zero.mp hfLead.ne')
        hfDegree t ht.injective htroot, eval_mul, eval_C]
      apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hfLead.ne')
      apply Lagrange.eval_nodal_not_at_node
      intro i _ hi
      exact hz.ne' (by simpa using congrArg Complex.im hi)
    let w := z * eg / ef
    have hw : 0 < w.im := im_mul_ratio_pos_of_real_root_signs t ht htneg f g hfDegree
      hgDegree hfLead htroot hgSign hz
    have hwr : w * ef = z * eg := div_mul_cancel₀ _ hef
    have hmat := matrix_transfer_upper_half_plane ((A.map Complex.ofRealHom).eval z)
      ((B.map Complex.ofRealHom).eval z) ((C.map Complex.ofRealHom).eval z)
      ((D.map Complex.ofRealHom).eval z) z w hw (hcols z hz) a b ha hb
    have hfinal := mul_ne_zero hmat hef
    rw [hp, hu]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, eval_add, eval_mul, eval_X]
    convert hfinal using 1
    linear_combination -(((D.map Complex.ofRealHom).eval z) +
        ((a : ℂ) * z + b) * ((B.map Complex.ofRealHom).eval z)) * hwr
