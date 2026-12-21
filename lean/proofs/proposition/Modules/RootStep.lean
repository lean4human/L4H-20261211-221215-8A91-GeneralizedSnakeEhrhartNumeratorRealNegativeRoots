import HalfPlane
import MatrixTransfer

open Polynomial

theorem next_roots_of_upper_half_plane {m : ℕ} (u p : ℝ[X])
    (hd : u.natDegree = m) (hdu : 0 < u.leadingCoeff)
    (hdegree : p.natDegree = m + 1) (hlead : 0 < p.leadingCoeff)
    (hconst : 0 < p.eval 0) (r : Fin m → ℝ) (hr : StrictMono r)
    (hneg : ∀ i, r i < 0) (hroots : ∀ i, u.eval (r i) = 0)
    (hcommon : ∀ i, p.eval (r i) ≠ 0)
    (havoid : ∀ z : ℂ, 0 < z.im → ∀ a b : ℝ, 0 < a → 0 < b →
      (p.map Complex.ofRealHom).eval z + ((a : ℂ) * z + b) *
        (u.map Complex.ofRealHom).eval z ≠ 0) :
    ∃ s : Fin (m + 1) → ℝ, StrictMono s ∧ (∀ i, p.eval (s i) = 0) ∧
      (∀ i, s i < 0) ∧ (∀ i : Fin m, s i.castSucc < r i ∧ r i < s i.succ) := by
  apply roots_in_strict_interlacing_intervals p m hdegree hlead r hr hneg hconst
  intro i
  let w := Lagrange.nodalWeight Finset.univ r i
  have hw := signed_nodal_weight_pos r hr i
  let rC (j : Fin m) : ℂ := r j
  let q := C (Complex.ofReal u.leadingCoeff) * Lagrange.nodal (Finset.univ.erase i) rC
  have hfac : u.map Complex.ofRealHom = (X - C (rC i)) * q := by
    rw [complex_factorization_of_real_roots u (leadingCoeff_ne_zero.mp hdu.ne') hd r
      hr.injective hroots]
    change C (Complex.ofReal u.leadingCoeff) * Lagrange.nodal Finset.univ rC = _
    rw [Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ i)]
    unfold q
    ring
  have hqe : q.eval (rC i) = Complex.ofReal u.leadingCoeff * (Complex.ofReal w)⁻¹ := by
    rw [eval_mul, eval_C]
    congr 1
    rw [← complex_nodal_weight_ofReal, Lagrange.nodalWeight_eq_eval_nodal_erase_inv, inv_inv]
  have hq : q.eval (rC i) ≠ 0 := by
    rw [hqe]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hdu.ne')
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr fun he => by simp [w, he] at hw))
  have hval := residue_sign_from_upper_half_plane _ _ q (r i) (hneg i) hq hfac havoid
  change (((p.map Complex.ofRealHom).eval (rC i)) / q.eval (rC i)).re ≤ 0 at hval
  have heval : (p.map Complex.ofRealHom).eval (rC i) = Complex.ofReal (p.eval (r i)) :=
    Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := p) (r i)
  rw [heval, hqe, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_re, div_mul_eq_div_div, div_inv_eq_mul] at hval
  have hle : p.eval (r i) * w ≤ 0 := by
    have hmul := mul_nonpos_of_nonpos_of_nonneg hval hdu.le
    convert hmul using 1
    field_simp [hdu.ne']
  have hnz : p.eval (r i) * w ≠ 0 := mul_ne_zero (hcommon i) fun he => by
    change 0 < (-1 : ℝ) ^ (m - 1 - i.val) * w at hw
    simp [he] at hw
  have hstrict : p.eval (r i) * w < 0 := lt_of_le_of_ne hle hnz
  have hexp : m - i.val = (m - 1 - i.val) + 1 := by have := i.isLt; omega
  rw [hexp, pow_succ]
  apply pos_of_mul_pos_right _ hw.le
  have hsq : (-1 : ℝ) ^ (m - 1 - i.val) * (-1 : ℝ) ^ (m - 1 - i.val) = 1 := by
    rw [← mul_pow]
    norm_num
  convert neg_pos.mpr hstrict using 1
  linear_combination -(p.eval (r i) * w) * hsq
