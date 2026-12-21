import AlternatingSigns

open Polynomial

theorem barycentric_ratio {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (r : I → K) (hr : Function.Injective r) (f : K[X])
    (hf : f.degree < Fintype.card I) (x : K) (hx : ∀ i, x ≠ r i) :
    f.eval x / (Lagrange.nodal Finset.univ r).eval x =
      ∑ i : I, Lagrange.nodalWeight Finset.univ r i * (x-r i)⁻¹ * f.eval (r i) := by
  have hfi : f = Lagrange.interpolate Finset.univ r (fun i => f.eval (r i)) := by
    apply Lagrange.eq_interpolate hr.injOn
    simpa using hf
  have hne : (Lagrange.nodal Finset.univ r).eval x ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (fun i _ => hx i)
  apply (div_eq_iff hne).mpr
  conv_lhs => rw [hfi]
  rw [Lagrange.eval_interpolate_not_at_node _ (fun i _ => hx i), mul_comm]

theorem inv_sub_ofReal_im_neg {z : ℂ} (h : 0 < z.im) (r : ℝ) :
    ((z-(r:ℂ))⁻¹).im < 0 := by
  have hn : z-(r:ℂ) ≠ 0 := by
    intro hz
    have hi := congrArg Complex.im hz
    exact h.ne' (by simpa using hi)
  rw [Complex.inv_im]
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (Complex.normSq_pos.mpr hn)

theorem sum_residues_in_lower_half_plane {I : Type*} [Fintype I] [Nonempty I]
    (r w : I → ℝ) (hw : ∀ i, 0 < w i) {x : ℂ} (hx : 0 < x.im) :
    (∑ i : I, (w i:ℂ)*(x-r i)⁻¹).im < 0 := by
  change Complex.imCLM _ < 0
  rw [map_sum]
  apply Finset.sum_neg
  · intro i _
    change ((w i:ℂ)*(x-r i)⁻¹).im < 0
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg (hw i) (inv_sub_ofReal_im_neg hx (r i))
  · exact Finset.univ_nonempty

theorem signed_product_pos {I : Type*} [DecidableEq I] (s : Finset I) (g : I → ℝ)
    (hn : ∀ i ∈ s, g i ≠ 0) :
    0 < (-1:ℝ)^(s.filter (fun i => g i < 0)).card * ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hg : g i ≠ 0 := hn i (by simp)
    have hh := ih (fun j hj => hn j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.filter_insert]
    by_cases h : g i < 0
    · rw [ite_eq_left h,Finset.card_insert_of_notMem (fun h => hi (Finset.mem_filter.mp h).1),pow_succ]
      have h' := mul_pos (neg_pos.mpr h) hh
      nlinarith only [h']
    · rw [ite_eq_right h]
      have h' := mul_pos (lt_of_le_of_ne (le_of_not_gt h) hg.symm) hh
      nlinarith only [h']

theorem signed_nodal_weight_pos {m : ℕ} (r : Fin m → ℝ) (hr : StrictMono r) (i : Fin m) :
    0 < (-1:ℝ)^(m-1-i.val) * Lagrange.nodalWeight Finset.univ r i := by
  classical
  let s := (Finset.univ : Finset (Fin m)).erase i
  have he : s.filter (fun j => r i-r j<0) = Finset.Ioi i := by
    ext j
    simp only [s,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_Ioi,sub_neg]
    rw [hr.lt_iff_lt]
    exact ⟨And.right,fun h => ⟨h.ne',h⟩⟩
  have hp := signed_product_pos s (fun j => r i-r j)
    (fun j hj => sub_ne_zero.mpr (hr.injective.ne ((Finset.mem_erase.mp hj).1.symm)))
  rw [he,Fin.card_Ioi] at hp
  rw [Lagrange.nodalWeight,Finset.prod_inv_distrib]
  have hsign : (-1:ℝ)^(m-1-i.val) * (-1:ℝ)^(m-1-i.val) = 1 := by rw [← mul_pow]; norm_num
  have h' := inv_pos.mpr hp
  rw [mul_inv] at h'
  have he' : ((-1:ℝ)^(m-1-i.val))⁻¹ = (-1:ℝ)^(m-1-i.val) := by
    apply inv_eq_of_mul_eq_one_right
    exact hsign
  rw [he'] at h'
  exact h'

theorem complex_nodal_weight_ofReal {I : Type*} [DecidableEq I]
    (s : Finset I) (r : I → ℝ) (i : I) :
    Lagrange.nodalWeight s (fun j => (r j : ℂ)) i =
      Complex.ofReal (Lagrange.nodalWeight s r i) := by
  simp [Lagrange.nodalWeight]

theorem im_ratio_neg_of_signed_values {m : ℕ} (r : Fin (m + 1) → ℝ)
    (hr : StrictMono r) (p : ℝ[X]) (hp : p.degree < m + 1)
    (hs : ∀ i, 0 < (-1 : ℝ) ^ (m - i.val) * p.eval (r i))
    {z : ℂ} (hz : 0 < z.im) :
    ((p.map Complex.ofRealHom).eval z /
      (Lagrange.nodal Finset.univ (fun i => (r i : ℂ))).eval z).im < 0 := by
  have hx (i : Fin (m + 1)) : z ≠ (r i : ℂ) := by
    intro h
    exact hz.ne' (by simpa using congrArg Complex.im h)
  have hp' : (p.map Complex.ofRealHom).degree < Fintype.card (Fin (m + 1)) := by
    rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective]
    simpa using hp
  have hr' : Function.Injective (fun i => (r i : ℂ)) :=
    Complex.ofReal_injective.comp hr.injective
  rw [barycentric_ratio _ hr' _ hp' z hx]
  let w (i : Fin (m + 1)) := Lagrange.nodalWeight Finset.univ r i * p.eval (r i)
  have hw (i : Fin (m + 1)) : 0 < w i := by
    have hweight := signed_nodal_weight_pos r hr i
    rw [Nat.add_sub_cancel] at hweight
    have hsign := hs i
    have hsq : (-1 : ℝ) ^ (m - i.val) * (-1 : ℝ) ^ (m - i.val) = 1 := by
      rw [← mul_pow]
      norm_num
    dsimp [w]
    convert mul_pos hweight hsign using 1
    linear_combination -(Lagrange.nodalWeight Finset.univ r i * p.eval (r i)) * hsq
  convert sum_residues_in_lower_half_plane r w hw hz using 2
  apply Finset.sum_congr rfl
  intro i _
  rw [complex_nodal_weight_ofReal,
    show (p.map Complex.ofRealHom).eval (r i : ℂ) = Complex.ofReal (p.eval (r i)) from
      Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := p) (r i)]
  change Complex.ofReal (Lagrange.nodalWeight Finset.univ r i) * (z - (r i : ℂ))⁻¹ *
    Complex.ofReal (p.eval (r i)) = (w i : ℂ) * (z - (r i : ℂ))⁻¹
  simp only [w, Complex.ofReal_mul]
  ring

theorem complex_factorization_of_real_roots {m : ℕ} (u : ℝ[X]) (hu : u ≠ 0)
    (hd : u.natDegree = m) (r : Fin m → ℝ) (hr : Function.Injective r)
    (hroots : ∀ i, u.eval (r i) = 0) :
    u.map Complex.ofRealHom = C (Complex.ofReal u.leadingCoeff) *
      Lagrange.nodal Finset.univ (fun i => (r i : ℂ)) := by
  subst m
  have hreal : u = C u.leadingCoeff * Lagrange.nodal Finset.univ r := by
    apply Polynomial.funext
    intro x
    rw [eval_mul, eval_C, Lagrange.eval_nodal]
    exact eval_factorized_of_root_enumeration u hu r hr hroots x
  conv_lhs => rw [hreal]
  simp [Lagrange.nodal_eq, Polynomial.map_prod]

theorem im_ratio_neg_of_real_root_signs {m : ℕ} (r : Fin (m + 1) → ℝ)
    (hr : StrictMono r) (u p : ℝ[X]) (hdegree : u.natDegree = m + 1)
    (hlead : 0 < u.leadingCoeff) (hroots : ∀ i, u.eval (r i) = 0)
    (hp : p.degree < m + 1) (hs : ∀ i, 0 < (-1 : ℝ) ^ (m - i.val) * p.eval (r i))
    {z : ℂ} (hz : 0 < z.im) :
    ((p.map Complex.ofRealHom).eval z / (u.map Complex.ofRealHom).eval z).im < 0 := by
  have hu : u ≠ 0 := leadingCoeff_ne_zero.mp hlead.ne'
  have hn := im_ratio_neg_of_signed_values r hr p hp hs hz
  have hfac := complex_factorization_of_real_roots u hu hdegree r hr.injective hroots
  rw [hfac, eval_mul, eval_C, mul_comm, ← div_div, Complex.div_ofReal_im]
  exact div_neg_of_neg_of_pos hn hlead

theorem im_mul_ratio_pos_of_real_root_signs {m : ℕ} (r : Fin (m + 1) → ℝ)
    (hr : StrictMono r) (hneg : ∀ i, r i < 0)
    (u g : ℝ[X]) (hdegree : u.natDegree = m + 1) (hgDegree : g.natDegree = m)
    (hlead : 0 < u.leadingCoeff) (hroots : ∀ i, u.eval (r i) = 0)
    (hs : ∀ i, 0 < (-1 : ℝ) ^ (m - i.val) * g.eval (r i))
    {z : ℂ} (hz : 0 < z.im) :
    (z * (g.map Complex.ofRealHom).eval z / (u.map Complex.ofRealHom).eval z).im > 0 := by
  let a := g.leadingCoeff / u.leadingCoeff
  let p := C a * u - X * g
  have hp : p.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    have jpos : 0 < j := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jpos.ne'
    simp only [p, coeff_sub, coeff_C_mul, coeff_X_mul]
    rcases eq_or_lt_of_le (show m ≤ k from by omega) with he | ht
    · subst k
      change a * u.coeff (m + 1) - g.coeff m = 0
      rw [← hdegree, coeff_natDegree, ← hgDegree, coeff_natDegree]
      dsimp [a]
      rw [div_mul_cancel₀ _ hlead.ne', sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k + 1),
        coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k), mul_zero, sub_self]
  have hps (i : Fin (m + 1)) : 0 < (-1 : ℝ) ^ (m - i.val) * p.eval (r i) := by
    simp only [p, eval_sub, eval_mul, hroots, eval_X, mul_zero, zero_sub]
    rw [← neg_mul, mul_left_comm]
    exact mul_pos (neg_pos.mpr (hneg i)) (hs i)
  have hpz := im_ratio_neg_of_real_root_signs r hr u p hdegree hlead hroots hp hps hz
  have huz : (u.map Complex.ofRealHom).eval z ≠ 0 := by
    rw [complex_factorization_of_real_roots u (leadingCoeff_ne_zero.mp hlead.ne')
      hdegree r hr.injective hroots, eval_mul, eval_C]
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hlead.ne')
    apply Lagrange.eval_nodal_not_at_node
    intro i _ hi
    exact hz.ne' (by simpa using congrArg Complex.im hi)
  simp only [p, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    eval_sub, eval_mul, eval_X, eval_C, sub_div, mul_div_cancel_right₀ _ huz] at hpz
  change ((a : ℂ) - z * (g.map Complex.ofRealHom).eval z /
    (u.map Complex.ofRealHom).eval z).im < 0 at hpz
  rw [Complex.sub_im, Complex.ofReal_im, zero_sub] at hpz
  linarith
