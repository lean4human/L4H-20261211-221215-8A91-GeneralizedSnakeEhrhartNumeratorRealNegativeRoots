import Mathlib

open Polynomial Set

theorem root_between_of_mul_neg (p : ℝ[X]) {a b : ℝ}
    (hab : a < b) (h : p.eval a * p.eval b < 0) :
    ∃ x ∈ Ioo a b, p.eval x = 0 := by
  have hna : p.eval a ≠ 0 := by
    intro he
    simp [he] at h
  have hnb : p.eval b ≠ 0 := by
    intro he
    simp [he] at h
  have hc : Continuous (fun x : ℝ => p.eval x) := p.continuous
  have hz : (0:ℝ) ∈ (fun x : ℝ => p.eval x) '' Icc a b := by
    rcases lt_or_gt_of_ne hna with hl | hl
    · have hh : 0 ≤ p.eval b := by nlinarith
      exact intermediate_value_Icc hab.le hc.continuousOn ⟨hl.le,hh⟩
    · have hh : p.eval b ≤ 0 := by nlinarith
      exact intermediate_value_Icc' hab.le hc.continuousOn ⟨hh,hl.le⟩
  obtain ⟨x,hx,hpx⟩ := hz
  refine ⟨x,⟨?_,?_⟩,hpx⟩
  · exact lt_of_le_of_ne hx.1 (fun he => hna (he ▸ hpx))
  · exact lt_of_le_of_ne hx.2 (fun he => hnb (he ▸ hpx))

theorem roots_real_negative_of_enumeration (p : ℝ[X]) (hp : p ≠ 0)
    (r : Fin p.natDegree → ℝ) (hr : Function.Injective r)
    (hroot : ∀ i, p.eval (r i) = 0) (hneg : ∀ i, r i < 0) :
    ∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → z.im = 0 ∧ z.re < 0 := by
  classical
  let f : Fin p.natDegree → ℂ := fun i => r i
  let S := Finset.univ.image f
  have hf : Function.Injective f := Complex.ofReal_injective.comp hr
  have hS : S.card = p.natDegree := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  have hp' : p.map Complex.ofRealHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  have hs (y : ℂ) (hy : y ∈ S) : y ∈ (p.map Complex.ofRealHom).roots := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    apply (Polynomial.mem_roots hp').mpr
    change (p.map Complex.ofRealHom).eval (Complex.ofRealHom (r i)) = 0
    rw [Polynomial.eval_map_apply,hroot,map_zero]
  intro z hz
  have hmem : z ∈ S := by
    by_contra hn
    have hsub : (insert z S).val ⊆ (p.map Complex.ofRealHom).roots := by
      intro y hy
      rcases Finset.mem_insert.mp (Finset.mem_def.mpr hy) with rfl | hy'
      · exact (Polynomial.mem_roots hp').mpr hz
      · exact hs y hy'
    have hb := Polynomial.card_le_degree_of_subset_roots hsub
    rw [Finset.card_insert_of_notMem hn,hS,
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective] at hb
    omega
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
  simpa [f] using hneg i

theorem roots_real_negative_of_alternating (p : ℝ[X]) (hp : p ≠ 0)
    (x : Fin (p.natDegree+1) → ℝ) (hx : StrictMono x)
    (hneg : ∀ i, x i ≤ 0)
    (hsign : ∀ i : Fin p.natDegree, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    ∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → z.im = 0 ∧ z.re < 0 := by
  have hbetween (i : Fin p.natDegree) : ∃ r, r ∈ Ioo (x i.castSucc) (x i.succ) ∧ p.eval r = 0 :=
    root_between_of_mul_neg p (hx Fin.castSucc_lt_succ) (hsign i)
  choose r hmem hroot using hbetween
  have hmono : StrictMono r := by
    intro i j hij
    have hj : i.succ ≤ j.castSucc := by
      change i.val+1≤j.val
      omega
    exact (hmem i).2.trans_le ((hx.monotone hj).trans (hmem j).1.le)
  exact roots_real_negative_of_enumeration p hp r hmono.injective hroot
    (fun i => (hmem i).2.trans_le (hneg i.succ))

open Filter Asymptotics

theorem eventually_eval_signed_left (p : ℝ[X]) (hp : 0 < p.leadingCoeff) :
    ∀ᶠ x in atBot, 0 < (-1:ℝ)^p.natDegree * p.eval x := by
  have hEq := (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ => (-1:ℝ)^p.natDegree)
    (l := atBot)).mul p.isEquivalent_atBot_lead
  apply hEq.eventually_pos
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  dsimp
  calc
    0 < p.leadingCoeff * (-x)^p.natDegree := mul_pos hp (pow_pos (neg_pos.mpr hx) _)
    _ = (-1:ℝ)^p.natDegree * (p.leadingCoeff * x^p.natDegree) := by
      rw [← neg_one_mul x,mul_pow]
      ring

theorem eval_factorized_of_root_enumeration (p : ℝ[X]) (hp : p ≠ 0)
    (r : Fin p.natDegree → ℝ) (hr : Function.Injective r)
    (hroot : ∀ i, p.eval (r i)=0) (x : ℝ) :
    p.eval x = p.leadingCoeff * ∏ i, (x-r i) := by
  classical
  let S : Finset ℝ := Finset.univ.image r
  have hS : S.card = p.natDegree := by
    rw [Finset.card_image_of_injective _ hr]
    simp
  have hsub : S.val ≤ p.roots := by
    apply Finset.val_le_iff_val_subset.mpr
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hy : y ∈ S)
    exact (Polynomial.mem_roots hp).mpr (hroot i)
  have hcard : p.roots.card = p.natDegree := by
    have hh := Multiset.card_le_card hsub
    change S.card ≤ p.roots.card at hh
    rw [hS] at hh
    exact le_antisymm p.card_roots' hh
  have he : S.val = p.roots := Multiset.eq_of_le_of_card_le hsub (by rw [hcard]; exact hS.ge)
  conv_lhs => rw [← p.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  rw [← he]
  simp only [Finset.prod, Polynomial.eval_mul, Polynomial.eval_C]
  change p.leadingCoeff * (∏ a ∈ S, (X - C a : ℝ[X])).eval x = _
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  change p.leadingCoeff * (∏ j ∈ Finset.univ.image r, (x - j)) = p.leadingCoeff * ∏ i, (x-r i)
  rw [Finset.prod_image (fun _ _ _ _ h => hr h)]

theorem eval_signed_by_root_count (p : ℝ[X]) (hp : 0 < p.leadingCoeff)
    (r : Fin p.natDegree → ℝ) (hr : Function.Injective r)
    (hroot : ∀ i, p.eval (r i)=0) (x : ℝ) (hx : ∀ i, x ≠ r i) :
    0 < (-1:ℝ)^(Finset.univ.filter (fun i => x < r i)).card * p.eval x := by
  let S := Finset.univ.filter (fun i => x < r i)
  have hfactor (i : Fin p.natDegree) :
      x-r i = (if i ∈ S then (-1:ℝ) else 1) * |x-r i| := by
    by_cases hi : x < r i
    · have hh : i ∈ S := by simp [S,hi]
      rw [ite_eq_left hh,abs_of_neg (sub_neg.mpr hi)]
      ring
    · have hh : i ∉ S := by simp [S,hi]
      rw [ite_eq_right hh,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hi)),one_mul]
  have hS : (∏ i : Fin p.natDegree, if i ∈ S then (-1:ℝ) else 1) = (-1:ℝ)^S.card := by
    rw [← Finset.prod_filter]
    simp
  have hprod : 0 < ∏ i : Fin p.natDegree, |x-r i| := by
    apply Finset.prod_pos
    intro i _
    exact abs_pos.mpr (sub_ne_zero.mpr (hx i))
  change 0 < (-1:ℝ)^S.card * p.eval x
  rw [eval_factorized_of_root_enumeration p (fun h => by simp [h] at hp) r hr hroot]
  have hh : (∏ i : Fin p.natDegree, (x-r i)) = (-1:ℝ)^S.card * ∏ i : Fin p.natDegree, |x-r i| := by
    rw [← hS, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => hfactor i)
  rw [hh]
  calc
    0 < p.leadingCoeff * ∏ i, |x-r i| := mul_pos hp hprod
    _ = (-1:ℝ)^S.card * (p.leadingCoeff * ((-1:ℝ)^S.card * ∏ i, |x-r i|)) := by
      have hs : (-1:ℝ)^S.card * (-1:ℝ)^S.card = 1 := by rw [← mul_pow]; norm_num
      linear_combination -(p.leadingCoeff * ∏ i, |x-r i|) * hs

theorem roots_in_strict_interlacing_intervals (p : ℝ[X]) (m : ℕ)
    (hdegree : p.natDegree=m+1) (hlead : 0 < p.leadingCoeff)
    (r : Fin m → ℝ) (hr : StrictMono r) (hneg : ∀ i, r i < 0)
    (hzero : 0 < p.eval 0) (hsign : ∀ i : Fin m, 0 < (-1:ℝ)^(m-i.val)*p.eval (r i)) :
    ∃ s : Fin (m+1) → ℝ, StrictMono s ∧ (∀ i, p.eval (s i)=0) ∧ (∀ i, s i<0) ∧
      ∀ i : Fin m, s i.castSucc < r i ∧ r i < s i.succ := by
  classical
  have hleft : ∃ a : ℝ, a < 0 ∧ (∀ i, a < r i) ∧ 0 < (-1:ℝ)^(m+1)*p.eval a := by
    have h := eventually_eval_signed_left p hlead
    rw [hdegree] at h
    have hh : ∀ᶠ x : ℝ in atBot, ∀ i : Fin m, x < r i := Filter.eventually_all.mpr (fun i => eventually_lt_atBot (r i))
    obtain ⟨a,h₀,h₁,h₂⟩ := ((eventually_lt_atBot (0:ℝ)).and (hh.and h)).exists
    exact ⟨a,h₀,h₁,h₂⟩
  obtain ⟨a,ha0,har,hasign⟩ := hleft
  let y : Fin (m+2) → ℝ := @Fin.snoc (m+1) (fun _ => ℝ) (Fin.cons a r) (0:ℝ)
  have hy : StrictMono y := by
    intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro hij
      have hj : i.val < m+1 := hij
      let i' : Fin (m+1) := ⟨i.val,hj⟩
      have hi' : i = i'.castSucc := Fin.ext rfl
      rw [hi']; dsimp only [y]; rw [Fin.snoc_castSucc,Fin.snoc_last]
      refine Fin.cases ?_ (fun i₁ => ?_) i'
      · simpa using ha0
      · simpa using hneg i₁
    · intro hij
      have hj : i.val < m+1 := lt_trans hij j'.isLt
      let i' : Fin (m+1) := ⟨i.val,hj⟩
      have hi' : i = i'.castSucc := Fin.ext rfl
      rw [hi']; dsimp only [y]; rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      exact (Fin.strictMono_cons.mpr ⟨har,hr⟩) hij
  have hysign (i : Fin (m+2)) : 0 < (-1:ℝ)^(m+1-i.val)*p.eval (y i) := by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [y,hzero]
    · rw [show y i'.castSucc = @Fin.cons m (fun _ => ℝ) a r i' by simp [y]]
      refine Fin.cases ?_ (fun j => ?_) i'
      · simpa using hasign
      · simpa [Nat.succ_sub_succ_eq_sub] using hsign j
  have hgap (i : Fin (m+1)) : p.eval (y i.castSucc)*p.eval (y i.succ) < 0 := by
    have h₀ := hysign i.castSucc
    have h₁ := hysign i.succ
    have hsub : m+1-i.castSucc.val = (m+1-i.succ.val)+1 := by
      simp only [Fin.val_castSucc,Fin.val_succ]
      omega
    rw [hsub,pow_succ] at h₀
    have hmul := mul_pos h₀ h₁
    have hs : (-1:ℝ)^(m+1-i.succ.val)*(-1:ℝ)^(m+1-i.succ.val) = 1 := by
      rw [← mul_pow]
      norm_num
    have he : ((-1:ℝ)^(m+1-i.succ.val)*(-1)*p.eval (y i.castSucc)) *
        ((-1:ℝ)^(m+1-i.succ.val)*p.eval (y i.succ)) = -(p.eval (y i.castSucc)*p.eval (y i.succ)) := by
      linear_combination -(p.eval (y i.castSucc)*p.eval (y i.succ))*hs
    rw [he] at hmul
    linarith
  have hbetween (i : Fin (m+1)) : ∃ s ∈ Ioo (y i.castSucc) (y i.succ), p.eval s=0 :=
    root_between_of_mul_neg p (hy Fin.castSucc_lt_succ) (hgap i)
  choose s hs hsval using hbetween
  refine ⟨s,?_,hsval,?_,?_⟩
  · intro i j hij
    have hj : i.succ ≤ j.castSucc := by change i.val+1≤j.val; omega
    exact (hs i).2.trans_le ((hy.monotone hj).trans (hs j).1.le)
  · intro i
    have hi : i.succ ≤ Fin.last (m+1) := Fin.le_last _
    exact (hs i).2.trans_le (by simpa [y] using hy.monotone hi)
  · intro i
    have he : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    have hev : y i.succ.castSucc = r i := by simp only [y,Fin.snoc_castSucc,Fin.cons_succ]
    refine ⟨?_,?_⟩
    · have h := (hs i.castSucc).2
      rw [he,hev] at h
      exact h
    · have h := (hs i.succ).1
      rw [hev] at h
      exact h

theorem smaller_poly_sign_on_interlacing (p : ℝ[X]) (m : ℕ)
    (hdegree : p.natDegree=m) (hlead : 0 < p.leadingCoeff)
    (r : Fin m → ℝ) (hr : StrictMono r) (hroots : ∀ i, p.eval (r i)=0)
    (s : Fin (m+1) → ℝ) (hs : StrictMono s)
    (hinter : ∀ i : Fin m, s i.castSucc < r i ∧ r i < s i.succ) (i : Fin (m+1)) :
    0 < (-1:ℝ)^(m-i.val)*p.eval (s i) := by
  subst m
  have hl (j : Fin p.natDegree) (hj : i.val ≤ j.val) : s i < r j :=
    (hs.monotone (show i ≤ j.castSucc from hj)).trans_lt (hinter j).1
  have hg (j : Fin p.natDegree) (hj : j.val < i.val) : r j < s i :=
    (hinter j).2.trans_le (hs.monotone (show j.succ ≤ i from by change j.val+1 ≤ i.val; omega))
  have hne (j : Fin p.natDegree) : s i ≠ r j := by
    rcases le_or_gt i.val j.val with hj|hj
    · exact (hl j hj).ne
    · exact (hg j hj).ne'
  have hc : (Finset.univ.filter (fun j : Fin p.natDegree => s i < r j)).card =
      p.natDegree-i.val := by
    by_cases hi : i.val < p.natDegree
    · let k : Fin p.natDegree := ⟨i.val,hi⟩
      have he : Finset.univ.filter (fun j : Fin p.natDegree => s i < r j) = Finset.Ici k := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ici]
        refine ⟨?_,hl j⟩
        intro h
        by_contra hk
        exact lt_asymm h (hg j (lt_of_not_ge hk))
      rw [he,Fin.card_Ici]
    · have he : Finset.univ.filter (fun j : Fin p.natDegree => s i < r j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have h := (Finset.mem_filter.mp hj).2
        exact lt_asymm h (hg j (by have := j.isLt; omega))
      rw [he,Finset.card_empty]
      omega
  simpa only [hc] using eval_signed_by_root_count p hlead r hr.injective hroots (s i) hne

theorem three_term_interlacing_step (p q h : ℝ[X]) (m : ℕ)
    (hp : p.natDegree=m) (hp0 : 0 < p.leadingCoeff)
    (hh : h.natDegree=m+2) (hh0 : 0 < h.leadingCoeff) (hzero : 0 < h.eval 0)
    (r : Fin m → ℝ) (hr : StrictMono r) (hrp : ∀ i, p.eval (r i)=0)
    (s : Fin (m+1) → ℝ) (hs : StrictMono s) (hsq : ∀ i, q.eval (s i)=0)
    (hsneg : ∀ i, s i < 0)
    (hinter : ∀ i : Fin m, s i.castSucc < r i ∧ r i < s i.succ)
    (A B : ℝ[X]) (hrec : h=A*q-B*p) (hB : ∀ i, 0 < B.eval (s i)) :
    ∃ t : Fin (m+2) → ℝ, StrictMono t ∧ (∀ i, h.eval (t i)=0) ∧ (∀ i, t i<0) ∧
      ∀ i : Fin (m+1), t i.castSucc < s i ∧ s i < t i.succ := by
  apply roots_in_strict_interlacing_intervals h (m+1) hh hh0 s hs hsneg hzero
  intro i
  have hsign := smaller_poly_sign_on_interlacing p m hp hp0 r hr hrp s hs hinter i
  have hexp : m+1-i.val = m-i.val+1 := by have := i.isLt; omega
  rw [hrec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, hsq, mul_zero, zero_sub,hexp,pow_succ]
  have hpos := mul_pos (hB i) hsign
  convert hpos using 1
  ring
