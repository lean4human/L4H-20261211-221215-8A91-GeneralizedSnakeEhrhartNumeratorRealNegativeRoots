import AlternatingSigns
import Turan

open Polynomial

noncomputable def narayanaRec : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | n+2 =>
      C ((2*(n:ℝ)+5)/((n:ℝ)+4)) * (1+X) * narayanaRec (n+1) -
      C (((n:ℝ)+1)/((n:ℝ)+4)) * (1-X)^2 * narayanaRec n

theorem narayanaRec_succ_succ (n : ℕ) :
    narayanaRec (n+2) =
      C ((2*(n:ℝ)+5)/((n:ℝ)+4)) * (1+X) * narayanaRec (n+1) -
      C (((n:ℝ)+1)/((n:ℝ)+4)) * (1-X)^2 * narayanaRec n := by
  rw [narayanaRec]

theorem one_add_X_monic_degree : IsMonicOfDegree (1+X : ℝ[X]) 1 := by
  rw [isMonicOfDegree_iff]
  constructor
  · exact natDegree_add_le_of_le (p := (1:ℝ[X])) (q := X) (m := 1) (n := 1) (by simp : (1:ℝ[X]).natDegree ≤ 1) (by simp)
  · simp [coeff_one]

theorem one_sub_X_square_monic_degree : IsMonicOfDegree ((1-X)^2 : ℝ[X]) 2 := by
  have hh : (1-X : ℝ[X])^2 = (X-1)^2 := by ring
  rw [hh]
  have h : IsMonicOfDegree (X-1 : ℝ[X]) 1 := by
    rw [isMonicOfDegree_iff]
    constructor
    · simpa only [max_self] using
        natDegree_sub_le_of_le (p := (X:ℝ[X])) (q := 1) (by simp : (X:ℝ[X]).natDegree ≤ 1) (by simp : (1:ℝ[X]).natDegree ≤ 1)
    · simp [coeff_one]
  simpa using h.pow 2

theorem narayanaRec_monic : ∀ n : ℕ, IsMonicOfDegree (narayanaRec n) n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [narayanaRec]
  | one => exact one_add_X_monic_degree
  | more n hn hm =>
    rw [narayanaRec_succ_succ, isMonicOfDegree_iff]
    have ha : IsMonicOfDegree ((1+X) * narayanaRec (n+1)) (n+2) := by
      simpa [Nat.add_comm 1] using one_add_X_monic_degree.mul hm
    have hb : IsMonicOfDegree ((1-X)^2 * narayanaRec n) (n+2) := by
      simpa [Nat.add_comm 2] using one_sub_X_square_monic_degree.mul hn
    rw [mul_assoc,mul_assoc]
    constructor
    · conv_rhs => rw [← max_self (n+2)]
      apply natDegree_sub_le_of_le
      · exact (natDegree_C_mul_le _ _).trans ha.natDegree_eq.le
      · exact (natDegree_C_mul_le _ _).trans hb.natDegree_eq.le
    · have ha' : ((1+X) * narayanaRec (n+1)).coeff (n+2) = 1 := by
        rw [← ha.natDegree_eq,ha.monic.coeff_natDegree]
      have hb' : ((1-X)^2 * narayanaRec n).coeff (n+2) = 1 := by
        rw [← hb.natDegree_eq,hb.monic.coeff_natDegree]
      simp only [coeff_sub,coeff_C_mul,ha',hb',mul_one]
      field_simp
      ring

theorem narayanaRec_const : ∀ n : ℕ, (narayanaRec n).eval 0=1 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [narayanaRec]
  | one => simp [narayanaRec]
  | more n hn hm =>
    rw [narayanaRec_succ_succ]
    simp [hn,hm]
    field_simp
    ring

theorem narayanaRec_turan (n : ℕ) {t : ℝ} (ht : t≤0) :
    0 ≤ (narayanaRec (n+1)).eval t ^ 2 -
      (narayanaRec n).eval t * (narayanaRec (n+2)).eval t := by
  apply narayana_turan_of_recurrence (fun k => (narayanaRec k).eval t) ht (by simp [narayanaRec]) (by simp [narayanaRec])
  intro j
  rw [narayanaRec_succ_succ]
  simp only [eval_sub, eval_mul, eval_C, eval_add, eval_one, eval_X, eval_pow]
  field_simp

def NarayanaPair (n : ℕ) : Prop :=
  ∃ (r : Fin n → ℝ) (s : Fin (n+1) → ℝ),
    StrictMono r ∧ (∀ i, (narayanaRec n).eval (r i)=0) ∧ (∀ i, r i<0) ∧
    StrictMono s ∧ (∀ i, (narayanaRec (n+1)).eval (s i)=0) ∧ (∀ i, s i<0) ∧
    ∀ i : Fin n, s i.castSucc < r i ∧ r i < s i.succ

theorem narayanaRec_interlaces : ∀ n, NarayanaPair n := by
  intro n
  induction n with
  | zero =>
    refine ⟨Fin.elim0,fun _ => -1,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i j h
      have hi := i.isLt
      have hj := j.isLt
      change i.val < j.val at h
      omega
    · intro i
      norm_num [narayanaRec]
    · intro i
      norm_num
    · intro i
      exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨r,s,hr,hrroot,hrneg,hs,hsroot,hsneg,hinter⟩ := ih
    let A : ℝ[X] := C ((2*(n:ℝ)+5)/((n:ℝ)+4))*(1+X)
    let B : ℝ[X] := C (((n:ℝ)+1)/((n:ℝ)+4))*(1-X)^2
    have hb (i : Fin (n+1)) : 0 < B.eval (s i) := by
      simp only [B,eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X]
      apply mul_pos (by positivity)
      apply pow_pos
      have hh := hsneg i
      linarith
    obtain ⟨t,ht,htroot,htneg,htinter⟩ :=
      three_term_interlacing_step (narayanaRec n) (narayanaRec (n+1)) (narayanaRec (n+2)) n
        (narayanaRec_monic n).natDegree_eq (by rw [(narayanaRec_monic n).leadingCoeff_eq]; norm_num)
        (narayanaRec_monic (n+2)).natDegree_eq (by rw [(narayanaRec_monic (n+2)).leadingCoeff_eq]; norm_num)
        (by rw [narayanaRec_const]; norm_num) r hr hrroot s hs hsroot hsneg hinter A B (narayanaRec_succ_succ n) hb
    exact ⟨s,t,hs,hsroot,hsneg,ht,htroot,htneg,htinter⟩

theorem narayanaRec_negative_roots (n : ℕ) :
    ∀ z : ℂ, ((narayanaRec n).map Complex.ofRealHom).eval z = 0 → z.im = 0 ∧ z.re < 0 := by
  obtain ⟨r,s,hr,hrroot,hrneg,_⟩ := narayanaRec_interlaces n
  have hd := (narayanaRec_monic n).natDegree_eq
  let u : Fin (narayanaRec n).natDegree → ℝ := r ∘ Fin.cast hd
  exact roots_real_negative_of_enumeration _ (narayanaRec_monic n).monic.ne_zero u
    (hr.injective.comp (Fin.cast_injective hd)) (fun i => hrroot _) (fun i => hrneg _)

theorem narayanaRec_turan_strict (n : ℕ) {t : ℝ} (ht : t<0) :
    0 < (narayanaRec (n+1)).eval t ^ 2 -
      (narayanaRec n).eval t * (narayanaRec (n+2)).eval t := by
  apply narayana_turan_strict_of_recurrence (fun k => (narayanaRec k).eval t) ht (by simp [narayanaRec]) (by simp [narayanaRec])
  intro j
  rw [narayanaRec_succ_succ]
  simp only [eval_sub, eval_mul, eval_C, eval_add, eval_one, eval_X, eval_pow]
  field_simp

noncomputable def weightedNarayana (lam nu : ℝ) (n : ℕ) : ℝ[X] :=
  narayanaRec (n+1) + (C lam * X + C nu) * narayanaRec n

theorem weighted_narayana_degree_lead (lam nu : ℝ) (hlam : 0 ≤ lam) (n : ℕ) :
    (weightedNarayana lam nu n).natDegree=n+1 ∧
      (weightedNarayana lam nu n).leadingCoeff=1+lam := by
  have he : weightedNarayana lam nu n =
      narayanaRec (n+1) + (C lam * (X * narayanaRec n) + C nu * narayanaRec n) := by
    unfold weightedNarayana
    ring
  have hm := narayanaRec_monic n
  have hm' := narayanaRec_monic (n+1)
  have hX : (X*narayanaRec n).natDegree=n+1 := by
    rw [natDegree_X_mul hm.monic.ne_zero,hm.natDegree_eq]
  have hle : (weightedNarayana lam nu n).natDegree ≤ n+1 := by
    rw [he]
    exact (natDegree_add_le_of_le hm'.natDegree_eq.le
      ((natDegree_add_le_of_le (natDegree_C_mul_le _ _ |>.trans hX.le)
        ((natDegree_C_mul_le _ _).trans hm.natDegree_eq.le)).trans (max_le (le_refl _) (Nat.le_succ n)))).trans
      (max_le (le_refl _) (le_refl _))
  have hc : (weightedNarayana lam nu n).coeff (n+1)=1+lam := by
    rw [he]
    have h₁ : (narayanaRec (n+1)).coeff (n+1)=1 := by nth_rewrite 2 [← hm'.natDegree_eq]; exact hm'.monic.coeff_natDegree
    have h₂ : (narayanaRec n).coeff n=1 := by nth_rewrite 2 [← hm.natDegree_eq]; exact hm.monic.coeff_natDegree
    have h₃ : (narayanaRec n).coeff (n+1)=0 := coeff_eq_zero_of_natDegree_lt (by rw [hm.natDegree_eq]; omega)
    simp only [coeff_add,coeff_C_mul,coeff_X_mul,h₁,h₂,h₃,mul_one,mul_zero,add_zero]
  have hd : (weightedNarayana lam nu n).natDegree = n+1 :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; linarith)
  exact ⟨hd, by rw [← coeff_natDegree,hd,hc]⟩

theorem weighted_narayana_eval_zero (lam nu : ℝ) (n : ℕ) :
    (weightedNarayana lam nu n).eval 0=1+nu := by
  simp [weightedNarayana, narayanaRec_const]

theorem weighted_narayana_roots (lam nu : ℝ) (hlam : 0≤lam) (hnu : -1<nu) (n : ℕ) :
    ∃ (r : Fin n → ℝ) (s : Fin (n+1) → ℝ),
      StrictMono r ∧ (∀ i, (narayanaRec n).eval (r i)=0) ∧
      StrictMono s ∧ (∀ i, (weightedNarayana lam nu n).eval (s i)=0) ∧ (∀ i, s i<0) ∧
      ∀ i : Fin n, s i.castSucc < r i ∧ r i < s i.succ := by
  obtain ⟨r,t,hr,hrroot,hrneg,ht,htroot,htneg,hinter⟩ := narayanaRec_interlaces n
  have hsign (i : Fin n) : 0 < (-1:ℝ)^(n-i.val)*(weightedNarayana lam nu n).eval (r i) := by
    have hsign' := smaller_poly_sign_on_interlacing (narayanaRec (n+1)) -- there are n+1 roots of P_{n+1}
    clear hsign'
    have hd := (narayanaRec_monic (n+1)).natDegree_eq
    let u : Fin (narayanaRec (n+1)).natDegree → ℝ := t ∘ Fin.cast hd
    have hnz (j : Fin (narayanaRec (n+1)).natDegree) : r i ≠ u j := by
      let j' := Fin.cast hd j
      by_cases h : j' ≤ i.castSucc
      · exact ((ht.monotone h).trans_lt (hinter i).1).ne'
      · apply Ne.symm
        exact (hinter i).2.trans_le (ht.monotone (show i.succ ≤ j' from by
          change i.val+1 ≤ j'.val
          change ¬ j'.val ≤ i.val at h
          omega)) |>.ne'
    have hf (j : Fin (n+1)) : r i < t j ↔ i.succ ≤ j := by
      constructor
      · intro hj
        by_contra h
        have he : j ≤ i.castSucc := by
          change j.val ≤ i.val
          change ¬ i.val+1 ≤ j.val at h
          omega
        exact lt_asymm hj ((ht.monotone he).trans_lt (hinter i).1)
      · intro hj
        exact (hinter i).2.trans_le (ht.monotone hj)
    have hc : (Finset.univ.filter (fun j : Fin (narayanaRec (n+1)).natDegree => r i < u j)).card = n-i.val := by
      have hEq : (Finset.univ.filter (fun j : Fin (narayanaRec (n+1)).natDegree => r i < u j)).card =
          (Finset.Ici i.succ).card := by
        apply Finset.card_bij (fun j _ => Fin.cast hd j)
        · intro j hj
          exact Finset.mem_Ici.mpr ((hf _).mp ((Finset.mem_filter.mp hj).2))
        · intro j _ j' _ h
          exact Fin.cast_injective hd h
        · intro j hj
          refine ⟨Fin.cast hd.symm j,?_,by simp⟩
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,u,Function.comp_apply,Fin.cast_cast]
          exact (hf _).mpr (Finset.mem_Ici.mp hj)
      rw [hEq,Fin.card_Ici]
      change (n+1)-(i.val+1)=n-i.val
      omega
    have hval := eval_signed_by_root_count (narayanaRec (n+1))
      (by rw [(narayanaRec_monic (n+1)).leadingCoeff_eq]; norm_num) u
      (ht.injective.comp (Fin.cast_injective hd)) (fun j => htroot _) (r i) hnz
    rw [hc] at hval
    simpa only [weightedNarayana,eval_add,eval_mul,hrroot,mul_zero,add_zero] using hval
  obtain ⟨hd,hlead⟩ := weighted_narayana_degree_lead lam nu hlam n
  obtain ⟨s,hs,hsroot,hsneg,hsinter⟩ := roots_in_strict_interlacing_intervals
    (weightedNarayana lam nu n) n hd (by rw [hlead]; linarith) r hr hrneg (by rw [weighted_narayana_eval_zero]; linarith) hsign
  exact ⟨r,s,hr,hrroot,hs,hsroot,hsneg,hsinter⟩

theorem weighted_narayana_interlaces (lam nu : ℝ) (hlam : 0≤lam) (hnu : -1<nu) (n : ℕ) :
    ∃ (s : Fin (n+1) → ℝ) (t : Fin (n+2) → ℝ),
      StrictMono s ∧ (∀ i, (weightedNarayana lam nu n).eval (s i)=0) ∧ (∀ i, s i<0) ∧
      StrictMono t ∧ (∀ i, (weightedNarayana lam nu (n+1)).eval (t i)=0) ∧ (∀ i, t i<0) ∧
      ∀ i : Fin (n+1), t i.castSucc < s i ∧ s i < t i.succ := by
  obtain ⟨r,s,hr,hrroot,hs,hsroot,hsneg,hinter⟩ := weighted_narayana_roots lam nu hlam hnu n
  have hsign (i : Fin (n+1)) :
      0 < (-1:ℝ)^(n+1-i.val)*(weightedNarayana lam nu (n+1)).eval (s i) := by
    have hp := smaller_poly_sign_on_interlacing (narayanaRec n) n
      (narayanaRec_monic n).natDegree_eq (by rw [(narayanaRec_monic n).leadingCoeff_eq]; norm_num)
      r hr hrroot s hs hinter i
    have hD := narayanaRec_turan_strict n (hsneg i)
    have hroot := hsroot i
    simp only [weightedNarayana, eval_add, eval_mul, eval_C, eval_X] at hroot
    have he : (weightedNarayana lam nu (n+1)).eval (s i) * (narayanaRec n).eval (s i) =
        (narayanaRec n).eval (s i)*(narayanaRec (n+2)).eval (s i) - (narayanaRec (n+1)).eval (s i)^2 := by
      simp only [weightedNarayana, eval_add, eval_mul, eval_C, eval_X]
      linear_combination (narayanaRec (n+1)).eval (s i) * hroot
    have hm : 0 < -((weightedNarayana lam nu (n+1)).eval (s i) * (narayanaRec n).eval (s i)) := by
      rw [he]
      linarith
    apply pos_of_mul_pos_right _ hp.le
    have hexp : n+1-i.val=(n-i.val)+1 := by have := i.isLt; omega
    rw [hexp,pow_succ]
    have hsq : (-1:ℝ)^(n-i.val)*(-1:ℝ)^(n-i.val)=1 := by rw [← mul_pow]; norm_num
    convert hm using 1
    linear_combination -((weightedNarayana lam nu (n+1)).eval (s i) * (narayanaRec n).eval (s i))*hsq
  obtain ⟨hd,hlead⟩ := weighted_narayana_degree_lead lam nu hlam (n+1)
  obtain ⟨t,ht,htroot,htneg,htinter⟩ := roots_in_strict_interlacing_intervals
    (weightedNarayana lam nu (n+1)) (n+1) hd (by rw [hlead]; linarith) s hs hsneg
    (by rw [weighted_narayana_eval_zero]; linarith) hsign
  exact ⟨s,t,hs,hsroot,hsneg,ht,htroot,htneg,htinter⟩
