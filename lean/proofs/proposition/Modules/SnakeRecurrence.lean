import SnakeNarayana

open Polynomial

def SnakeRootPair (p : List Bool → ℝ[X]) (w : List Bool) : Prop :=
  ∃ (r : Fin w.length → ℝ) (s : Fin (w.length + 1) → ℝ),
    StrictMono r ∧ (∀ i, (p w.dropLast).eval (r i) = 0) ∧ (∀ i, r i < 0) ∧
    StrictMono s ∧ (∀ i, (p w).eval (s i) = 0) ∧ (∀ i, s i < 0) ∧
    ∀ i : Fin w.length, s i.castSucc < r i ∧ r i < s i.succ

structure SnakePolynomialRecurrence (p : List Bool → ℝ[X]) : Prop where
  monic (w : List Bool) : IsMonicOfDegree (p w) (w.length + 1)
  constant_pos (w : List Bool) : 0 < (p w).eval 0
  initial : p [] = narayanaRec 1
  step (w : List Bool) (hw : w ≠ []) :
    (p w.dropLast = narayanaRec w.length ∧ p w = narayanaRec (w.length + 1)) ∨
    ∃ (u : List Bool) (n : ℕ), u ≠ [] ∧ u.length < w.length ∧
      p w.dropLast = narayanaRec n * p u + narayanaG n * (X * p u.dropLast) ∧
      p w = narayanaRec (n + 1) * p u + narayanaG (n + 1) * (X * p u.dropLast)

theorem snake_root_pair_of_recurrence (p : List Bool → ℝ[X])
    (hp : SnakePolynomialRecurrence p) (w : List Bool) : SnakeRootPair p w := by
  have hpos (u : List Bool) (hu : u ≠ []) : 0 < u.length := by
    cases u with
    | nil => exact (hu rfl).elim
    | cons hd tl => simp
  induction hlength : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hw : w = []
    · subst w
      obtain ⟨r,s,hr,_,hrneg,hs,hsroot,hsneg,hi⟩ := narayanaRec_interlaces 0
      exact ⟨r,s,hr,fun i => Fin.elim0 i,hrneg,hs,by rw [hp.initial]; exact hsroot,hsneg,hi⟩
    · rcases hp.step w hw with ⟨he,he'⟩ | ⟨u,k,hu,huLt,hpre,hcur⟩
      · obtain ⟨r,s,hr,hrroot,hrneg,hs,hsroot,hsneg,hi⟩ := narayanaRec_interlaces w.length
        exact ⟨r,s,hr,by rwa [he],hrneg,hs,by rwa [he'],hsneg,hi⟩
      · have hpreLt : w.dropLast.length < n := by
          rw [← hlength, List.length_dropLast]
          exact Nat.sub_lt (hpos w hw) Nat.zero_lt_one
        obtain ⟨r, s, hr, hrroot, hrneg, hs, hsroot, hsneg, hi⟩ :=
          ih w.dropLast.length hpreLt w.dropLast rfl
        have hsLen : w.dropLast.length + 1 = w.length := by
          rw [List.length_dropLast]
          have := hpos w hw
          omega
        let v : Fin w.length → ℝ := s ∘ Fin.cast hsLen.symm
        have hv : StrictMono v := hs.comp (Fin.castOrderIso hsLen.symm).strictMono
        have hvroot (i : Fin w.length) : (p w.dropLast).eval (v i) = 0 := hsroot _
        have hvneg (i : Fin w.length) : v i < 0 := hsneg _
        obtain ⟨t, t', ht, htroot, _, ht', htroot', htneg', hti⟩ :=
          ih u.length (hlength ▸ huLt) u rfl
        have hgDegree : (p u.dropLast).natDegree = u.length := by
          rw [(hp.monic _).natDegree_eq, List.length_dropLast]
          have := hpos u hu
          omega
        have hlead (a : List Bool) : 0 < (p a).leadingCoeff := by
          rw [(hp.monic a).leadingCoeff_eq]
          exact zero_lt_one
        obtain ⟨q,hq,hqroot,hqneg,hqi⟩ := next_roots_of_recursion_matrix
          (p u) (p u.dropLast) (p w.dropLast) (p w)
          (narayanaRec k) (narayanaG k) (narayanaRec (k + 1)) (narayanaG (k + 1))
          (hp.monic _).natDegree_eq hgDegree (hlead _) (hlead _)
          t' ht' htneg' htroot' t ht htroot hti hpre hcur
          (fun _ hx => narayanaG_det k hx) (fun _ hz => narayanaG_columns k hz)
          ((hp.monic _).natDegree_eq.trans hsLen) (hp.monic _).natDegree_eq
          (hlead _) (hlead _) (hp.constant_pos _) v hv hvneg hvroot
        exact ⟨v,q,hv,hvroot,hvneg,hq,hqroot,hqneg,hqi⟩

theorem snake_real_negative_of_recurrence (p : List Bool → ℝ[X])
    (hp : SnakePolynomialRecurrence p) (w : List Bool) :
    ∀ z : ℂ, (p w |>.map Complex.ofRealHom).eval z = 0 → z.im = 0 ∧ z.re < 0 := by
  obtain ⟨r,s,_,_,_,hs,hsroot,hsneg,_⟩ := snake_root_pair_of_recurrence p hp w
  have hm := hp.monic w
  intro z hz
  have he := complex_factorization_of_real_roots (p w) hm.monic.ne_zero
    hm.natDegree_eq s hs.injective hsroot
  rw [he, eval_mul, eval_C, hm.leadingCoeff_eq, Complex.ofReal_one, one_mul,
    Lagrange.eval_nodal] at hz
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
  rw [sub_eq_zero.mp hi]
  exact ⟨Complex.ofReal_im _, by simpa only [Complex.ofReal_re] using hsneg i⟩
