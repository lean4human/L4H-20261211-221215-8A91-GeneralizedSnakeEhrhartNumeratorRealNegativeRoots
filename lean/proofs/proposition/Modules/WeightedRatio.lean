import Narayana
import PartialFractions

open Polynomial

theorem larger_poly_sign_on_interlacing (p : ℝ[X]) (m : ℕ)
    (hdegree : p.natDegree = m + 1) (hlead : 0 < p.leadingCoeff)
    (r : Fin m → ℝ) (s : Fin (m + 1) → ℝ) (hs : StrictMono s)
    (hroots : ∀ j, p.eval (s j) = 0)
    (hinter : ∀ i, s i.castSucc < r i ∧ r i < s i.succ) (i : Fin m) :
    0 < (-1 : ℝ) ^ (m - i.val) * p.eval (r i) := by
  let c : Fin p.natDegree ≃ Fin (m + 1) := Fin.castOrderIso hdegree |>.toEquiv
  have hl (j : Fin (m + 1)) (hj : j ≤ i.castSucc) : s j < r i :=
    (hs.monotone hj).trans_lt (hinter i).1
  have hg (j : Fin (m + 1)) (hj : i.castSucc < j) : r i < s j :=
    (hinter i).2.trans_le (hs.monotone (show i.succ ≤ j from hj))
  have hn (j : Fin p.natDegree) : r i ≠ s (c j) := by
    rcases le_or_gt (c j) i.castSucc with hj | hj
    · exact (hl _ hj).ne'
    · exact (hg _ hj).ne
  have he : ((Finset.univ.filter fun j : Fin p.natDegree => r i < s (c j)).map
      c.toEmbedding) = Finset.Ioi i.castSucc := by
    ext j
    rw [Finset.mem_map, Finset.mem_Ioi]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact lt_of_not_ge fun h => lt_asymm (Finset.mem_filter.mp hk).2 (hl _ h)
    · intro hj
      exact ⟨c.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using hg j hj⟩, c.apply_symm_apply j⟩
  have hc : (Finset.univ.filter fun j : Fin p.natDegree => r i < s (c j)).card =
      m - i.val := by
    rw [← Finset.card_map c.toEmbedding, he, Fin.card_Ioi]
    rfl
  have hval := eval_signed_by_root_count p hlead (fun j => s (c j))
    (hs.injective.comp c.injective) (fun j => hroots (c j)) (r i) hn
  rw [hc] at hval
  exact hval

theorem weighted_narayana_quotient_im_neg (lam nu : ℝ) (hlam : 0 ≤ lam)
    (hnu : -1 < nu) (n : ℕ) (v : ℝ[X]) (hdeg : v.degree < n + 1)
    (hrel : weightedNarayana lam nu (n + 1) =
      (1 + X) * weightedNarayana lam nu n + X * v)
    {z : ℂ} (hz : 0 < z.im) :
    ((v.map Complex.ofRealHom).eval z /
      ((weightedNarayana lam nu n).map Complex.ofRealHom).eval z).im < 0 := by
  obtain ⟨r, s, hr, hroots, hneg, hs, hsroots, _, hinter⟩ :=
    weighted_narayana_interlaces lam nu hlam hnu n
  obtain ⟨huDegree, huLead⟩ := weighted_narayana_degree_lead lam nu hlam n
  obtain ⟨htDegree, htLead⟩ := weighted_narayana_degree_lead lam nu hlam (n + 1)
  refine im_ratio_neg_of_real_root_signs r hr _ v huDegree
    (by rw [huLead]; linarith) hroots hdeg (fun i => ?_) hz
  have hsign := larger_poly_sign_on_interlacing _ (n + 1) htDegree
    (by rw [htLead]; linarith) r s hs hsroots hinter i
  rw [hrel] at hsign
  simp only [eval_add, eval_mul, eval_X, hroots, mul_zero, zero_add] at hsign
  have hexp : n + 1 - i.val = n - i.val + 1 := by have := i.isLt; omega
  rw [hexp, pow_succ] at hsign
  have hp : 0 < (-r i) * ((-1 : ℝ) ^ (n - i.val) * v.eval (r i)) := by
    calc
      _ = (-1 : ℝ) ^ (n - i.val) * (-1) * (r i * v.eval (r i)) := by ring
      _ > 0 := hsign
  exact pos_of_mul_pos_right hp (neg_pos.mpr (hneg i)).le
