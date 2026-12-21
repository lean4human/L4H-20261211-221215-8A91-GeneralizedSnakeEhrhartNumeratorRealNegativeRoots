import SnakeBoardTransport
import TriangleRooks
import SnakeNarayana

open scoped BigOperators
open Polynomial

namespace SnakeOrderCounting

theorem lowerTriangle_poly (n : ℕ) : rookPolynomial (lowerTriangle n) = narayanaRec n :=
  triangle_rook_eq_narayanaRec n

theorem cornerContribution_zero (n : ℕ) :
    cornerContribution (0 : Fin (n+1)) = narayanaG n := by
  have h := lowerTriangle_corner_formula n
  rw [laterTriangle_zero_poly, lowerTriangle_poly, lowerTriangle_poly] at h
  change narayanaRec (n+1) = (1+X)*narayanaRec n + X*cornerContribution (0 : Fin (n+1)) at h
  have hc := h.symm.trans (narayanaG_relation n)
  have hp := add_left_cancel hc
  exact (mul_left_cancel₀ Polynomial.X_ne_zero hp)

theorem zero_cut_results (d : ℕ) (z : Fin d) (hz : z.val = 0) :
    rookPolynomial (laterTriangle z) = narayanaRec (d-1) ∧
    cornerContribution z = narayanaG (d-1) := by
  cases d with
  | zero => exact Fin.elim0 z
  | succ d =>
    obtain rfl : z = 0 := Fin.ext hz
    rw [laterTriangle_zero_poly, lowerTriangle_poly, cornerContribution_zero, Nat.add_sub_cancel]
    exact ⟨rfl,rfl⟩

theorem smallerTriangle_and_corner {m : ℕ} (k : Fin m) :
    rookPolynomial (laterTriangle k) = narayanaRec (m-k.val-1) ∧
    cornerContribution k = narayanaG (m-k.val-1) := by
  have hpoly : rookPolynomial (laterTriangle k) =
      rookPolynomial (laterTriangle (suffixZero k)) := by
    rw [← laterTriangle_suffix k, rookPolynomial_map]
    exact suffixCells_preserves_before k
  have hcorner : cornerContribution k = cornerContribution (suffixZero k) :=
    final_corner_sum_suffix k
  have hz := zero_cut_results _ (suffixZero k) rfl
  exact ⟨hpoly.trans hz.1, hcorner.trans hz.2⟩

theorem final_false_run_narayana {n : ℕ} (w : Fin (n+1) → Bool) (k : Fin (n+2))
    (hk : snakeLayerOddTag w k = true)
    (ht : ∀ m : Fin (n+2), k < m → snakeLayerOddTag w m = false) :
    rookPolynomial (snakeRookBoard w) =
      rookPolynomial (earlierBoard w k) * narayanaRec (n+2-k.val-1) +
      X * rookPolynomial (earlierBoardStrict w k) * narayanaG (n+2-k.val-1) := by
  have h := final_false_run_rookPolynomial w k hk ht
  change _ = _ + X * (_ * cornerContribution k) at h
  rw [(smallerTriangle_and_corner k).1, (smallerTriangle_and_corner k).2] at h
  rw [h, mul_assoc]

end SnakeOrderCounting

namespace SnakeOrderCounting

open Polynomial

theorem tagged_final_false_narayana {m : ℕ} (tag : Fin m → Bool) (k : Fin m)
    (hpos : 0 < k.val) (hk : tag k = true)
    (ht : ∀ i, k < i → tag i = false) :
    rookPolynomial (taggedBoard tag) =
      rookPolynomial (taggedBoard (tag ∘ Fin.castLE (Nat.succ_le_of_lt k.isLt))) *
        narayanaRec (m-k.val-1) +
      X * rookPolynomial (taggedBoard (tag ∘ Fin.castLE k.isLt.le)) *
        narayanaG (m-k.val-1) := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ m =>
    cases m with
    | zero => omega
    | succ n =>
      let w : Fin (n+1) → Bool := fun i => tag i.succ
      have hsame (i : Fin (n+2)) (hi : 0 < i.val) : snakeLayerOddTag w i = tag i := by
        have he : (⟨i.val-1, by have := i.isLt; omega⟩ : Fin (n+1)).succ = i := by
          apply Fin.ext
          change (i.val-1)+1 = i.val
          omega
        simp only [snakeLayerOddTag, dite_eq_left hi, w]
        rw [he]
      have htag : taggedBoard (snakeLayerOddTag w) = taggedBoard tag :=
        taggedBoard_agrees_off_zero _ _ hsame
      have hprefix (l : ℕ) (hl : l ≤ n+2) :
          taggedBoard ((snakeLayerOddTag w) ∘ Fin.castLE hl) =
            taggedBoard (tag ∘ Fin.castLE hl) :=
        taggedBoard_agrees_off_zero _ _ (fun i hi => hsame (Fin.castLE hl i) hi)
      have hfalse := final_false_run_narayana w k (by rw [hsame k hpos, hk])
        (fun j hj => (hsame j (hpos.trans hj)).trans (ht j hj))
      rw [snakeRookBoard_tagged, htag, earlierBoard_poly, earlierBoardStrict_poly,
        hprefix, hprefix] at hfalse
      exact hfalse

theorem tagged_final_narayana {m : ℕ} (tag : Fin m → Bool) (k : Fin m) (b : Bool)
    (hpos : 0 < k.val) (hk : tag k ≠ b)
    (ht : ∀ i, k < i → tag i = b) :
    rookPolynomial (taggedBoard tag) =
      rookPolynomial (taggedBoard (tag ∘ Fin.castLE (Nat.succ_le_of_lt k.isLt))) *
        narayanaRec (m-k.val-1) +
      X * rookPolynomial (taggedBoard (tag ∘ Fin.castLE k.isLt.le)) *
        narayanaG (m-k.val-1) := by
  cases b with
  | false =>
    apply tagged_final_false_narayana tag k hpos _ ht
    cases h : tag k
    · exact (hk h).elim
    · rfl
  | true =>
    let neg := fun i => !(tag i)
    have h := tagged_final_false_narayana neg k hpos (by
      cases he : tag k
      · simp [neg,he]
      · exact (hk he).elim) (fun i hi => by simp [neg, ht i hi])
    change rookPolynomial (taggedBoard (fun i => !tag i)) = _ at h
    rw [rookPolynomial_complement_tagged] at h
    change _ = rookPolynomial (taggedBoard (fun i => !(tag ∘ Fin.castLE _) i)) * _ +
      X * rookPolynomial (taggedBoard (fun i => !(tag ∘ Fin.castLE _) i)) * _ at h
    rw [rookPolynomial_complement_tagged, rookPolynomial_complement_tagged] at h
    exact h

end SnakeOrderCounting
