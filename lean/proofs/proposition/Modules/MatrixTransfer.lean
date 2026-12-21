import WeightedRatio

open Polynomial

theorem add_mul_ne_zero_of_im_div_neg {a b w : ℂ}
    (hcol : (b / a).im < 0) (hw : 0 < w.im) : a + b * w ≠ 0 := by
  have ha : a ≠ 0 := by rintro rfl; simp at hcol
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hinv : (w⁻¹).im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hw) (Complex.normSq_pos.mpr hw0)
  intro hzero
  have hmul : b / a * w = -1 := by
    have hb : b * w = -a := by linear_combination hzero
    calc
      b / a * w = (b * w) / a := by ring
      _ = -1 := by rw [hb, neg_div, div_self ha]
  have hEq : b / a = -w⁻¹ := by
    rw [← one_div, ← neg_div]
    exact (eq_div_iff hw0).mpr hmul
  rw [hEq, Complex.neg_im] at hcol
  linarith

theorem matrix_transfer_upper_half_plane (a b c d z w : ℂ)
    (hw : 0 < w.im)
    (hcols : ∀ α β : ℝ, 0 < α → 0 < β →
      ((((α : ℂ) * z + β) * b + d) / (((α : ℂ) * z + β) * a + c)).im < 0) :
    ∀ α β : ℝ, 0 < α → 0 < β →
      c + d * w + ((α : ℂ) * z + β) * (a + b * w) ≠ 0 := by
  intro α β hα hβ
  have h := add_mul_ne_zero_of_im_div_neg (hcols α β hα hβ) hw
  convert h using 1
  ring
