import PartialFractions

open Polynomial Filter
open scoped Topology

theorem residue_sign_from_upper_half_plane (u v q : ℂ[X]) (r : ℝ)
    (hr : r < 0) (hq : q.eval (r:ℂ) ≠ 0) (hfac : u = (X-C (r:ℂ))*q)
    (havoid : ∀ z : ℂ, 0 < z.im → ∀ a b : ℝ, 0<a → 0<b →
      v.eval z + ((a:ℂ)*z+b)*u.eval z ≠ 0) :
    (v.eval (r:ℂ) / q.eval (r:ℂ)).re ≤ 0 := by
  by_contra! hpos
  let z (y : ℝ) : ℂ := (r:ℂ)+(y:ℂ)*Complex.I
  let R (y : ℝ) := v.eval (z y) / q.eval (z y)
  have hz : Continuous z := by unfold z; fun_prop
  have hz0 : z 0 = (r:ℂ) := by simp [z]
  have hR : ContinuousAt R 0 :=
    (v.continuous.comp hz).continuousAt.div (q.continuous.comp hz).continuousAt (by rw [hz0]; exact hq)
  have hRr : ContinuousAt (fun y => (R y).re) 0 := Complex.continuous_re.continuousAt.comp hR
  have hRi : ContinuousAt (fun y => (R y).im) 0 := Complex.continuous_im.continuousAt.comp hR
  let B (y : ℝ) := -y*(R y).im-r*(R y).re
  have hB : ContinuousAt B 0 := by
    unfold B
    exact (continuous_neg.continuousAt.mul hRi).sub (continuousAt_const.mul hRr)
  have hR0 : 0 < (R 0).re := by simpa [R,hz0] using hpos
  have hB0 : 0 < B 0 := by
    simp only [B,neg_zero,zero_mul,zero_sub]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hr hR0)
  have hE₁ : ∀ᶠ y in 𝓝 (0:ℝ), 0 < (R y).re := hRr.eventually (eventually_gt_nhds hR0)
  have hE₂ : ∀ᶠ y in 𝓝 (0:ℝ), 0 < B y := hB.eventually (eventually_gt_nhds hB0)
  have hQ : ∀ᶠ y in 𝓝 (0:ℝ), q.eval (z y) ≠ 0 :=
    (q.continuous.comp hz).continuousAt.eventually (isOpen_ne.mem_nhds (by
      change q.eval (z 0) ≠ 0
      rw [hz0]
      exact hq))
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp ((hE₁.and hE₂).and hQ)
  let y := δ/2
  have hy : 0 < y := by dsimp [y]; positivity
  have hdist : dist y 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hy]; dsimp [y]; linarith
  obtain ⟨⟨hyr,hyb⟩,hyq⟩ := hball hdist
  let a := (R y).re/y^2
  let b := B y/y^2
  have ha : 0<a := div_pos hyr (pow_pos hy _)
  have hb : 0<b := div_pos hyb (pow_pos hy _)
  have him : (z y).im=y := by simp [z,Complex.mul_im]
  apply havoid (z y) (him.symm ▸ hy) a b ha hb
  have hfac' : u.eval (z y) = ((y:ℂ)*Complex.I)*q.eval (z y) := by
    rw [hfac,eval_mul,eval_sub,eval_X,eval_C]
    unfold z
    ring
  have hcoef : ((a:ℂ)*z y+b) * ((y:ℂ)*Complex.I) = -(R y) := by
    apply Complex.ext
    · simp only [a,b,B,z,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,zero_add,sub_zero,add_zero,Complex.neg_re]
      field_simp [hy.ne']
      ring
    · simp only [a,b,B,z,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,zero_add,sub_zero,add_zero,Complex.neg_im]
      field_simp [hy.ne']
      ring
  rw [hfac', ← mul_assoc, hcoef, neg_mul]
  dsimp [R]
  rw [div_mul_cancel₀ _ hyq,add_neg_cancel]
