import Mathlib

theorem normalized_turan_step {x u v w p b : ℝ} (hx : x^2 ≤ 1)
    (hp : 0 ≤ p) (hpb : p ≤ b) (hb : b ≤ 1)
    (hprev : 0 ≤ v^2 - u*w)
    (hrec : w = (1+p)*x*v-p*u) :
    0 ≤ w^2-v*((1+b)*x*w-b*v) := by
  by_cases h : 0 ≤ v*(v-x*w)
  · have he : w^2-v*((1+b)*x*w-b*v) =
        p*(v^2-u*w)+(b-p)*(v*(v-x*w)) := by
      linear_combination w*hrec
    rw [he]
    exact add_nonneg (mul_nonneg hp hprev) (mul_nonneg (sub_nonneg.mpr hpb) h)
  · have hsign : 0 < x*v*w-v^2 := by nlinarith
    have hv : 0 < v^2 := by
      apply sq_pos_of_ne_zero
      intro hz
      simp [hz] at h
    have hc : 0 ≤ (x*v*w-v^2)*(x*v*w-b*v^2) := by
      apply mul_nonneg hsign.le
      have hsq := mul_nonneg (sub_nonneg.mpr hb) hv.le
      nlinarith
    have hd : 0 ≤ (1-x^2)*v^2*w^2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg v)) (sq_nonneg w)
    have he : 0 ≤ v^2*(w^2-v*((1+b)*x*w-b*v)) := by
      linear_combination hc + hd
    exact nonneg_of_mul_nonneg_right he hv

theorem normalized_turan {x : ℝ} (hx : x^2 ≤ 1) (b q : ℕ → ℝ)
    (hb0 : ∀ n, 0 ≤ b n) (hb1 : ∀ n, b n ≤ 1) (hmono : Monotone b)
    (hq0 : q 0=1) (hq1 : q 1=x)
    (hrec : ∀ n, q (n+2) = (1+b n)*x*q (n+1)-b n*q n) :
    ∀ n, 0 ≤ q (n+1)^2-q n*q (n+2) := by
  intro n
  induction n with
  | zero =>
    rw [hrec 0,hq0,hq1]
    have hh := mul_nonneg (hb0 0) (sub_nonneg.mpr hx)
    nlinarith
  | succ n ih =>
    rw [show n.succ+2=n+1+2 by omega,hrec (n+1)]
    exact normalized_turan_step hx (hb0 n) (hmono (Nat.le_succ n)) (hb1 (n+1)) ih (hrec n)

theorem narayana_turan_of_recurrence (p : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0)
    (hp0 : p 0=1) (hp1 : p 1=1+t)
    (hrec : ∀ n : ℕ, ((n:ℝ)+4)*p (n+2) =
      (2*(n:ℝ)+5)*(1+t)*p (n+1)-((n:ℝ)+1)*(1-t)^2*p n) :
    ∀ n, 0 ≤ p (n+1)^2-p n*p (n+2) := by
  let a := 1-t
  have ha : 0 < a := by dsimp [a]; linarith
  let x := (1+t)/a
  have hx : x^2 ≤ 1 := by
    dsimp [x]
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos ha _)).mpr
    dsimp [a]
    nlinarith
  let q (n : ℕ) := p n/a^n
  let b (n : ℕ) := ((n:ℝ)+1)/((n:ℝ)+4)
  have hb0 (n : ℕ) : 0 ≤ b n := by dsimp [b]; positivity
  have hb1 (n : ℕ) : b n ≤ 1 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hbmono : Monotone b := by
    intro i j hij
    dsimp [b]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hcast : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
    nlinarith
  have hq0 : q 0=1 := by simp [q,hp0]
  have hq1 : q 1=x := by simp [q,x,hp1]
  have hqrec (n : ℕ) : q (n+2) = (1+b n)*x*q (n+1)-b n*q n := by
    have hn : 0 < (n:ℝ)+4 := by positivity
    dsimp [q,b,x]
    rw [pow_add a n 2, pow_add a n 1, pow_one]
    have h := hrec n
    change ((n:ℝ)+4)*p (n+2) =
      (2*(n:ℝ)+5)*(1+t)*p (n+1)-((n:ℝ)+1)*a^2*p n at h
    field_simp [ha.ne',hn.ne']
    linear_combination h
  intro n
  have h := normalized_turan hx b q hb0 hb1 hbmono hq0 hq1 hqrec n
  dsimp [q] at h
  rw [div_pow,pow_add a n 2,pow_add a n 1,pow_one] at h
  have h' : 0 ≤ (p (n+1)^2-p n*p (n+2))/((a^n*a)^2) := by
    convert h using 1
    field_simp [ha.ne']
  have hd : 0 < (a^n*a)^2 := pow_pos (mul_pos (pow_pos ha _) ha) _
  have h'' := (le_div_iff₀ hd).mp h'
  simpa only [zero_mul] using h''

theorem normalized_turan_strict_step {x u v w p b : ℝ} (hx : x^2 ≤ 1)
    (hp : 0 < p) (hpb : p ≤ b) (hb : b ≤ 1)
    (hprev : 0 < v^2 - u*w)
    (hrec : w = (1+p)*x*v-p*u) :
    0 < w^2-v*((1+b)*x*w-b*v) := by
  by_cases h : 0 ≤ v*(v-x*w)
  · have he : w^2-v*((1+b)*x*w-b*v) =
        p*(v^2-u*w)+(b-p)*(v*(v-x*w)) := by
      linear_combination w*hrec
    rw [he]
    exact add_pos_of_pos_of_nonneg (mul_pos hp hprev) (mul_nonneg (sub_nonneg.mpr hpb) h)
  · have hsign : 0 < x*v*w-v^2 := by nlinarith
    have hv : 0 < v^2 := by
      apply sq_pos_of_ne_zero
      intro hz
      simp [hz] at h
    have hc : 0 < (x*v*w-v^2)*(x*v*w-b*v^2) := by
      apply mul_pos hsign
      have hsq := mul_nonneg (sub_nonneg.mpr hb) hv.le
      nlinarith
    have hd : 0 ≤ (1-x^2)*v^2*w^2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg v)) (sq_nonneg w)
    have he : 0 < v^2*(w^2-v*((1+b)*x*w-b*v)) := by
      have hsum := add_pos_of_pos_of_nonneg hc hd
      linear_combination hsum
    exact pos_of_mul_pos_right he hv.le

theorem normalized_turan_strict {x : ℝ} (hx : x^2 < 1) (b q : ℕ → ℝ)
    (hb0 : ∀ n, 0 < b n) (hb1 : ∀ n, b n ≤ 1) (hmono : Monotone b)
    (hq0 : q 0=1) (hq1 : q 1=x)
    (hrec : ∀ n, q (n+2) = (1+b n)*x*q (n+1)-b n*q n) :
    ∀ n, 0 < q (n+1)^2-q n*q (n+2) := by
  intro n
  induction n with
  | zero =>
    rw [hrec 0,hq0,hq1]
    have hh := mul_pos (hb0 0) (sub_pos.mpr hx)
    nlinarith
  | succ n ih =>
    rw [show n.succ+2=n+1+2 by omega,hrec (n+1)]
    exact normalized_turan_strict_step hx.le (hb0 n) (hmono (Nat.le_succ n)) (hb1 (n+1)) ih (hrec n)

theorem narayana_turan_strict_of_recurrence (p : ℕ → ℝ) {t : ℝ} (ht : t < 0)
    (hp0 : p 0=1) (hp1 : p 1=1+t)
    (hrec : ∀ n : ℕ, ((n:ℝ)+4)*p (n+2) =
      (2*(n:ℝ)+5)*(1+t)*p (n+1)-((n:ℝ)+1)*(1-t)^2*p n) :
    ∀ n, 0 < p (n+1)^2-p n*p (n+2) := by
  let a := 1-t
  have ha : 0 < a := by dsimp [a]; linarith
  let x := (1+t)/a
  have hx : x^2 < 1 := by
    dsimp [x]
    rw [div_pow]
    apply (div_lt_iff₀ (pow_pos ha _)).mpr
    dsimp [a]
    nlinarith
  let q (n : ℕ) := p n/a^n
  let b (n : ℕ) := ((n:ℝ)+1)/((n:ℝ)+4)
  have hb0 (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hb1 (n : ℕ) : b n ≤ 1 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hbmono : Monotone b := by
    intro i j hij
    dsimp [b]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hcast : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
    nlinarith
  have hq0 : q 0=1 := by simp [q,hp0]
  have hq1 : q 1=x := by simp [q,x,hp1]
  have hqrec (n : ℕ) : q (n+2) = (1+b n)*x*q (n+1)-b n*q n := by
    have hn : 0 < (n:ℝ)+4 := by positivity
    dsimp [q,b,x]
    rw [pow_add a n 2, pow_add a n 1, pow_one]
    have h := hrec n
    change ((n:ℝ)+4)*p (n+2) =
      (2*(n:ℝ)+5)*(1+t)*p (n+1)-((n:ℝ)+1)*a^2*p n at h
    field_simp [ha.ne',hn.ne']
    linear_combination h
  intro n
  have h := normalized_turan_strict hx b q hb0 hb1 hbmono hq0 hq1 hqrec n
  dsimp [q] at h
  rw [div_pow,pow_add a n 2,pow_add a n 1,pow_one] at h
  have h' : 0 < (p (n+1)^2-p n*p (n+2))/((a^n*a)^2) := by
    convert h using 1
    field_simp [ha.ne']
  have hd : 0 < (a^n*a)^2 := pow_pos (mul_pos (pow_pos ha _) ha) _
  have h'' := (lt_div_iff₀ hd).mp h'
  simpa only [zero_mul] using h''
