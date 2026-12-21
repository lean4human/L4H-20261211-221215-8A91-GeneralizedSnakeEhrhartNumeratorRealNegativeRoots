import RookReflection
import RookBoards
import Narayana

open Polynomial SnakeOrderCounting RookReflection

noncomputable section

open Classical

def triangleBoard (m : ℕ) : Finset (Cell m) :=
  Finset.univ.filter (fun p => p.2 ≤ p.1)

abbrev FixedTriangleRooks (m k : ℕ) :=
  {s : IncreasingRooks (triangleBoard m) // s.val.card = k}

def triangleLexOrder {m k : ℕ} (s : FixedTriangleRooks m k) :
    Fin k ↪o Lex (Cell m) :=
  (s.val.val.map toLex.toEmbedding).orderEmbOfFin (by simpa only [Finset.card_map] using s.property)

theorem triangleLexOrder_mem {m k : ℕ} (s : FixedTriangleRooks m k) (i : Fin k) :
    ofLex (triangleLexOrder s i) ∈ s.val.val := by
  have hc : (s.val.val.map toLex.toEmbedding).card = k := by
    simpa only [Finset.card_map] using s.property
  have h := (s.val.val.map toLex.toEmbedding).orderEmbOfFin_mem hc i
  change triangleLexOrder s i ∈ s.val.val.map toLex.toEmbedding at h
  simpa using h

theorem triangleLexOrder_coordinates {m k : ℕ} (s : FixedTriangleRooks m k)
    (i j : Fin k) (h : i < j) :
    CellBefore (ofLex (triangleLexOrder s i)) (ofLex (triangleLexOrder s j)) := by
  have hl := (triangleLexOrder s).strictMono h
  have hne : ofLex (triangleLexOrder s i) ≠ ofLex (triangleLexOrder s j) :=
    ofLex.injective.ne hl.ne
  rcases s.val.property.2 _ (triangleLexOrder_mem s i) _ (triangleLexOrder_mem s j) hne with hs | hs
  · exact hs
  · have hh : triangleLexOrder s j < triangleLexOrder s i := Prod.Lex.lt_iff.mpr (Or.inl hs.1)
    exact (not_lt_of_gt hl) hh |>.elim

def goodPairsToTriangleRooks {m k : ℕ} (s : GoodTuplePair k m) : FixedTriangleRooks m k :=
  let f (i : Fin k) := (s.val.2.val i,s.val.1.val i)
  have hi : Function.Injective f := fun _ _ he => s.val.1.property.injective (congrArg Prod.snd he)
  ⟨⟨Finset.univ.image f, by
      intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.property i⟩, by
      intro p hp q hq hne
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      rcases lt_or_gt_of_ne (fun he => hne (congrArg f he)) with h | h
      · exact Or.inl ⟨s.val.2.property h,s.val.1.property h⟩
      · exact Or.inr ⟨s.val.2.property h,s.val.1.property h⟩⟩,
    by rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]⟩

def triangleRooksToGoodPairs {m k : ℕ} (s : FixedTriangleRooks m k) : GoodTuplePair k m :=
  ⟨(⟨fun i => (ofLex (triangleLexOrder s i)).2, fun _ _ h => (triangleLexOrder_coordinates s _ _ h).2⟩,
    ⟨fun i => (ofLex (triangleLexOrder s i)).1, fun _ _ h => (triangleLexOrder_coordinates s _ _ h).1⟩),
    fun i => (Finset.mem_filter.mp (s.val.property.1 (triangleLexOrder_mem s i))).2⟩

def triangleRooksEquivGoodPairs (m k : ℕ) : FixedTriangleRooks m k ≃ GoodTuplePair k m where
  toFun := triangleRooksToGoodPairs
  invFun := goodPairsToTriangleRooks
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    ext p
    constructor
    · intro hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact triangleLexOrder_mem s i
    · intro hp
      have hl : toLex p ∈ s.val.val.map toLex.toEmbedding := by simpa
      obtain ⟨i,hi⟩ : toLex p ∈ Set.range (triangleLexOrder s) := by
        change toLex p ∈ Set.range ((s.val.val.map toLex.toEmbedding).orderEmbOfFin _)
        rwa [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg ofLex hi⟩
  right_inv s := by
    apply Subtype.ext
    let f (i : Fin k) := toLex (s.val.2.val i,s.val.1.val i)
    have hf : f = triangleLexOrder (goodPairsToTriangleRooks s) := by
      apply Finset.orderEmbOfFin_unique
      · intro i
        apply Finset.mem_map.mpr
        exact ⟨_, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
      · intro i j hij
        exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (s.val.2.property hij))
    apply Prod.ext
    · apply Subtype.ext
      funext i
      have he : f i = triangleLexOrder (goodPairsToTriangleRooks s) i := congrFun hf i
      exact congrArg (fun x => (ofLex x).2) he.symm
    · apply Subtype.ext
      funext i
      have he : f i = triangleLexOrder (goodPairsToTriangleRooks s) i := congrFun hf i
      exact congrArg (fun x => (ofLex x).1) he.symm

theorem triangle_rook_coeff_natCard (m k : ℕ) :
    (rookPolynomial (triangleBoard m)).coeff k = (Nat.card (GoodTuplePair k m) : ℝ) := by
  rw [rookPolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  let pred : IncreasingRooks (triangleBoard m) → Prop := fun s => s.val.card = k
  have hc : Nat.card (GoodTuplePair k m) = (Finset.univ.filter pred).card := by
    rw [← Nat.card_congr (triangleRooksEquivGoodPairs m k)]
    let _ : Fintype (FixedTriangleRooks m k) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun s => Finset.mem_filter_univ s)
  rw [hc, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.val.card = k
  · simp [h]
  · simp [h,Ne.symm h]

noncomputable def narayanaCoefficient (m k : ℕ) : ℝ :=
  (((m + 1).choose k : ℝ) * ((m + 1).choose (k + 1) : ℝ)) / ((m : ℝ) + 1)

private theorem cast_choose_right (m k : ℕ) (h : k ≤ m) :
    (m.choose (k + 1) : ℝ) = (m.choose k : ℝ) * ((m : ℝ) - k) / ((k : ℝ) + 1) := by
  have he := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq m k)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub h] at he
  exact (eq_div_iff (by positivity : (k : ℝ) + 1 ≠ 0)).mpr he

theorem triangle_rook_coeff_formula (m k : ℕ) :
    (rookPolynomial (triangleBoard m)).coeff k = narayanaCoefficient m k := by
  rw [triangle_rook_coeff_natCard]
  cases k with
  | zero =>
    rw [goodTuple_card_zero]
    simp [narayanaCoefficient, div_self (by positivity : (m : ℝ) + 1 ≠ 0)]
  | succ j =>
    have hC := congrArg (fun x : ℕ => (x : ℝ)) (goodTuple_card_add_det j m)
    push_cast at hC
    change (Nat.card (GoodTuplePair (j + 1) m) : ℝ) + (m.choose (j + 2) : ℝ) *
      (m.choose j : ℝ) = (m.choose (j + 1) : ℝ) ^ 2 at hC
    have hval : (Nat.card (GoodTuplePair (j + 1) m) : ℝ) =
        (m.choose (j + 1) : ℝ) ^ 2 - (m.choose (j + 2) : ℝ) * (m.choose j : ℝ) := by
      linarith only [hC]
    rw [hval]
    by_cases hj : j + 1 ≤ m
    · have h₁ := cast_choose_right m j (by omega)
      have h₂ := cast_choose_right m (j + 1) hj
      push_cast at h₂
      have h₁' : (m.choose j : ℝ) = (m.choose (j + 1) : ℝ) *
          ((j : ℝ) + 1) / ((m : ℝ) - j) := by
        have hd : (m : ℝ) - j ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ j))
        apply (eq_div_iff hd).mpr
        linear_combination -(eq_div_iff (by positivity : (j : ℝ) + 1 ≠ 0)).mp h₁
      unfold narayanaCoefficient
      rw [Nat.choose_succ_succ', Nat.choose_succ_succ']
      push_cast
      rw [h₁', h₂]
      have hd : (m : ℝ) - j ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ j))
      field_simp [hd]
      ring
    · have hz : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hz' : m.choose (j + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hz'' : (m + 1).choose (j + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [narayanaCoefficient, hz, hz', hz'']

private theorem cast_choose_right_all (m k : ℕ) :
    (m.choose (k + 1) : ℝ) = (m.choose k : ℝ) * ((m : ℝ) - k) / ((k : ℝ) + 1) := by
  by_cases h : k ≤ m
  · exact cast_choose_right m k h
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k + 1),
      Nat.choose_eq_zero_of_lt (by omega : m < k)]
    simp

private theorem cast_choose_down (m k : ℕ) :
    (m.choose k : ℝ) = ((m + 1).choose k : ℝ) *
      ((m : ℝ) + 1 - k) / ((m : ℝ) + 1) := by
  by_cases h : k ≤ m + 1
  · have he := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq m k)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub h,
      Nat.cast_add, Nat.cast_one] at he
    exact (eq_div_iff (by positivity : (m : ℝ) + 1 ≠ 0)).mpr he
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k),
      Nat.choose_eq_zero_of_lt (by omega : m + 1 < k)]
    simp

private theorem cast_choose_down_left (m k : ℕ) :
    (m.choose k : ℝ) = ((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) / ((m : ℝ) + 1) := by
  have he := congrArg (fun x : ℕ => (x : ℝ)) (Nat.add_one_mul_choose_eq m k)
  push_cast at he
  apply (eq_div_iff (by positivity : (m : ℝ) + 1 ≠ 0)).mpr
  simpa only [mul_comm (m : ℝ) _] using (by linarith only [he] :
    (m.choose k : ℝ) * ((m : ℝ) + 1) = ((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1))

theorem narayanaCoefficient_zero (m : ℕ) : narayanaCoefficient m 0 = 1 := by
  simp [narayanaCoefficient, div_self (by positivity : (m : ℝ) + 1 ≠ 0)]

theorem narayanaCoefficient_one (m : ℕ) :
    narayanaCoefficient m 1 = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  unfold narayanaCoefficient
  rw [cast_choose_right_all (m + 1) 1]
  simp
  field_simp
  ring

theorem narayanaCoefficient_three_term (n j : ℕ) :
    ((n : ℝ) + 4) * narayanaCoefficient (n + 2) (j + 2) =
      (2 * (n : ℝ) + 5) *
        (narayanaCoefficient (n + 1) (j + 2) + narayanaCoefficient (n + 1) (j + 1)) -
      ((n : ℝ) + 1) *
        (narayanaCoefficient n (j + 2) - 2 * narayanaCoefficient n (j + 1) +
          narayanaCoefficient n j) := by
  unfold narayanaCoefficient
  have e₁ := cast_choose_down (n + 1 + 1) (j + 2)
  have e₂ := cast_choose_down (n + 1 + 1) (j + 2 + 1)
  have e₃ := cast_choose_down_left (n + 1 + 1) (j + 1)
  rw [cast_choose_down (n + 1) (j + 2), cast_choose_down (n + 1) (j + 2 + 1),
    cast_choose_down_left (n + 1) (j + 1), cast_choose_down_left (n + 1) j,
    e₁, e₂, e₃]
  rw [cast_choose_right_all (n + 2 + 1) (j + 2),
    show n + 1 + 1 + 1 = n + 2 + 1 by omega,
    show j + 1 + 1 = j + 2 by omega]
  push_cast
  field_simp
  ring

theorem triangle_rook_three_term (n : ℕ) :
    rookPolynomial (triangleBoard (n + 2)) =
      C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * (1 + X) *
        rookPolynomial (triangleBoard (n + 1)) -
      C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * (1 - X) ^ 2 *
        rookPolynomial (triangleBoard n) := by
  let p := rookPolynomial (triangleBoard n)
  let q := rookPolynomial (triangleBoard (n + 1))
  have he₁ : ((1 + X) * q : ℝ[X]) = q + X * q := by ring
  have he₂ : ((1 - X) ^ 2 * p : ℝ[X]) =
      p - C 2 * (X * p) + X * (X * p) := by
    rw [map_ofNat C 2]
    ring
  rw [mul_assoc, mul_assoc]
  change _ = C _ * ((1 + X) * q) - C _ * ((1 - X) ^ 2 * p)
  rw [he₁, he₂]
  ext k
  simp only [coeff_sub, coeff_add, coeff_C_mul]
  dsimp only [p, q]
  cases k with
  | zero =>
    simp only [coeff_X_mul_zero, triangle_rook_coeff_formula, narayanaCoefficient_zero]
    field_simp
    ring
  | succ k =>
    cases k with
    | zero =>
      simp only [coeff_X_mul, coeff_X_mul_zero, triangle_rook_coeff_formula,
        narayanaCoefficient_zero]
      simp only [Nat.zero_add, narayanaCoefficient_one]
      push_cast
      field_simp
      ring
    | succ k =>
      simp only [coeff_X_mul, triangle_rook_coeff_formula]
      have h := narayanaCoefficient_three_term n k
      field_simp
      linear_combination h

theorem triangle_rook_eq_narayanaRec (n : ℕ) :
    rookPolynomial (triangleBoard n) = narayanaRec n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    ext k
    rw [triangle_rook_coeff_formula]
    cases k with
    | zero => simp [narayanaCoefficient, narayanaRec]
    | succ k =>
      simp [narayanaCoefficient, narayanaRec, Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < k + 1 + 1),
        coeff_one]
  | one =>
    ext k
    rw [triangle_rook_coeff_formula]
    cases k with
    | zero => norm_num [narayanaCoefficient, narayanaRec, coeff_one]
    | succ k =>
      cases k with
      | zero => norm_num [narayanaCoefficient, narayanaRec, coeff_one]
      | succ k =>
        simp [narayanaCoefficient, narayanaRec, coeff_one,
          Nat.choose_eq_zero_of_lt (by omega : 1 + 1 < k + 1 + 1 + 1),
          coeff_X]
  | more n hp hq =>
    rw [triangle_rook_three_term, narayanaRec_succ_succ, hp, hq]
