import SnakeRunSplit

open scoped BigOperators
open Polynomial

namespace SnakeOrderCounting

def taggedCell {m : ℕ} (tag : Fin m → Bool) (p : Cell m) : Prop :=
  (∀ x : Fin m, p.2 < x → x ≤ p.1 → tag x = false) ∧
  (∀ x : Fin m, p.1 < x → x ≤ p.2 → tag x = true)

noncomputable def taggedBoard {m : ℕ} (tag : Fin m → Bool) : Finset (Cell m) := by
  classical
  exact Finset.univ.filter (taggedCell tag)

theorem mem_taggedBoard {m : ℕ} (tag : Fin m → Bool) (p : Cell m) :
    p ∈ taggedBoard tag ↔ taggedCell tag p := by
  simp [taggedBoard]

theorem snakeRookBoard_tagged {n : ℕ} (w : Fin (n+1) → Bool) :
    snakeRookBoard w = taggedBoard (snakeLayerOddTag w) := by
  ext p
  rw [mem_snakeRookBoard, mem_taggedBoard]
  rfl

def prefixCells {m n : ℕ} (hm : m ≤ n) : Cell m ↪ Cell n :=
  (Fin.castLEEmb hm).prodMap (Fin.castLEEmb hm)

theorem prefixCells_preserves_before {m n : ℕ} (hm : m ≤ n) (p q : Cell m) :
    CellBefore (prefixCells hm p) (prefixCells hm q) ↔ CellBefore p q := Iff.rfl

theorem taggedCell_prefix_iff {m n : ℕ} (hm : m ≤ n) (tag : Fin n → Bool) (p : Cell m) :
    taggedCell (tag ∘ Fin.castLE hm) p ↔ taggedCell tag (prefixCells hm p) := by
  constructor
  · intro h
    constructor
    · intro j h₁ h₂
      have hbound : j.val < m := (show j.val ≤ p.1.val from h₂).trans_lt p.1.isLt
      exact h.1 ⟨j.val,hbound⟩ h₁ h₂
    · intro j h₁ h₂
      have hbound : j.val < m := (show j.val ≤ p.2.val from h₂).trans_lt p.2.isLt
      exact h.2 ⟨j.val,hbound⟩ h₁ h₂
  · intro h
    constructor
    · intro j h₁ h₂
      exact h.1 (Fin.castLE hm j) h₁ h₂
    · intro j h₁ h₂
      exact h.2 (Fin.castLE hm j) h₁ h₂

theorem taggedBoard_prefix_map {m n : ℕ} (hm : m ≤ n) (tag : Fin n → Bool) :
    (taggedBoard (tag ∘ Fin.castLE hm)).map (prefixCells hm) =
      (taggedBoard tag).filter (fun p => p.1.val < m ∧ p.2.val < m) := by
  ext p
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_filter.mpr
      ⟨(mem_taggedBoard _ _).mpr ((taggedCell_prefix_iff hm tag q).mp ((mem_taggedBoard _ _).mp hq)),
        q.1.isLt, q.2.isLt⟩
  · intro h
    obtain ⟨hp,h₁,h₂⟩ := Finset.mem_filter.mp h
    let q : Cell m := (⟨p.1.val,h₁⟩,⟨p.2.val,h₂⟩)
    have hq : prefixCells hm q = p := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    apply Finset.mem_map.mpr
    refine ⟨q, (mem_taggedBoard _ _).mpr ((taggedCell_prefix_iff hm tag q).mpr ?_), hq⟩
    rw [hq]
    exact (mem_taggedBoard _ _).mp hp

theorem rookPolynomial_taggedBoard_prefix {m n : ℕ} (hm : m ≤ n) (tag : Fin n → Bool) :
    rookPolynomial ((taggedBoard tag).filter (fun p => p.1.val < m ∧ p.2.val < m)) =
      rookPolynomial (taggedBoard (tag ∘ Fin.castLE hm)) := by
  rw [← taggedBoard_prefix_map hm tag, rookPolynomial_map]
  exact prefixCells_preserves_before hm

theorem earlierBoard_poly {n : ℕ} (w : Fin (n+1) → Bool) (k : Fin (n+2)) :
    rookPolynomial (earlierBoard w k) =
      rookPolynomial (taggedBoard ((snakeLayerOddTag w) ∘ Fin.castLE (Nat.succ_le_of_lt k.isLt))) := by
  unfold earlierBoard
  rw [snakeRookBoard_tagged]
  simpa only [Fin.le_iff_val_le_val, Nat.lt_succ_iff] using
    rookPolynomial_taggedBoard_prefix (Nat.succ_le_of_lt k.isLt) (snakeLayerOddTag w)

theorem earlierBoardStrict_poly {n : ℕ} (w : Fin (n+1) → Bool) (k : Fin (n+2)) :
    rookPolynomial (earlierBoardStrict w k) =
      rookPolynomial (taggedBoard ((snakeLayerOddTag w) ∘ Fin.castLE k.isLt.le)) := by
  unfold earlierBoardStrict
  rw [snakeRookBoard_tagged]
  exact rookPolynomial_taggedBoard_prefix k.isLt.le (snakeLayerOddTag w)

end SnakeOrderCounting

namespace SnakeOrderCounting

theorem taggedCell_complement {m : ℕ} (tag : Fin m → Bool) (p : Cell m) :
    taggedCell (fun i => !tag i) p ↔ taggedCell tag (p.2,p.1) := by
  unfold taggedCell
  simp only [Bool.not_eq_false', Bool.not_eq_true']
  exact and_comm

theorem rookPolynomial_complement_tagged {m : ℕ} (tag : Fin m → Bool) :
    rookPolynomial (taggedBoard (fun i => !tag i)) = rookPolynomial (taggedBoard tag) := by
  let E : Cell m ≃ Cell m := Equiv.prodComm (Fin m) (Fin m)
  have he (p q : Cell m) : CellBefore (E p) (E q) ↔ CellBefore p q := and_comm
  have hboard : (taggedBoard tag).map E.toEmbedding = taggedBoard (fun i => !tag i) := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,ha,hp⟩ := Finset.mem_map.mp hp
      subst p
      apply (mem_taggedBoard _ _).mpr
      exact (taggedCell_complement tag (E a)).mpr ((mem_taggedBoard _ _).mp ha)
    · intro hp
      apply Finset.mem_map.mpr
      refine ⟨E p, ?_, by cases p; rfl⟩
      exact (mem_taggedBoard _ _).mpr ((taggedCell_complement tag p).mp
        ((mem_taggedBoard _ _).mp hp))
  rw [← hboard]
  exact rookPolynomial_map _ E.toEmbedding he

theorem taggedCell_agrees_off_zero {m : ℕ} (tag tag' : Fin m → Bool)
    (h : ∀ i : Fin m, 0 < i.val → tag i = tag' i) (p : Cell m) :
    taggedCell tag p ↔ taggedCell tag' p := by
  constructor
  · intro hp
    exact ⟨fun j hj hle => (h j (Nat.zero_lt_of_lt hj)).symm.trans (hp.1 j hj hle),
      fun j hj hle => (h j (Nat.zero_lt_of_lt hj)).symm.trans (hp.2 j hj hle)⟩
  · intro hp
    exact ⟨fun j hj hle => (h j (Nat.zero_lt_of_lt hj)).trans (hp.1 j hj hle),
      fun j hj hle => (h j (Nat.zero_lt_of_lt hj)).trans (hp.2 j hj hle)⟩

theorem taggedBoard_agrees_off_zero {m : ℕ} (tag tag' : Fin m → Bool)
    (h : ∀ i : Fin m, 0 < i.val → tag i = tag' i) :
    taggedBoard tag = taggedBoard tag' := by
  ext p
  rw [mem_taggedBoard, mem_taggedBoard]
  exact taggedCell_agrees_off_zero tag tag' h p

theorem snakeRookPolynomial_complement {n : ℕ} (w : Fin (n+1) → Bool) :
    rookPolynomial (snakeRookBoard (fun i => !w i)) =
      rookPolynomial (snakeRookBoard w) := by
  rw [snakeRookBoard_tagged, snakeRookBoard_tagged]
  rw [taggedBoard_agrees_off_zero _
    (fun i => !(snakeLayerOddTag w i))]
  · exact rookPolynomial_complement_tagged _
  · intro i hi
    simp only [snakeLayerOddTag, dite_eq_left hi]

end SnakeOrderCounting

namespace SnakeOrderCounting

open scoped BigOperators
open Polynomial

def lowerTriangle (m : ℕ) : Finset (Cell m) :=
  Finset.univ.filter (fun p => p.2 ≤ p.1)

theorem lowerTriangle_corner_formula (n : ℕ) :
    rookPolynomial (lowerTriangle (n+1)) =
      (1+X) * rookPolynomial (laterTriangle (0 : Fin (n+1))) +
      X * ∑ p ∈ cornerColumn (0 : Fin (n+1)),
        rookPolynomial (afterCorner 0 p.1) := by
  let k : Fin (n+1) := 0
  let A : Finset (Cell (n+1)) := {(k,k)}
  let B := laterTriangle k
  let D := cornerColumn k
  have hboard : lowerTriangle (n+1) = (A ∪ B) ∪ D := by
    ext p
    rcases p with ⟨i,j⟩
    simp only [lowerTriangle, A, B, D, Finset.mem_union, laterTriangle, cornerColumn,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq]
    by_cases h : j = k
    · subst j
      rcases le_or_gt i k with hi | hi
      · have h0 : k ≤ i := Fin.zero_le _
        have he := hi.antisymm h0
        simp [he]
      · have h0 : k ≤ i := Fin.zero_le _
        simp [h0, hi]
    · have hpos : k < j := (Fin.zero_le j).lt_of_ne (Ne.symm h)
      simp [h,hpos]
  have hseparated : ∀ p ∈ A, ∀ q ∈ B, CellBefore p q := by
    intro p hp q hq
    have he : p = (k,k) := Finset.mem_singleton.mp hp
    have h := (Finset.mem_filter.mp hq).2
    subst p
    exact ⟨h.1.trans_le h.2,h.1⟩
  have hdis : Disjoint (A ∪ B) D := by
    apply Finset.disjoint_left.mpr
    intro p hp hpD
    obtain ⟨hr,hc⟩ := (Finset.mem_filter.mp hpD).2
    rcases Finset.mem_union.mp hp with hp | hp
    · have hp' : p = (k,k) := Finset.mem_singleton.mp hp
      subst p
      exact hr.false
    · exact (Finset.mem_filter.mp hp).2.1.ne hc.symm
  have hcol : ∀ p ∈ D, ∀ q ∈ D, p.2 = q.2 :=
    fun p hp q hq => (Finset.mem_filter.mp hp).2.2.trans (Finset.mem_filter.mp hq).2.2.symm
  have hcompatible (p : Cell (n+1)) (hp : p ∈ D) :
      compatibleBoard (A ∪ B) p = afterCorner k p.1 := by
    obtain ⟨hr,hc⟩ := (Finset.mem_filter.mp hp).2
    ext q
    rw [mem_compatibleBoard]
    simp only [Finset.mem_union, A, Finset.mem_singleton, afterCorner, Finset.mem_filter]
    constructor
    · rintro ⟨he | hB, horder⟩
      · subst q
        rcases horder with h | h
        · exact (h.2.ne hc).elim
        · exact (h.2.ne hc.symm).elim
      · rcases horder with h | h
        · exact ⟨hB,h.1⟩
        · exact ((Finset.mem_filter.mp hB).2.1.not_gt (hc ▸ h.2)).elim
    · exact fun ⟨hB,hq⟩ =>
        ⟨Or.inr hB, Or.inl ⟨hq, hc.symm ▸ (Finset.mem_filter.mp hB).2.1⟩⟩
  rw [hboard, rookPolynomial_add_incompatible_cells _ _ hdis hcol,
    rookPolynomial_union_of_separated _ _ hseparated]
  rw [show A = {(k,k)} from rfl, rookPolynomial_singleton]
  congr 1
  apply congrArg ((X : ℝ[X]) * ·)
  exact Finset.sum_congr rfl fun p hp => congrArg rookPolynomial (hcompatible p hp)

end SnakeOrderCounting

namespace SnakeOrderCounting

open scoped BigOperators

def suffixIndex {m : ℕ} (k : Fin m) : Fin (m-k.val) ↪ Fin m where
  toFun i := ⟨k.val+i.val, by have hi := i.isLt; have hk := k.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change k.val+i.val = k.val+j.val at hv
    omega

def suffixCells {m : ℕ} (k : Fin m) : Cell (m-k.val) ↪ Cell m :=
  (suffixIndex k).prodMap (suffixIndex k)

def suffixZero {m : ℕ} (k : Fin m) : Fin (m-k.val) :=
  ⟨0, by have := k.isLt; omega⟩

theorem suffixIndex_zero {m : ℕ} (k : Fin m) : suffixIndex k (suffixZero k) = k := by
  apply Fin.ext
  change k.val + 0 = k.val
  exact Nat.add_zero _

theorem suffixIndex_lt_iff {m : ℕ} (k : Fin m) (i j : Fin (m-k.val)) :
    suffixIndex k i < suffixIndex k j ↔ i < j := by
  change k.val+i.val < k.val+j.val ↔ i.val < j.val
  omega

theorem suffixIndex_le_iff {m : ℕ} (k : Fin m) (i j : Fin (m-k.val)) :
    suffixIndex k i ≤ suffixIndex k j ↔ i ≤ j := by
  change k.val+i.val ≤ k.val+j.val ↔ i.val ≤ j.val
  omega

theorem suffixCells_preserves_before {m : ℕ} (k : Fin m) (p q : Cell (m-k.val)) :
    CellBefore (suffixCells k p) (suffixCells k q) ↔ CellBefore p q := by
  change (suffixIndex k p.1 < suffixIndex k q.1 ∧ suffixIndex k p.2 < suffixIndex k q.2) ↔ _
  rw [suffixIndex_lt_iff, suffixIndex_lt_iff]
  rfl

theorem map_suffix_filtered {m : ℕ} (k : Fin m) (P : Cell m → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun p => P (suffixCells k p))).map (suffixCells k) =
      Finset.univ.filter (fun p => (k ≤ p.1 ∧ k ≤ p.2) ∧ P p) := by
  ext p
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, (Finset.mem_filter.mp hq).2⟩
    · change k.val ≤ k.val+q.1.val
      omega
    · change k.val ≤ k.val+q.2.val
      omega
  · intro hp
    obtain ⟨_,⟨h₁,h₂⟩,hP⟩ := Finset.mem_filter.mp hp
    let q : Cell (m-k.val) :=
      (⟨p.1.val-k.val, by have hp := p.1.isLt; have hk := k.isLt; omega⟩,
       ⟨p.2.val-k.val, by have hp := p.2.isLt; have hk := k.isLt; omega⟩)
    have heq : suffixCells k q = p := by
      apply Prod.ext <;> apply Fin.ext
      · have hl : k.val ≤ p.1.val := h₁
        change k.val+(p.1.val-k.val) = p.1.val
        omega
      · have hl : k.val ≤ p.2.val := h₂
        change k.val+(p.2.val-k.val) = p.2.val
        omega
    exact Finset.mem_map.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hP⟩,heq⟩

theorem laterTriangle_suffix {m : ℕ} (k : Fin m) :
    (laterTriangle (suffixZero k)).map (suffixCells k) = laterTriangle k := by
  unfold laterTriangle
  have hm := map_suffix_filtered k (fun p => k < p.2 ∧ p.2 ≤ p.1)
  have hin : Finset.univ.filter (fun p : Cell (m-k.val) =>
      suffixZero k < p.2 ∧ p.2 ≤ p.1) =
      Finset.univ.filter (fun p : Cell (m-k.val) =>
        k < (suffixCells k p).2 ∧ (suffixCells k p).2 ≤ (suffixCells k p).1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ k < suffixIndex k p.2 ∧ suffixIndex k p.2 ≤ suffixIndex k p.1
    have hh := suffixIndex_lt_iff k (suffixZero k) p.2
    rw [suffixIndex_zero k] at hh
    rw [hh, suffixIndex_le_iff]
  rw [hin, hm]
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨⟨h.1.le.trans h.2,h.1.le⟩,h⟩⟩

theorem cornerColumn_suffix {m : ℕ} (k : Fin m) :
    (cornerColumn (suffixZero k)).map (suffixCells k) = cornerColumn k := by
  unfold cornerColumn
  have hm := map_suffix_filtered k (fun p => k < p.1 ∧ p.2 = k)
  have hin : Finset.univ.filter (fun p : Cell (m-k.val) =>
      suffixZero k < p.1 ∧ p.2 = suffixZero k) =
      Finset.univ.filter (fun p : Cell (m-k.val) =>
        k < (suffixCells k p).1 ∧ (suffixCells k p).2 = k) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ k < suffixIndex k p.1 ∧ suffixIndex k p.2 = k
    have hh := suffixIndex_lt_iff k (suffixZero k) p.1
    rw [suffixIndex_zero k] at hh
    have he := (suffixIndex k).injective.eq_iff (a := p.2) (b := suffixZero k)
    rw [suffixIndex_zero k] at he
    rw [hh, he]
  rw [hin, hm]
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨⟨h.1.le,h.2.ge⟩,h⟩⟩

theorem afterCorner_suffix {m : ℕ} (k : Fin m) (i : Fin (m-k.val)) :
    (afterCorner (suffixZero k) i).map (suffixCells k) = afterCorner k (suffixIndex k i) := by
  unfold afterCorner
  rw [← laterTriangle_suffix k]
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hQ,hlt⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_map.mpr ⟨q,hQ,rfl⟩,(suffixIndex_lt_iff k i q.1).mpr hlt⟩
  · intro hp
    obtain ⟨hP,hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨q,hQ,rfl⟩ := Finset.mem_map.mp hP
    exact Finset.mem_map.mpr
      ⟨q,Finset.mem_filter.mpr ⟨hQ,(suffixIndex_lt_iff k i q.1).mp hlt⟩,rfl⟩

theorem final_corner_sum_suffix {m : ℕ} (k : Fin m) :
    (∑ p ∈ cornerColumn k, rookPolynomial (afterCorner k p.1)) =
      ∑ p ∈ cornerColumn (suffixZero k), rookPolynomial (afterCorner (suffixZero k) p.1) := by
  rw [← cornerColumn_suffix k, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  change rookPolynomial (afterCorner k (suffixIndex k p.1)) = _
  rw [← afterCorner_suffix k, rookPolynomial_map]
  exact suffixCells_preserves_before k

end SnakeOrderCounting

namespace SnakeOrderCounting

open scoped BigOperators

def succCells (n : ℕ) : Cell n ↪ Cell (n+1) :=
  ⟨fun p => (p.1.succ,p.2.succ), fun _ _ h => Prod.ext
    (Fin.succ_injective _ (congrArg Prod.fst h))
    (Fin.succ_injective _ (congrArg Prod.snd h))⟩

theorem laterTriangle_zero_map (n : ℕ) :
    (lowerTriangle n).map (succCells n) = laterTriangle (0 : Fin (n+1)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    have hl := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos _, Fin.succ_le_succ_iff.mpr hl⟩
  · intro hp
    obtain ⟨_,hj,hji⟩ := Finset.mem_filter.mp hp
    have hi := hj.trans_le hji
    rcases Fin.eq_zero_or_eq_succ p.1 with h0 | ⟨i,hiEq⟩
    · exact (hi.ne' h0).elim
    rcases Fin.eq_zero_or_eq_succ p.2 with h0 | ⟨j,hjEq⟩
    · exact (hj.ne' h0).elim
    have he : succCells n (i,j) = p := Prod.ext hiEq.symm hjEq.symm
    exact Finset.mem_map.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.succ_le_succ_iff.mp (hiEq ▸ hjEq ▸ hji)⟩, he⟩

theorem laterTriangle_zero_poly (n : ℕ) :
    rookPolynomial (laterTriangle (0 : Fin (n+1))) = rookPolynomial (lowerTriangle n) := by
  rw [← laterTriangle_zero_map]
  apply rookPolynomial_map
  intro p q
  change (p.1.succ < q.1.succ ∧ p.2.succ < q.2.succ) ↔ (p.1 < q.1 ∧ p.2 < q.2)
  rw [Fin.succ_lt_succ_iff, Fin.succ_lt_succ_iff]

noncomputable def cornerContribution {m : ℕ} (k : Fin m) : ℝ[X] :=
  ∑ p ∈ cornerColumn k, rookPolynomial (afterCorner k p.1)

end SnakeOrderCounting
