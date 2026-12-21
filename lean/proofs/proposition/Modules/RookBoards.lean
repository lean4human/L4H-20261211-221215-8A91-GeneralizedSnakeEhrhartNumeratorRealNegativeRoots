import SnakeDescents

open scoped BigOperators
open Polynomial

namespace SnakeOrderCounting

abbrev Cell (m : ℕ) := Fin m × Fin m

def CellBefore {m : ℕ} (p q : Cell m) : Prop := p.1 < q.1 ∧ p.2 < q.2

abbrev IncreasingRooks {m : ℕ} (board : Finset (Cell m)) :=
  {s : Finset (Cell m) // s ⊆ board ∧
    ∀ p ∈ s, ∀ q ∈ s, p ≠ q → CellBefore p q ∨ CellBefore q p}

instance {m : ℕ} (board : Finset (Cell m)) : Finite (IncreasingRooks board) :=
  inferInstanceAs (Finite {_s : Finset (Cell m) // _})

noncomputable instance {m : ℕ} (board : Finset (Cell m)) : Fintype (IncreasingRooks board) :=
  Fintype.ofFinite _

noncomputable def rookPolynomial {m : ℕ} (board : Finset (Cell m)) : ℝ[X] :=
  ∑ s : IncreasingRooks board, X ^ s.val.card

def restrictRooks {m : ℕ} {board target : Finset (Cell m)} (s : IncreasingRooks board) :
    IncreasingRooks target :=
  ⟨s.val ∩ target, Finset.inter_subset_right, by
    intro p hp q hq hne
    exact s.property.2 p (Finset.mem_inter.mp hp).1 q (Finset.mem_inter.mp hq).1 hne⟩

def splitRooks {m : ℕ} (A B : Finset (Cell m))
    (hAB : ∀ p ∈ A, ∀ q ∈ B, CellBefore p q) :
    IncreasingRooks (A ∪ B) ≃ IncreasingRooks A × IncreasingRooks B where
  toFun s := ⟨restrictRooks s, restrictRooks s⟩
  invFun := fun ⟨a,b⟩ => ⟨a.val ∪ b.val, Finset.union_subset_union a.property.1 b.property.1, by
    intro p hp q hq hne
    rcases Finset.mem_union.mp hp with hpa | hpb <;>
      rcases Finset.mem_union.mp hq with hqa | hqb
    · exact a.property.2 p hpa q hqa hne
    · exact Or.inl (hAB p (a.property.1 hpa) q (b.property.1 hqb))
    · exact Or.inr (hAB q (a.property.1 hqa) p (b.property.1 hpb))
    · exact b.property.2 p hpb q hqb hne⟩
  left_inv s := by
    apply Subtype.ext
    change (s.val ∩ A) ∪ (s.val ∩ B) = s.val
    ext p
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h <;> exact (Finset.mem_inter.mp h).1
    · intro h
      rcases Finset.mem_union.mp (s.property.1 h) with hA | hB
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h,hA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h,hB⟩)
  right_inv := by
    rintro ⟨a,b⟩
    have hd : Disjoint A B := Finset.disjoint_left.mpr
      fun p hA hB => (hAB p hA p hB).1.false
    apply Prod.ext <;> apply Subtype.ext
    · change (a.val ∪ b.val) ∩ A = a.val
      ext p
      constructor
      · intro h
        obtain ⟨hab,hA⟩ := Finset.mem_inter.mp h
        rcases Finset.mem_union.mp hab with ha | hb
        · exact ha
        · exact (Finset.disjoint_left.mp hd hA (b.property.1 hb)).elim
      · intro h
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h, a.property.1 h⟩
    · change (a.val ∪ b.val) ∩ B = b.val
      ext p
      constructor
      · intro h
        obtain ⟨hab,hB⟩ := Finset.mem_inter.mp h
        rcases Finset.mem_union.mp hab with ha | hb
        · exact (Finset.disjoint_left.mp hd (a.property.1 ha) hB).elim
        · exact hb
      · intro h
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h, b.property.1 h⟩

theorem rookPolynomial_union_of_separated {m : ℕ} (A B : Finset (Cell m))
    (hAB : ∀ p ∈ A, ∀ q ∈ B, CellBefore p q) :
    rookPolynomial (A ∪ B) = rookPolynomial A * rookPolynomial B := by
  classical
  have hd : Disjoint A B := Finset.disjoint_left.mpr
    fun p hA hB => (hAB p hA p hB).1.false
  unfold rookPolynomial
  rw [Finset.sum_mul_sum]
  let weight (pair : IncreasingRooks A × IncreasingRooks B) : ℝ[X] :=
    X ^ pair.1.val.card * X ^ pair.2.val.card
  have hprod := Fintype.sum_prod_type weight
  change _ = ∑ a, ∑ b, weight (a,b)
  rw [← hprod]
  let e := splitRooks A B hAB
  rw [← e.sum_comp weight]
  apply Finset.sum_congr rfl
  intro s _
  symm
  change X ^ (s.val ∩ A).card * X ^ (s.val ∩ B).card = X ^ s.val.card
  rw [← pow_add]
  congr 1
  have hDisjoint : Disjoint (s.val ∩ A) (s.val ∩ B) :=
    hd.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint hDisjoint]
  exact congrArg Finset.card (congrArg Subtype.val ((splitRooks A B hAB).left_inv s))

end SnakeOrderCounting

namespace SnakeOrderCounting

open Polynomial

noncomputable def compatibleBoard {m : ℕ} (B : Finset (Cell m)) (p : Cell m) : Finset (Cell m) := by
  classical
  exact B.filter (fun q => CellBefore p q ∨ CellBefore q p)

theorem mem_compatibleBoard {m : ℕ} (B : Finset (Cell m)) (p q : Cell m) :
    q ∈ compatibleBoard B p ↔ q ∈ B ∧ (CellBefore p q ∨ CellBefore q p) := by
  simp [compatibleBoard]

def omitNewCell {m : ℕ} {B : Finset (Cell m)} {p : Cell m}
    (s : IncreasingRooks (insert p B)) (h : p ∉ s.val) : IncreasingRooks B :=
  ⟨s.val, fun _ hq => (Finset.mem_insert.mp (s.property.1 hq)).resolve_left
    (fun he => h (he ▸ hq)), s.property.2⟩

def removeNewCell {m : ℕ} {B : Finset (Cell m)} {p : Cell m}
    (s : IncreasingRooks (insert p B)) (h : p ∈ s.val) :
    IncreasingRooks (compatibleBoard B p) :=
  ⟨s.val.erase p, by
    intro q hq
    have ⟨hne, hs⟩ := Finset.mem_erase.mp hq
    exact (mem_compatibleBoard B p q).mpr
      ⟨(Finset.mem_insert.mp (s.property.1 hs)).resolve_left hne,
        s.property.2 p h q hs hne.symm⟩,
    fun p hp q hq => s.property.2 p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq)⟩

def addNewCell {m : ℕ} {B : Finset (Cell m)} {p : Cell m}
    (s : IncreasingRooks (compatibleBoard B p)) : IncreasingRooks (insert p B) :=
  ⟨insert p s.val, by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((mem_compatibleBoard B p q).mp (s.property.1 hq)).1,
    by
      intro q hq r hr hne
      rcases Finset.mem_insert.mp hq with rfl | hq <;>
        rcases Finset.mem_insert.mp hr with he | hr
      · exact (hne he.symm).elim
      · exact ((mem_compatibleBoard B q r).mp (s.property.1 hr)).2
      · subst r
        exact ((mem_compatibleBoard B p q).mp (s.property.1 hq)).2.symm
      · exact s.property.2 q hq r hr hne⟩

def includeOldRooks {m : ℕ} {B : Finset (Cell m)} {p : Cell m}
    (s : IncreasingRooks B) : IncreasingRooks (insert p B) :=
  ⟨s.val, fun _ hq => Finset.mem_insert_of_mem (s.property.1 hq), s.property.2⟩

noncomputable def splitByNewCell {m : ℕ} (B : Finset (Cell m)) (p : Cell m) (hp : p ∉ B) :
    IncreasingRooks (insert p B) ≃ IncreasingRooks B ⊕ IncreasingRooks (compatibleBoard B p) where
  toFun s := if h : p ∈ s.val then Sum.inr (removeNewCell s h) else Sum.inl (omitNewCell s h)
  invFun := Sum.elim (includeOldRooks (p := p)) (addNewCell (p := p))
  left_inv s := by
    by_cases h : p ∈ s.val
    · simp only [dite_eq_left h, Sum.elim_inr]
      exact Subtype.ext (Finset.insert_erase h)
    · simp only [dite_eq_right h, Sum.elim_inl]
      exact Subtype.ext rfl
  right_inv s := by
    cases s with
    | inl s =>
      have h : p ∉ (includeOldRooks (p := p) s).val := fun hm => hp (s.property.1 hm)
      change (if h : p ∈ (includeOldRooks (p := p) s).val then
        Sum.inr (removeNewCell (includeOldRooks (p := p) s) h) else
        Sum.inl (omitNewCell (includeOldRooks (p := p) s) h)) = Sum.inl s
      rw [dite_eq_right h]
      rfl
    | inr s =>
      have h : p ∈ (addNewCell (p := p) s).val := Finset.mem_insert_self _ _
      change (if h : p ∈ (addNewCell (p := p) s).val then
        Sum.inr (removeNewCell (addNewCell (p := p) s) h) else
        Sum.inl (omitNewCell (addNewCell (p := p) s) h)) = Sum.inr s
      rw [dite_eq_left h]
      apply congrArg Sum.inr
      apply Subtype.ext
      change (insert p s.val).erase p = s.val
      exact Finset.erase_insert (fun hm => hp ((mem_compatibleBoard B p p).mp (s.property.1 hm)).1)

theorem rookPolynomial_insert {m : ℕ} (B : Finset (Cell m)) (p : Cell m) (hp : p ∉ B) :
    rookPolynomial (insert p B) = rookPolynomial B + X * rookPolynomial (compatibleBoard B p) := by
  classical
  let e := splitByNewCell B p hp
  let weight (s : IncreasingRooks B ⊕ IncreasingRooks (compatibleBoard B p)) : ℝ[X] :=
    X ^ (e.symm s).val.card
  unfold rookPolynomial
  have hequiv := e.symm.sum_comp (fun s : IncreasingRooks (insert p B) => (X : ℝ[X]) ^ s.val.card)
  change ∑ s, weight s = _ at hequiv
  rw [← hequiv, Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  change (X : ℝ[X]) ^ (insert p s.val).card = X * X ^ s.val.card
  rw [Finset.card_insert_of_notMem
    (fun hm => hp ((mem_compatibleBoard B p p).mp (s.property.1 hm)).1), pow_succ']

end SnakeOrderCounting

namespace SnakeOrderCounting

open Polynomial

theorem compatibleBoard_union_of_incompatible {m : ℕ}
    (A B : Finset (Cell m)) (p : Cell m)
    (h : ∀ q ∈ B, ¬ (CellBefore p q ∨ CellBefore q p)) :
    compatibleBoard (A ∪ B) p = compatibleBoard A p := by
  ext q
  rw [mem_compatibleBoard, mem_compatibleBoard, Finset.mem_union]
  constructor
  · rintro ⟨hA | hB, hc⟩
    · exact ⟨hA,hc⟩
    · exact (h q hB hc).elim
  · exact fun ⟨ha,hc⟩ => ⟨Or.inl ha,hc⟩

theorem rookPolynomial_add_incompatible_cells {m : ℕ}
    (base extra : Finset (Cell m)) (disjoint : Disjoint base extra)
    (sameColumn : ∀ p ∈ extra, ∀ q ∈ extra, p.2 = q.2) :
    rookPolynomial (base ∪ extra) =
      rookPolynomial base + X * ∑ p ∈ extra, rookPolynomial (compatibleBoard base p) := by
  classical
  induction extra using Finset.induction_on with
  | empty => simp
  | @insert p extra hpe ih =>
    have hpb : p ∉ base := by
      intro h
      exact (Finset.disjoint_left.mp disjoint) h (Finset.mem_insert_self _ _)
    have hdis : Disjoint base extra :=
      disjoint.mono Finset.Subset.rfl (Finset.subset_insert p extra)
    have hcol : ∀ q ∈ extra, ∀ r ∈ extra, q.2 = r.2 :=
      fun q hq r hr => sameColumn q (Finset.mem_insert_of_mem hq) r (Finset.mem_insert_of_mem hr)
    have hc : compatibleBoard (base ∪ extra) p = compatibleBoard base p := by
      apply compatibleBoard_union_of_incompatible
      intro q hq hcomp
      have he := sameColumn p (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq)
      rcases hcomp with h | h
      · exact h.2.ne he
      · exact h.2.ne he.symm
    rw [Finset.union_insert, rookPolynomial_insert _ _ (by
      intro h
      exact (Finset.mem_union.mp h).elim hpb hpe), ih hdis hcol, hc, Finset.sum_insert hpe]
    ring

end SnakeOrderCounting

namespace SnakeOrderCounting

noncomputable def rookMapEquiv {m n : ℕ} (B : Finset (Cell m)) (e : Cell m ↪ Cell n)
    (he : ∀ p q, CellBefore (e p) (e q) ↔ CellBefore p q) :
    IncreasingRooks B ≃ IncreasingRooks (B.map e) where
  toFun s := ⟨s.val.map e, Finset.map_subset_map.mpr s.property.1, by
    intro p hp q hq hne
    obtain ⟨a, ha, hpa⟩ := Finset.mem_map.mp hp
    obtain ⟨b, hb, hqb⟩ := Finset.mem_map.mp hq
    subst p
    subst q
    rcases s.property.2 a ha b hb (fun h => hne (congrArg e h)) with h | h
    · exact Or.inl ((he a b).mpr h)
    · exact Or.inr ((he b a).mpr h)⟩
  invFun s := ⟨s.val.preimage e e.injective.injOn, Finset.preimage_subset s.property.1, by
    intro p hp q hq hne
    rcases s.property.2 (e p) (Finset.mem_preimage.mp hp) (e q)
        (Finset.mem_preimage.mp hq) (fun h => hne (e.injective h)) with h | h
    · exact Or.inl ((he p q).mp h)
    · exact Or.inr ((he q p).mp h)⟩
  left_inv s := Subtype.ext (Finset.preimage_map e s.val)
  right_inv s := by
    apply Subtype.ext
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
      exact (Finset.mem_preimage (hf := e.injective.injOn)).mp hq
    · intro hp
      obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp (s.property.1 hp)
      exact Finset.mem_map.mpr ⟨q,(Finset.mem_preimage (hf := e.injective.injOn)).mpr hp,rfl⟩

theorem rookPolynomial_map {m n : ℕ} (B : Finset (Cell m)) (e : Cell m ↪ Cell n)
    (he : ∀ p q, CellBefore (e p) (e q) ↔ CellBefore p q) :
    rookPolynomial (B.map e) = rookPolynomial B := by
  unfold rookPolynomial
  let E := rookMapEquiv B e he
  rw [← E.sum_comp]
  apply Finset.sum_congr rfl
  intro s _
  change (Polynomial.X : ℝ[X]) ^ (s.val.map e).card = Polynomial.X ^ s.val.card
  rw [Finset.card_map]

end SnakeOrderCounting

namespace SnakeOrderCounting

open Polynomial

theorem rookPolynomial_empty {m : ℕ} : rookPolynomial (∅ : Finset (Cell m)) = 1 := by
  let zeroRooks : IncreasingRooks (∅ : Finset (Cell m)) :=
    ⟨∅, Finset.Subset.rfl, by simp⟩
  have : Unique (IncreasingRooks (∅ : Finset (Cell m))) :=
    ⟨⟨zeroRooks⟩,fun s => Subtype.ext (Finset.subset_empty.mp s.property.1)⟩
  unfold rookPolynomial
  rw [Fintype.sum_unique]
  have h : (default : IncreasingRooks (∅ : Finset (Cell m))).val = ∅ :=
    Finset.subset_empty.mp (default : IncreasingRooks (∅ : Finset (Cell m))).property.1
  simp [h]

theorem rookPolynomial_singleton {m : ℕ} (p : Cell m) :
    rookPolynomial {p} = 1+X := by
  change rookPolynomial (insert p ∅) = _
  rw [rookPolynomial_insert _ _ (by simp), rookPolynomial_empty]
  have h : compatibleBoard (∅ : Finset (Cell m)) p = ∅ := by
    ext q
    simp [mem_compatibleBoard]
  rw [h, rookPolynomial_empty, mul_one]

end SnakeOrderCounting
