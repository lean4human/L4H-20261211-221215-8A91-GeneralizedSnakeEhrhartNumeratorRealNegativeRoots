import DescentFibers

open SnakeOrderCounting

namespace RookReflection

def entry {k m : ℕ} (a : StrictTuple k m) (i : ℕ) : ℕ :=
  if h : i < k then (a.val ⟨i,h⟩).val else m

theorem entry_in_range {k m : ℕ} (a : StrictTuple k m) {i : ℕ} (hi : i < k) :
    entry a i < m := by
  rw [entry, dite_eq_left hi]
  exact (a.val ⟨i, hi⟩).isLt

theorem entry_lt_entry {k m : ℕ} (a : StrictTuple k m) {i j : ℕ} (hij : i < j)
    (hj : j < k) : entry a i < entry a j := by
  rw [entry, entry, dite_eq_left (hij.trans hj), dite_eq_left hj]
  exact a.property hij

def tupleOfEntries {k m : ℕ} (f : ℕ → ℕ) (hb : ∀ i < k, f i < m)
    (hs : ∀ i, i + 1 < k → f i < f (i + 1)) : StrictTuple k m :=
  ⟨fun i => ⟨f i.val, hb _ i.isLt⟩, by
    cases k with
    | zero => exact (fun i => Fin.elim0 i)
    | succ k =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact hs _ i.succ.isLt⟩

theorem entry_tupleOfEntries {k m : ℕ} (f : ℕ → ℕ) (hb : ∀ i < k, f i < m)
    (hs : ∀ i, i + 1 < k → f i < f (i + 1)) {i : ℕ} (hi : i < k) :
    entry (tupleOfEntries f hb hs) i = f i := by
  rw [entry, dite_eq_left hi]
  rfl

theorem tuple_eq_of_entry_eq {k m : ℕ} {a b : StrictTuple k m}
    (h : ∀ i < k, entry a i = entry b i) : a = b := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  have he := h i.val i.isLt
  rwa [entry, entry, dite_eq_left i.isLt, dite_eq_left i.isLt] at he

noncomputable def firstIndex {k : ℕ} (P : Fin k → Prop) (h : ∃ i, P i) : Fin k := by
  classical
  exact (Finset.univ.filter P).min' (by
    obtain ⟨i,hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)

theorem firstIndex_holds {k : ℕ} (P : Fin k → Prop) (h : ∃ i, P i) :
    P (firstIndex P h) := by
  classical
  unfold firstIndex
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem firstIndex_min {k : ℕ} (P : Fin k → Prop) (h : ∃ i, P i)
    (i : Fin k) (hi : P i) : firstIndex P h ≤ i := by
  classical
  unfold firstIndex
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

theorem firstIndex_before {k : ℕ} (P : Fin k → Prop) (h : ∃ i, P i)
    (i : Fin k) (hi : i < firstIndex P h) : ¬ P i :=
  fun hp => (not_le_of_gt hi) (firstIndex_min P h i hp)

theorem firstIndex_eq {k : ℕ} (P : Fin k → Prop) (h : ∃ i, P i)
    (i : Fin k) (hp : P i) (hfirst : ∀ j < i, ¬ P j) : firstIndex P h = i :=
  le_antisymm (firstIndex_min P h i hp)
    (le_of_not_gt fun hg => hfirst _ hg (firstIndex_holds P h))

def BadTuplePair (k m : ℕ) :=
  {p : StrictTuple (k + 1) m × StrictTuple (k + 1) m //
    ∃ i : Fin (k + 1), entry p.2 i.val < entry p.1 i.val}

noncomputable def badPivot {k m : ℕ} (p : BadTuplePair k m) : Fin (k + 1) :=
  firstIndex _ p.property

theorem badPivot_lt {k m : ℕ} (p : BadTuplePair k m) :
    entry p.val.2 (badPivot p).val < entry p.val.1 (badPivot p).val :=
  firstIndex_holds _ p.property

theorem badPivot_before {k m : ℕ} (p : BadTuplePair k m) (i : ℕ) (h : i < (badPivot p).val) :
    entry p.val.1 i ≤ entry p.val.2 i :=
  le_of_not_gt (firstIndex_before _ p.property ⟨i,h.trans (badPivot p).isLt⟩ h)

def reflectLongEntries {k m : ℕ} (p : BadTuplePair k m) (pivot i : ℕ) : ℕ :=
  if i ≤ pivot then entry p.val.2 i else entry p.val.1 (i - 1)

def reflectShortEntries {k m : ℕ} (p : BadTuplePair k m) (pivot i : ℕ) : ℕ :=
  if i < pivot then entry p.val.1 i else entry p.val.2 (i + 1)

noncomputable def reflectLong {k m : ℕ} (p : BadTuplePair k m) : StrictTuple (k + 2) m :=
  let t := (badPivot p).val
  tupleOfEntries (reflectLongEntries p t) (by
    intro i hi
    have h := (badPivot p).isLt
    unfold reflectLongEntries
    split
    · exact entry_in_range _ (by omega)
    · exact entry_in_range _ (by omega)) (by
    intro i hi
    have h := (badPivot p).isLt
    unfold reflectLongEntries
    by_cases hlt : i < t
    · rw [ite_eq_left hlt.le, ite_eq_left (by omega : i + 1 ≤ t)]
      exact entry_lt_entry _ (by omega) (by omega)
    · by_cases he : i = t
      · subst i
        rw [ite_eq_left le_rfl, ite_eq_right (by omega : ¬ t + 1 ≤ t), Nat.add_sub_cancel]
        exact badPivot_lt p
      · rw [ite_eq_right (by omega : ¬ i ≤ t), ite_eq_right (by omega : ¬ i + 1 ≤ t)]
        exact entry_lt_entry _ (by omega) (by omega))

noncomputable def reflectShort {k m : ℕ} (p : BadTuplePair k m) : StrictTuple k m :=
  let t := (badPivot p).val
  tupleOfEntries (reflectShortEntries p t) (by
    intro i hi
    unfold reflectShortEntries
    split
    · exact entry_in_range _ (by omega)
    · exact entry_in_range _ (by omega)) (by
    intro i hi
    unfold reflectShortEntries
    by_cases hlt : i + 1 < t
    · rw [ite_eq_left (by omega : i < t), ite_eq_left hlt]
      exact entry_lt_entry _ (by omega) (by omega)
    · by_cases hb : i < t
      · rw [ite_eq_left hb, ite_eq_right hlt]
        exact (badPivot_before p i hb).trans_lt (entry_lt_entry _ (by omega) (by omega))
      · rw [ite_eq_right hb, ite_eq_right hlt]
        exact entry_lt_entry _ (by omega) (by omega))

theorem reflectLong_at {k m : ℕ} (p : BadTuplePair k m) {i : ℕ} (hi : i < k + 2) :
    entry (reflectLong p) i = reflectLongEntries p (badPivot p).val i := by
  unfold reflectLong
  rw [entry_tupleOfEntries _ _ _ hi]

theorem reflectShort_at {k m : ℕ} (p : BadTuplePair k m) {i : ℕ} (hi : i < k) :
    entry (reflectShort p) i = reflectShortEntries p (badPivot p).val i := by
  unfold reflectShort
  rw [entry_tupleOfEntries _ _ _ hi]


theorem long_short_has_pivot {k m : ℕ} (p : StrictTuple (k + 2) m × StrictTuple k m) :
    ∃ i : Fin (k + 1), entry p.1 i.val < entry p.2 i.val := by
  refine ⟨Fin.last k, ?_⟩
  change entry p.1 k < entry p.2 k
  have h : entry p.2 k = m := by
    unfold entry
    rw [dite_eq_right (Nat.lt_irrefl _)]
  rw [h]
  exact entry_in_range _ (by omega)

noncomputable def returnPivot {k m : ℕ}
    (p : StrictTuple (k + 2) m × StrictTuple k m) : Fin (k + 1) :=
  firstIndex _ (long_short_has_pivot p)

theorem returnPivot_lt {k m : ℕ} (p : StrictTuple (k + 2) m × StrictTuple k m) :
    entry p.1 (returnPivot p).val < entry p.2 (returnPivot p).val :=
  firstIndex_holds _ (long_short_has_pivot p)

theorem returnPivot_before {k m : ℕ} (p : StrictTuple (k + 2) m × StrictTuple k m)
    (i : ℕ) (h : i < (returnPivot p).val) :
    entry p.2 i ≤ entry p.1 i :=
  le_of_not_gt (firstIndex_before _ (long_short_has_pivot p)
    ⟨i,h.trans (returnPivot p).isLt⟩ h)

def returnLeftEntries {k m : ℕ} (p : StrictTuple (k + 2) m × StrictTuple k m)
    (pivot i : ℕ) : ℕ :=
  if i < pivot then entry p.2 i else entry p.1 (i + 1)

def returnRightEntries {k m : ℕ} (p : StrictTuple (k + 2) m × StrictTuple k m)
    (pivot i : ℕ) : ℕ :=
  if i ≤ pivot then entry p.1 i else entry p.2 (i - 1)

noncomputable def returnLeft {k m : ℕ} (p : StrictTuple (k + 2) m × StrictTuple k m) :
    StrictTuple (k + 1) m :=
  let t := (returnPivot p).val
  tupleOfEntries (returnLeftEntries p t) (by
    intro i hi
    have h := (returnPivot p).isLt
    unfold returnLeftEntries
    split
    · exact entry_in_range _ (by omega)
    · exact entry_in_range _ (by omega)) (by
    intro i hi
    unfold returnLeftEntries
    by_cases hlt : i + 1 < t
    · rw [ite_eq_left (by omega : i < t), ite_eq_left hlt]
      exact entry_lt_entry _ (by omega) (by omega)
    · by_cases hb : i < t
      · rw [ite_eq_left hb, ite_eq_right hlt]
        exact (returnPivot_before p i hb).trans_lt (entry_lt_entry _ (by omega) (by omega))
      · rw [ite_eq_right hb, ite_eq_right hlt]
        exact entry_lt_entry _ (by omega) (by omega))

noncomputable def returnRight {k m : ℕ} (p : StrictTuple (k + 2) m × StrictTuple k m) :
    StrictTuple (k + 1) m :=
  let t := (returnPivot p).val
  tupleOfEntries (returnRightEntries p t) (by
    intro i hi
    unfold returnRightEntries
    split
    · exact entry_in_range _ (by omega)
    · exact entry_in_range _ (by omega)) (by
    intro i hi
    unfold returnRightEntries
    by_cases hlt : i < t
    · rw [ite_eq_left hlt.le, ite_eq_left (by omega : i + 1 ≤ t)]
      exact entry_lt_entry _ (by omega) (by omega)
    · by_cases he : i = t
      · subst i
        rw [ite_eq_left le_rfl, ite_eq_right (by omega : ¬ t + 1 ≤ t), Nat.add_sub_cancel]
        exact returnPivot_lt p
      · rw [ite_eq_right (by omega : ¬ i ≤ t), ite_eq_right (by omega : ¬ i + 1 ≤ t)]
        exact entry_lt_entry _ (by omega) (by omega))

theorem returnLeft_at {k m : ℕ} (p : StrictTuple (k + 2) m × StrictTuple k m)
    {i : ℕ} (hi : i < k + 1) :
    entry (returnLeft p) i = returnLeftEntries p (returnPivot p).val i := by
  unfold returnLeft
  rw [entry_tupleOfEntries _ _ _ hi]

theorem returnRight_at {k m : ℕ} (p : StrictTuple (k + 2) m × StrictTuple k m)
    {i : ℕ} (hi : i < k + 1) :
    entry (returnRight p) i = returnRightEntries p (returnPivot p).val i := by
  unfold returnRight
  rw [entry_tupleOfEntries _ _ _ hi]

noncomputable def returnBad {k m : ℕ} (p : StrictTuple (k + 2) m × StrictTuple k m) :
    BadTuplePair k m :=
  ⟨(returnLeft p, returnRight p), returnPivot p, by
    let t := returnPivot p
    rw [returnLeft_at p t.isLt, returnRight_at p t.isLt, returnLeftEntries, returnRightEntries,
      ite_eq_right (Nat.lt_irrefl _), ite_eq_left le_rfl]
    exact entry_lt_entry _ (Nat.lt_succ_self _) (by have := t.isLt; omega)⟩


noncomputable def reflectPair {k m : ℕ} (p : BadTuplePair k m) :
    StrictTuple (k + 2) m × StrictTuple k m :=
  (reflectLong p, reflectShort p)

theorem badPivot_return {k m : ℕ} (q : StrictTuple (k + 2) m × StrictTuple k m) :
    badPivot (returnBad q) = returnPivot q := by
  apply firstIndex_eq
  · let t := returnPivot q
    change entry (returnRight q) t.val < entry (returnLeft q) t.val
    rw [returnRight_at q t.isLt, returnLeft_at q t.isLt, returnRightEntries, returnLeftEntries,
      ite_eq_left le_rfl, ite_eq_right (Nat.lt_irrefl _)]
    exact entry_lt_entry _ (Nat.lt_succ_self _) (by have := t.isLt; omega)
  · intro j hj
    let t := (returnPivot q).val
    change j.val < t at hj
    change ¬ (entry (returnRight q) j.val < entry (returnLeft q) j.val)
    rw [returnRight_at q j.isLt, returnLeft_at q j.isLt]
    change ¬ (returnRightEntries q t j.val < returnLeftEntries q t j.val)
    rw [returnRightEntries, returnLeftEntries, ite_eq_left hj.le, ite_eq_left hj]
    exact not_lt_of_ge (returnPivot_before q j.val hj)

theorem returnPivot_reflect {k m : ℕ} (p : BadTuplePair k m) :
    returnPivot (reflectPair p) = badPivot p := by
  apply firstIndex_eq
  · let t := (badPivot p).val
    have ht : t < k + 1 := (badPivot p).isLt
    change entry (reflectLong p) t < entry (reflectShort p) t
    rw [reflectLong_at p (by omega : t < k + 2), reflectLongEntries, ite_eq_left le_rfl]
    by_cases hk : t < k
    · rw [reflectShort_at p hk, reflectShortEntries, ite_eq_right (Nat.lt_irrefl _)]
      exact entry_lt_entry _ (Nat.lt_succ_self _) (by omega)
    · rw [show entry (reflectShort p) t = m by unfold entry; rw [dite_eq_right hk]]
      exact entry_in_range _ ht
  · intro j hj
    let t := (badPivot p).val
    change j.val < t at hj
    change ¬ (entry (reflectLong p) j.val < entry (reflectShort p) j.val)
    have hl : j.val < k + 2 := by have := j.isLt; omega
    have hs : j.val < k := by have := (badPivot p).isLt; omega
    rw [reflectLong_at p hl, reflectShort_at p hs]
    change ¬ (reflectLongEntries p t j.val < reflectShortEntries p t j.val)
    rw [reflectLongEntries, reflectShortEntries, ite_eq_left hj.le, ite_eq_left hj]
    exact not_lt_of_ge (badPivot_before p j.val hj)

theorem return_reflect {k m : ℕ} (p : BadTuplePair k m) :
    returnBad (reflectPair p) = p := by
  apply Subtype.ext
  have h := returnPivot_reflect p
  let t := (badPivot p).val
  have ht := (badPivot p).isLt
  refine Prod.ext (tuple_eq_of_entry_eq fun i hi => ?_) (tuple_eq_of_entry_eq fun i hi => ?_)
  · change entry (returnLeft (reflectPair p)) i = entry p.val.1 i
    rw [returnLeft_at _ hi, h, returnLeftEntries]
    change (if i < t then entry (reflectShort p) i else entry (reflectLong p) (i + 1)) = _
    by_cases he : i < t
    · rw [ite_eq_left he, reflectShort_at p (by omega : i < k), reflectShortEntries, ite_eq_left he]
    · rw [ite_eq_right he, reflectLong_at p (by omega : i + 1 < k + 2), reflectLongEntries,
        ite_eq_right (by omega : ¬ i + 1 ≤ t), Nat.add_sub_cancel]
  · change entry (returnRight (reflectPair p)) i = entry p.val.2 i
    rw [returnRight_at _ hi, h, returnRightEntries]
    change (if i ≤ t then entry (reflectLong p) i else entry (reflectShort p) (i - 1)) = _
    by_cases he : i ≤ t
    · rw [ite_eq_left he, reflectLong_at p (by omega : i < k + 2), reflectLongEntries, ite_eq_left he]
    · rw [ite_eq_right he, reflectShort_at p (by omega : i - 1 < k), reflectShortEntries,
        ite_eq_right (by omega : ¬ i - 1 < t), Nat.sub_add_cancel (by omega)]

theorem reflect_return {k m : ℕ} (q : StrictTuple (k + 2) m × StrictTuple k m) :
    reflectPair (returnBad q) = q := by
  have h := badPivot_return q
  let t := (returnPivot q).val
  have ht := (returnPivot q).isLt
  refine Prod.ext (tuple_eq_of_entry_eq fun i hi => ?_) (tuple_eq_of_entry_eq fun i hi => ?_)
  · change entry (reflectLong (returnBad q)) i = entry q.1 i
    rw [reflectLong_at _ hi, h, reflectLongEntries]
    change (if i ≤ t then entry (returnRight q) i else entry (returnLeft q) (i - 1)) = _
    by_cases he : i ≤ t
    · rw [ite_eq_left he, returnRight_at q (by omega : i < k + 1), returnRightEntries, ite_eq_left he]
    · rw [ite_eq_right he, returnLeft_at q (by omega : i - 1 < k + 1), returnLeftEntries,
        ite_eq_right (by omega : ¬ i - 1 < t), Nat.sub_add_cancel (by omega)]
  · change entry (reflectShort (returnBad q)) i = entry q.2 i
    rw [reflectShort_at _ hi, h, reflectShortEntries]
    change (if i < t then entry (returnLeft q) i else entry (returnRight q) (i + 1)) = _
    by_cases he : i < t
    · rw [ite_eq_left he, returnLeft_at q (by omega : i < k + 1), returnLeftEntries, ite_eq_left he]
    · rw [ite_eq_right he, returnRight_at q (by omega : i + 1 < k + 1), returnRightEntries,
        ite_eq_right (by omega : ¬ i + 1 ≤ t), Nat.add_sub_cancel]

noncomputable def badTupleEquivLongShort (k m : ℕ) :
    BadTuplePair k m ≃ StrictTuple (k + 2) m × StrictTuple k m where
  toFun := reflectPair
  invFun := returnBad
  left_inv := return_reflect
  right_inv := reflect_return


def GoodTuplePair (k m : ℕ) :=
  {p : StrictTuple k m × StrictTuple k m // ∀ i : Fin k, p.1.val i ≤ p.2.val i}

instance strictTupleFinite (k m : ℕ) : Finite (StrictTuple k m) :=
  inferInstanceAs (Finite {_p : Fin k → Fin m // _})

instance (k m : ℕ) : Finite (GoodTuplePair k m) := inferInstanceAs
  (Finite {_p : StrictTuple k m × StrictTuple k m // _})

instance (k m : ℕ) : Finite (BadTuplePair k m) := inferInstanceAs
  (Finite {_p : StrictTuple (k + 1) m × StrictTuple (k + 1) m // _})

theorem goodTuple_card_add_det (k m : ℕ) :
    Nat.card (GoodTuplePair (k + 1) m) + m.choose (k + 2) * m.choose k =
      m.choose (k + 1) ^ 2 := by
  classical
  let P : StrictTuple (k + 1) m × StrictTuple (k + 1) m → Prop :=
    fun p => ∀ i : Fin (k + 1), p.1.val i ≤ p.2.val i
  let E : {p // ¬ P p} ≃ BadTuplePair k m := Equiv.subtypeEquivRight (fun p => by
    unfold P
    rw [not_forall]
    apply exists_congr
    intro i
    rw [not_le, entry, entry, dite_eq_left i.isLt, dite_eq_left i.isLt]
    rfl)
  have h := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum, Nat.card_congr E, Nat.card_congr (badTupleEquivLongShort k m),
    Nat.card_prod, Nat.card_prod, strictTuple_card, strictTuple_card, strictTuple_card] at h
  change Nat.card (GoodTuplePair (k + 1) m) + _ = _ at h
  simpa only [pow_two] using h

theorem goodTuple_card_zero (m : ℕ) : Nat.card (GoodTuplePair 0 m) = 1 := by
  let hUnique : Unique (GoodTuplePair 0 m) :=
    ⟨⟨⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, ⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩,
      fun i => Fin.elim0 i⟩⟩, fun p => by
      apply Subtype.ext
      apply Prod.ext
      · exact tuple_eq_of_entry_eq (by omega)
      · exact tuple_eq_of_entry_eq (by omega)⟩
  let _ : Nonempty (GoodTuplePair 0 m) := ⟨hUnique.default⟩
  let _ : Subsingleton (GoodTuplePair 0 m) := ⟨fun a b =>
    (hUnique.uniq a).trans (hUnique.uniq b).symm⟩
  exact Nat.card_unique

end RookReflection
