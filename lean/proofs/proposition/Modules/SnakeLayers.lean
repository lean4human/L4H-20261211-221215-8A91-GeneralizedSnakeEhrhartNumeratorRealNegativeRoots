import FrozenCovers

def snakeLayerOddTag {n : ℕ} (w : Fin (n + 1) → Bool) (j : Fin (n + 2)) : Bool :=
  if h : 0 < j.val then w ⟨j.val - 1, by have := j.isLt; omega⟩ else false

def snakeLayerIndex {n : ℕ} (w : Fin (n + 1) → Bool) :
    (Fin (n + 2) × Bool) ≃ Fin (2 * (n + 1) + 2) where
  toFun p := ⟨2 * p.1.val + if p.2 = snakeLayerOddTag w p.1 then 0 else 1,
    by have hp := p.1.isLt; split <;> omega⟩
  invFun j :=
    let k : Fin (n + 2) := ⟨j.val / 2, by have := j.isLt; omega⟩
    (k, if j.val % 2 = 0 then snakeLayerOddTag w k else !snakeLayerOddTag w k)
  left_inv := by
    rintro ⟨i,b⟩
    have h₀ : (2 * i.val + 0) / 2 = i.val := by omega
    have h₁ : (2 * i.val + 1) / 2 = i.val := by omega
    have hm₀ : (2 * i.val + 0) % 2 = 0 := by omega
    have hm₁ : (2 * i.val + 1) % 2 ≠ 0 := by omega
    by_cases h : b = snakeLayerOddTag w i
    · dsimp
      simp only [ite_eq_left h]
      have he : (⟨(2 * i.val + 0) / 2, by have := i.isLt; omega⟩ : Fin (n + 2)) = i :=
        Fin.ext h₀
      rw [he, ite_eq_left hm₀, ← h]
    · dsimp
      simp only [ite_eq_right h]
      have he : (⟨(2 * i.val + 1) / 2, by have := i.isLt; omega⟩ : Fin (n + 2)) = i :=
        Fin.ext h₁
      rw [he, ite_eq_right hm₁]
      have hb : (!snakeLayerOddTag w i) = b := by
        cases hb' : snakeLayerOddTag w i <;> cases b <;> simp_all
      rw [hb]
  right_inv j := by
    apply Fin.ext
    dsimp
    by_cases h : j.val % 2 = 0
    · simp only [h, ite_true]
      omega
    · have hne (b : Bool) : (!b) ≠ b := by cases b <;> decide
      simp only [h, ite_false, hne]
      omega

def snakeLayerRelation {n : ℕ} (w : Fin (n + 1) → Bool)
    (p q : Fin (n + 2) × Bool) : Prop :=
  p.1.val = q.1.val + 1 ∧ (p.2 = q.2 ∨ p.2 = snakeLayerOddTag w p.1)

theorem snakeLayerOddTag_succ {n : ℕ} (w : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    snakeLayerOddTag w i.succ = w i := by
  unfold snakeLayerOddTag
  rw [dite_eq_left (show 0 < i.succ.val from Nat.succ_pos _)]
  congr 1

theorem snakeLayerOddTag_castSucc {n : ℕ} (w : Fin (n + 1) → Bool) (i : Fin (n + 1))
    (hi : 0 < i.val) :
    snakeLayerOddTag w i.castSucc =
      w ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  unfold snakeLayerOddTag
  rw [dite_eq_left (show 0 < i.castSucc.val from hi)]
  rfl

theorem frozenSnakeUpper_eq_layer {n : ℕ} (w : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    frozenSnakeUpper w i =
      (snakeLayerIndex w (i.castSucc, !w i)).val + 1 := by
  let f := snakeLayerOddTag w i.castSucc
  have hf : ((if i.val = 0 then w i else decide
      (w ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ ≠ w i)) : Bool) = true ↔
      (!w i) = f := by
    by_cases hi : i.val = 0
    · have he : f = false := by
        unfold f snakeLayerOddTag
        rw [dite_eq_right (show ¬ 0 < i.castSucc.val from Nat.not_lt.mpr hi.le)]
      rw [ite_eq_left hi, he]
      cases w i <;> decide
    · rw [ite_eq_right hi]
      dsimp only [f]
      rw [snakeLayerOddTag_castSucc w i (Nat.pos_of_ne_zero hi), decide_eq_true_eq]
      cases w i <;> cases w ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ <;> decide
  change (if (if i.val = 0 then w i else decide
      (w ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ ≠ w i)) = true
      then 2 * (i.val + 1) - 1 else 2 * (i.val + 1)) =
      (2 * i.val + if (!w i) = f then 0 else 1) + 1
  simp only [hf]
  split <;> omega

theorem snakeLayerIndex_odd {n : ℕ} (w : Fin (n + 1) → Bool) (j : Fin (n + 2)) :
    (snakeLayerIndex w (j, snakeLayerOddTag w j)).val + 1 = 2 * j.val + 1 := by
  change 2 * j.val + (if snakeLayerOddTag w j = snakeLayerOddTag w j then 0 else 1) + 1 = _
  simp

theorem snakeLayerIndex_even {n : ℕ} (w : Fin (n + 1) → Bool) (j : Fin (n + 2)) :
    (snakeLayerIndex w (j, !snakeLayerOddTag w j)).val + 1 = 2 * j.val + 2 := by
  have hne (b : Bool) : (!b) ≠ b := by cases b <;> decide
  change 2 * j.val + (if (!snakeLayerOddTag w j) = snakeLayerOddTag w j then 0 else 1) + 1 = _
  simp only [hne, ite_false]

theorem snakeLayerIndex_val_injective {n : ℕ} (w : Fin (n + 1) → Bool) :
    Function.Injective (fun p => (snakeLayerIndex w p).val + 1) :=
  fun _ _ h => (snakeLayerIndex w).injective (Fin.ext (Nat.add_right_cancel h))

theorem frozen_odd_source_in_layer {n : ℕ} (w : Fin (n + 1) → Bool)
    (p q : Fin (n + 2) × Bool) (i : Fin (n + 1))
    (hp : (snakeLayerIndex w p).val + 1 = 2 * (i.val + 1) + 1)
    (hq : (snakeLayerIndex w q).val + 1 = 2 * i.val + 1 ∨
      (snakeLayerIndex w q).val + 1 = 2 * i.val + 2) :
    snakeLayerRelation w p q := by
  have hp' : p = (i.succ, snakeLayerOddTag w i.succ) := by
    apply snakeLayerIndex_val_injective w
    exact hp.trans (snakeLayerIndex_odd w i.succ).symm
  have hq' : q.1 = i.castSucc := by
    rcases hq with hq | hq
    · have he : q = (i.castSucc, snakeLayerOddTag w i.castSucc) := by
        apply snakeLayerIndex_val_injective w
        exact hq.trans (snakeLayerIndex_odd w i.castSucc).symm
      exact congrArg Prod.fst he
    · have he : q = (i.castSucc, !snakeLayerOddTag w i.castSucc) := by
        apply snakeLayerIndex_val_injective w
        exact hq.trans (snakeLayerIndex_even w i.castSucc).symm
      exact congrArg Prod.fst he
  rw [hp']
  exact ⟨congrArg (fun j : Fin (n + 2) => j.val + 1) hq'.symm, Or.inr rfl⟩

theorem frozen_even_source_in_layer {n : ℕ} (w : Fin (n + 1) → Bool)
    (p q : Fin (n + 2) × Bool) (i : Fin (n + 1))
    (hp : (snakeLayerIndex w p).val + 1 = 2 * (i.val + 1) + 2)
    (hq : (snakeLayerIndex w q).val + 1 = frozenSnakeUpper w i) :
    snakeLayerRelation w p q := by
  have hp' : p = (i.succ, !snakeLayerOddTag w i.succ) := by
    apply snakeLayerIndex_val_injective w
    exact hp.trans (snakeLayerIndex_even w i.succ).symm
  have hq' : q = (i.castSucc, !w i) := by
    apply snakeLayerIndex_val_injective w
    exact hq.trans (frozenSnakeUpper_eq_layer w i)
  rw [hp', hq']
  exact ⟨rfl, Or.inl (by rw [snakeLayerOddTag_succ])⟩

theorem interior_equiv_snake_layers {n : ℕ} (w : Fin (n + 1) → Bool)
    (p q : Fin (n + 2) × Bool) :
    interiorSnakeRelation w (snakeLayerIndex w p) (snakeLayerIndex w q) ↔
      snakeLayerRelation w p q := by
  constructor
  · intro h
    unfold interiorSnakeRelation frozenSnakeCovers at h
    rcases List.mem_append.mp h with h | h
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩
      · omega
      · omega
      · exact frozen_odd_source_in_layer w p q 0 hp (Or.inl hq)
      · exact frozen_odd_source_in_layer w p q 0 hp (Or.inr hq)
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hi
      have hpBound := (snakeLayerIndex w p).isLt
      rcases hi with ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩
      · let j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
        exact frozen_odd_source_in_layer w p q j (by dsimp [j]; omega) (Or.inl hq)
      · let j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
        exact frozen_odd_source_in_layer w p q j (by dsimp [j]; omega) (Or.inr hq)
      · exact frozen_even_source_in_layer w p q i hp hq
  · intro h
    obtain ⟨hLayer, htag⟩ := h
    have hpBound := p.1.isLt
    let i : Fin (n + 1) := ⟨q.1.val, by omega⟩
    have hIp : i.succ = p.1 := Fin.ext hLayer.symm
    have hIq : i.castSucc = q.1 := rfl
    by_cases hpodd : p.2 = snakeLayerOddTag w p.1
    · have he : p = (i.succ, snakeLayerOddTag w i.succ) := Prod.ext hIp.symm (by rwa [hIp])
      have hcov := frozenSnake_odd_cover w (Nat.le_of_lt i.isLt)
      unfold interiorSnakeRelation
      rw [he, snakeLayerIndex_odd]
      by_cases hqodd : q.2 = snakeLayerOddTag w q.1
      · have heq : q = (i.castSucc, snakeLayerOddTag w i.castSucc) := Prod.ext hIq.symm (by rwa [hIq])
        rw [heq, snakeLayerIndex_odd]
        exact hcov.1
      · have hqeven : q.2 = !snakeLayerOddTag w q.1 := by
          revert hqodd; cases q.2 <;> cases snakeLayerOddTag w q.1 <;> decide
        have heq : q = (i.castSucc, !snakeLayerOddTag w i.castSucc) := Prod.ext hIq.symm (by rwa [hIq])
        rw [heq, snakeLayerIndex_even]
        exact hcov.2
    · have hpeven : p.2 = !snakeLayerOddTag w p.1 := by
        revert hpodd; cases p.2 <;> cases snakeLayerOddTag w p.1 <;> decide
      have htags : p.2 = q.2 := htag.resolve_right hpodd
      have he : p = (i.succ, !snakeLayerOddTag w i.succ) := Prod.ext hIp.symm (by rwa [hIp])
      have heq : q = (i.castSucc, !w i) := by
        refine Prod.ext hIq.symm ?_
        rw [← htags, hpeven, ← snakeLayerOddTag_succ w i, hIp]
      unfold interiorSnakeRelation
      rw [he, heq, snakeLayerIndex_even, ← frozenSnakeUpper_eq_layer]
      apply List.mem_append_right _
      apply List.mem_flatMap.mpr
      exact ⟨i, by simp, by simp⟩

theorem snake_same_chain_reaches {n : ℕ} (w : Fin (n + 1) → Bool)
    (b : Bool) (i j : Fin (n + 2)) (h : j ≤ i) :
    Relation.ReflTransGen (snakeLayerRelation w) (i,b) (j,b) := by
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases he : i = j
    · subst i
      exact Relation.ReflTransGen.refl
    · have hlt : j < i := lt_of_le_of_ne h (Ne.symm he)
      let p : Fin (n + 2) := ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
      apply Relation.ReflTransGen.head (b := (p,b))
      · refine ⟨?_, Or.inl rfl⟩
        change i.val = i.val - 1 + 1
        have : j.val < i.val := hlt
        omega
      · apply ih p.val (by dsimp [p]; have : j.val < i.val := hlt; omega) p
        · change j.val ≤ i.val - 1
          exact Nat.le_sub_one_of_lt hlt
        · rfl

theorem snake_reaches_iff {n : ℕ} (w : Fin (n + 1) → Bool) (p q : Fin (n + 2) × Bool) :
    Relation.ReflTransGen (snakeLayerRelation w) p q ↔
      q.1 ≤ p.1 ∧ (p.2 = q.2 ∨ ∃ m : Fin (n + 2), q.1 < m ∧ m ≤ p.1 ∧
        p.2 = snakeLayerOddTag w m) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨le_rfl, Or.inl rfl⟩
    | @tail a b hreach hab ih =>
      have hba : b.1 < a.1 := by
        change b.1.val < a.1.val
        have := hab.1
        omega
      refine ⟨hba.le.trans ih.1, ?_⟩
      rcases ih.2 with he | ⟨m,hm₁,hm₂,hTag⟩
      · rcases hab.2 with habTag | habTag
        · exact Or.inl (he.trans habTag)
        · exact Or.inr ⟨a.1,hba,ih.1,he.trans habTag⟩
      · exact Or.inr ⟨m,hba.trans hm₁,hm₂,hTag⟩
  · rintro ⟨hle, he | ⟨m, hm₁, hm₂, htag⟩⟩
    · obtain ⟨i,b⟩ := p
      obtain ⟨j,c⟩ := q
      dsimp at he
      subst c
      exact snake_same_chain_reaches w b i j hle
    · let j : Fin (n + 2) := ⟨m.val - 1, (Nat.sub_le _ _).trans_lt m.isLt⟩
      have hstart : Relation.ReflTransGen (snakeLayerRelation w) p (m,p.2) :=
        snake_same_chain_reaches w p.2 p.1 m hm₂
      have hmid : snakeLayerRelation w (m,p.2) (j,q.2) := by
        refine ⟨?_, Or.inr htag⟩
        change m.val = m.val - 1 + 1
        have : q.1.val < m.val := hm₁
        omega
      have htail : Relation.ReflTransGen (snakeLayerRelation w) (j,q.2) q :=
        snake_same_chain_reaches w q.2 j q.1 (Nat.le_sub_one_of_lt hm₁)
      exact (hstart.tail hmid).trans htail

def snakeIncomparableCell {n : ℕ} (w : Fin (n + 1) → Bool)
    (i j : Fin (n + 2)) : Prop :=
  (∀ m : Fin (n + 2), j < m → m ≤ i → snakeLayerOddTag w m = false) ∧
  (∀ m : Fin (n + 2), i < m → m ≤ j → snakeLayerOddTag w m = true)

theorem snake_cell_iff_incomparable {n : ℕ} (w : Fin (n + 1) → Bool)
    (i j : Fin (n + 2)) :
    snakeIncomparableCell w i j ↔
      ¬ Relation.ReflTransGen (snakeLayerRelation w) (i,true) (j,false) ∧
      ¬ Relation.ReflTransGen (snakeLayerRelation w) (j,false) (i,true) := by
  rw [snake_reaches_iff, snake_reaches_iff]
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · rintro ⟨_, he | ⟨m, hm, hmi, ht⟩⟩
      · cases he
      · rw [hl m hm hmi] at ht
        cases ht
    · rintro ⟨_, he | ⟨m, hm, hmj, ht⟩⟩
      · cases he
      · rw [hr m hm hmj] at ht
        cases ht
  · rintro ⟨hl,hr⟩
    refine ⟨fun m hj hi => ?_, fun m hi hj => ?_⟩
    · cases he : snakeLayerOddTag w m
      · rfl
      · exact (hl ⟨hj.le.trans hi, Or.inr ⟨m,hj,hi,he.symm⟩⟩).elim
    · cases he : snakeLayerOddTag w m
      · exact (hr ⟨hi.le.trans hj, Or.inr ⟨m,hi,hj,he.symm⟩⟩).elim
      · rfl
