import SnakeBoard

noncomputable section

open Classical

def snakeBPredecessors {n : ℕ} (w : Fin (n + 1) → Bool) (i : Fin (n + 2)) :
    Finset (Fin (n + 2)) :=
  Finset.univ.filter (fun j => Relation.ReflTransGen (snakeLayerRelation w) (j,false) (i,true))

def snakeBCut {n : ℕ} (w : Fin (n + 1) → Bool) (i : Fin (n + 2)) : ℕ :=
  (snakeBPredecessors w i).sup (fun j => j.rev.val + 1)

theorem snakeB_mem_predecessors {n : ℕ} (w : Fin (n + 1) → Bool) (i j : Fin (n + 2)) :
    j ∈ snakeBPredecessors w i ↔ Relation.ReflTransGen (snakeLayerRelation w) (j,false) (i,true) := by
  simp [snakeBPredecessors]

theorem snakeBCut_spec {n : ℕ} (w : Fin (n + 1) → Bool) (i j : Fin (n + 2)) :
    j.rev.val < snakeBCut w i ↔
      Relation.ReflTransGen (snakeLayerRelation w) (j,false) (i,true) := by
  constructor
  · intro h
    have hne : (snakeBPredecessors w i).Nonempty := by
      by_contra hnot
      have he := Finset.not_nonempty_iff_eq_empty.mp hnot
      simp [snakeBCut, he] at h
    obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup _ hne (fun j => j.rev.val + 1)
    have hle : j.rev ≤ k.rev := by
      change j.rev.val ≤ k.rev.val
      unfold snakeBCut at h
      omega
    exact (snake_same_chain_reaches w false j k (Fin.rev_le_rev.mp hle)).trans
      ((snakeB_mem_predecessors w i k).mp hk)
  · intro h
    have hle : j.rev.val + 1 ≤ snakeBCut w i :=
      Finset.le_sup (f := fun a => a.rev.val + 1) ((snakeB_mem_predecessors w i j).mpr h)
    omega

theorem snakeBCut_mono {n : ℕ} (w : Fin (n + 1) → Bool) (i j : Fin (n + 2)) (h : j ≤ i) :
    snakeBCut w i ≤ snakeBCut w j := by
  apply Finset.sup_le
  intro b hb
  exact Finset.le_sup (f := fun a => a.rev.val + 1) ((snakeB_mem_predecessors w j b).mpr <|
    ((snakeB_mem_predecessors w i b).mp hb).trans (snake_same_chain_reaches w true i j h))

def snakeOrderKey {n : ℕ} (w : Fin (n + 1) → Bool) :
    (Fin (n + 2) × Bool) → Lex (ℕ × ℕ)
  | (i, true) => toLex (snakeBCut w i, i.rev.val)
  | (j, false) => toLex (j.rev.val, n + 2)

theorem snakeOrderKey_same {n : ℕ} (w : Fin (n + 1) → Bool) (b : Bool)
    (i j : Fin (n + 2)) (h : j < i) :
    snakeOrderKey w (i,b) < snakeOrderKey w (j,b) := by
  have hr : i.rev.val < j.rev.val := Fin.rev_lt_rev.mpr h
  cases b
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hr)
  · rcases (snakeBCut_mono w i j h.le).lt_or_eq with hl | he
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hl)
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨he,hr⟩)

theorem snakeOrderKey_cross {n : ℕ} (w : Fin (n + 1) → Bool) (i j : Fin (n + 2)) :
    snakeOrderKey w (j,false) < snakeOrderKey w (i,true) ↔
      Relation.ReflTransGen (snakeLayerRelation w) (j,false) (i,true) := by
  rw [← snakeBCut_spec]
  change toLex (j.rev.val, n + 2) < toLex (snakeBCut w i, i.rev.val) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  exact ⟨fun h => h.resolve_right (fun h' => (Nat.not_lt_of_ge i.rev.isLt.le) h'.2),
    Or.inl⟩

theorem snakeOrderKey_injective {n : ℕ} (w : Fin (n + 1) → Bool) :
    Function.Injective (snakeOrderKey w) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hi : i.rev.val < n + 2 := i.rev.isLt
  have hj : j.rev.val < n + 2 := j.rev.isLt
  cases b <;> cases c
  · have e : i.rev.val = j.rev.val := congrArg (fun p => (ofLex p).1) h
    exact Prod.ext (Fin.rev_injective (Fin.ext e)) rfl
  · have e : n + 2 = j.rev.val := congrArg (fun p => (ofLex p).2) h
    omega
  · have e : i.rev.val = n + 2 := congrArg (fun p => (ofLex p).2) h
    omega
  · have e : i.rev.val = j.rev.val := congrArg (fun p => (ofLex p).2) h
    exact Prod.ext (Fin.rev_injective (Fin.ext e)) rfl

def snakeNaturalLabel {n : ℕ} (w : Fin (n + 1) → Bool) :
    (Fin (n + 2) × Bool) ≃ Fin (2 * (n + 1) + 2) :=
  (snakeLayerIndex w).trans (Tuple.sort (snakeOrderKey w ∘ (snakeLayerIndex w).symm)).symm

theorem snakeNaturalLabel_lt_iff {n : ℕ} (w : Fin (n + 1) → Bool)
    (a b : Fin (n + 2) × Bool) :
    snakeNaturalLabel w a < snakeNaturalLabel w b ↔ snakeOrderKey w a < snakeOrderKey w b := by
  let key := snakeOrderKey w ∘ (snakeLayerIndex w).symm
  let σ := Tuple.sort key
  have hi : Function.Injective (key ∘ σ) :=
    ((snakeOrderKey_injective w).comp (snakeLayerIndex w).symm.injective).comp σ.injective
  have hs : StrictMono (key ∘ σ) := (Tuple.monotone_sort key).strictMono_of_injective hi
  have he (p : Fin (n + 2) × Bool) : (key ∘ σ) (snakeNaturalLabel w p) = snakeOrderKey w p := by
    simp [key, σ, snakeNaturalLabel]
  rw [← he a, ← he b, hs.lt_iff_lt]

theorem snakeNaturalLabel_monotone {n : ℕ} (w : Fin (n + 1) → Bool)
    (a b : Fin (n + 2) × Bool) (hab : snakeLayerRelation w a b) :
    snakeNaturalLabel w a ≤ snakeNaturalLabel w b := by
  have hab' : Relation.ReflTransGen (snakeLayerRelation w) a b := Relation.ReflTransGen.single hab
  have hlt : b.1 < a.1 := by
    change b.1.val < a.1.val
    have := hab.1
    omega
  apply le_of_lt
  rw [snakeNaturalLabel_lt_iff]
  rcases a with ⟨i, false | _⟩ <;> rcases b with ⟨j, false | _⟩
  · exact snakeOrderKey_same w false i j hlt
  · exact (snakeOrderKey_cross w j i).mpr hab'
  · have hnot : ¬ snakeOrderKey w (j,false) < snakeOrderKey w (i,true) := by
      rw [snakeOrderKey_cross, snake_reaches_iff]
      exact fun h => (not_le_of_gt hlt) h.1
    apply lt_of_le_of_ne (le_of_not_gt hnot)
    exact fun h => Bool.noConfusion (congrArg Prod.snd (snakeOrderKey_injective w h))
  · exact snakeOrderKey_same w true i j hlt

def naturallyLabeledSnakeRelation {n : ℕ} (w : Fin (n + 1) → Bool)
    (a b : Fin (2 * (n + 1) + 2)) : Prop :=
  snakeLayerRelation w ((snakeNaturalLabel w).symm a) ((snakeNaturalLabel w).symm b)

theorem naturallyLabeledSnakeRelation_le {n : ℕ} (w : Fin (n + 1) → Bool) :
    ∀ a b, naturallyLabeledSnakeRelation w a b → a ≤ b := by
  intro a b h
  have hnat := snakeNaturalLabel_monotone w _ _ h
  simpa using hnat

def naturalSnakeLabelEquiv {n : ℕ} (w : Fin (n + 1) → Bool) (t : ℕ) :
    BoundedRelLabels (interiorSnakeRelation w) t ≃
      BoundedRelLabels (naturallyLabeledSnakeRelation w) t where
  toFun f := ⟨f.val ∘ (snakeLayerIndex w) ∘ (snakeNaturalLabel w).symm, by
    intro a b h
    exact f.property _ _ ((interior_equiv_snake_layers w _ _).mpr h)⟩
  invFun f := ⟨f.val ∘ (snakeNaturalLabel w) ∘ (snakeLayerIndex w).symm, by
    intro a b h
    apply f.property
    change naturallyLabeledSnakeRelation w (snakeNaturalLabel w ((snakeLayerIndex w).symm a))
      (snakeNaturalLabel w ((snakeLayerIndex w).symm b))
    unfold naturallyLabeledSnakeRelation
    simp only [Equiv.symm_apply_apply]
    apply (interior_equiv_snake_layers w _ _).mp
    simpa using h⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    simp
  right_inv f := by
    apply Subtype.ext
    funext a
    simp
