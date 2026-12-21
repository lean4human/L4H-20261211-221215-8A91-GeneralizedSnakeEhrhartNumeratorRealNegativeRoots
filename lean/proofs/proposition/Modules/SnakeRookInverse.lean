import SnakeDescents

noncomputable section

open Classical

def snakeRookCut {n : ℕ} (w : Fin (n + 1) → Bool)
    (S : Finset (Fin (n + 2) × Fin (n + 2))) (i : Fin (n + 2)) : ℕ :=
  max (snakeBCut w i) ((S.filter (fun p => i ≤ p.1)).sup (fun p => p.2.rev.val + 1))

theorem snakeRookCut_mono {n : ℕ} (w : Fin (n + 1) → Bool)
    (S : Finset (Fin (n + 2) × Fin (n + 2))) {i j : Fin (n + 2)} (h : j ≤ i) :
    snakeRookCut w S i ≤ snakeRookCut w S j := by
  apply max_le_max (snakeBCut_mono w i j h)
  apply Finset.sup_le
  intro p hp
  have hn : p ∈ S.filter (fun q => j ≤ q.1) := Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hp).1, h.trans (Finset.mem_filter.mp hp).2⟩
  exact Finset.le_sup (f := fun p => p.2.rev.val + 1) hn

theorem snakeRookCut_le_of_reaches {n : ℕ} (w : Fin (n + 1) → Bool)
    (S : Finset (Fin (n + 2) × Fin (n + 2))) (hS : SnakeRookSet w S)
    (i j : Fin (n + 2)) (h : Relation.ReflTransGen (snakeLayerRelation w) (i,true) (j,false)) :
    snakeRookCut w S i ≤ j.rev.val := by
  apply max_le
  · by_contra! hlt
    have hj := (snakeBCut_spec w i j).mp hlt
    have h₁ := (snake_reaches_iff w (i,true) (j,false)).mp h
    have h₂ := (snake_reaches_iff w (j,false) (i,true)).mp hj
    have he : i = j := le_antisymm h₂.1 h₁.1
    subst j
    rcases h₁.2 with he | ⟨k, hk, hk', _⟩
    · cases he
    · exact (not_le_of_gt hk) hk'
  · apply Finset.sup_le
    intro p hp
    obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hp
    have hreach := (snake_same_chain_reaches w true p.1 i hi).trans h
    by_contra! hlt
    have hle : j.rev ≤ p.2.rev := by
      change j.rev.val ≤ p.2.rev.val
      omega
    exact ((snake_cell_iff_incomparable w p.1 p.2).mp (hS.1 p hm)).1 <|
      hreach.trans (snake_same_chain_reaches w false j p.2 (Fin.rev_le_rev.mp hle))

def snakeCutKey {n : ℕ} (cut : Fin (n + 2) → ℕ) :
    (Fin (n + 2) × Bool) → Lex (ℕ × ℕ)
  | (i, true) => toLex (cut i, i.rev.val)
  | (j, false) => toLex (j.rev.val, n + 2)

theorem snakeCutKey_cross {n : ℕ} (cut : Fin (n + 2) → ℕ) (i j : Fin (n + 2)) :
    snakeCutKey cut (j,false) < snakeCutKey cut (i,true) ↔ j.rev.val < cut i := by
  change toLex (j.rev.val, n + 2) < toLex (cut i, i.rev.val) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  exact ⟨fun h => h.resolve_right (fun h' => (Nat.not_lt_of_ge i.rev.isLt.le) h'.2), Or.inl⟩

theorem snakeCutKey_cross' {n : ℕ} (cut : Fin (n + 2) → ℕ) (i j : Fin (n + 2)) :
    snakeCutKey cut (i,true) < snakeCutKey cut (j,false) ↔ cut i ≤ j.rev.val := by
  change toLex (cut i, i.rev.val) < toLex (j.rev.val, n + 2) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  exact ⟨fun h => h.elim le_of_lt (fun h' => h'.1.le),
    fun h => h.lt_or_eq.imp_right (fun he => ⟨he,i.rev.isLt⟩)⟩

theorem snakeCutKey_same {n : ℕ} (cut : Fin (n + 2) → ℕ)
    (hcut : ∀ i j, j ≤ i → cut i ≤ cut j) (b : Bool)
    (i j : Fin (n + 2)) (h : j < i) :
    snakeCutKey cut (i,b) < snakeCutKey cut (j,b) := by
  have hr : i.rev.val < j.rev.val := Fin.rev_lt_rev.mpr h
  cases b
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hr)
  · rcases (hcut i j h.le).lt_or_eq with hl | he
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hl)
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨he,hr⟩)

theorem snakeCutKey_inj {n : ℕ} (cut : Fin (n + 2) → ℕ) :
    Function.Injective (snakeCutKey cut) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hi := i.rev.isLt
  have hj := j.rev.isLt
  cases b <;> cases c
  · have e : i.rev.val = j.rev.val := congrArg (fun p => (ofLex p).1) h
    exact Prod.ext (Fin.rev_injective (Fin.ext e)) rfl
  · have e : n + 2 = j.rev.val := congrArg (fun p => (ofLex p).2) h
    omega
  · have e : i.rev.val = n + 2 := congrArg (fun p => (ofLex p).2) h
    omega
  · have e : i.rev.val = j.rev.val := congrArg (fun p => (ofLex p).2) h
    exact Prod.ext (Fin.rev_injective (Fin.ext e)) rfl

def snakeCutPerm {n : ℕ} (w : Fin (n + 1) → Bool) (cut : Fin (n + 2) → ℕ) :
    Equiv.Perm (Fin (2 * (n + 1) + 2)) :=
  Tuple.sort (snakeCutKey cut ∘ (snakeNaturalLabel w).symm)

theorem snakeCutPerm_lt_iff {n : ℕ} (w : Fin (n + 1) → Bool) (cut : Fin (n + 2) → ℕ)
    (p q : Fin (n + 2) × Bool) :
    (snakeCutPerm w cut).symm (snakeNaturalLabel w p) <
      (snakeCutPerm w cut).symm (snakeNaturalLabel w q) ↔
      snakeCutKey cut p < snakeCutKey cut q := by
  let key := snakeCutKey cut ∘ (snakeNaturalLabel w).symm
  let σ := Tuple.sort key
  have hi : Function.Injective (key ∘ σ) :=
    ((snakeCutKey_inj cut).comp (snakeNaturalLabel w).symm.injective).comp σ.injective
  have hs : StrictMono (key ∘ σ) := (Tuple.monotone_sort key).strictMono_of_injective hi
  have he (p : Fin (n + 2) × Bool) : (key ∘ σ)
      ((snakeCutPerm w cut).symm (snakeNaturalLabel w p)) = snakeCutKey cut p := by
    simp [key, σ, snakeCutPerm]
  rw [← he p, ← he q, hs.lt_iff_lt]

def snakeExtensionOfRooks {n : ℕ} (w : Fin (n + 1) → Bool)
    (S : Finset (Fin (n + 2) × Fin (n + 2))) (hS : SnakeRookSet w S) :
    SnakeExtension w :=
  ⟨snakeCutPerm w (snakeRookCut w S), by
    intro a b hab
    let p := (snakeNaturalLabel w).symm a
    let q := (snakeNaturalLabel w).symm b
    have he : snakeLayerRelation w p q := hab
    have hr := Relation.ReflTransGen.single he
    change (snakeCutPerm w (snakeRookCut w S)).symm a ≤
      (snakeCutPerm w (snakeRookCut w S)).symm b
    have ea : a = snakeNaturalLabel w p := ((snakeNaturalLabel w).apply_symm_apply a).symm
    have eb : b = snakeNaturalLabel w q := ((snakeNaturalLabel w).apply_symm_apply b).symm
    rw [ea, eb]
    apply le_of_lt
    rw [snakeCutPerm_lt_iff]
    have hl : q.1 < p.1 := by
      change q.1.val < p.1.val
      have := he.1
      omega
    rcases p with ⟨i, false | _⟩ <;> rcases q with ⟨j, false | _⟩
    · exact snakeCutKey_same _ (fun _ _ h => snakeRookCut_mono w S h) false _ _ hl
    · apply (snakeCutKey_cross _ _ _).mpr
      exact ((snakeBCut_spec w j i).mpr hr).trans_le (le_max_left _ _)
    · exact (snakeCutKey_cross' _ _ _).mpr (snakeRookCut_le_of_reaches w S hS i j hr)
    · exact snakeCutKey_same _ (fun _ _ h => snakeRookCut_mono w S h) true _ _ hl⟩

theorem snakeRookPos_iff {n : ℕ} (w : Fin (n + 1) → Bool)
    (S : Finset (Fin (n + 2) × Fin (n + 2))) (hS : SnakeRookSet w S)
    (p q : Fin (n + 2) × Bool) :
    snakeExtensionPosition (snakeExtensionOfRooks w S hS) p <
      snakeExtensionPosition (snakeExtensionOfRooks w S hS) q ↔
      snakeCutKey (snakeRookCut w S) p < snakeCutKey (snakeRookCut w S) q :=
  snakeCutPerm_lt_iff w (snakeRookCut w S) p q

theorem snakeRookCut_of_member_le {n : ℕ} (w : Fin (n + 1) → Bool)
    (S : Finset (Fin (n + 2) × Fin (n + 2))) {i j : Fin (n + 2)} (h : (i,j) ∈ S) :
    j.rev.val + 1 ≤ snakeRookCut w S i := by
  have hm : (i,j) ∈ S.filter (fun p => i ≤ p.1) :=
    Finset.mem_filter.mpr ⟨h,le_rfl⟩
  exact (Finset.le_sup (f := fun p => p.2.rev.val + 1) hm).trans (le_max_right _ _)

theorem snakeRookCut_eq_of_member {n : ℕ} (w : Fin (n + 1) → Bool)
    (S : Finset (Fin (n + 2) × Fin (n + 2))) (hS : SnakeRookSet w S)
    {i j : Fin (n + 2)} (h : (i,j) ∈ S) :
    snakeRookCut w S i = j.rev.val + 1 := by
  apply le_antisymm _ (snakeRookCut_of_member_le w S h)
  apply max_le
  · have hc := ((snake_cell_iff_incomparable w i j).mp (hS.1 _ h)).2
    exact (le_of_not_gt fun hlt => hc ((snakeBCut_spec w i j).mp hlt)).trans (Nat.le_succ _)
  · apply Finset.sup_le
    intro p hp
    obtain ⟨hp, hrow⟩ := Finset.mem_filter.mp hp
    by_cases he : p = (i,j)
    · subst p
      exact le_rfl
    · rcases hS.2 _ hp _ h he with hl | hl
      · exact (not_le_of_gt hl.1 hrow).elim
      · exact Nat.succ_le_succ (Fin.rev_le_rev.mpr hl.2.le)

theorem snakeRookCut_before_member {n : ℕ} (w : Fin (n + 1) → Bool)
    (S : Finset (Fin (n + 2) × Fin (n + 2))) (hS : SnakeRookSet w S)
    {i j a : Fin (n + 2)} (h : (i,j) ∈ S) (ha : i < a) :
    snakeRookCut w S a ≤ j.rev.val := by
  apply max_le
  · have hc := ((snake_cell_iff_incomparable w i j).mp (hS.1 _ h)).2
    exact (snakeBCut_mono w a i ha.le).trans
      (le_of_not_gt fun hlt => hc ((snakeBCut_spec w i j).mp hlt))
  · apply Finset.sup_le
    intro p hp
    obtain ⟨hp, hrow⟩ := Finset.mem_filter.mp hp
    have hi : i < p.1 := ha.trans_le hrow
    have hne : p ≠ (i,j) := fun he => hi.ne' (congrArg Prod.fst he)
    rcases hS.2 _ hp _ h hne with hl | hl
    · exact (not_lt_of_ge hi.le hl.1).elim
    · exact Fin.rev_lt_rev.mpr hl.2

theorem snakeExtensionOfRooks_cells {n : ℕ} (w : Fin (n + 1) → Bool)
    (S : Finset (Fin (n + 2) × Fin (n + 2))) (hS : SnakeRookSet w S) :
    snakeExtensionCells (snakeExtensionOfRooks w S hS) = S := by
  let σ := snakeExtensionOfRooks w S hS
  let pos := snakeExtensionPosition σ
  let cut := snakeRookCut w S
  have hBA (i j : Fin (n + 2)) : pos (j,false) < pos (i,true) ↔ j.rev.val < cut i :=
    (snakeRookPos_iff w S hS _ _).trans (snakeCutKey_cross _ _ _)
  have hAB (i j : Fin (n + 2)) : pos (i,true) < pos (j,false) ↔ cut i ≤ j.rev.val :=
    (snakeRookPos_iff w S hS _ _).trans (snakeCutKey_cross' _ _ _)
  have hsame (i j : Fin (n + 2)) (b : Bool) (h : j < i) : pos (i,b) < pos (j,b) :=
    (snakeRookPos_iff w S hS _ _).mpr
      (snakeCutKey_same _ (fun _ _ h => snakeRookCut_mono w S h) b _ _ h)
  ext p
  rcases p with ⟨i,j⟩
  change (i,j) ∈ snakeExtensionCells σ ↔ (i,j) ∈ S
  rw [snake_mem_extensionCells_iff]
  constructor
  · rintro ⟨hc,hadj⟩
    change (pos (j,false)).val + 1 = (pos (i,true)).val at hadj
    have hlt : j.rev.val < cut i :=
      (hBA i j).mp (show pos (j,false) < pos (i,true) from by
        change (pos (j,false)).val < (pos (i,true)).val
        omega)
    have hbase : snakeBCut w i ≤ j.rev.val :=
      le_of_not_gt fun h => ((snake_cell_iff_incomparable w i j).mp hc).2 ((snakeBCut_spec w i j).mp h)
    let T := S.filter (fun p => i ≤ p.1)
    have ht : j.rev.val < T.sup (fun p => p.2.rev.val + 1) := by
      dsimp [cut,snakeRookCut] at hlt
      exact (lt_max_iff.mp hlt).resolve_left (not_lt_of_ge hbase)
    have hT : T.Nonempty := by
      by_contra hn
      have he := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [he] at ht
    obtain ⟨⟨a,b⟩,hp,he⟩ := Finset.exists_mem_eq_sup T hT (fun p => p.2.rev.val + 1)
    obtain ⟨hab,hia⟩ := Finset.mem_filter.mp hp
    have hbor : j.rev.val ≤ b.rev.val := by simp only [he] at ht; omega
    have hb : b = j := by
      by_contra hne
      have hlt' : j.rev < b.rev := lt_of_le_of_ne hbor fun h => hne (Fin.rev_injective h.symm)
      have hl := hsame j b false (Fin.rev_lt_rev.mp hlt')
      have hr := (hBA i b).mpr (lt_of_lt_of_le (Nat.lt_succ_self _)
        (Finset.le_sup (f := fun p => p.2.rev.val + 1) hp |>.trans (le_max_right _ _)))
      change (pos (j,false)).val < (pos (b,false)).val at hl
      change (pos (b,false)).val < (pos (i,true)).val at hr
      omega
    subst b
    have ha : a = i := by
      by_contra hne
      have hl := (hBA a j).mpr (lt_of_lt_of_le (Nat.lt_succ_self _)
        (snakeRookCut_of_member_le w S hab))
      have hr := hsame a i true (lt_of_le_of_ne hia (fun he => hne he.symm))
      change (pos (j,false)).val < (pos (a,true)).val at hl
      change (pos (a,true)).val < (pos (i,true)).val at hr
      omega
    simpa only [ha] using hab
  · intro h
    refine ⟨hS.1 _ h, ?_⟩
    have hcut : cut i = j.rev.val + 1 := snakeRookCut_eq_of_member w S hS h
    apply extension_pos_adjacent σ (j,false) (i,true) ((hBA i j).mpr (by rw [hcut]; omega))
    rintro ⟨a, false | _⟩ ⟨h₁,h₂⟩
    · have hl := Fin.rev_lt_rev.mpr (layer_decreases_within_chain σ j a false h₁)
      have hr := (hBA i a).mp h₂
      rw [hcut] at hr
      change j.rev.val < a.rev.val at hl
      omega
    · have ha := layer_decreases_within_chain σ a i true h₂
      have hr := (hAB a j).mpr (snakeRookCut_before_member w S hS h ha)
      exact (not_lt_of_gt h₁) hr

theorem same_chain_layer_le_of_position_le {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (i j : Fin (n + 2)) (b : Bool)
    (h : snakeExtensionPosition σ (i,b) ≤ snakeExtensionPosition σ (j,b)) : j ≤ i := by
  by_contra! hlt
  have hr := extension_reaches_le σ (snake_same_chain_reaches w b j i hlt.le)
  have he := congrArg (snakeExtensionVertex σ) (le_antisymm h hr)
  rw [extension_vertex_at_position, extension_vertex_at_position] at he
  exact hlt.ne (congrArg Prod.fst he)

theorem snake_extension_pos_cross_cut {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (i j : Fin (n + 2)) :
    snakeExtensionPosition σ (j,false) < snakeExtensionPosition σ (i,true) ↔
      j.rev.val < snakeRookCut w (snakeExtensionCells σ) i := by
  let pos := snakeExtensionPosition σ
  let S := snakeExtensionCells σ
  let U := S.filter (fun p => i ≤ p.1)
  have hBA_below (a b : Fin (n + 2))
      (h : Relation.ReflTransGen (snakeLayerRelation w) (b,false) (a,true)) :
      pos (b,false) < pos (a,true) := by
    apply lt_of_le_of_ne (extension_reaches_le σ h)
    intro he
    have e := congrArg (snakeExtensionVertex σ) he
    simp only [extension_vertex_at_position] at e
    exact Bool.noConfusion (congrArg Prod.snd e)
  change pos (j,false) < pos (i,true) ↔ j.rev.val < max (snakeBCut w i)
    (U.sup (fun p => p.2.rev.val + 1))
  rw [lt_max_iff]
  constructor
  · intro hj
    by_cases hb : j.rev.val < snakeBCut w i
    · exact Or.inl hb
    · apply Or.inr
      let T := Finset.univ.filter (fun k : Fin (2 * (n + 1) + 2) =>
        k < pos (i,true) ∧ (snakeExtensionVertex σ k).2 = false)
      have hJ : pos (j,false) ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hj, by rw [show pos = snakeExtensionPosition σ from rfl,
          extension_vertex_at_position]⟩
      let k := T.max' ⟨_,hJ⟩
      have hk : k ∈ T := Finset.max'_mem T _
      have hJk : pos (j,false) ≤ k := Finset.le_max' T _ hJ
      have hkA : k < pos (i,true) := (Finset.mem_filter.mp hk).2.1
      let k' : Fin (2 * (n + 1) + 2) := ⟨k.val + 1,
        (show k.val + 1 ≤ (pos (i,true)).val from hkA).trans_lt (pos (i,true)).isLt⟩
      have hk' : k' ≤ pos (i,true) := hkA
      let b := (snakeExtensionVertex σ k).1
      let a := (snakeExtensionVertex σ k').1
      have hB : snakeExtensionVertex σ k = (b,false) :=
        Prod.ext rfl (Finset.mem_filter.mp hk).2.2
      have hA : snakeExtensionVertex σ k' = (a,true) := by
        refine Prod.ext (show (snakeExtensionVertex σ k').1 = a from rfl) ?_
        cases he : (snakeExtensionVertex σ k').2
        · exfalso
          rcases hk'.lt_or_eq with hlt | heq
          · have hm : k' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,he⟩
            have hle : k' ≤ k := Finset.le_max' T _ hm
            change k.val + 1 ≤ k.val at hle
            omega
          · have h := extension_vertex_at_position σ (i,true)
            change snakeExtensionVertex σ (pos (i,true)) = (i,true) at h
            rw [heq, h] at he
            cases he
        · rfl
      have hpk : pos (b,false) = k := by
        rw [← hB]
        exact extensionPosition_vertex σ _
      have hpk' : pos (a,true) = k' := by
        rw [← hA]
        exact extensionPosition_vertex σ _
      have hia : i ≤ a := by
        apply same_chain_layer_le_of_position_le σ a i true
        change pos (a,true) ≤ pos (i,true)
        rwa [hpk']
      have hbj : b ≤ j := by
        apply same_chain_layer_le_of_position_le σ j b false
        change pos (j,false) ≤ pos (b,false)
        rwa [hpk]
      have hcell : snakeIncomparableCell w a b := by
        apply (snake_cell_iff_incomparable w a b).mpr
        refine ⟨?_, ?_⟩
        · intro h
          have hle := extension_reaches_le σ h
          change pos (a,true) ≤ pos (b,false) at hle
          rw [hpk',hpk] at hle
          change k.val + 1 ≤ k.val at hle
          omega
        · intro h
          apply hb
          apply (snakeBCut_spec w i j).mpr
          exact ((snake_same_chain_reaches w false j b hbj).trans h).trans
            (snake_same_chain_reaches w true a i hia)
      have hm : (a,b) ∈ S := (snake_mem_extensionCells_iff σ a b).mpr ⟨hcell,by
        change (pos (b,false)).val + 1 = (pos (a,true)).val
        rw [hpk,hpk']⟩
      have hu : (a,b) ∈ U := Finset.mem_filter.mpr ⟨hm,hia⟩
      have hrev : j.rev.val ≤ b.rev.val := Fin.rev_le_rev.mpr hbj
      exact (lt_of_le_of_lt hrev (Nat.lt_succ_self b.rev.val)).trans_le
        (Finset.le_sup (f := fun p => p.2.rev.val + 1) hu)
  · rintro (hb | hU)
    · exact hBA_below i j ((snakeBCut_spec w i j).mp hb)
    · have hne : U.Nonempty := by
        by_contra hn
        have he := Finset.not_nonempty_iff_eq_empty.mp hn
        simp [he] at hU
      obtain ⟨⟨a,b⟩,hmem,he⟩ := Finset.exists_mem_eq_sup U hne (fun p => p.2.rev.val + 1)
      obtain ⟨hm, hia⟩ := Finset.mem_filter.mp hmem
      have hbj : b ≤ j := by
        apply Fin.rev_le_rev.mp
        rw [he] at hU
        exact Nat.le_of_lt_succ hU
      have hab := ((snake_mem_extensionCells_iff σ a b).mp hm).2
      have hab' : pos (b,false) < pos (a,true) := by
        change (pos (b,false)).val < (pos (a,true)).val
        change (pos (b,false)).val + 1 = (pos (a,true)).val at hab
        omega
      exact ((extension_reaches_le σ (snake_same_chain_reaches w false j b hbj)).trans_lt hab').trans_le
        (extension_reaches_le σ (snake_same_chain_reaches w true a i hia))

theorem snake_extension_position_injective {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) : Function.Injective (snakeExtensionPosition σ) :=
  σ.val.symm.injective.comp (snakeNaturalLabel w).injective

theorem snake_extension_pos_same_iff {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (i j : Fin (n + 2)) (b : Bool) :
    snakeExtensionPosition σ (i,b) < snakeExtensionPosition σ (j,b) ↔ j < i := by
  refine ⟨layer_decreases_within_chain σ i j b, fun h => ?_⟩
  apply lt_of_le_of_ne (extension_reaches_le σ (snake_same_chain_reaches w b i j h.le))
  exact fun he => h.ne' (congrArg Prod.fst (snake_extension_position_injective σ he))

theorem snakeExtensionCells_injective {n : ℕ} {w : Fin (n + 1) → Bool} :
    Function.Injective (snakeExtensionCells (w := w)) := by
  intro σ τ he
  have hcross (i j : Fin (n + 2)) :
      snakeExtensionPosition σ (j,false) < snakeExtensionPosition σ (i,true) ↔
        snakeExtensionPosition τ (j,false) < snakeExtensionPosition τ (i,true) := by
    rw [snake_extension_pos_cross_cut, snake_extension_pos_cross_cut, he]
  have horder (p q : Fin (n + 2) × Bool) :
      snakeExtensionPosition σ p < snakeExtensionPosition σ q ↔
        snakeExtensionPosition τ p < snakeExtensionPosition τ q := by
    rcases p with ⟨i, false | _⟩ <;> rcases q with ⟨j, false | _⟩
    · rw [snake_extension_pos_same_iff, snake_extension_pos_same_iff]
    · exact hcross j i
    · have hc (υ : SnakeExtension w) :
          snakeExtensionPosition υ (i,true) < snakeExtensionPosition υ (j,false) ↔
            ¬ snakeExtensionPosition υ (j,false) < snakeExtensionPosition υ (i,true) := by
        refine ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (le_of_not_gt h) ?_⟩
        intro h
        exact Bool.noConfusion (congrArg Prod.snd (snake_extension_position_injective υ h))
      rw [hc σ, hc τ, hcross]
    · rw [snake_extension_pos_same_iff, snake_extension_pos_same_iff]
  let u := σ.val.trans τ.val.symm
  have hm : StrictMono u := by
    intro i j hij
    have h := (horder (snakeExtensionVertex σ i) (snakeExtensionVertex σ j)).mp (by
      rwa [extensionPosition_vertex, extensionPosition_vertex])
    simpa [u, snakeExtensionPosition, snakeExtensionVertex] using h
  have hm' : StrictMono u.symm := by
    intro i j hij
    apply (hm.lt_iff_lt).mp
    simpa only [Equiv.apply_symm_apply] using hij
  have hu (i : Fin (2 * (n + 1) + 2)) : u i = i := by
    apply Fin.ext
    have h₁ := SnakeOrderCounting.strict_tuple_at_least_index ⟨u,hm⟩ i
    have h₂ := SnakeOrderCounting.strict_tuple_at_least_index ⟨u.symm,hm'⟩ (u i)
    change i.val ≤ (u i).val at h₁
    change (u i).val ≤ (u.symm (u i)).val at h₂
    rw [Equiv.symm_apply_apply] at h₂
    exact le_antisymm h₂ h₁
  apply Subtype.ext
  apply Equiv.ext
  intro i
  apply τ.val.symm.injective
  change u i = τ.val.symm (τ.val i)
  rw [hu, Equiv.symm_apply_apply]

def snakeExtensionsEquivRooks {n : ℕ} (w : Fin (n + 1) → Bool) :
    SnakeExtension w ≃ {S // SnakeRookSet w S} where
  toFun σ := ⟨snakeExtensionCells σ, snakeExtensionCells_rook σ⟩
  invFun S := snakeExtensionOfRooks w S.val S.property
  left_inv σ := snakeExtensionCells_injective (snakeExtensionOfRooks_cells w
    (snakeExtensionCells σ) (snakeExtensionCells_rook σ))
  right_inv S := Subtype.ext (snakeExtensionOfRooks_cells w S.val S.property)
