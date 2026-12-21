import SnakeLabel
import DescentFibers

open SnakeOrderCounting

noncomputable section

abbrev SnakeExtension {n : ℕ} (w : Fin (n + 1) → Bool) :=
  LinearExtensions (naturallyLabeledSnakeRelation w)

def snakeExtensionPosition {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (a : Fin (n + 2) × Bool) : Fin (2 * (n + 1) + 2) :=
  σ.val.symm (snakeNaturalLabel w a)

theorem extension_reaches_le {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) {a b : Fin (n + 2) × Bool}
    (h : Relation.ReflTransGen (snakeLayerRelation w) a b) :
    snakeExtensionPosition σ a ≤ snakeExtensionPosition σ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ edge ih =>
    refine ih.trans (σ.property _ _ ?_)
    unfold naturallyLabeledSnakeRelation
    simpa using edge

theorem layer_decreases_within_chain {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (i j : Fin (n + 2)) (b : Bool)
    (h : snakeExtensionPosition σ (i,b) < snakeExtensionPosition σ (j,b)) :
    j < i := by
  by_contra h'
  have h' := le_of_not_gt h'
  exact (not_le_of_gt h) (extension_reaches_le σ (snake_same_chain_reaches w b j i h'))

theorem extension_descent_iff_cell {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (a b : Fin (n + 2) × Bool)
    (hpos : snakeExtensionPosition σ a < snakeExtensionPosition σ b) :
    snakeNaturalLabel w b < snakeNaturalLabel w a ↔
      a.2 = false ∧ b.2 = true ∧ snakeIncomparableCell w b.1 a.1 := by
  rw [snakeNaturalLabel_lt_iff]
  rcases a with ⟨i, false | _⟩ <;> rcases b with ⟨j, false | _⟩
  · have h := snakeOrderKey_same w false i j (layer_decreases_within_chain σ i j false hpos)
    simp [not_lt_of_gt h]
  · rw [snake_cell_iff_incomparable]
    have h₁ : ¬ Relation.ReflTransGen (snakeLayerRelation w) (j,true) (i,false) :=
      fun h => (not_le_of_gt hpos) (extension_reaches_le σ h)
    have hne : snakeOrderKey w (i,false) ≠ snakeOrderKey w (j,true) :=
      fun h => Bool.noConfusion (congrArg Prod.snd (snakeOrderKey_injective w h))
    simp only [true_and, h₁, not_false_eq_true]
    constructor
    · intro h hcontr
      exact (not_lt_of_gt h) ((snakeOrderKey_cross w j i).mpr hcontr)
    · intro h
      exact lt_of_le_of_ne (le_of_not_gt (fun hc => h ((snakeOrderKey_cross w j i).mp hc))) hne.symm
  · rw [snakeOrderKey_cross]
    have h : ¬ Relation.ReflTransGen (snakeLayerRelation w) (j,false) (i,true) :=
      fun h => (not_le_of_gt hpos) (extension_reaches_le σ h)
    simp [h]
  · have h := snakeOrderKey_same w true i j (layer_decreases_within_chain σ i j true hpos)
    simp [not_lt_of_gt h]

def snakeExtensionVertex {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (i : Fin (2 * (n + 1) + 2)) : Fin (n + 2) × Bool :=
  (snakeNaturalLabel w).symm (σ.val i)

theorem extensionPosition_vertex {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (i : Fin (2 * (n + 1) + 2)) :
    snakeExtensionPosition σ (snakeExtensionVertex σ i) = i := by
  simp [snakeExtensionPosition, snakeExtensionVertex]

def snakeDescentCell {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (i : Fin (2 * (n + 1) + 1)) : Fin (n + 2) × Fin (n + 2) :=
  ((snakeExtensionVertex σ i.succ).1, (snakeExtensionVertex σ i.castSucc).1)

theorem snake_descent_iff {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (i : Fin (2 * (n + 1) + 1)) :
    σ.val i.succ < σ.val i.castSucc ↔
      (snakeExtensionVertex σ i.castSucc).2 = false ∧
      (snakeExtensionVertex σ i.succ).2 = true ∧
      snakeIncomparableCell w (snakeDescentCell σ i).1 (snakeDescentCell σ i).2 := by
  have hpos : snakeExtensionPosition σ (snakeExtensionVertex σ i.castSucc) <
      snakeExtensionPosition σ (snakeExtensionVertex σ i.succ) := by
    rw [extensionPosition_vertex, extensionPosition_vertex]
    exact Fin.castSucc_lt_succ
  simpa [snakeDescentCell, snakeExtensionVertex]
    using extension_descent_iff_cell σ _ _ hpos

theorem snake_descent_cells_decrease {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) {i j : Fin (2 * (n + 1) + 1)}
    (hi : σ.val i.succ < σ.val i.castSucc) (hj : σ.val j.succ < σ.val j.castSucc) (hij : i < j) :
    (snakeDescentCell σ j).1 < (snakeDescentCell σ i).1 ∧
      (snakeDescentCell σ j).2 < (snakeDescentCell σ i).2 := by
  obtain ⟨hiB, hiA, _⟩ := (snake_descent_iff σ i).mp hi
  obtain ⟨hjB, hjA, _⟩ := (snake_descent_iff σ j).mp hj
  constructor
  · apply layer_decreases_within_chain σ _ _ true
    have he (k : Fin (2 * (n + 1) + 1)) (hk : (snakeExtensionVertex σ k.succ).2 = true) :
        ((snakeDescentCell σ k).1,true) = snakeExtensionVertex σ k.succ :=
      Prod.ext rfl hk.symm
    rw [he i hiA, he j hjA, extensionPosition_vertex, extensionPosition_vertex]
    exact Fin.succ_lt_succ_iff.mpr hij
  · apply layer_decreases_within_chain σ _ _ false
    have he (k : Fin (2 * (n + 1) + 1)) (hk : (snakeExtensionVertex σ k.castSucc).2 = false) :
        ((snakeDescentCell σ k).2,false) = snakeExtensionVertex σ k.castSucc :=
      Prod.ext rfl hk.symm
    rw [he i hiB, he j hjB, extensionPosition_vertex, extensionPosition_vertex]
    exact Fin.castSucc_lt_castSucc_iff.mpr hij

def snakeDescentIndices {n : ℕ} {w : Fin (n + 1) → Bool} (σ : SnakeExtension w) :
    Finset (Fin (2 * (n + 1) + 1)) :=
  Finset.univ.filter (fun i => σ.val i.succ < σ.val i.castSucc)

def snakeExtensionCells {n : ℕ} {w : Fin (n + 1) → Bool} (σ : SnakeExtension w) :
    Finset (Fin (n + 2) × Fin (n + 2)) :=
  (snakeDescentIndices σ).image (snakeDescentCell σ)

def SnakeRookSet {n : ℕ} (w : Fin (n + 1) → Bool)
    (S : Finset (Fin (n + 2) × Fin (n + 2))) : Prop :=
  (∀ p ∈ S, snakeIncomparableCell w p.1 p.2) ∧
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
    (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)

theorem snakeExtensionCells_rook {n : ℕ} {w : Fin (n + 1) → Bool} (σ : SnakeExtension w) :
    SnakeRookSet w (snakeExtensionCells σ) := by
  constructor
  · rintro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact ((snake_descent_iff σ i).mp (Finset.mem_filter.mp hi).2).2.2
  · intro p hp q hq hpq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    have hi := (Finset.mem_filter.mp hi).2
    have hj := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne (fun he => hpq (congrArg (snakeDescentCell σ) he)) with hij | hij
    · exact Or.inr (snake_descent_cells_decrease σ hi hj hij)
    · exact Or.inl (snake_descent_cells_decrease σ hj hi hij)

theorem snakeExtensionCells_card {n : ℕ} {w : Fin (n + 1) → Bool} (σ : SnakeExtension w) :
    (snakeExtensionCells σ).card = descentCount σ.val := by
  unfold snakeExtensionCells
  rw [Finset.card_image_of_injOn, descentCount_eq_card]
  · rfl
  · intro i hi j hj he
    have hi := (Finset.mem_filter.mp hi).2
    have hj := (Finset.mem_filter.mp hj).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hij
    · exact (snake_descent_cells_decrease σ hi hj hij).1.ne' (congrArg Prod.fst he)
    · exact (snake_descent_cells_decrease σ hj hi hij).1.ne (congrArg Prod.fst he)

theorem extension_vertex_at_position {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (a : Fin (n + 2) × Bool) :
    snakeExtensionVertex σ (snakeExtensionPosition σ a) = a := by
  simp [snakeExtensionPosition, snakeExtensionVertex]

theorem snake_mem_extensionCells_iff {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (i j : Fin (n + 2)) :
    (i,j) ∈ snakeExtensionCells σ ↔
      snakeIncomparableCell w i j ∧
      (snakeExtensionPosition σ (j,false)).val + 1 =
        (snakeExtensionPosition σ (i,true)).val := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
    obtain ⟨hB, hA, hc⟩ := (snake_descent_iff σ k).mp (Finset.mem_filter.mp hk).2
    have hx : (snakeDescentCell σ k).1 = i := congrArg Prod.fst he
    have hy : (snakeDescentCell σ k).2 = j := congrArg Prod.snd he
    have hB' : snakeExtensionVertex σ k.castSucc = (j,false) :=
      Prod.ext hy hB
    have hA' : snakeExtensionVertex σ k.succ = (i,true) :=
      Prod.ext hx hA
    have ep := congrArg (snakeExtensionPosition σ) hB'
    have eq := congrArg (snakeExtensionPosition σ) hA'
    rw [extensionPosition_vertex] at ep eq
    refine ⟨?_, ?_⟩
    · rwa [he] at hc
    · rw [← ep, ← eq]
      rfl
  · rintro ⟨hcell, hadj⟩
    let pos := snakeExtensionPosition σ (j,false)
    have hlt : pos.val < 2 * (n + 1) + 1 := by
      have := (snakeExtensionPosition σ (i,true)).isLt
      change pos.val + 1 = _ at hadj
      omega
    let k : Fin (2 * (n + 1) + 1) := ⟨pos.val,hlt⟩
    have he₁ : k.castSucc = snakeExtensionPosition σ (j,false) := Fin.ext rfl
    have he₂ : k.succ = snakeExtensionPosition σ (i,true) := Fin.ext hadj
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (snake_descent_iff σ k).mpr ?_⟩, ?_⟩
    · unfold snakeDescentCell
      rw [he₁, he₂, extension_vertex_at_position, extension_vertex_at_position]
      exact ⟨rfl,rfl,hcell⟩
    · unfold snakeDescentCell
      rw [he₁, he₂, extension_vertex_at_position, extension_vertex_at_position]

theorem extension_pos_adjacent {n : ℕ} {w : Fin (n + 1) → Bool}
    (σ : SnakeExtension w) (p q : Fin (n + 2) × Bool)
    (hlt : snakeExtensionPosition σ p < snakeExtensionPosition σ q)
    (hNone : ∀ a, ¬ (snakeExtensionPosition σ p < snakeExtensionPosition σ a ∧
        snakeExtensionPosition σ a < snakeExtensionPosition σ q)) :
    (snakeExtensionPosition σ p).val + 1 = (snakeExtensionPosition σ q).val := by
  let pp := snakeExtensionPosition σ p
  let qp := snakeExtensionPosition σ q
  have hlt' : pp.val < qp.val := hlt
  have hle : pp.val + 1 ≤ qp.val := hlt'
  by_contra hne
  have hgap : pp.val + 1 < qp.val := lt_of_le_of_ne hle hne
  let middle : Fin (2 * (n + 1) + 2) := ⟨pp.val + 1, hgap.trans qp.isLt⟩
  apply hNone (snakeExtensionVertex σ middle)
  rw [extensionPosition_vertex]
  exact ⟨Nat.lt_succ_self _, hgap⟩
