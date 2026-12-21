import SnakeLayers

theorem snake_cell_diagonal {n : ℕ} (w : Fin (n + 1) → Bool) (i : Fin (n + 2)) :
    snakeIncomparableCell w i i := by
  exact ⟨fun _ hm hmi => (not_le_of_gt hm hmi).elim,
    fun _ hm hmi => (not_le_of_gt hm hmi).elim⟩

theorem snake_cell_across_false_run {n : ℕ} (w : Fin (n + 1) → Bool)
    (k i j : Fin (n + 2)) (hprev : snakeLayerOddTag w k = true)
    (hlater : ∀ m : Fin (n + 2), k < m → snakeLayerOddTag w m = false)
    (hj : j ≤ k) (hi : k < i) :
    snakeIncomparableCell w i j ↔ j = k := by
  constructor
  · intro h
    by_contra hne
    have hk := h.1 k (lt_of_le_of_ne hj hne) hi.le
    rw [hprev] at hk
    cases hk
  · rintro rfl
    refine ⟨fun m hm _ => hlater m hm, ?_⟩
    exact fun _ hm hk => (not_le_of_gt (hi.trans hm) hk).elim

theorem snake_cell_no_reverse_across_false_run {n : ℕ}
    (w : Fin (n + 1) → Bool) (k i j : Fin (n + 2))
    (hlater : ∀ m : Fin (n + 2), k < m → snakeLayerOddTag w m = false)
    (hi : i ≤ k) (hj : k < j) :
    ¬ snakeIncomparableCell w i j := by
  intro h
  have htag := h.2 j (hi.trans_lt hj) le_rfl
  rw [hlater j hj] at htag
  cases htag

theorem snake_cell_within_false_run {n : ℕ} (w : Fin (n + 1) → Bool)
    (k i j : Fin (n + 2))
    (hlater : ∀ m : Fin (n + 2), k < m → snakeLayerOddTag w m = false)
    (hj : k < j) :
    snakeIncomparableCell w i j ↔ j ≤ i := by
  constructor
  · intro h
    by_contra hji
    have htag := h.2 j (lt_of_not_ge hji) le_rfl
    rw [hlater j hj] at htag
    cases htag
  · intro hji
    exact ⟨fun m hm _ => hlater m (hj.trans hm), fun m hm hmj =>
      (not_le_of_gt hm (hmj.trans hji)).elim⟩

theorem snake_cell_before_corner_of_false_run {n : ℕ} (w : Fin (n + 1) → Bool)
    (k j : Fin (n + 2)) (hprev : snakeLayerOddTag w k = true) (hj : j < k) :
    ¬ snakeIncomparableCell w k j := by
  intro h
  have htag := h.1 k hj le_rfl
  rw [hprev] at htag
  cases htag

theorem snake_cell_complement_swap {n : ℕ} (w : Fin (n + 1) → Bool) (i j : Fin (n + 2)) :
    snakeIncomparableCell (fun k => !w k) i j ↔ snakeIncomparableCell w j i := by
  have hf (m : Fin (n + 2)) (hm : 0 < m.val) :
      snakeLayerOddTag (fun k => !w k) m = !(snakeLayerOddTag w m) := by
    simp only [snakeLayerOddTag, dite_eq_left hm]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro m hm hmj
      have hp : 0 < m.val := (Nat.zero_le _).trans_lt (show i.val < m.val from hm)
      have h := h₂ m hm hmj
      rw [hf m hp] at h
      cases he : snakeLayerOddTag w m <;> simp_all
    · intro m hm hmi
      have hp : 0 < m.val := (Nat.zero_le _).trans_lt (show j.val < m.val from hm)
      have h := h₁ m hm hmi
      rw [hf m hp] at h
      cases he : snakeLayerOddTag w m <;> simp_all
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro m hm hmi
      have hp : 0 < m.val := (Nat.zero_le _).trans_lt (show j.val < m.val from hm)
      rw [hf m hp, h₂ m hm hmi]
      rfl
    · intro m hm hmj
      have hp : 0 < m.val := (Nat.zero_le _).trans_lt (show i.val < m.val from hm)
      rw [hf m hp, h₁ m hm hmj]
      rfl
