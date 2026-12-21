import EhrhartNumerator

def frozenSnakeUpper {n : ℕ} (w : Fin (n + 1) → Bool) (i : Fin (n + 1)) : ℕ :=
  let step := i.val + 1
  let previous : Fin (n + 1) := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  let useLeft := if i.val = 0 then w i else decide (w previous ≠ w i)
  if useLeft then 2 * step - 1 else 2 * step

def frozenSnakeCovers {n : ℕ} (w : Fin (n + 1) → Bool) : List (ℕ × ℕ) :=
  [(1, 0), (2, 0), (3, 1), (3, 2)] ++
    (List.finRange (n + 1)).flatMap fun i =>
      let step := i.val + 1
      [(2 * step + 3, 2 * step + 1), (2 * step + 3, 2 * step + 2),
        (2 * step + 2, frozenSnakeUpper w i)]

theorem frozenSnake_odd_cover {n : ℕ} (w : Fin (n + 1) → Bool) {j : ℕ}
    (hj : j ≤ n + 1) :
    (2 * (j + 1) + 1, 2 * j + 1) ∈ frozenSnakeCovers w ∧
      (2 * (j + 1) + 1, 2 * j + 2) ∈ frozenSnakeCovers w := by
  cases j with
  | zero => simp [frozenSnakeCovers]
  | succ k =>
    let i : Fin (n + 1) := ⟨k, by omega⟩
    have hi : i ∈ List.finRange (n + 1) := by simp
    constructor
    · apply List.mem_append_right _
      apply List.mem_flatMap.mpr
      exact ⟨i, hi, by simp [i]; omega⟩
    · apply List.mem_append_right _
      apply List.mem_flatMap.mpr
      exact ⟨i, hi, by simp [i]; omega⟩

theorem frozenSnake_even_cover {n : ℕ} (w : Fin (n + 1) → Bool) {j : ℕ}
    (hj : j ≤ n + 1) :
    j = 0 ∨ (2 * j + 2, 2 * (j - 1) + 1) ∈ frozenSnakeCovers w ∨
      (2 * j + 2, 2 * (j - 1) + 2) ∈ frozenSnakeCovers w := by
  cases j with
  | zero => exact Or.inl rfl
  | succ k =>
    let i : Fin (n + 1) := ⟨k, by omega⟩
    have hi : i ∈ List.finRange (n + 1) := by simp
    have hpair : (2 * (i.val + 1) + 2, frozenSnakeUpper w i) ∈ frozenSnakeCovers w := by
      apply List.mem_append_right _
      apply List.mem_flatMap.mpr
      exact ⟨i, hi, by simp⟩
    have he : frozenSnakeUpper w i = 2 * k + 1 ∨ frozenSnakeUpper w i = 2 * k + 2 := by
      let previous : Fin (n + 1) := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      let flag := if i.val = 0 then w i else decide (w previous ≠ w i)
      change (if flag then 2 * (k + 1) - 1 else 2 * (k + 1)) = 2 * k + 1 ∨
        (if flag then 2 * (k + 1) - 1 else 2 * (k + 1)) = 2 * k + 2
      by_cases hf : flag = true
      · rw [ite_eq_left hf]
        left
        omega
      · rw [ite_eq_right hf]
        right
        omega
    rcases he with he | he
    · exact Or.inr (Or.inl (by simpa [he, i, Nat.succ_eq_add_one] using hpair))
    · exact Or.inr (Or.inr (by simpa [he, i, Nat.succ_eq_add_one] using hpair))

theorem frozenSnake_extrema {n t : ℕ} (w : Fin (n + 1) → Bool)
    (labels : ℕ → Fin (t + 1))
    (h : ∀ a b, (a, b) ∈ frozenSnakeCovers w → labels a ≤ labels b) :
    ∀ j < 2 * (n + 1) + 4,
      labels (2 * (n + 1) + 3) ≤ labels j ∧ labels j ≤ labels 0 := by
  have hodd (j : ℕ) (hj : j ≤ n + 2) : labels (2 * j + 1) ≤ labels 0 := by
    induction j with
    | zero => exact h 1 0 (by simp [frozenSnakeCovers])
    | succ k ih =>
      exact (h _ _ (frozenSnake_odd_cover w (by omega : k ≤ n + 1)).1).trans (ih (by omega))
  have heven (j : ℕ) (hj : j ≤ n + 1) : labels (2 * j + 2) ≤ labels 0 := by
    induction j with
    | zero => exact h 2 0 (by simp [frozenSnakeCovers])
    | succ k ih =>
      rcases frozenSnake_even_cover w hj with he | he | he
      · omega
      · exact (h _ _ he).trans (hodd k (by omega))
      · exact (h _ _ he).trans (ih (by omega))
  have hchain (b : ℕ) (hb : b ≤ n + 2) (a : ℕ) (ha : a ≤ b) :
      labels (2 * b + 1) ≤ labels (2 * a + 1) := by
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact le_rfl
    | succ k ih =>
      by_cases he : a = k + 1
      · subst a
        exact le_rfl
      · exact (h _ _ (frozenSnake_odd_cover w (by omega : k ≤ n + 1)).1).trans
          (ih (by omega) (by omega))
  have hbottom (j : ℕ) (hj : j ≤ n + 2) :
      labels (2 * (n + 1) + 3) ≤ labels (2 * j + 1) := by
    have he : 2 * (n + 1) + 3 = 2 * (n + 2) + 1 := by omega
    rw [he]
    exact hchain (n + 2) le_rfl j hj
  intro j hj
  rcases j with _ | j
  · exact ⟨(hbottom 0 (by omega)).trans (h 1 0 (by simp [frozenSnakeCovers])), le_rfl⟩
  · by_cases hp : (j + 1) % 2 = 0
    · let a := (j + 1) / 2 - 1
      have he : j + 1 = 2 * a + 2 := by dsimp [a]; omega
      have ha : a ≤ n + 1 := by omega
      rw [he]
      exact ⟨(hbottom (a + 1) (by omega)).trans
        (h _ _ (frozenSnake_odd_cover w ha).2), heven a ha⟩
    · let a := (j + 1) / 2
      have he : j + 1 = 2 * a + 1 := by dsimp [a]; omega
      have ha : a ≤ n + 2 := by omega
      rw [he]
      exact ⟨hbottom a ha, hodd a ha⟩

theorem frozenSnake_cover_decreases {n : ℕ} (w : Fin (n + 1) → Bool) {a b : ℕ}
    (h : (a,b) ∈ frozenSnakeCovers w) : a < 2 * (n + 1) + 4 ∧ b < a := by
  unfold frozenSnakeCovers at h
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hi
    have hiBound := i.isLt
    rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · omega
    · omega
    · constructor
      · omega
      · have hx : frozenSnakeUpper w i ≤ 2 * (i.val + 1) := by
          unfold frozenSnakeUpper
          split <;> dsimp <;> split <;> omega
        omega

def frozenSnakeIndex (n : ℕ) :
    Option (Option (Fin (2 * (n + 1) + 2))) ≃ Fin (2 * (n + 1) + 4) where
  toFun
    | none => ⟨2 * (n + 1) + 3, by omega⟩
    | some none => ⟨0, by omega⟩
    | some (some j) => ⟨j.val + 1, by have := j.isLt; omega⟩
  invFun j :=
    if h : j.val = 0 then some none else
      if he : j.val = 2 * (n + 1) + 3 then none else
        some (some ⟨j.val - 1, by have := j.isLt; omega⟩)
  left_inv a := by
    rcases a with _ | (_ | j)
    · simp
    · simp
    · have hj := j.isLt
      simp
      omega
  right_inv j := by
    have hlt := j.isLt
    dsimp
    by_cases hz : j.val = 0
    · rw [ite_eq_left hz]
      exact Fin.ext hz.symm
    · rw [ite_eq_right hz]
      by_cases he : j.val = 2 * (n + 1) + 3
      · rw [dite_eq_left he]
        exact Fin.ext he.symm
      · rw [dite_eq_right he]
        apply Fin.ext
        change j.val - 1 + 1 = j.val
        omega

def interiorSnakeRelation {n : ℕ} (w : Fin (n + 1) → Bool)
    (a b : Fin (2 * (n + 1) + 2)) : Prop :=
  (a.val + 1, b.val + 1) ∈ frozenSnakeCovers w

def frozenSnakeLabelEquiv {n : ℕ} (w : Fin (n + 1) → Bool) (t : ℕ) :
    BoundedRelLabels (fun a b : Fin (2 * (n + 1) + 4) => (a.val,b.val) ∈ frozenSnakeCovers w) t ≃
      BoundedRelLabels (addRelBottom (addRelTop (interiorSnakeRelation w))) t where
  toFun f := ⟨f.val ∘ frozenSnakeIndex n, by
    let labels (j : ℕ) := if hj : j < 2 * (n + 1) + 4 then f.val ⟨j,hj⟩ else 0
    have hl (a : Fin (2 * (n + 1) + 4)) : labels a.val = f.val a := by
      simp [labels, a.isLt]
    have hLabels (a b : ℕ) (h : (a,b) ∈ frozenSnakeCovers w) : labels a ≤ labels b := by
      have hb := frozenSnake_cover_decreases w h
      rw [hl ⟨a,hb.1⟩, hl ⟨b,hb.2.trans hb.1⟩]
      exact f.property _ _ h
    have hx := frozenSnake_extrema w labels hLabels
    intro a b h
    have ha := hx (frozenSnakeIndex n a).val (frozenSnakeIndex n a).isLt
    have hb := hx (frozenSnakeIndex n b).val (frozenSnakeIndex n b).isLt
    rcases a with _ | (_ | a) <;> rcases b with _ | (_ | b)
    all_goals try exact le_rfl
    all_goals try exact h.elim
    · simp only [Function.comp_apply, ← hl]
      exact hb.1
    · simp only [Function.comp_apply, ← hl]
      exact hb.1
    · simp only [Function.comp_apply, ← hl]
      exact ha.2
    · exact f.property _ _ h⟩
  invFun f := ⟨f.val ∘ (frozenSnakeIndex n).symm, by
    intro a b h
    apply f.property
    let e := frozenSnakeIndex n
    have he (x y) (hxy : ((e x).val,(e y).val) ∈ frozenSnakeCovers w) :
        addRelBottom (addRelTop (interiorSnakeRelation w)) x y := by
      have hdec := (frozenSnake_cover_decreases w hxy).2
      rcases x with _ | (_ | x) <;> rcases y with _ | (_ | y)
      all_goals try exact trivial
      all_goals try exact hxy
      all_goals simp [e, frozenSnakeIndex] at hdec
      · have := x.isLt
        omega
    apply he
    simpa only [e, Equiv.apply_symm_apply] using h⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    simp
  right_inv f := by
    apply Subtype.ext
    funext a
    simp
