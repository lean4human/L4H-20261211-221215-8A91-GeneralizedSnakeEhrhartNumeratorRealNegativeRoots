import LinearExtensions
import Mathlib.Order.Hom.PowersetCard

open scoped BigOperators
namespace SnakeOrderCounting

def riseBefore {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) : ℕ :=
  ∑ k ∈ Finset.range i.val,
    if h : k+1 < n+1 then
      if σ ⟨k, by omega⟩ < σ ⟨k+1,h⟩ then 1 else 0
    else 0

theorem riseBefore_succ {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    riseBefore σ i.succ = riseBefore σ i.castSucc +
      if σ i.castSucc < σ i.succ then 1 else 0 := by
  unfold riseBefore
  simp only [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ]
  rw [dite_eq_left (by omega : i.val+1 < n+1)]
  rfl

theorem riseBefore_mono {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Monotone (riseBefore σ) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [riseBefore_succ]
  omega

theorem stableTuple_adjacent {n t : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (g : Fin (n+1) → Fin (t+1)) :
    (Monotone g ∧ (∀ i j, i < j → g i = g j → σ i < σ j)) ↔
      ∀ i : Fin n, g i.castSucc ≤ g i.succ ∧
        (σ i.castSucc < σ i.succ ∨ g i.castSucc < g i.succ) := by
  let key := fun i : Fin (n+1) => toLex (g i, σ i)
  have full :
      (Monotone g ∧ (∀ i j, i < j → g i = g j → σ i < σ j)) ↔ StrictMono key := by
    constructor
    · intro h i j hij
      rcases (h.1 hij.le).eq_or_lt with he | hl
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨he, h.2 i j hij he⟩)
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hl)
    · intro h
      constructor
      · intro i j hij
        rcases hij.eq_or_lt with he | hl
        · subst j
          exact le_rfl
        · rcases Prod.Lex.toLex_lt_toLex.mp (h hl) with hs | ⟨he, _⟩
          · exact hs.le
          · exact he.le
      · intro i j hij he
        exact ((Prod.Lex.toLex_lt_toLex.mp (h hij)).resolve_left he.not_lt).2
  rw [full, Fin.strictMono_iff_lt_succ]
  constructor
  · intro h i
    rcases Prod.Lex.toLex_lt_toLex.mp (h i) with hl | ⟨he, hs⟩
    · exact ⟨hl.le, Or.inr hl⟩
    · exact ⟨he.le, Or.inl hs⟩
  · intro h i
    rcases (h i).1.eq_or_lt with he | hl
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨he, (h i).2.resolve_right he.not_lt⟩)
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hl)

end SnakeOrderCounting

namespace SnakeOrderCounting

def StrictTuple (n m : ℕ) := {f : Fin n → Fin m // StrictMono f}

theorem stretch_strict {n t : ℕ} (σ : Equiv.Perm (Fin (n+1))) (g : StableTuple t σ) :
    StrictMono (fun i => (g.val i).val + riseBefore σ i) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h := (stableTuple_adjacent σ g.val).mp g.property i
  rw [riseBefore_succ]
  by_cases hs : σ i.castSucc < σ i.succ
  · rw [ite_eq_left hs]
    exact Nat.add_lt_add_of_le_of_lt h.1 (by omega)
  · rw [ite_eq_right hs, add_zero]
    exact Nat.add_lt_add_right (h.2.resolve_left hs) _

theorem strict_tuple_at_least_index {n m : ℕ} (g : StrictTuple (n+1) m) (i : Fin (n+1)) :
    i.val ≤ (g.val i).val := by
  have hmono : Monotone (fun j : Fin (n+1) => ((g.val j).val : ℤ) - j.val) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    have hl := g.property ((Fin.castSucc_lt_succ (i := j)))
    change (g.val j.castSucc).val < (g.val j.succ).val at hl
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    omega
  have hzero := hmono (Fin.zero_le i)
  change ((g.val (0 : Fin (n+1))).val : ℤ) - 0 ≤ ((g.val i).val : ℤ) - i.val at hzero
  omega

theorem riseBefore_le_index {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
    riseBefore σ i ≤ i.val := by
  unfold riseBefore
  have h := Finset.sum_le_sum (s := Finset.range i.val)
    (f := fun k => if hk : k+1 < n+1 then
      if σ ⟨k, by omega⟩ < σ ⟨k+1,hk⟩ then 1 else 0 else 0)
    (g := fun _ => 1) (by
      intro k _
      split
      · split <;> omega
      · omega)
  simpa using h

def stretchStableTuple {n t : ℕ} (σ : Equiv.Perm (Fin (n+1))) (g : StableTuple t σ) :
    StrictTuple (n+1) (t+1+riseBefore σ (Fin.last n)) :=
  ⟨fun i => ⟨(g.val i).val + riseBefore σ i,
    Nat.add_lt_add_of_lt_of_le (g.val i).isLt (riseBefore_mono σ (Fin.le_last i))⟩,
    fun _ _ h => stretch_strict σ g h⟩

theorem shrinkTuple_mono {n t : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (g : StrictTuple (n+1) (t+1+riseBefore σ (Fin.last n))) :
    Monotone (fun i => (g.val i).val - riseBefore σ i) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have hs := g.property ((Fin.castSucc_lt_succ (i := i)))
  change (g.val i.castSucc).val < (g.val i.succ).val at hs
  rw [riseBefore_succ]
  split <;> omega

def shrinkStableTuple {n t : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (g : StrictTuple (n+1) (t+1+riseBefore σ (Fin.last n))) : StableTuple t σ := by
  let z : Fin (n+1) → Fin (t+1) := fun i =>
    ⟨(g.val i).val - riseBefore σ i, by
      have hle := shrinkTuple_mono σ g (Fin.le_last i)
      dsimp only at hle
      have htop : (g.val (Fin.last n)).val < t+1+riseBefore σ (Fin.last n) := (g.val (Fin.last n)).isLt
      omega⟩
  refine ⟨z, (stableTuple_adjacent σ z).mpr ?_⟩
  intro i
  refine ⟨shrinkTuple_mono σ g ((Fin.castSucc_lt_succ (i := i))).le, ?_⟩
  by_cases hs : σ i.castSucc < σ i.succ
  · exact Or.inl hs
  · right
    change (g.val i.castSucc).val - riseBefore σ i.castSucc <
      (g.val i.succ).val - riseBefore σ i.succ
    rw [riseBefore_succ, ite_eq_right hs, add_zero]
    have hl := g.property ((Fin.castSucc_lt_succ (i := i)))
    change (g.val i.castSucc).val < (g.val i.succ).val at hl
    have hle := (riseBefore_le_index σ i.castSucc).trans (strict_tuple_at_least_index g i.castSucc)
    omega

def stableTupleEquivStrict {n t : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    StableTuple t σ ≃ StrictTuple (n+1) (t+1+riseBefore σ (Fin.last n)) where
  toFun := stretchStableTuple σ
  invFun := shrinkStableTuple σ
  left_inv g := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (g.val i).val + riseBefore σ i - riseBefore σ i = (g.val i).val
    omega
  right_inv g := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (g.val i).val - riseBefore σ i + riseBefore σ i = (g.val i).val
    exact Nat.sub_add_cancel ((riseBefore_le_index σ i).trans (strict_tuple_at_least_index g i))

end SnakeOrderCounting

namespace SnakeOrderCounting

noncomputable def strictTupleEquivPowerset (n m : ℕ) :
    StrictTuple n m ≃ Set.powersetCard (Fin m) n := by
  let e : StrictTuple n m ≃ (Fin n ↪o Fin m) :=
    { toFun := fun f => OrderEmbedding.ofStrictMono f.val f.property
      invFun := fun f => ⟨f, f.strictMono⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => DFunLike.ext _ _ (fun _ => rfl) }
  exact e.trans Set.powersetCard.ofFinEmbEquiv

theorem strictTuple_card (n m : ℕ) : Nat.card (StrictTuple n m) = m.choose n := by
  rw [Nat.card_congr (strictTupleEquivPowerset n m), Set.powersetCard.card]
  simp

def descentCount {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : ℕ :=
  n - riseBefore σ (Fin.last n)

theorem stableTuple_card {n t : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    Nat.card (StableTuple t σ) = (t+(n+1)-descentCount σ).choose (n+1) := by
  rw [Nat.card_congr (stableTupleEquivStrict σ), strictTuple_card]
  have hr : riseBefore σ (Fin.last n) ≤ n := riseBefore_le_index σ (Fin.last n)
  have heq : t+1+riseBefore σ (Fin.last n) = t+(n+1)-descentCount σ := by
    unfold descentCount
    omega
  rw [heq]

theorem order_count_binomial {n : ℕ} (R : Fin (n+1) → Fin (n+1) → Prop) (t : ℕ)
    (naturalLabel : ∀ a b, R a b → a ≤ b) :
    Nat.card (BoundedRelLabels R t) =
      ∑ σ : LinearExtensions R, (t+(n+1)-descentCount σ.val).choose (n+1) := by
  rw [count_by_linearExtensions R t naturalLabel]
  exact Finset.sum_congr rfl fun _ _ => stableTuple_card _

end SnakeOrderCounting

namespace SnakeOrderCounting

theorem riseBefore_last_eq {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    riseBefore σ (Fin.last n) = (Finset.univ.filter
      (fun i : Fin n => σ i.castSucc < σ i.succ)).card := by
  unfold riseBefore
  rw [Fin.val_last, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [dite_eq_left (by have h := k.isLt; omega)]
  rfl

theorem descentCount_eq_card {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    descentCount σ = (Finset.univ.filter (fun i : Fin n => σ i.succ < σ i.castSucc)).card := by
  unfold descentCount
  rw [riseBefore_last_eq]
  have disjoint : Disjoint (Finset.univ.filter (fun i : Fin n => σ i.castSucc < σ i.succ))
      (Finset.univ.filter (fun i : Fin n => σ i.succ < σ i.castSucc)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp hi).2.not_gt (Finset.mem_filter.mp hj).2
  have exhaustive : Finset.univ.filter (fun i : Fin n => σ i.castSucc < σ i.succ) ∪
      Finset.univ.filter (fun i : Fin n => σ i.succ < σ i.castSucc) = Finset.univ := by
    ext i
    have hne : σ i.castSucc ≠ σ i.succ :=
      fun he => (Fin.castSucc_lt_succ (i := i)).ne (σ.injective he)
    simp [lt_or_gt_of_ne hne]
  have hcard := Finset.card_union_of_disjoint disjoint
  rw [exhaustive, Finset.card_univ, Fintype.card_fin] at hcard
  omega

end SnakeOrderCounting
