import RookBoards
import SnakeRookSeries
import SnakeBoard

open scoped BigOperators
open Polynomial

namespace SnakeOrderCounting

variable {n : ℕ}

noncomputable def earlierBoard (w : Fin (n+1) → Bool) (k : Fin (n+2)) : Finset (Cell (n+2)) :=
  (snakeRookBoard w).filter (fun p => p.1 ≤ k ∧ p.2 ≤ k)

noncomputable def earlierBoardStrict (w : Fin (n+1) → Bool) (k : Fin (n+2)) : Finset (Cell (n+2)) :=
  (snakeRookBoard w).filter (fun p => p.1 < k ∧ p.2 < k)

def laterTriangle {m : ℕ} (k : Fin m) : Finset (Cell m) :=
  Finset.univ.filter (fun p => k < p.2 ∧ p.2 ≤ p.1)

def cornerColumn {m : ℕ} (k : Fin m) : Finset (Cell m) :=
  Finset.univ.filter (fun p => k < p.1 ∧ p.2 = k)

def afterCorner {m : ℕ} (k i : Fin m) : Finset (Cell m) :=
  (laterTriangle k).filter (fun q => i < q.1)

theorem snakeRookBoard_final_false (w : Fin (n+1) → Bool) (k : Fin (n+2))
    (hk : snakeLayerOddTag w k = true)
    (ht : ∀ m : Fin (n+2), k < m → snakeLayerOddTag w m = false) :
    snakeRookBoard w = (earlierBoard w k ∪ laterTriangle k) ∪ cornerColumn k := by
  ext p
  have hw : p ∈ snakeRookBoard w ↔ snakeIncomparableCell w p.1 p.2 :=
    mem_snakeRookBoard w p
  simp only [Finset.mem_union, earlierBoard, laterTriangle, cornerColumn, Finset.mem_filter,
    Finset.mem_univ, true_and, hw]
  rcases le_or_gt p.1 k with h₁ | h₁ <;> rcases le_or_gt p.2 k with h₂ | h₂
  · simp [h₁,h₂,not_lt_of_ge h₁,not_lt_of_ge h₂]
  · have hb := snake_cell_no_reverse_across_false_run w k p.1 p.2 ht h₁ h₂
    simp [hb, not_lt_of_ge h₁, not_le_of_gt h₂, (h₁.trans_lt h₂).not_ge]
  · have hb := snake_cell_across_false_run w k p.1 p.2 hk ht h₂ h₁
    simp [hb, not_le_of_gt h₁, not_lt_of_ge h₂, h₁]
  · have hb := snake_cell_within_false_run w k p.1 p.2 ht h₂
    simp [hb, not_le_of_gt h₁, h₂, h₂.ne']

theorem compatible_before_after (w : Fin (n+1) → Bool) (k : Fin (n+2))
    (hk : snakeLayerOddTag w k = true) (p : Cell (n+2)) (hp : p ∈ cornerColumn k) :
    compatibleBoard (earlierBoard w k ∪ laterTriangle k) p =
      earlierBoardStrict w k ∪ afterCorner k p.1 := by
  obtain ⟨hpr,hpc⟩ : k < p.1 ∧ p.2 = k := (Finset.mem_filter.mp hp).2
  ext q
  rw [mem_compatibleBoard]
  simp only [Finset.mem_union, earlierBoard, earlierBoardStrict, laterTriangle, afterCorner,
    Finset.mem_filter, Finset.mem_univ, true_and, CellBefore, hpc]
  constructor
  · rintro ⟨⟨hB,hqr,hqc⟩ | ⟨hqc,hcr⟩, horder⟩
    · have hlt : q.2 < k := by
        rcases horder with h | h
        · exact (h.2.not_ge hqc).elim
        · exact h.2
      have hn : q.1 ≠ k := by
        intro he
        exact (snake_cell_before_corner_of_false_run w k q.2 hk hlt)
          (he ▸ (mem_snakeRookBoard w q).mp hB)
      exact Or.inl ⟨hB, hqr.lt_of_ne hn, hlt⟩
    · rcases horder with h | h
      · exact Or.inr ⟨⟨hqc,hcr⟩,h.1⟩
      · exact (hqc.not_gt h.2).elim
  · rintro (⟨hB,hqr,hqc⟩ | ⟨⟨hqc,hcr⟩,hqr⟩)
    · exact ⟨Or.inl ⟨hB,hqr.le,hqc.le⟩, Or.inr ⟨hqr.trans hpr,hqc⟩⟩
    · exact ⟨Or.inr ⟨hqc,hcr⟩,Or.inl ⟨hqr,hqc⟩⟩

end SnakeOrderCounting

namespace SnakeOrderCounting

open scoped BigOperators
open Polynomial

theorem final_false_run_rookPolynomial {n : ℕ} (w : Fin (n+1) → Bool) (k : Fin (n+2))
    (hk : snakeLayerOddTag w k = true)
    (ht : ∀ m : Fin (n+2), k < m → snakeLayerOddTag w m = false) :
    rookPolynomial (snakeRookBoard w) =
      rookPolynomial (earlierBoard w k) * rookPolynomial (laterTriangle k) +
      X * (rookPolynomial (earlierBoardStrict w k) *
        ∑ p ∈ cornerColumn k, rookPolynomial (afterCorner k p.1)) := by
  have hsep : ∀ p ∈ earlierBoard w k, ∀ q ∈ laterTriangle k, CellBefore p q := by
    intro p hp q hq
    have hP := (Finset.mem_filter.mp hp).2
    have hQ := (Finset.mem_filter.mp hq).2
    exact ⟨hP.1.trans_lt (hQ.1.trans_le hQ.2), hP.2.trans_lt hQ.1⟩
  have hdis : Disjoint (earlierBoard w k ∪ laterTriangle k) (cornerColumn k) := by
    apply Finset.disjoint_left.mpr
    intro p hp hc
    have hC := (Finset.mem_filter.mp hc).2
    rcases Finset.mem_union.mp hp with hA | hB
    · exact hC.1.not_ge (Finset.mem_filter.mp hA).2.1
    · exact (Finset.mem_filter.mp hB).2.1.ne hC.2.symm
  have hcol : ∀ p ∈ cornerColumn k, ∀ q ∈ cornerColumn k, p.2 = q.2 := by
    intro p hp q hq
    exact (Finset.mem_filter.mp hp).2.2.trans (Finset.mem_filter.mp hq).2.2.symm
  rw [snakeRookBoard_final_false w k hk ht, rookPolynomial_add_incompatible_cells _ _ hdis hcol,
    rookPolynomial_union_of_separated _ _ hsep]
  congr 1
  apply congrArg ((X : ℝ[X]) * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [compatible_before_after w k hk p hp, rookPolynomial_union_of_separated]
  intro q hq r hr
  have hQ := (Finset.mem_filter.mp hq).2
  have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
  exact ⟨hQ.1.trans (hR.1.trans_le hR.2), hQ.2.trans hR.1⟩

end SnakeOrderCounting
