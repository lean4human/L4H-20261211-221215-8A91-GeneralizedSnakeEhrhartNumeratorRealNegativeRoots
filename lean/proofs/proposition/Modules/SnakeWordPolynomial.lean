import SnakeRunNarayana
import SnakeRecurrence

open Polynomial
namespace SnakeOrderCounting

def wordTag (w : List Bool) (i : Fin (w.length+1)) : Bool :=
  if hi : 0 < i.val then w[i.val-1]'(by have := i.isLt; omega) else false

noncomputable def snakeWordPolynomial (w : List Bool) : ℝ[X] :=
  rookPolynomial (taggedBoard (wordTag w))

theorem wordTag_take_agrees (w : List Bool) (k : ℕ) (hk : k ≤ w.length)
    (i : Fin ((w.take k).length+1)) :
    wordTag (w.take k) i = wordTag w (Fin.castLE (by rw [List.length_take, min_eq_left hk]; omega) i) := by
  by_cases hi : 0 < i.val
  · simp only [wordTag, Fin.val_castLE, dite_eq_left hi, List.getElem_take]
  · simp only [wordTag, Fin.val_castLE, dite_eq_right hi]

theorem snake_take_poly (w : List Bool) (k d : ℕ) (hk : k ≤ w.length)
    (hd : (w.take k).length+1 = d) (hle : d ≤ w.length+1) :
    snakeWordPolynomial (w.take k) =
      rookPolynomial (taggedBoard (wordTag w ∘ Fin.castLE hle)) := by
  subst d
  unfold snakeWordPolynomial
  congr 1
  apply taggedBoard_agrees_off_zero
  intro i _
  exact wordTag_take_agrees w k hk i

theorem rookPolynomial_ofFn (n : ℕ) (w : Fin (n+1) → Bool) :
    snakeWordPolynomial (List.ofFn w) = rookPolynomial (snakeRookBoard w) := by
  unfold snakeWordPolynomial
  rw [snakeRookBoard_tagged]
  let e : Cell ((List.ofFn w).length+1) ↪ Cell (n+2) :=
    prefixCells (by simp)
  have he (p q) : CellBefore (e p) (e q) ↔ CellBefore p q := Iff.rfl
  have hmap : (taggedBoard (wordTag (List.ofFn w))).map e =
      taggedBoard (snakeLayerOddTag w) := by
    have htag : taggedBoard (wordTag (List.ofFn w)) =
        taggedBoard (snakeLayerOddTag w ∘ Fin.castLE (by simp)) := by
      apply taggedBoard_agrees_off_zero
      intro i hi
      simp only [wordTag, snakeLayerOddTag, Fin.val_castLE, dite_eq_left hi,
        List.getElem_ofFn, Function.comp_apply]
    rw [htag]
    change (taggedBoard (snakeLayerOddTag w ∘ Fin.castLE _)).map (prefixCells _) = _
    rw [taggedBoard_prefix_map]
    apply Finset.filter_true_of_mem
    intro p _
    simpa only [List.length_ofFn] using And.intro p.1.isLt p.2.isLt
  rw [← hmap, rookPolynomial_map _ _ he]

theorem word_poly_of_all_false (w : List Bool)
    (h : ∀ i : Fin (w.length+1), 0 < i.val → wordTag w i = false) :
    snakeWordPolynomial w = narayanaRec (w.length+1) := by
  unfold snakeWordPolynomial
  have he : taggedBoard (wordTag w) = lowerTriangle (w.length+1) := by
    ext p
    rw [mem_taggedBoard]
    simp only [lowerTriangle, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro htag
      by_contra! hp
      have h₂ := htag.2 p.2 hp le_rfl
      rw [h p.2 (Nat.zero_lt_of_lt hp)] at h₂
      cases h₂
    · intro hp
      exact ⟨fun i hi _ => h i (Nat.zero_lt_of_lt hi),
        fun i hi hi' => (hi.not_ge (hi'.trans hp)).elim⟩
  rw [he, lowerTriangle_poly]

theorem word_poly_of_constant (w : List Bool) (b : Bool)
    (h : ∀ i : Fin (w.length+1), 0 < i.val → wordTag w i = b) :
    snakeWordPolynomial w = narayanaRec (w.length+1) := by
  cases b with
  | false => exact word_poly_of_all_false w h
  | true =>
    have he : taggedBoard (fun i => !wordTag w i) = lowerTriangle (w.length+1) := by
      ext p
      rw [mem_taggedBoard]
      simp only [lowerTriangle, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro htag
        by_contra! hp
        have h₂ := htag.2 p.2 hp le_rfl
        change (!wordTag w p.2) = true at h₂
        rw [h p.2 (Nat.zero_lt_of_lt hp)] at h₂
        cases h₂
      · intro hp
        exact ⟨fun i hi _ => by
          change (!wordTag w i) = false
          rw [h i (Nat.zero_lt_of_lt hi)]
          rfl,
          fun i hi hi' => (hi.not_ge (hi'.trans hp)).elim⟩
    unfold snakeWordPolynomial
    rw [← rookPolynomial_complement_tagged, he, lowerTriangle_poly]

theorem snakeWordPoly_cut (w : List Bool) (k : Fin (w.length+1)) (b : Bool)
    (hk : 0 < k.val) (hopp : wordTag w k ≠ b)
    (hafter : ∀ i, k < i → wordTag w i = b) :
    snakeWordPolynomial w =
      narayanaRec (w.length-k.val) * snakeWordPolynomial (w.take k.val) +
      narayanaG (w.length-k.val) * (X * snakeWordPolynomial (w.take (k.val-1))) := by
  have h := tagged_final_narayana (wordTag w) k b hk hopp hafter
  have hle : k.val ≤ w.length := Nat.le_of_lt_succ k.isLt
  have h₁ := snake_take_poly w k.val (k.val+1) hle
    (by rw [List.length_take, min_eq_left hle]) (Nat.succ_le_succ hle)
  have h₂ := snake_take_poly w (k.val-1) k.val (by omega)
    (by rw [List.length_take, min_eq_left (by omega : k.val-1 ≤ w.length)]; omega) k.isLt.le
  have hdeg : w.length+1-k.val-1 = w.length-k.val := by omega
  rw [hdeg] at h
  rw [← h₁, ← h₂] at h
  change rookPolynomial (taggedBoard (wordTag w)) = _
  rw [h]
  ring

end SnakeOrderCounting

namespace SnakeOrderCounting

open Polynomial

theorem snakeWordPolynomial_initial : snakeWordPolynomial [] = narayanaRec 1 :=
  word_poly_of_constant [] false (by intro i hi; have := i.isLt; simp only [List.length_nil] at this; omega)

theorem snakeWordPolynomial_step (w : List Bool) (hw : w ≠ []) :
    (snakeWordPolynomial w.dropLast = narayanaRec w.length ∧
      snakeWordPolynomial w = narayanaRec (w.length+1)) ∨
    ∃ (u : List Bool) (r : ℕ), u ≠ [] ∧ u.length < w.length ∧
      (r+1)+(u.length+1) = w.length+1 ∧
      snakeWordPolynomial w.dropLast =
        narayanaRec r * snakeWordPolynomial u + narayanaG r * (X * snakeWordPolynomial u.dropLast) ∧
      snakeWordPolynomial w =
        narayanaRec (r+1) * snakeWordPolynomial u +
          narayanaG (r+1) * (X * snakeWordPolynomial u.dropLast) := by
  classical
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw
  let c : Fin (w.length+1) := Fin.last w.length
  let b := wordTag w c
  let S := Finset.univ.filter (fun i : Fin (w.length+1) => 0 < i.val ∧ wordTag w i ≠ b)
  have hdrop : w.dropLast.length = w.length-1 := List.length_dropLast
  have htag (i : Fin (w.dropLast.length+1)) :
      wordTag w.dropLast i = wordTag w (Fin.castLE (by omega) i) := by
    by_cases hi : 0 < i.val
    · simp only [wordTag, Fin.val_castLE, dite_eq_left hi, List.getElem_dropLast]
    · simp only [wordTag, Fin.val_castLE, dite_eq_right hi]
  by_cases hS : S.Nonempty
  · let k := S.max' hS
    have hkS : k ∈ S := Finset.max'_mem S hS
    obtain ⟨hkpos, hkopp⟩ := (Finset.mem_filter.mp hkS).2
    have hklt : k.val < w.length := by
      by_contra! h
      have he : k = c := Fin.ext (by have := k.isLt; change k.val = w.length; omega)
      exact hkopp (congrArg (wordTag w) he)
    have ht (i : Fin (w.length+1)) (hki : k < i) : wordTag w i = b := by
      by_contra h
      have hi : i ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hkpos.trans hki, h⟩
      exact hki.not_ge (Finset.le_max' _ _ hi)
    let u := w.take k.val
    have hu : u.length = k.val := by simp [u, Nat.le_of_lt hklt]
    have hun : u ≠ [] := by intro h; rw [h, List.length_nil] at hu; omega
    have hude : u.dropLast = w.take (k.val-1) := by
      simp only [List.dropLast_eq_take, hu, u, List.take_take,
        min_eq_left (Nat.sub_le _ _)]
    let r := w.length-1-k.val
    have hr : r+1 = w.length-k.val := by dsimp [r]; omega
    right
    refine ⟨u,r,hun,hu ▸ hklt,by rw [hr, hu]; omega,?_,?_⟩
    · by_cases hcut : k.val = w.dropLast.length
      · have he : w.dropLast = u := by simp [u, List.dropLast_eq_take, hcut]
        have hr0 : r = 0 := by dsimp [r]; omega
        rw [he, hr0, narayanaG_zero]
        simp [narayanaRec]
      · let j : Fin (w.dropLast.length+1) := ⟨k.val, by omega⟩
        have he : Fin.castLE (by omega : w.dropLast.length+1 ≤ w.length+1) j = k := Fin.ext rfl
        have hj : wordTag w.dropLast j ≠ b := by rwa [htag j, he]
        have hcase := snakeWordPoly_cut w.dropLast j b hkpos hj (fun i hi => by
          rw [htag i]
          apply ht
          exact hi)
        have h₁ : w.dropLast.take k.val = u := by
          simp [u, List.dropLast_eq_take, List.take_take, min_eq_left (by omega : k.val ≤ w.length-1)]
        have h₂ : w.dropLast.take (k.val-1) = u.dropLast := by
          simp [hude, List.dropLast_eq_take, List.take_take,
            min_eq_left (by omega : k.val-1 ≤ w.length-1)]
        change _ = narayanaRec (w.dropLast.length-k.val) * snakeWordPolynomial (w.dropLast.take k.val) +
          narayanaG (w.dropLast.length-k.val) * (X * snakeWordPolynomial (w.dropLast.take (k.val-1))) at hcase
        rw [h₁, h₂, hdrop] at hcase
        exact hcase
    · rw [hr, hude]
      exact snakeWordPoly_cut w k b hkpos hkopp ht
  · have hconst (i : Fin (w.length+1)) (hi : 0 < i.val) : wordTag w i = b := by
      by_contra h
      exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,h⟩⟩
    left
    refine ⟨?_,word_poly_of_constant w b hconst⟩
    have hd := word_poly_of_constant w.dropLast b fun i hi => (htag i).trans (hconst _ hi)
    rw [hdrop, show w.length-1+1 = w.length by omega] at hd
    exact hd

end SnakeOrderCounting

namespace SnakeOrderCounting

open Polynomial

theorem snakeWordPolynomial_monic (w : List Bool) :
    IsMonicOfDegree (snakeWordPolynomial w) (w.length+1) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h len ih =>
    rw [← hlen]
    by_cases hw : w = []
    · subst w
      rw [snakeWordPolynomial_initial]
      exact narayanaRec_monic 1
    · rcases snakeWordPolynomial_step w hw with ⟨_, hconst⟩ |
        ⟨u,r,hun,hult,hlen',_, hstep⟩
      · rw [hconst]
        exact narayanaRec_monic (w.length+1)
      · have hMon := ih u.length (hlen ▸ hult) u rfl
        have hu : 0 < u.length := List.length_pos_iff.mpr hun
        have hde : u.dropLast.length+1 = u.length := by rw [List.length_dropLast]; omega
        have hlt : u.dropLast.length < len := by
          rw [← hlen]
          omega
        have hDrop := ih u.dropLast.length hlt u.dropLast rfl
        rw [hde] at hDrop
        have hprod := (narayanaRec_monic (r+1)).mul hMon
        rw [hlen'] at hprod
        rw [hstep]
        apply hprod.add_right
        have hn : (narayanaG (r+1)).natDegree ≤ r := by
          have hdeg := narayanaG_degree (r+1)
          by_cases hz : narayanaG (r+1) = 0
          · simp [hz]
          · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr hdeg)
        have hd : (X * snakeWordPolynomial u.dropLast).natDegree ≤ 1+u.length :=
          natDegree_mul_le.trans (by rw [natDegree_X, hDrop.natDegree_eq])
        exact natDegree_mul_le.trans_lt (by omega)

theorem snakeWordPolynomial_constant_pos (w : List Bool) :
    0 < (snakeWordPolynomial w).eval 0 := by
  classical
  let B := taggedBoard (wordTag w)
  let e : IncreasingRooks B := ⟨∅, by simp, by simp⟩
  change 0 < (rookPolynomial B).eval 0
  unfold rookPolynomial
  rw [eval_finsetSum]
  have hp : 0 < (X ^ e.val.card : ℝ[X]).eval 0 := by simp [e]
  exact hp.trans_le (Finset.single_le_sum
    (f := fun s : IncreasingRooks B => (X ^ s.val.card : ℝ[X]).eval 0)
    (fun s _ => by simp only [eval_pow, eval_X]; exact pow_nonneg (by norm_num) _)
    (Finset.mem_univ e))

theorem snakeWordPolynomial_recurrence : SnakePolynomialRecurrence snakeWordPolynomial where
  monic := snakeWordPolynomial_monic
  constant_pos := snakeWordPolynomial_constant_pos
  initial := snakeWordPolynomial_initial
  step := fun w hw => by
    rcases snakeWordPolynomial_step w hw with he | ⟨u,k,hu,hlt,_,h₁,h₂⟩
    · exact Or.inl he
    · exact Or.inr ⟨u,k,hu,hlt,h₁,h₂⟩

end SnakeOrderCounting
