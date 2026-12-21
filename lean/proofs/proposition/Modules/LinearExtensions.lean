import OrderCount

open scoped BigOperators

namespace SnakeOrderCounting

def LinearExtensions {n : ℕ} (R : Fin n → Fin n → Prop) :=
  {σ : Equiv.Perm (Fin n) // ∀ a b, R a b → σ.symm a ≤ σ.symm b}

def StableTuple {n : ℕ} (t : ℕ) (σ : Equiv.Perm (Fin n)) :=
  {g : Fin n → Fin (t+1) // Monotone g ∧
    ∀ i j, i < j → g i = g j → σ i < σ j}

instance {n : ℕ} (R : Fin n → Fin n → Prop) : Finite (LinearExtensions R) :=
  inferInstanceAs (Finite {_σ : Equiv.Perm (Fin n) // _})

noncomputable instance {n : ℕ} (R : Fin n → Fin n → Prop) : Fintype (LinearExtensions R) :=
  Fintype.ofFinite _

instance {n : ℕ} (t : ℕ) (σ : Equiv.Perm (Fin n)) : Finite (StableTuple t σ) :=
  inferInstanceAs (Finite {_g : Fin n → Fin (t+1) // _})

theorem sort_is_linearExtension {n t : ℕ} {R : Fin n → Fin n → Prop}
    (naturalLabel : ∀ a b, R a b → a ≤ b) (f : BoundedRelLabels R t) :
    ∀ a b, R a b → (Tuple.sort f.val).symm a ≤ (Tuple.sort f.val).symm b := by
  let σ := Tuple.sort f.val
  have hsort := (Tuple.eq_sort_iff (σ := σ) (f := f.val)).mp rfl
  intro a b hab
  by_contra! h
  have hval : f.val a = f.val b :=
    le_antisymm (f.property a b hab) (by simpa [σ] using hsort.1 h.le)
  have ht := hsort.2 (σ.symm b) (σ.symm a) h
  have hba : b < a := by
    simpa using ht (by simpa using hval.symm)
  exact (not_lt_of_ge (naturalLabel a b hab)) hba

private theorem stableSigma_ext {n t : ℕ} {R : Fin n → Fin n → Prop}
    {u v : Σ σ : LinearExtensions R, StableTuple t σ.val}
    (h₁ : u.1 = v.1) (h₂ : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨σ, u⟩
  rcases v with ⟨τ, v⟩
  dsimp only at h₁ h₂
  subst τ
  exact congrArg (fun x : StableTuple t σ.val => (⟨σ, x⟩ :
    Σ σ : LinearExtensions R, StableTuple t σ.val)) (Subtype.ext h₂)

def labelsEquivStableTuples {n : ℕ} (R : Fin n → Fin n → Prop) (t : ℕ)
    (naturalLabel : ∀ a b, R a b → a ≤ b) :
    BoundedRelLabels R t ≃ Σ σ : LinearExtensions R, StableTuple t σ.val where
  toFun f := by
    let σ := Tuple.sort f.val
    have hsort := (Tuple.eq_sort_iff (σ := σ) (f := f.val)).mp rfl
    exact ⟨⟨σ, sort_is_linearExtension naturalLabel f⟩, ⟨f.val ∘ σ, hsort⟩⟩
  invFun := fun ⟨σ, g⟩ =>
    ⟨g.val ∘ σ.val.symm, fun a b hab => g.property.1 (σ.property a b hab)⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    simp [Function.comp_def]
  right_inv := by
    rintro ⟨⟨σ, hσ⟩, ⟨g, hg⟩⟩
    let f := g ∘ σ.symm
    have heq : σ = Tuple.sort f := (Tuple.eq_sort_iff).mpr (by
      have hcomp : f ∘ σ = g := by funext i; simp [f, Function.comp_def]
      refine ⟨hcomp ▸ hg.1, ?_⟩
      intro i j hij hval
      exact hg.2 i j hij (by simpa [f, Function.comp_def] using hval))
    change (⟨⟨Tuple.sort f, _⟩, ⟨f ∘ Tuple.sort f, _⟩⟩ : Σ σ : LinearExtensions R, StableTuple t σ.val)
      = ⟨⟨σ, hσ⟩, ⟨g, hg⟩⟩
    apply stableSigma_ext
    · exact Subtype.ext heq.symm
    · funext i
      change g (σ.symm (Tuple.sort f i)) = g i
      rw [← heq, Equiv.symm_apply_apply]

theorem count_by_linearExtensions {n : ℕ} (R : Fin n → Fin n → Prop) (t : ℕ)
    (naturalLabel : ∀ a b, R a b → a ≤ b) :
    Nat.card (BoundedRelLabels R t) =
      ∑ σ : LinearExtensions R, Nat.card (StableTuple t σ.val) := by
  classical
  rw [Nat.card_congr (labelsEquivStableTuples R t naturalLabel), Nat.card_sigma]

end SnakeOrderCounting
