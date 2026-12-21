import Mathlib

open scoped BigOperators

def BoundedRelLabels {A : Type*} (R : A → A → Prop) (t : ℕ) :=
  {f : A → Fin (t + 1) // ∀ a b, R a b → f a ≤ f b}

instance {A : Type*} [Finite A] (R : A → A → Prop) (t : ℕ) :
    Finite (BoundedRelLabels R t) := inferInstanceAs (Finite {_f : A → Fin (t + 1) // _})

def addRelTop {A : Type*} (R : A → A → Prop) : Option A → Option A → Prop
  | some a, some b => R a b
  | _, none => True
  | none, some _ => False

def addRelBottom {A : Type*} (R : A → A → Prop) : Option A → Option A → Prop
  | some a, some b => R a b
  | none, _ => True
  | some _, none => False

def labelsWithTopEquiv {A : Type*} (R : A → A → Prop) (t : ℕ) :
    BoundedRelLabels (addRelTop R) t ≃ Σ s : Fin (t + 1), BoundedRelLabels R s.val where
  toFun f := ⟨f.val none, ⟨fun a => ⟨f.val (some a), Nat.lt_succ_of_le (f.property _ _ trivial)⟩,
    fun a b h => f.property _ _ h⟩⟩
  invFun := fun ⟨s, f⟩ => ⟨fun
    | none => s
    | some a => ⟨f.val a, (f.val a).isLt.trans_le (Nat.succ_le_of_lt s.isLt)⟩, by
      intro a b h
      cases a <;> cases b
      · exact le_rfl
      · exact h.elim
      · exact Nat.le_of_lt_succ (Fin.isLt (f.val _))
      · exact f.property _ _ h⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    cases a <;> rfl
  right_inv := by
    rintro ⟨s, f⟩
    congr 1

def labelsWithBottomEquiv {A : Type*} (R : A → A → Prop) (t : ℕ) :
    BoundedRelLabels (addRelBottom R) t ≃
      Σ s : Fin (t + 1), BoundedRelLabels R (t - s.val) where
  toFun f := ⟨f.val none, ⟨fun a => ⟨f.val (some a) - f.val none, by
      have := (f.val (some a)).isLt
      omega⟩, fun a b h => Nat.sub_le_sub_right (f.property (some a) (some b) h) _⟩⟩
  invFun := fun ⟨s, f⟩ => ⟨fun
    | none => s
    | some a => ⟨s.val + (f.val a).val, by
        have := (f.val a).isLt
        have := s.isLt
        omega⟩, by
      intro a b h
      cases a <;> cases b
      · exact le_rfl
      · exact Nat.le_add_right _ _
      · exact h.elim
      · exact Nat.add_le_add_left (f.property _ _ h) _⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    cases a with
    | none => rfl
    | some a =>
      apply Fin.ext
      have hle : (f.val none).val ≤ (f.val (some a)).val := f.property _ _ trivial
      change (f.val none).val + ((f.val (some a)).val - (f.val none).val) = (f.val (some a)).val
      omega
  right_inv := by
    rintro ⟨s, f⟩
    change @Sigma.mk _ (fun j : Fin (t + 1) => BoundedRelLabels R (t - j.val)) s _ =
      Sigma.mk s f
    apply congrArg (@Sigma.mk _ (fun j : Fin (t + 1) => BoundedRelLabels R (t - j.val)) s)
    apply Subtype.ext
    funext a
    apply Fin.ext
    change s.val + (f.val a).val - s.val = (f.val a).val
    omega

theorem card_labels_with_top {A : Type*} [Finite A] (R : A → A → Prop) (t : ℕ) :
    Nat.card (BoundedRelLabels (addRelTop R) t) =
      ∑ s : Fin (t + 1), Nat.card (BoundedRelLabels R s.val) := by
  rw [Nat.card_congr (labelsWithTopEquiv R t), Nat.card_sigma]

theorem card_labels_with_bottom {A : Type*} [Finite A] (R : A → A → Prop) (t : ℕ) :
    Nat.card (BoundedRelLabels (addRelBottom R) t) =
      ∑ s : Fin (t + 1), Nat.card (BoundedRelLabels R (t - s.val)) := by
  rw [Nat.card_congr (labelsWithBottomEquiv R t), Nat.card_sigma]
