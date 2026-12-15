import Init.Data.Function
open Function (Surjective)

def ExistsNonFix (A : Type) : Type :=
  {f : A → A // ∀ x : A, x ≠ f x}

-- Challenges

theorem lawvere {A B : Type} (h₁ : ExistsNonFix B) (f : A → A → B) : ¬ Surjective f := by
  intro hsurj
  obtain ⟨g, hg⟩ := h₁
  let h := fun x ↦ g (f x x)
  obtain ⟨y, hy⟩ := hsurj h
  exact hg (f y y) (congrFun hy y)

theorem cantor {A : Type} (f : A → A → Bool) : ¬ Surjective f := by
  apply lawvere
  exact ⟨not, by simp⟩
