import Init.Data.Function
open Function (Surjective)

def ExistsNonFix (A : Type) : Type :=
  {f : A → A // ∀ x : A, x ≠ f x}

-- Challenges

theorem lawvere {A B : Type} (h₁ : ExistsNonFix B) (f : A → A → B) : ¬ Surjective f := by
  simp [Surjective]
  obtain ⟨g, hg⟩ := h₁
  refine ⟨fun a ↦ g (f a a), ?_⟩
  intro a hfix
  exact hg (f a a) (congrFun hfix a)

theorem cantor {A : Type} (f : A → A → Bool) : ¬ Surjective f := by
  apply lawvere
  exact ⟨not, by simp⟩
