inductive Actions (M : Type) where
| inp (m : M)
| out (m : M)

variable {M : Type}

def stop (t : List (Actions M)) : Prop := t = []

def inp (P : M → List (Actions M) → Prop) (t : List (Actions M)) : Prop := t = [] ∨ ∃ m t', P m t' ∧ t = Actions.inp m :: t'

def out (m : M) (P : List (Actions M) → Prop) (t : List (Actions M)) : Prop := t = [] ∨ ∃ t', P t' ∧ t = Actions.out m :: t'

inductive interleaves : (List (Actions M)) → (List (Actions M)) → List (Actions M) → Prop where
| nil : interleaves [] [] []
| cons_left (l m n) (h : interleaves l m n) (a : Actions M) : interleaves (a :: l) m (a :: n)
| cons_right (l m n) (h : interleaves l m n) (a : Actions M) : interleaves l (a :: m) (a :: n)

def par (P Q : List (Actions M) → Prop) (t : List (Actions M)) : Prop := ∃ t₁ t₂, P t₁ ∧ Q t₂ ∧ interleaves t₁ t₂ t

inductive isClosed : List (Actions M) → Prop where
| nil : isClosed []
| comm (t m) (h : isClosed t) : isClosed (.out m :: .inp m :: t)

def close (P : List (Actions M) → Prop) (t : List (Actions M)) : Prop := P t ∧ isClosed t

theorem challenge (msg : M) (t : List (Actions M)) :
    close (par (inp (fun _ ↦ stop)) (out msg stop)) t ↔ t = [] ∨ t = [.out msg, .inp msg] := by
  constructor
  · grind [stop, inp, out, interleaves, par, isClosed, close]
  · intro h
    cases h with
    | inl h =>
      simp only [close, h]
      constructor
      · simp only [par, exists_and_left]
        refine ⟨[], ?_⟩
        constructor
        · simp [inp]
        · refine ⟨[], ?_⟩
          simp only [out, List.nil_eq, reduceCtorEq, and_false, exists_const, or_false, true_and]
          exact interleaves.nil
      · exact isClosed.nil
    | inr h =>
      simp only [close, h]
      constructor
      · simp only [par, exists_and_left]
        refine ⟨[Actions.inp msg], ?_⟩
        constructor
        · simp [inp, stop]
        · refine ⟨[Actions.out msg], ?_⟩
          constructor
          · simp [out, stop]
          · apply interleaves.cons_right
            apply interleaves.cons_left
            exact interleaves.nil
      · apply isClosed.comm
        exact isClosed.nil
