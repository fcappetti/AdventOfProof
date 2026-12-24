inductive Alphabet : Type where
  | star : Alphabet
  | P : Alphabet
  | Q : Alphabet
  deriving DecidableEq, Repr

open Alphabet

inductive StarOnly : List Alphabet → Prop where
  | base : StarOnly []
  | cons (z : List Alphabet) : StarOnly z → StarOnly (z ++ [star])

inductive Theorem : List Alphabet → Type where
  | Axiom {z : List Alphabet} :
      StarOnly z → Theorem (z ++ P :: Q :: z)
  | Production {x y z s : List Alphabet} : StarOnly x → StarOnly y → StarOnly z →
      Theorem s → s = x ++ P :: (y ++ Q :: z) →
      Theorem (x ++ P :: (y ++ star :: Q :: (z ++ [star])))

def f (m n : Nat) : Nat := m + n

inductive Model : Nat × Nat × Nat → Type where
  | pqpred {m n : Nat} : Model (m, n, f m n)

def fwd {s : List Alphabet} (h : Theorem s) : Σ m : Nat × Nat × Nat, Model m :=
  match h with
  | .Axiom (z := z) _ => ⟨(z.length, 0, z.length), .pqpred⟩
  | .Production _ _ _ hs rfl =>
    let ⟨(m, n, _), _⟩ := fwd hs
    ⟨(m, n + 1, m + n + 1), .pqpred⟩

def replicateStar : Nat → List Alphabet
  | 0 => []
  | n + 1 => replicateStar n ++ [star]

theorem StarOnly_of_replicateStar {n : Nat} : StarOnly (replicateStar n) := by
  induction n with
  | zero => simp [replicateStar]; exact .base
  | succ _ ih => simp [replicateStar]; exact .cons _ ih

def decompose {s : List Alphabet} (hs : Theorem s) :
    Σ' x y z, StarOnly x ∧ StarOnly y ∧ StarOnly z ∧ s = x ++ P :: (y ++ Q :: z) :=
  match hs with
  | @Theorem.Axiom z hz => ⟨z, [], z, hz, .base, hz, by simp⟩
  | @Theorem.Production x y z s hx hy hz hs heq =>
    ⟨x, y ++ [star], z ++ [star], hx, .cons _ hy, .cons _ hz, by simp⟩

def bwd {m n o : Nat} (model : Model (m, n, o)) : Σ s : List Alphabet, Theorem s :=
  match n with
  | 0 =>
    let s := replicateStar m ++ P :: Q :: replicateStar m
    ⟨s, .Axiom StarOnly_of_replicateStar⟩
  | n + 1 =>
    let ⟨_, snd⟩ := bwd (@Model.pqpred m n)
    let ⟨x, y, z, hx, hy, hz, heq⟩ := decompose snd
    let s := x ++ P :: (y ++ star :: Q :: (z ++ [star]))
    ⟨s, .Production hx hy hz snd heq⟩

theorem replicateStar_length {n : Nat} : (replicateStar n).length = n := by
  induction n with
  | zero => simp [replicateStar]
  | succ n ih => simp [replicateStar, ih]

def isomorphism : (a b c : Nat) → (p : Model (a, b, c)) →
    Σ' s : List Alphabet, Σ' p2 : Theorem s, (bwd p).1 = s ∧ (fwd p2).1 = (a, b, c) := by
  intro a b c p
  refine ⟨(bwd p).fst, (bwd p).snd, ?_⟩
  simp
  fun_induction bwd with
  | case1 s _ =>
    simp [fwd, replicateStar_length]
    grind [Model, f]
  | case2 n x y z hx hy hz snd hbwd hdecompose _ ih =>
    rw [hdecompose]
    simp [fwd]
    rw [hbwd] at ih
    simp at ih
    grind [Model, f]
