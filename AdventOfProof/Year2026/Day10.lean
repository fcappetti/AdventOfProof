-- Semiring definitions

class Operations (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  mul  : R → R → R

notation "𝟘" => Operations.zero
notation "𝟙" => Operations.one
infixl:65 " ⊞ " => Operations.add
infixl:70 " ⊠ " => Operations.mul

class Semiring (R : Type) extends Operations R where
  add_assoc : ∀ a b c : R, (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c)
  add_comm  : ∀ a b : R, a ⊞ b = b ⊞ a
  zero_add  : ∀ a : R, 𝟘 ⊞ a = a
  mul_assoc : ∀ a b c : R, (a ⊠ b) ⊠ c = a ⊠ (b ⊠ c)
  one_mul   : ∀ a : R, 𝟙 ⊠ a = a
  mul_one   : ∀ a : R, a ⊠ 𝟙 = a
  zero_mul  : ∀ a : R, 𝟘 ⊠ a = 𝟘
  mul_zero  : ∀ a : R, a ⊠ 𝟘 = 𝟘
  mul_add   : ∀ a b c : R, a ⊠ (b ⊞ c) = (a ⊠ b) ⊞ (a ⊠ c)
  add_mul   : ∀ a b c : R, (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c)

open Semiring

-- Natural numbers
instance : Semiring Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  mul_add := Nat.mul_add
  add_mul := Nat.add_mul

variable {R : Type} [Semiring R]

-- Sum of list of weights
def lsum : List R → R
  | []      => 𝟘
  | x :: xs => x ⊞ lsum xs

-- On a turn, you can take one step or two
inductive Move : Type where
  | one_step  : Move
  | two_step : Move

-- Weights for each of the jumps
structure Weights (R : Type) where
  one_step  : Nat → R
  two_step : Nat → R


def weight (W : Weights R) : Nat → List Move → R
  | _, [] => 𝟙
  | i, .one_step :: ms => W.one_step i ⊠ weight W (i + 1) ms
  | i, .two_step :: ms => W.two_step i ⊠ weight W (i + 2) ms


-- Brute forcing ways to climb n steps
def climbs : Nat → List (List Move)
  | 0 => [[]]
  | 1 => [[.one_step]]
  | n + 2 => ((climbs (n + 1)).map (.one_step :: ·))
                  ++ ((climbs n).map (.two_step :: ·))

-- `dp W n i` is the total weight of all the ways to climb n steps, starting from step i.
def dp (W : Weights R) : Nat → Nat → R
  | 0, _ => 𝟙
  | 1, i => W.one_step i
  | n + 2, i => (W.one_step i ⊠ dp W (n + 1) (i + 1)) ⊞ (W.two_step i ⊠ dp W n (i + 2))


def ones : Weights Nat := ⟨fun _ => 1, fun _ => 1⟩


-- Challenge

theorem add_zero : ∀ a : R, a ⊞ 𝟘 = a := by
  intro a
  rw [add_comm, zero_add]

theorem lsum_append : ∀ (l₁ l₂ : List R), lsum (l₁ ++ l₂) = lsum l₁ ⊞ lsum l₂ := by
  intro l₁ l₂
  induction l₁ with
  | nil => simp [lsum, zero_add]
  | cons x xs ih => simp [lsum, ih, add_assoc]

theorem weight_comp_one_step (W : Weights R) (i : Nat) :
    weight W i ∘ (Move.one_step :: ·) = (W.one_step i ⊠ weight W (i + 1) ·) := by
  ext ms
  simp [weight]

theorem weight_comp_two_step (W : Weights R) (i : Nat) :
    weight W i ∘ (Move.two_step :: ·) = (W.two_step i ⊠ weight W (i + 2) ·) := by
  ext ms
  simp [weight]

theorem lsum_mul (mss : List (List Move)) (W : Weights R) (w : R) (i : Nat) :
    lsum (mss.map (w ⊠ weight W i ·)) = w ⊠ lsum (mss.map (weight W i ·)) := by
  induction mss with
  | nil => simp [lsum, mul_zero]
  | cons ms mss ih => simp [lsum, ih, mul_add]

-- The DP computes the total weight of all the ways to climb, in every semiring
theorem dp_correct (W : Weights R) : ∀ (n i : Nat),
    dp W n i = lsum ((climbs n).map (weight W i)) := by
  intro n i
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [dp, climbs, weight, mul_one, lsum, add_zero]
    | n + 2 =>
      simp [dp, ih, climbs, lsum_append, weight_comp_one_step, weight_comp_two_step, lsum_mul]

theorem weight_ones (ms : List Move) (i : Nat) :
    weight ones i ms = 1 := by
  induction ms generalizing i with
  | nil => simp only [weight]; norm_cast
  | cons m ms ih =>
    cases m with
    | one_step | two_step =>
      simp only [weight]
      conv => lhs; lhs; simp only [ones]
      simp only [ih]
      norm_cast

theorem lsum_weight_ones (mss : List (List Move)) (i : Nat) :
    lsum (mss.map (weight ones i)) = mss.length := by
  induction mss with
  | nil => simp [lsum]; norm_cast
  | cons ms mss ih => simp [lsum, ih, weight_ones, add_comm]; norm_cast

--  DP count over possible ways to climb the stairs
theorem dp_counts (n i : Nat) : dp ones n i = (climbs n).length := by
  simp [dp_correct, lsum_weight_ones]
