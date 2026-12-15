-- Encrypt a message m with a key k.
def enc {n : Nat} (k m : BitVec n) : BitVec n := k ^^^ m

-- Decrypt the ciphertext c with its key k.
def dec {n : Nat} (k c : BitVec n) : BitVec n := k ^^^ c

-- a ^^^ b ^^^ b = a
theorem xor_cancel {n : Nat} (a b : BitVec n) : a ^^^ b ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

-- Challenges

-- Decrypting an encrypted message recovers the original message.
theorem otp_correct {n : Nat} (k m : BitVec n) : dec k (enc k m) = m := by
  rw [enc, dec, ← BitVec.xor_assoc, BitVec.xor_comm, ← BitVec.xor_assoc, xor_cancel]

-- Reusing a key leaks information - XORing ciphertexts reveals the XOR of their plaintexts.
theorem otp_reused_key {n : Nat} (k m_1 m_2 : BitVec n) :
    enc k m_1 ^^^ enc k m_2 = m_1 ^^^ m_2 := by
  rw [enc, enc, BitVec.xor_comm k m_1, ← BitVec.xor_assoc, xor_cancel]

-- Exactly one key maps a message m to its ciphertext c.
-- c reveals nothing about m - perfect secrecy!
theorem otp_perfect_secrecy {n : Nat} (m c : BitVec n) :
    ∃ k, enc k m = c ∧ ∀ k', enc k' m = c → k' = k := by
  refine ⟨c ^^^ m, ?_⟩
  constructor
  · rw [enc, xor_cancel]
  · intro k' h
    rw [enc, ← BitVec.xor_left_inj m, xor_cancel] at h
    exact h
