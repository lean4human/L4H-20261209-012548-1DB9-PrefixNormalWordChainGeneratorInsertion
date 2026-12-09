import Mathlib.Logic.Equiv.Defs

/-- Number of ones in a factor starting at the zero-based position `start`. -/
def PrefixNormalInsertion.ones (word : Nat → Nat) (start length : Nat) : Nat :=
  match length with
  | 0 => 0
  | length + 1 => PrefixNormalInsertion.ones word start length + word (start + length)

/-- Each factor has at most as many ones as the equally long prefix. -/
def PrefixNormalInsertion.prefixNormal (n : Nat) (word : Nat → Nat) : Prop :=
  ∀ start length : Nat, start + length ≤ n →
    PrefixNormalInsertion.ones word start length ≤ PrefixNormalInsertion.ones word 0 length

/-- The inverse of the flip-order permutation, extended outside the word. -/
def PrefixNormalInsertion.rankAt {n : Nat} (rank : Fin n ≃ Fin n) (position : Nat) : Nat :=
  if h : position < n then (rank ⟨position, h⟩).val else 0

/-- The word left after `time` flips. A coordinate is still 1 if its flip is pending. -/
def PrefixNormalInsertion.chainWord (rank : Nat → Nat) (time position : Nat) : Nat :=
  if time ≤ rank position then 1 else 0

/-- Insert the flip of coordinate `n` after the first `slot` old flips. -/
def PrefixNormalInsertion.insertRank (n slot : Nat) (rank : Nat → Nat) (position : Nat) : Nat :=
  if position = n then slot
  else if rank position < slot then rank position else rank position + 1

/-- All chain states, from the initial word to the word after the final flip. -/
def PrefixNormalInsertion.validGenerator (n : Nat) (rank : Nat → Nat) : Prop :=
  ∀ time : Nat, time ≤ n → PrefixNormalInsertion.prefixNormal n (PrefixNormalInsertion.chainWord rank time)

/-- For every insertion slot, test only suffixes of the original chain states
    up to and including the insertion time. -/
def wishpool_target_prop : Prop :=
  ∀ (n : Nat) (rank : Fin n ≃ Fin n) (slot : Nat),
    0 < n → slot ≤ n →
    PrefixNormalInsertion.validGenerator n (PrefixNormalInsertion.rankAt rank) →
    (PrefixNormalInsertion.validGenerator (n + 1)
      (PrefixNormalInsertion.insertRank n slot (PrefixNormalInsertion.rankAt rank)) ↔
    ∀ time : Nat, time ≤ slot → ∀ length : Nat, length < n →
      PrefixNormalInsertion.ones
        (PrefixNormalInsertion.chainWord (PrefixNormalInsertion.rankAt rank) time)
        (n - length) length <
      PrefixNormalInsertion.ones
        (PrefixNormalInsertion.chainWord (PrefixNormalInsertion.rankAt rank) time)
        0 (length + 1))
