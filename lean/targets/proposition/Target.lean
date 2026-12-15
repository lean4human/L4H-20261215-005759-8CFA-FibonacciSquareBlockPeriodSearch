import Mathlib

def fibBlock (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, Nat.fib (i + j) ^ 2

def hasBlock (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ i : ℕ, 1 ≤ i ∧ k ∣ fibBlock i k

def returnsPair (k d : ℕ) : Prop :=
  1 ≤ d ∧ Nat.fib d % k = 0 ∧ Nat.fib (d+1) % k = 1 % k

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ d : ℕ, IsLeast {r : ℕ | returnsPair k r} d ∧
      (∀ j : ℕ, Nat.fib (j+d) % k = Nat.fib j % k) ∧
      (hasBlock k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ k ∣ fibBlock i k)
