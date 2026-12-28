module

public import Init

public section

namespace NineDigitRuns

/-- Product of the decimal digits. Leading padding plays no role. -/
@[expose] def digitProduct (n : Nat) : Nat :=
  if n < 10 then n else n % 10 * digitProduct (n / 10)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- The iteration has the same positive increment on its first length inputs. -/
@[expose] def Run (length n p : Nat) : Prop :=
  0 < n ∧ 0 < p ∧ ∀ i : Nat, i < length → digitProduct (n + i * p) = p

theorem decimal_rule (x : Nat) :
    digitProduct x = if x < 10 then x else x % 10 * digitProduct (x / 10) := by
  rw [digitProduct]

/-- The equation in the challenge determines the function uniquely. -/
theorem unique_decimal (P : Nat → Nat)
    (h : ∀ x : Nat, P x = if x < 10 then x else x % 10 * P (x / 10)) :
    ∀ x : Nat, P x = digitProduct x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind n ih =>
    rw [h n, decimal_rule n]
    split
    · rfl
    · rw [ih (n / 10) (Nat.div_lt_self (by omega) (by decide))]

/-- The i-th iterate, starting at index zero. -/
def iterate (n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => iterate n i + digitProduct (iterate n i)

theorem iterate_eq {length n p : Nat} (h : Run length n p)
    (i : Nat) (hi : i ≤ length) : iterate n i = n + i * p := by
  induction i with
  | zero => simp [iterate]
  | succ i ih =>
    rw [iterate, ih (by omega), h.2.2 i (by omega), Nat.succ_mul, Nat.add_assoc]

end NineDigitRuns
