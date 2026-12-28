module

public import Init

public section

namespace NineDigitRuns

/-- A 757-digit start and a 542-digit step give exactly 9 consecutive
equal nonzero decimal digit products. The equation for P on all naturals
uniquely specifies the ordinary decimal product, with P 0 = 0. -/
theorem nineTerms :
    ∃ P : Nat → Nat, (∀ x : Nat, P x = if x < 10 then x else x % 10 * P (x / 10)) ∧
    ∃ n p : Nat, 0 < n ∧ 0 < p ∧
      10^756 ≤ n ∧ n < 10^757 ∧ 10^541 ≤ p ∧ p < 10^542 ∧
      (∀ i : Nat, i < 9 → P (n + i * p) = p) ∧
      P (n + 9 * p) = 0 := by
  sorry

/-- A 278-digit start and a 199-digit step give exactly 8 consecutive
equal nonzero decimal digit products. The equation for P on all naturals
uniquely specifies the ordinary decimal product, with P 0 = 0. -/
theorem eightShort :
    ∃ P : Nat → Nat, (∀ x : Nat, P x = if x < 10 then x else x % 10 * P (x / 10)) ∧
    ∃ n p : Nat, 0 < n ∧ 0 < p ∧
      10^277 ≤ n ∧ n < 10^278 ∧ 10^198 ≤ p ∧ p < 10^199 ∧
      (∀ i : Nat, i < 8 → P (n + i * p) = p) ∧
      125 * P (n + 8 * p) = 12706092 * p ∧ P (n + 8 * p) ≠ p := by
  sorry

/-- A 474-digit start and a 337-digit step give exactly 8 consecutive
equal nonzero decimal digit products. The equation for P on all naturals
uniquely specifies the ordinary decimal product, with P 0 = 0. -/
theorem eightTerms :
    ∃ P : Nat → Nat, (∀ x : Nat, P x = if x < 10 then x else x % 10 * P (x / 10)) ∧
    ∃ n p : Nat, 0 < n ∧ 0 < p ∧
      10^473 ≤ n ∧ n < 10^474 ∧ 10^336 ≤ p ∧ p < 10^337 ∧
      (∀ i : Nat, i < 8 → P (n + i * p) = p) ∧
      P (n + 8 * p) = 0 := by
  sorry

end NineDigitRuns
