module

public import DigitProduct

public section

namespace NineDigitRuns

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 100000

/-- Multiply exactly k low digits, including zeros. -/
def low : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, n => n % 10 * low k (n / 10)

theorem digitProduct_eq (k n : Nat) (h : 10^k ≤ n) (h' : n < 10^(k+1)) :
    digitProduct n = low (k+1) n := by
  induction k generalizing n with
  | zero =>
    rw [decimal_rule, ite_eq_left (show n < 10 from h'), low, low,
      Nat.mod_eq_of_lt h', Nat.mul_one]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [Nat.pow_succ] at h'
    have hx : 0 < 10^k := Nat.pow_pos (by decide)
    rw [decimal_rule, ite_eq_right (by omega)]
    exact congrArg (n % 10 * ·) (ih (n / 10) (by omega) (by omega))

/-- Both inequalities certify the exact digit length before reduction. -/
theorem certify (k n p : Nat) (h : 10^k ≤ n) (h' : n < 10^(k+1))
    (check : low (k+1) n = p) : digitProduct n = p :=
  (digitProduct_eq k n h h').trans check

namespace W757

def n : Nat := 7777777777777777777777777777777777777777888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888223398586372753357269359134852623626943376212536235577382759915314455383242349995529543426178388892355355289964316478898544111619831858119398489779226671261123921856118992899897835811991999285117431264755141451428711923539631537278548947869885736833779825326271268878582251245353598951433789116682672833632275119997437717332998533114599132345995831483561336645514378119363783464972645759457287237469687358372111417483268929583763284276258647928289315244657479326867662483331645718692867588888888888888888888888888888888888888999999999999999999
def p : Nat := 2^1001 * 3^263 * 5^56 * 7^89

theorem at0 : digitProduct (n + 0 * p) = p :=
  certify 756 _ _ (by decide) (by decide) (by rfl)

theorem at1 : digitProduct (n + 1 * p) = p :=
  certify 756 _ _ (by decide) (by decide) (by rfl)

theorem at2 : digitProduct (n + 2 * p) = p :=
  certify 756 _ _ (by decide) (by decide) (by rfl)

theorem at3 : digitProduct (n + 3 * p) = p :=
  certify 756 _ _ (by decide) (by decide) (by rfl)

theorem at4 : digitProduct (n + 4 * p) = p :=
  certify 756 _ _ (by decide) (by decide) (by rfl)

theorem at5 : digitProduct (n + 5 * p) = p :=
  certify 756 _ _ (by decide) (by decide) (by rfl)

theorem at6 : digitProduct (n + 6 * p) = p :=
  certify 756 _ _ (by decide) (by decide) (by rfl)

theorem at7 : digitProduct (n + 7 * p) = p :=
  certify 756 _ _ (by decide) (by decide) (by rfl)

theorem at8 : digitProduct (n + 8 * p) = p :=
  certify 756 _ _ (by decide) (by decide) (by rfl)

theorem at9 : digitProduct (n + 9 * p) = 0 :=
  certify 756 _ _ (by decide) (by decide) (by rfl)

theorem run : Run 9 n p := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8

theorem orbit : (∀ i : Nat, i < 9 → digitProduct (iterate n i) = p) ∧
    digitProduct (iterate n 9) ≠ p := by
  constructor
  · intro i hi
    rw [iterate_eq run i (Nat.le_of_lt hi)]
    exact run.2.2 i hi
  · rw [iterate_eq run 9 (Nat.le_refl _), at9]
    decide

end W757

/-- A 757-digit start and a 542-digit step give exactly 9 consecutive
equal nonzero decimal digit products. The equation for P on all naturals
uniquely specifies the ordinary decimal product, with P 0 = 0. -/
theorem nineTerms :
    ∃ P : Nat → Nat, (∀ x : Nat, P x = if x < 10 then x else x % 10 * P (x / 10)) ∧
    ∃ n p : Nat, 0 < n ∧ 0 < p ∧
      10^756 ≤ n ∧ n < 10^757 ∧ 10^541 ≤ p ∧ p < 10^542 ∧
      (∀ i : Nat, i < 9 → P (n + i * p) = p) ∧
      P (n + 9 * p) = 0 := by
  refine ⟨digitProduct, decimal_rule, W757.n, W757.p,
    W757.run.1, W757.run.2.1, by decide, by decide, by decide, by decide,
    W757.run.2.2, ?_⟩
  exact W757.at9

namespace W278

def n : Nat := 99999999999999999995555555555555555555555555555555555555555555555555557777777721352126327779253412225269593317633936811689485644652997595662294487681233433267872545195893733576728955277616434119524495974478228437777777777777777777777777777777777777777777777777777777777777777777
def p : Nat := 2^94 * 3^99 * 5^67 * 7^90

theorem at0 : digitProduct (n + 0 * p) = p :=
  certify 277 _ _ (by decide) (by decide) (by rfl)

theorem at1 : digitProduct (n + 1 * p) = p :=
  certify 277 _ _ (by decide) (by decide) (by rfl)

theorem at2 : digitProduct (n + 2 * p) = p :=
  certify 277 _ _ (by decide) (by decide) (by rfl)

theorem at3 : digitProduct (n + 3 * p) = p :=
  certify 277 _ _ (by decide) (by decide) (by rfl)

theorem at4 : digitProduct (n + 4 * p) = p :=
  certify 277 _ _ (by decide) (by decide) (by rfl)

theorem at5 : digitProduct (n + 5 * p) = p :=
  certify 277 _ _ (by decide) (by decide) (by rfl)

theorem at6 : digitProduct (n + 6 * p) = p :=
  certify 277 _ _ (by decide) (by decide) (by rfl)

theorem at7 : digitProduct (n + 7 * p) = p :=
  certify 277 _ _ (by decide) (by decide) (by rfl)

theorem at8 : digitProduct (n + 8 * p) = 268373533332569385003612434531678404642002825190831884035206905378619167288322695712940190807773221225105407989090297283716954003616710000640000000000000000000000000000000000000000000000000000000000000000 :=
  certify 277 _ _ (by decide) (by decide) (by rfl)

theorem run : Run 8 n p := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7

theorem orbit : (∀ i : Nat, i < 8 → digitProduct (iterate n i) = p) ∧
    digitProduct (iterate n 8) ≠ p := by
  constructor
  · intro i hi
    rw [iterate_eq run i (Nat.le_of_lt hi)]
    exact run.2.2 i hi
  · rw [iterate_eq run 8 (Nat.le_refl _), at8]
    decide

end W278

/-- A 278-digit start and a 199-digit step give exactly 8 consecutive
equal nonzero decimal digit products. The equation for P on all naturals
uniquely specifies the ordinary decimal product, with P 0 = 0. -/
theorem eightShort :
    ∃ P : Nat → Nat, (∀ x : Nat, P x = if x < 10 then x else x % 10 * P (x / 10)) ∧
    ∃ n p : Nat, 0 < n ∧ 0 < p ∧
      10^277 ≤ n ∧ n < 10^278 ∧ 10^198 ≤ p ∧ p < 10^199 ∧
      (∀ i : Nat, i < 8 → P (n + i * p) = p) ∧
      125 * P (n + 8 * p) = 12706092 * p ∧ P (n + 8 * p) ≠ p := by
  refine ⟨digitProduct, decimal_rule, W278.n, W278.p,
    W278.run.1, W278.run.2.1, by decide, by decide, by decide, by decide,
    W278.run.2.2, ?_⟩
  rw [W278.at8]
  exact ⟨by decide, by decide⟩

namespace W474

def n : Nat := 888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888849999999999999999999999777777711999798754759969816163161229871434528561156986847553994751124353939667711754665879921966333159172386279526961599592964549384379887485113311911245815423218846696748132796718556146514888792255678165788524248439866874631447367635115647542231233125666535734969946856577139218632232218298764152381117211795777777777777777777777777777777777777
def p : Nat := 2^537 * 3^184 * 5^36 * 7^73

theorem at0 : digitProduct (n + 0 * p) = p :=
  certify 473 _ _ (by decide) (by decide) (by rfl)

theorem at1 : digitProduct (n + 1 * p) = p :=
  certify 473 _ _ (by decide) (by decide) (by rfl)

theorem at2 : digitProduct (n + 2 * p) = p :=
  certify 473 _ _ (by decide) (by decide) (by rfl)

theorem at3 : digitProduct (n + 3 * p) = p :=
  certify 473 _ _ (by decide) (by decide) (by rfl)

theorem at4 : digitProduct (n + 4 * p) = p :=
  certify 473 _ _ (by decide) (by decide) (by rfl)

theorem at5 : digitProduct (n + 5 * p) = p :=
  certify 473 _ _ (by decide) (by decide) (by rfl)

theorem at6 : digitProduct (n + 6 * p) = p :=
  certify 473 _ _ (by decide) (by decide) (by rfl)

theorem at7 : digitProduct (n + 7 * p) = p :=
  certify 473 _ _ (by decide) (by decide) (by rfl)

theorem at8 : digitProduct (n + 8 * p) = 0 :=
  certify 473 _ _ (by decide) (by decide) (by rfl)

theorem run : Run 8 n p := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7

theorem orbit : (∀ i : Nat, i < 8 → digitProduct (iterate n i) = p) ∧
    digitProduct (iterate n 8) ≠ p := by
  constructor
  · intro i hi
    rw [iterate_eq run i (Nat.le_of_lt hi)]
    exact run.2.2 i hi
  · rw [iterate_eq run 8 (Nat.le_refl _), at8]
    decide

end W474

/-- A 474-digit start and a 337-digit step give exactly 8 consecutive
equal nonzero decimal digit products. The equation for P on all naturals
uniquely specifies the ordinary decimal product, with P 0 = 0. -/
theorem eightTerms :
    ∃ P : Nat → Nat, (∀ x : Nat, P x = if x < 10 then x else x % 10 * P (x / 10)) ∧
    ∃ n p : Nat, 0 < n ∧ 0 < p ∧
      10^473 ≤ n ∧ n < 10^474 ∧ 10^336 ≤ p ∧ p < 10^337 ∧
      (∀ i : Nat, i < 8 → P (n + i * p) = p) ∧
      P (n + 8 * p) = 0 := by
  refine ⟨digitProduct, decimal_rule, W474.n, W474.p,
    W474.run.1, W474.run.2.1, by decide, by decide, by decide, by decide,
    W474.run.2.2, ?_⟩
  exact W474.at8

end NineDigitRuns
