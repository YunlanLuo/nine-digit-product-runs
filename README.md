# Nine consecutive equal decimal digit products

**心夏** · [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) · [Apache 2.0](LICENSE)

Let $P(x)$ be the product of the digits in the ordinary decimal expansion of a nonnegative integer $x$, with $P(0)=0$. Starting at $x_0=n$, set $x_{i+1}=x_i+P(x_i)$. **There are positive integers $n,p$ for which $P(x_i)=p$ for $0\le i<9$.** Our example starts at a 757-digit integer, has a 542-digit increment, and satisfies $P(x_9)=0$.

[Left to Solve P-0128](https://lefttosolve.com/p/is-there-a-run-of-eight-terms-with-the-same-digit-product-un-p-0128) asks for eight terms. The first eight terms of the nine-term example suffice. Two additional starting values below give exactly eight equal products each.

## The three witnesses

Each file contains two ordinary base-ten integers, first $n$ and then $p$. Indexing starts at zero. The last column gives the ratio of the product at the next input after the indicated run to the step.

| Lean theorem | Integers | Equal terms | Digits in $n$ | Digits in $p$ | $P(x_L)/p$ |
|---|---|---:|---:|---:|---:|
| `NineDigitRuns.nineTerms` | [nine757.txt](witnesses/nine757.txt) | 9 | 757 | 542 | 0 |
| `NineDigitRuns.eightShort` | [eight278.txt](witnesses/eight278.txt) | 8 | 278 | 199 | $12706092/125$ |
| `NineDigitRuns.eightTerms` | [eight474.txt](witnesses/eight474.txt) | 8 | 474 | 337 | 0 |

In table order the increments are

$$
2^{1001}3^{263}5^{56}7^{89},\qquad
2^{94}3^{99}5^{67}7^{90},\qquad
2^{537}3^{184}5^{36}7^{73}.
$$

No minimality, discovery priority, or universal upper bound is claimed. The failure at the next input applies only to each specified pair. The existence of a longer run is outside the scope of this repository.

## Why the checks prove the claim

The digit rule $P(x)=x$ for $x<10$ and $P(x)=(x\bmod 10)P(\lfloor x/10\rfloor)$ for $x\ge10$ uniquely specifies $P$. The quotient in the second case is smaller than $x$. The theorem `unique_decimal` in [DigitProduct.lean](DigitProduct.lean) proves uniqueness by strong induction. Each statement in [Challenge.lean](Challenge.lean) requires a function satisfying this rule on every natural number. The solution supplies the ordinary decimal function in all three cases.

For a proposed $n,p$, it suffices to check $P(n+ip)=p$ for $0\le i<L$. By induction on $i$, each successful check makes the next input $x_{i+1}=n+(i+1)p$. This also identifies $x_L$ and lets us check where equality first fails. See `iterate_eq` and the three `orbit` theorems.

[Solution.lean](Solution.lean) defines a function `low` that multiplies exactly a prescribed number of digits. The lemma `digitProduct_eq` proves by induction that it agrees with the decimal rule between the two corresponding powers of ten. Each numerical certificate checks both bounds before reducing the product in Lean's kernel. A leading padding zero cannot be mistaken for a written digit. The formal results include the positive starts and steps, their digit lengths, the equalities, and the stated next products or ratio.

## Reproduction

Run the following commands from the repository root. The arithmetic check needs only Python 3. The Lean project imports Lean core and has no package dependencies.

```sh
python verify.py
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints axiom dependencies for the main theorems, the iteration checks, and uniqueness. The permitted standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The solutions use no custom axioms, proof holes, or native evaluation. [Challenge.lean](Challenge.lean) contains three deliberate `sorry` placeholders for the statement-only side of the [Palomar](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) comparison. [Solution.lean](Solution.lean) imports no part of that file. The two modules are compared using [comparator.json](comparator.json). A successful local build alone does not constitute registry acceptance.

## Background and attribution

Bernard Schott asked about longer strings in [OEIS A340907](https://oeis.org/A340907). Valentin Strach's [digit-product-runs](https://github.com/ValentinStrach/digit-product-runs) documents earlier constructions through seven terms and related Lean work. The decimal rule and runs here concern the same iteration. The proofs here evaluate the supplied integers directly.

Two public submissions already give eight-term examples. [EugeneDraitsev's pull request 345039](https://github.com/lefttosolve2/open-math-agents/pull/345039) of 23 December 2026 gives a 3,007-digit start and a 2,145-digit step. [drdedge's pull request 364134](https://github.com/lefttosolve2/open-math-agents/pull/364134) of 25 December 2026 gives a 3,127-digit start and a 2,081-digit step. Their numerical examples can be checked independently of their review status. The three witnesses and proofs in this repository do not require either submission as a dependency.

心夏 directed the investigation and is the author and maintainer. OpenAI Codex assisted with numerical search, constructing the witnesses, writing the Lean proofs, and testing the project. ChatGPT Dot contributed independent arithmetic checks, prior-work research, and an initial proof draft. Search used digit-wise carry constraints and balancing of prime exponents. The proof of existence needs only the supplied witnesses and their arithmetic verification. The work has not undergone independent human peer review. See [formalization.yaml](formalization.yaml) for scope and provenance.
