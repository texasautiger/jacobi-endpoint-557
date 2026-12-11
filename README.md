# The endpoint in Jacobi’s condition on a time scale

John M. Davis · December 11, 2026

[Read the PDF](paper/jacobi-endpoint-557.pdf) · [LaTeX source](paper/jacobi-endpoint-557.tex) · [Lean proof](Jacobi557.lean) · [Axiom audit](audit.txt)

A correction to the necessity direction of Bohner and Peterson’s Theorem 5.57. On the time scale [0,1] ∪ {2}, with P(1) = −2, P = 1 elsewhere, and Q = 0, the Dirichlet functional on [0,1] is positive definite. The principal solution is invertible on (0,1], yet its endpoint sign test gives D(1) = −1. The integral ends at 1, while D(1) uses the outgoing jump to 2.

[AFTS](https://github.com/timescales-lean/TimeScales/blob/28a1f47482f58a00d91088b7914eacc8bb51e6c1/FORMALIZATION_NOTES.md#L687) identified the example and proved the corrected equivalence with the sign test on the open interval. The accompanying Lean file verifies the coefficient hypotheses, identifies the principal solution, and proves positive definiteness and failure of the printed predicate for the same coefficients. For positivity it uses the sufficiency direction proved in AFTS.

## Verification

The project uses Lean 4.36.0 and pins AFTS to commit `28a1f47482f58a00d91088b7914eacc8bb51e6c1`. From the repository root run

```sh
lake update
lake exe cache get
lake build
lake env lean Jacobi557.lean
```

The last command prints the axioms of the five audited declarations. Each uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Licenses

The Lean source is licensed under [Apache-2.0](LICENSES/Apache-2.0.txt). The paper and LaTeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
