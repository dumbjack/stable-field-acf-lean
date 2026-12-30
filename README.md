# Model-Theoretic Stability of Algebraically Closed Fields

## 1. Mathematical Overview

This repository provides a complete, self-contained Lean 4 formalization proving that every algebraically closed field $K$ is model-theoretically stable in the first-order language of rings $\mathcal{L}_{\mathrm{ring}} = (+, \cdot, -, 0, 1)$, i.e. no finitely partitioned formula $\varphi(\bar{x}; \bar{y})$ admits arbitrarily large finite half-graphs (Shelah's order property) in $K$.

## 2. Target Statement & Upstream Alignment

Target theorem in `Challenge.lean` and `Solution.lean` (`StableFieldConjecture.isStableRing_of_isAlgClosed`):

```lean
theorem isStableRing_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    FirstOrder.Ring.IsStableRing K
```

| Theorem | Upstream Statement | Status |
| --- | --- | --- |
| `StableFieldConjecture.isStableRing_of_isAlgClosed` | `FormalConjectures/Wikipedia/StableFieldConjecture.lean` @ `afa871bc41c37d66121cea679f4e2c3553ac5e7a` | **EXACT** |

The definitions `FirstOrder.Language.Formula.IsStableIn`, `FirstOrder.Language.IsStableStructure`, and `FirstOrder.Ring.IsStableRing` are reproduced verbatim from `FormalConjecturesForMathlib/ModelTheory/Stability.lean` without `sorry`.

## 3. Proof Architecture

1. **Infinite 2-color Ramsey theorem** (`exists_homogeneous_of_coloring`): proved from scratch on pairs of natural numbers.
2. **Closure of `NoOrder`** (`noOrder_compl`, `noOrder_or`, `noOrder_and`): the property that neither a binary relation $R$ nor its flip admits an infinite strict half-graph $R(a_i, b_j) \iff i < j$ is closed under Boolean combinations.
3. **Noetherianity for polynomial zero sets** (`not_hasStrictOrder_mvPoly_zero`, `noOrder_of_constructibleSetData`): using Hilbert's Basis Theorem (`MvPolynomial.isNoetherianRing`), no single polynomial equation $P(x, y) = 0$ (and hence no finite constructible set) admits an infinite strict half-graph over any field.
4. **Definable sets are Zariski-constructible** (`isZariskiConstr_boundedFormula`): by structural induction on formulas in `Language.ring` over an algebraically closed field, quantifier elimination reduces to Chevalley's theorem (`PrimeSpectrum.isConstructible_comap_C`) plus `IsAlgClosed.exists_root` and infinitude of $K$.
5. **First-order compactness** (`isStableRing_of_isAlgClosed`): if some partitioned formula $\varphi$ admits arbitrarily large finite half-graphs in $K$, compactness for `Theory.ACF (ringChar K)` extended by fresh constants yields an algebraically closed field $M$ with an infinite half-graph for $\varphi$, contradicting step 3–4.

## 4. Repository Structure

- `Challenge.lean` — target theorem statement (with `sorry` placeholder for comparator verification).
- `Solution.lean` — complete Lean 4 proof (0 `sorry`, 0 `admit`, 0 `native_decide`, standard 3 axioms only).
- `comparator.json` — Palomar comparator configuration.
- `formalization.yaml` — formalization metadata (v0.4 schema).
- `.github/workflows/palomar-preflight.yml` — pinned Palomar preflight verification workflow.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — pinned Lean/Mathlib build configuration.

## 5. Toolchain & Dependencies

- Lean: `leanprover/lean4:v4.36.0`
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Build command: `lake build Challenge Solution`

## 6. Verification Results

- `lake build Solution`: 0 errors, 0 warnings (`3.9s`).
- `#print axioms StableFieldConjecture.isStableRing_of_isAlgClosed`: `[propext, Classical.choice, Quot.sound]`.
- `verify_before_publish.py`: verified before publication.

## 7. Sources & References

- David Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, Vol. 217, Springer, 2002, Example 4.1.14.
- `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/StableFieldConjecture.lean` at commit `afa871bc41c37d66121cea679f4e2c3553ac5e7a`.

## 8. Authors & Maintainers

- **洪浩淼 (Hong Haomiao)** — GitHub: `dumbjack` (`281856524+dumbjack@users.noreply.github.com`)

## 9. AI Assistance Disclosure

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 10. Review Status

Mechanically checked via Lake build, axiom verification, and upstream statement alignment checks. No independent human review of the mathematical proof is claimed.

## 11. License

Licensed under the Apache License, Version 2.0. See `LICENSE`.
