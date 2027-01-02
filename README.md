# Conditional Closure under Schinzel's Hypothesis H (p²q jump residuals) — Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25373396.svg)](https://doi.org/10.5281/zenodo.25373396)

[![Lean CI](https://github.com/BenFrohman/p2q-schinzel-conditional-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/BenFrohman/p2q-schinzel-conditional-lean/actions/workflows/lean.yml)
[![Kernel certificate](https://github.com/BenFrohman/p2q-schinzel-conditional-lean/actions/workflows/kernel-certificate.yml/badge.svg)](https://github.com/BenFrohman/p2q-schinzel-conditional-lean/actions/workflows/kernel-certificate.yml)
[![Truth Gate](https://github.com/BenFrohman/p2q-schinzel-conditional-lean/actions/workflows/truth-gate.yml/badge.svg)](https://github.com/BenFrohman/p2q-schinzel-conditional-lean/actions/workflows/truth-gate.yml)
[![Paper PDF](https://github.com/BenFrohman/p2q-schinzel-conditional-lean/actions/workflows/paper.yml/badge.svg)](https://github.com/BenFrohman/p2q-schinzel-conditional-lean/actions/workflows/paper.yml)

**Author:** Benjamin Stanley Frohman, Independent Researcher, Texas, United States ·
ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)

In this formalization, Schinzel's Hypothesis H and Bunyakovsky's conjecture are open problems represented as named propositions (`SchinzelH`, `Bunyakovsky`) passed as explicit hypotheses rather than axioms.

Formalization of the framework of the 30 November 2026 draft "Finite Box Reduction and Conditional Closure
under Schinzel's Hypothesis H" for the residual cases of the p²q jump problem
(φ(N) = φ(p²q) + 12, σ(N) = σ(p²q) + 12, N = p²q + 12; concept DOI
[10.5281/zenodo.22713135](https://doi.org/10.5281/zenodo.22713135)).

**Paper DOI:** [10.5281/zenodo.25373396](https://doi.org/10.5281/zenodo.25373396) (version 1.0.3, 2026-12-18; concept DOI [10.5281/zenodo.25019548](https://doi.org/10.5281/zenodo.25019548); previous version v1.0.2: [10.5281/zenodo.25062745](https://doi.org/10.5281/zenodo.25062745)).

## What is proved

| Lean theorem | Status | Statement |
| :--- | :--- | :--- |
| `fixedDivisor_finite` | **unconditional** | non-constant `f₁,…,f_m ∈ ℤ[X]` with a fixed prime divisor have only finitely many `n` with every `fᵢ(n)` prime |
| `bunyakovsky_degree_one` | **unconditional** (Dirichlet) | degree-1 `f` with positive leading coefficient and no fixed prime divisor: `f(n)` prime for infinitely many `n` |
| `schinzel_dichotomy` | conditional on `SchinzelH` | irreducible, non-constant, positive leading coefficients: infinitely many simultaneous prime values ⇔ no fixed prime divisor |
| `bunyakovsky_of_schinzelH` | conditional | `SchinzelH → Bunyakovsky` |
| `prefix_system_q_identity` | **unconditional** | elimination identity `Δ·q = R(P(2S−p²−p−13) + S(p²−p−12)) + 24PS` |
| `prefix_system_unique` | **unconditional** | if `Δ ≠ 0`, `R ≠ 0`, `P ≠ 0`, the prefix system has at most one solution |
| `prefixSysDet_not_always_pos` | **unconditional** | the draft's claim "`Δ > 0` for all p ≥ 5, rᵢ ≥ p+2" is false (p = 5, L = 23,…,43) |

Consequences for the draft: the closure direction ("every system has a local obstruction ⇒ finitely many
realizations") needs **no** hypothesis; Hypothesis H is needed only for the existence direction; a single
linear residual polynomial needs no hypothesis (Dirichlet); two or more linear polynomials at once is
Dickson's conjecture (open). The systems 𝓕_E of Theorem E are not listed explicitly in the draft, so their
local checks are not formalized here.

## Checks

* `lean.yml`: `lake build` and `#print axioms` (`SchinzelP2q/AxiomCheck.lean`).
* `kernel-certificate.yml`: build, sorry/admit/native_decide/axiom scan, `#print axioms` of every theorem,
  external kernel replay of every module.
* `truth-gate.yml`: the semantics lock (`TRUTH_GATE.md`, `SchinzelP2q/Semantics.lean`, `truth-gate.lock.json`).
* `paper.yml`: builds `paper/p2q-schinzel-conditional.tex` with Tectonic (fixed `SOURCE_DATE_EPOCH`), after
  checking its sha256 against the lock.

Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); 0 `sorry`. Toolchain `leanprover/lean4:v4.36.0`,
Mathlib `v4.36.0`. Rebuild: `lake exe cache get && lake build`.

## Licence

Lean code: Apache-2.0 (`LICENSE`). Paper: CC BY 4.0. See `NOTICE` and `CITATION.cff`.

## Citation

Please cite [CITATION.cff](CITATION.cff) and the published Zenodo record: [10.5281/zenodo.25373396](https://doi.org/10.5281/zenodo.25373396).
