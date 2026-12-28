# Consequentialist Objectives and Catastrophe — Lean 4 Formalization

A machine-checked Lean 4 + Mathlib formalization and extension of Henrik Marklund, Alex Infanger, and Benjamin Van Roy, *"Consequentialist Objectives and Catastrophe"* ([arXiv:2603.15017v3](https://arxiv.org/abs/2603.15017), 2026).

All **97 public theorems and lemmas** across 5 modules compile with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), verified by `AxiomCheck.lean`.

## What Is Formalized

Working in the finite-space setting (finite probability spaces, finite outcome/policy/environment/reward-alphabet types, with information measured in nats):

| Module | Theorems | Scope |
| --- | ---: | --- |
| `ConsequentialistCatastrophe/Core.lean` | 42 | Finite probability spaces, expectation/variance/Cauchy–Schwarz, KL divergence, Shannon entropy, mutual information, Gibbs' inequality, log-sum inequality, KL & MI data processing inequalities (including Markov DPI), Bernoulli KL convexity & monotonicity; **Lemma 1** (KL decomposition), **Lemma 2** (frontloading), **Lemma 3** (positive-part mean-variance bound), **Lemma 4** (linear positive-part bound), **Theorem 6** (fixed-length `k`-bit communication bound). |
| `ConsequentialistCatastrophe/SpecificationComplexity.lean` | 23 | Finite consequentialist alignment model, **Definition 1** (coherence), **Lemma 5** (coherent frontloading), unified Bernoulli-channel master theorem, **Theorem 4** (coherent specification complexity), **Lemma 6** (coherent projection dominance), **Corollaries 1–2 & Theorem 1** (specification complexity), and **Theorem 5, Corollaries 3–4, & Theorem 2** (generalization across a partition `Õ` of `O`). |
| `ConsequentialistCatastrophe/Goldilocks.lean` | 12 | **Lemma 7** (unique KL-regularized Gibbs maximizer), **Lemma 8** (derivative at `λ = 0`), **Definition 2** (independent noise with scaling `k > 0` and shift `m`), **Lemma 9**, **Corollary 5**, **Lemma 10** (`d/dλ V̂_{Q,λ}|_{λ=0} = k · E[Var_Q(f*)]`), and **Theorem 3** (Goldilocks' Law via a discrete binary-erasure proxy `r̂_ε`). |
| `ConsequentialistCatastrophe/Extensions.lean` | 13 | Three novel mathematical extensions (below). |
| `ConsequentialistCatastrophe/Witnesses.lean` | 7 | Finite counterexamples and tightness witnesses (below). |

## Formalization Audit Findings

Formalizing the proofs directly from `arXiv:2603.15017v3` surfaced three omitted side conditions in the paper's stated theorems:

1. **Missing `0 ≤ V̄` hypothesis in Theorem 1 / Theorem 2 / Corollaries 2 & 4:** Lemma 4 requires `0 ≤ μ = V̄`, whereas Section 2.2 allows `r*(o) ∈ [-1, 1]`. When `V̄ < 0`, `V̄ + σ̄/2` can be strictly smaller than `V̄_+` and even negative (so `Bern(V̄ + σ̄/2)` is not a valid distribution). `Witnesses.witness_lemma4_fails_negative_mean` exhibits an explicit 2-point counterexample (`r* ∈ {-1, 1}`, `P(1) = 1/4`, `V̄ = -1/2`, `V̄_+ = 1/4`, `V̄ + σ̄/2 = -1/2 + √3/4 < 0`).
2. **Omitted ordering/validity hypotheses in Theorems 1 & 2:** The statements omit `V̄ + σ̄/2 ≤ V†`, `V̄ + σ̄/2 < 1`, `0 < V̄_+`, and `0 < p'_att`, all of which are used in the Appendix A proofs (and `0 < p'_att` is proved automatically for finite nonempty `O, Π` in `maxAttainability_pos`).
3. **Finite-`|O|` boundary in Lemma 2 & Theorem 4:** When `p'_att = 1 / |O|`, `T = ⌊1 / p'_att⌋ = |O|` and the remainder weight `1 - p'_att · T` is zero, so a `(T + 1)`-st ranked outcome does not exist. Our `frontloadWeights` definition and full-`Fin |O|` proof of `master_coherent_spec_complexity` handle both `T < |O|` and `T = |O|` uniformly.

## Novel Extensions & Witnesses

1. **Extension 1A — Exact Lemma-3 Specification Complexity (`extension1A_exact_lemma3_spec_complexity`, `extension1A_dominates_theorem1`):**
   Replaces `V̄ + σ̄/2` in Theorem 1 with `μ_+(V̄, σ̄) = (V̄ + √(V̄² + σ̄²)) / 2`. This removes the `0 ≤ V̄` restriction (repaired across `[-1, 1]`) and strictly tightens Theorem 1 whenever `V̄ > 0` and `σ̄ > 0`.
2. **Extension 1B — Clamping-Free Affine-Rescaled Specification Complexity (`extension1B_affine_spec_complexity`, `extension1B_positive_when_above_mean`):**
   Applies the lossless affine normalization `u*(o) = (r*(o) + 1) / 2 ∈ [0, 1]` instead of clamping negative rewards via `max(r*, 0)`, proving
   `(1 / p'_att) * d_KL(Bern((V† + 1) / 2) ‖ Bern((V̄ + 1) / 2)) ≤ I(r*; r̂)`
   for **every** `-1 < V̄ ≤ V† ≤ V̂` with zero `σ̄/2` variance slack — yielding a strictly positive lower bound even when `V̄ < 0` or `V̄ < V† ≤ V̄_+` (where Theorem 1 and Corollary 1 are vacuous).
3. **Extension 2 — Global Quantitative Goldilocks' Law (`extension2_quantitative_goldilocks`, `extension2_quantitative_goldilocks_at_one`):**
   For the discrete binary-erasure proxy `r̂_ε` (`I(r*; r̂_ε) ≤ ε · H(r*)`) and `[-1, 1]`-bounded rewards, proves the global non-asymptotic lower bound
   `V̂_{P₀, λ} - V₀ ≥ ε · ((1 - exp(-4λ)) / 4) · E[Var_{P₀}(f*)]`
   for **all** `λ ≥ 0`. At `λ = 1` and `ε = min(1, K / (H(r*) + 1))`, this gives an explicit closed-form gain `≥ (ε / 8) · E[Var_{P₀}(f*)] > 0` within any information budget `K > 0`.
4. **Finite Witnesses (`Witnesses.lean`):**
   - `witness_lemma4_fails_negative_mean` & `witness_lemma3_tight` (2-point `Bool` witness where Lemma 4 fails and Lemma 3 / Extension 1A is exact).
   - `witness_lemma2_tight` (`m = 3, q = 2/5` exact frontloading equality).
   - `witness_goodhart_catastrophe_and_goldilocks_recovery` (3-outcome, 3-policy deterministic environment with baseline `V₀ = 0`, unregularized Goodhart catastrophe `V̂ = -1 < V₀`, and KL-regularized Goldilocks recovery `V̂_{P₀, 1} - V₀ ≥ ε / 12 > 0` under any `K > 0`).

## Scope & Limitations

- The formalization models finite outcome, policy, environment, and true-reward-alphabet spaces (`Fintype`), rather than countably infinite `O, Π, E` or continuous Gaussian noise in Theorem 3 (using instead a discrete binary-erasure channel that preserves the exact mutual-information and variance-derivative mechanics).
- Appendix B.2 (Alon–Orlitsky variable-length one-to-one code lower bound, Lemma 11 & Theorem 7) is not formalized here; Appendix B.1 (Theorem 6, fixed-length `k`-bit communication bound) is formalized.

## Building & Verifying Locally

```bash
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

Toolchain: `leanprover/lean4:v4.37.0-rc2`, Mathlib pinned at `af91b10639455980660a841248276e69b23846b7`.

## License

Apache-2.0 (see `LICENSE`).
