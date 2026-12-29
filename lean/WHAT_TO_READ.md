# Reading Guide: Finite-Lattice Stability and Variational Optimality Core (Version 1)

Dave Goel

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Overview and layout

This minimal comparison package formalizes three completely unconditional declarations from version 1 of *Strongly Polarized Unitary Fermi Gases Keep Their Full Fermi Pressure, and the Bertsch Parameter Exceeds 1/5*: Theorem 1.6 and the finite-lattice energy stability steps of Propositions 2.1 and 2.2 (Eq. (2.6) and the finite-lattice SVD decoupling step). All three declarations use zero external structures, rely only on Lean's three standard axioms, and have zero open proofs in the proof library. Lemma 4.2, Proposition 5.1, and Lemma 5.2 are proved in the library and are not compared as standalone targets here; the proof of Theorem 1.6 uses Proposition 5.1, Lemma 5.2, and parts (i) and (iii) of Lemma 4.2, but not part (ii). Outside this minimal copy are the infinite-lattice `a Z^d` large-torus and general-`h` passages of Propositions 2.1 and 2.2, the continuum STM quadratic-form results (Theorem 1.1, Corollary 1.2, Theorems 1.3–1.5, Remark 4.4, Lemma 3.1, Proposition 3.2, Theorem 3.3, and Lemma 4.1), and the ten-decimal evaluations of Remark 4.3.

### Files in this package

- `BertschFermiGas/Defs.lean` — All pure-Mathlib definitions matching `RegistryChallenge.lean` verbatim in identical order. Momentum-space splittings use Borel-measurable representatives (`Measurable`) with pointwise bounds.
- `BertschFermiGas/Proofs/PhiAndTStar.lean` — Elementary calculus and rational bounds for `Phi`, uniqueness of `tStar` in `(31/50, 5/8)` with `Phi tStar = 1`, `tStar^(10/3) > 1/5`, and approximation of the supremum `alphaStar` from below (`exists_t_lt_alphaStar`: for each positive `r` below `alphaStar`, there exists `t` in `(0, tStar)` for which the expression defining the supremum, including its prefactor, exceeds `r`).
- `BertschFermiGas/Proofs/RadialIntegrals.lean` — Spherical integration in `R^3`, exact evaluation of `J3(kappa, lambda)` across all four regimes (parts (i) and (iii) of Lemma 4.2 are used internally by `Optimality.lean`), and shift monotonicity (Lemma 4.2(ii), proved in the library and exposed in `Paper/Statements.lean`, not used by `Optimality.lean`).
- `BertschFermiGas/Proofs/LatticeStability.lean` — Finite-dimensional fermionic Fock-space formalization from scratch: mixed creation–annihilation anticommutation relation and its vacuum case (`fermion_CAR`), exterior powers `extPow n M`, Laplace expansion, Cauchy–Binet, Lieb spin-reflection positivity, finite-lattice stability Eq. (2.6) (`prop_lattice_NN`), and species-dependent SVD decoupling stability (`prop_lattice_NM`).
- `BertschFermiGas/Proofs/Optimality.lean` — Internal proofs of Proposition 5.1(i)–(ii) and Lemma 5.2, essential-supremum height characterization (`AdmissibleSplitting3.ae_le_iff`, `AdmissibleSplitting3.height_eq_of_ae`), and complete proof of Theorem 1.6 (species averaging via strict concavity of `x -> -1/x`, rescaling to `lambda = 1`, and reduction to Proposition 5.1 and Lemma 5.2, where the variational maximum is genuinely attained).
- `BertschFermiGas/Paper/Statements.lean` — Public declarations (preserving the verified solution module).
- `BertschFermiGas.lean` — Root module importing `Defs`, the four proof modules, and `Paper.Statements`.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `PrintAxioms.lean`, `CLAIM_MAP.tsv` — Statement comparison, axiom auditing, and claim mapping for the three compared declarations.

## The three compared declarations

### 1. `theorem_1_6` (Theorem 1.6 — Global variational optimality and a.e. uniqueness)

For every `N >= 1` and nonempty bounded open `Lambda` in `R^3`, sets `kappa_* = t_*^(2/3) k_F(N, vol(Lambda))` and `lambda_* = (1 - t_*^2) kappa_*^2 > 0`, and proves:
- Attainment: `cutoff3 kappa_*` is admissible, saturates the unitary Birman–Schwinger constraint, and attains `BLYFunctional3 = t_*^(10/3) E_free^TF(N, N; Lambda)`.
- Global optimality and uniqueness: for every pair of Borel-measurable admissible 3D splittings `(h_up, eta_up)`, `(h_down, eta_down)` and all positive shifts `lambda_up, lambda_down > 0` obeying `(1/2)(J_3[h_up, lambda_up] + J_3[h_down, lambda_down]) >= 0`, `BLYFunctional3 <= t_*^(10/3) E_free^TF(N, N; Lambda)`, with equality if and only if `h_up =^ae cutoff3 kappa_*`, `h_down =^ae cutoff3 kappa_*`, `eta_up = eta_down = kappa_*^2`, and `lambda_up = lambda_down = lambda_*`.

Proof structure in `Optimality.lean`: averages the two species first (`hbar = (h_up + h_down)/2`, `eta_bar = (eta_up + eta_down)/2`, `lambda_bar = (lambda_up + lambda_down)/2`) and applies strict concavity of `x -> -1/x` on `(0, +infty)` to obtain `(1/2)(J_3[h_up, lambda_up] + J_3[h_down, lambda_down]) <= J_3[hbar, lambda_bar]` (with equality iff `lambda_up = lambda_down` and `h_up =^ae h_down`), rescales `hbar` to `lambda = 1`, and applies Proposition 5.1 and Lemma 5.2. That `BLYFunctional3` bounds the continuum STM ground-state energy (Theorem 3.3, Lemma 4.1) is outside this minimal copy.

### 2. `proposition_2_1` and `proposition_2_2` (Finite-lattice steps of Propositions 2.1 and 2.2)

Proved completely from scratch in `LatticeStability.lean` on any finite linearly ordered site set `S` and any `N, M : Nat`:
- Constructs the Jordan–Wigner creation/annihilation matrices (`fermionCre`, `fermionAnn`), proves the mixed creation–annihilation anticommutation relation and its vacuum case (`fermion_CAR`) and `fermionCre x * fermionAnn x = numOp (N + 1) x`.
- Defines the exterior power `extPow n M` on `FockBasis S n`, proves Cauchy–Binet (`extPow_mul`), positivity (`extPow_posDef`), and the Laplace expansion identity `c_x * G_{n+1} = G_n * C(G_x)`.
- Uses Lieb spin-reflection positivity inside the proof to establish finite-lattice `(N+1)+(N+1)` energy stability (`proposition_2_1`, Eq. (2.6)) for any real symmetric positive semidefinite `T`, shift `mu > 0`, resolvent `(T + mu I) G = I`, and `U >= 0` with `U G(x, x) <= 2` at every site.
- Applies singular value decomposition decoupling on the coefficient matrix `W` to establish finite-lattice `(N+1)+(M+1)` species-dependent energy stability (`proposition_2_2`) for real symmetric positive semidefinite `T_up, T_down`, shifts `mu_up, mu_down > 0`, resolvents `(T_sigma + mu_sigma I) G_sigma = I` with diagonal bounds `G_sigma(x, x) <= g_sigma` (`g_sigma > 0`), and the sufficient geometric-mean coupling condition `0 <= U <= 2 / sqrt(g_up g_down)`.

Scope boundary: these two declarations formalize the abstract finite-lattice matrix inequalities used inside Step 1 of Proposition 2.1 (Eq. (2.6)) and the proof of Proposition 2.2. The paper's infinite-lattice `a Z^d` statements, the large-torus convergence argument, and Step 2 for general measurable `h` are not formalized here.

## Mathlib foundations and checks

Mathlib provides Lebesgue and spherical integration, real calculus and differentiation, filter limits, and finite-dimensional matrix algebra (`PosSemidef`, `PosDef`, `IsHermitian`, spectral theorem).

Run `bash scripts/check.sh` to run source hygiene checks, frozen statement hash verification, a library build, and `PrintAxioms.lean`. Run `lake --no-cache comparator --config=comparator.json` to compare the three declarations in `RegistryChallenge.lean` against `RegistrySolution.lean` (and `--paranoid` on Linux for independent kernel checks).

Copyright (C) Dave Goel 2026–now. The material in this copy is licensed under [CC BY-NC-SA 4.0](../LICENSE).
