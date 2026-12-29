# Reading Guide: Zero-Range Attractive Fermi Gas (Version 1)

Dave Goel

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Overview and layout

This package formalizes version 1 of *Strongly Polarized Unitary Fermi Gases Keep Their Full Fermi Pressure, and the Bertsch Parameter Exceeds 1/5* in Lean 4 (`v4.37.1`). All proofs compile with zero custom Lean axioms (5 compared declarations are unconditional and 12 are conditional on typed interfaces).

### Files in this package

- `BertschFermiGas/Defs.lean` — All definitions, constants, lattice Fock-space operators, and typed interfaces (`STMSystem3D`, `ThermodynamicLimit3D`, `WeylUpperLimit3D`, `STMSystem2D`), matching `RegistryChallenge.lean` verbatim in identical order. Momentum-space splittings use Borel-measurable representatives (`Measurable`) with pointwise bounds.
- `BertschFermiGas/Proofs/PhiAndTStar.lean` — Elementary calculus and rational bounds for `Phi`, the unique root `tStar` in `(31/50, 5/8)` with `Phi tStar = 1`, `tStar^(10/3) > 1/5`, `lambertW`, `alphaStar > 211/1000`, approximation of the supremum `alphaStar` from below (`exists_t_lt_alphaStar`: for each positive `r < alphaStar`, there exists `t` in `(0, tStar)` for which the expression defining the supremum, including its prefactor, exceeds `r`, which suffices for the strict BEC window; attainment of the separate variational optimum in `theorem_1_6` is proved in `Optimality.lean`), and the 2D threshold `(sqrt(2) + 1) e^(sqrt(2)) / 2 < 5`.
- `BertschFermiGas/Proofs/RadialIntegrals.lean` — Spherical and polar integration in `R^3` and `R^2`, exact evaluation of `J3(kappa, lambda)` across all four regimes, shift monotonicity, and exact 2D `J2(B, kappa, lambda)` with ultraviolet logarithmic cancellation.
- `BertschFermiGas/Proofs/LatticeStability.lean` — Complete finite-dimensional fermionic Fock-space formalization from scratch: Jordan–Wigner CAR, exterior powers `extPow n M`, Laplace expansion, Cauchy–Binet, Lieb spin-reflection positivity, finite-lattice stability Eq. (2.6) (`prop_lattice_NN`), species-dependent SVD decoupling stability (`prop_lattice_NM`), and Step 2 continuous approximation bounds (`prop_lattice_approx_bounds`).
- `BertschFermiGas/Proofs/ContinuumMaster.lean` — Algebraic Lemma 3.1 (`lem_domain_shift_identity`), Brillouin-zone lower and tail bounds Eq. (3.4), dominated convergence limits of lattice diagonal resolvent differences in 3D and 2D, supporting one-variable 3D resolvent-difference and `O(a^4)` umklapp bounds for Proposition 3.2, weighted Schur radial kernel estimate, Theorem 3.3 (`thm_master_3d`, `thm_master_2d`), and Lemma 4.1 (`lem_bly_3d`, `lem_bly_2d`) proved from the momentum-density fields `momDensity_pauli`.
- `BertschFermiGas/Proofs/MainBounds.lean` — Proofs of Theorem 1.1, Corollary 1.2, Theorem 1.3 (uniform, fixed-domain with minority `C M^(5/3)` bound derived directly from `weyl_asymp`, and thermodynamic limits), Theorem 1.4 (parametric crossover, weak-coupling BCS Eq. (4.9) and balanced form, BEC positivity window, global Pauli superstability Eq. (4.11), and high-density limit), and Theorem 1.5 (2D parametric, Lambert `W`, log-minus-log-log, asymptotic constant `2`, `e^2` threshold, and Remark 4.4 threshold).
- `BertschFermiGas/Proofs/Optimality.lean` — Complete unconditional proof of Proposition 5.1(i)–(ii) (flat-bottomed convex duality reduction, uniqueness of the cutoff parameter `c > 0` for `eta > (1 - t_*^2)^(-1)`, and a.e. equality characterization), Lemma 5.2 (strict 1D suboptimality of `s > 0` via exact ODE, tangent-line Jensen bound, and three-interval rational verification), and Theorem 1.6 (species averaging via strict concavity of `x -> -1/x`, rescaling to `lambda = 1`, and reduction to Proposition 5.1 and Lemma 5.2).
- `BertschFermiGas/Inputs/Witness.lean` — Concrete non-vacuous semiclassical Thomas–Fermi consistency witnesses inhabiting `STMSystem3D`, `ThermodynamicLimit3D`, `WeylUpperLimit3D`, and `STMSystem2D` with strictly positive ground-state energies on all nonempty bounded open domains and `N, M >= 1`.
- `BertschFermiGas/Paper/Statements.lean` — Public declarations of all seventeen compared theorems.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `PrintAxioms.lean`, `CLAIM_MAP.tsv` — Statement comparison, axiom auditing, and claim mapping.

## Unconditional vs. interface-conditional scope

### Unconditional core (`PROVED`, zero external structures)

The following five compared declarations take no external structures:
1. `theorem_1_6` (Theorem 1.6): for `N >= 1` and nonempty bounded open `Lambda` in `R^3`, attainment, global variational optimality, and a.e. uniqueness of `h_up = h_down = cutoff3 kappa_*` and exact uniqueness of `eta_up, eta_down, lambda_up, lambda_down` among all Borel-measurable admissible species-dependent pairs and positive shifts `lambda_up, lambda_down > 0`.
2. `proposition_2_1` (finite-lattice step of Proposition 2.1, Eq. (2.6)): finite-lattice `(N+1)+(N+1)` energy stability for real symmetric positive semidefinite `T`, `mu > 0`, and `U >= 0` with `U G(x, x) <= 2` at every site (using Lieb spin-reflection positivity in the proof). The infinite-lattice `a Z^d` large-torus and general-`h` passages are outside this statement.
3. `proposition_2_2` (finite-lattice step of Proposition 2.2): finite-lattice `(N+1)+(M+1)` species-dependent energy stability via SVD decoupling for positive semidefinite `T_up, T_down`, diagonal resolvent bounds `g_up, g_down > 0`, and sufficient geometric-mean coupling condition `0 <= U <= 2 / sqrt(g_up g_down)`. The infinite-lattice `a Z^d` large-torus and general-`h` passages are outside this statement.
4. `lemma_4_2` (Lemma 4.2): exact four-regime evaluation of `J3(kappa, lambda)` (`kappa >= 0`, `lambda > 0`, with `kappa > 0` when `lambda <= kappa^2`), shift monotonicity (`kappa >= 0`, `lambda_0 > 0`, `mu >= 0`), unique root `t_*` in `(0, 1)` of `Phi(t_*) = 1` with `Phi(t_*) = 1`, and elementary rational bounds `31/50 < t_* < 5/8` and `t_*^(10/3) > 1/5`.
5. `proposition_5_1_and_lemma_5_2` (Proposition 5.1 & Lemma 5.2): for Borel-measurable splittings with `G(h) <= 0`, proves `Xi(h, eta) <= (1 - 1/eta)^(5/3) <= t_*^(10/3)` when `1 < eta <= (1 - t_*^2)^(-1)`, proves existence and uniqueness of the cutoff parameter `c > 0` solving `G(h_c) = 0` (paper multiplier `nu = (1 + c)^2`) and a.e.-unique optimality of `h_c` for both `I` and `Xi` when `eta > (1 - t_*^2)^(-1)`, and proves strict 1D suboptimality of `s > 0`.

### Interface-conditional continuum results (`PROVED GIVEN`)

The twelve compared declarations `theorem_1_1`, `corollary_1_2`, `theorem_1_3_uniform`, `theorem_1_3_fixed_domain`, `theorem_1_3_td` (three editorial subdivisions of the single unlettered Theorem 1.3 in Section 1), `theorem_1_4_i`, `theorem_1_4_ii`, `theorem_1_4_iii`, `theorem_1_5_i`, `theorem_1_5_ii`, `theorem_3_3_3d`, and `theorem_3_3_2d` take typed interfaces (`STMSystem3D`, `STMSystem2D`, `ThermodynamicLimit3D`, `WeylUpperLimit3D`):

- **Cited external inputs:**
  - Goto, *Stability and thermodynamic limit of N+M fermion systems with point interactions* (arXiv:2612.22150v2): STM quadratic form representation `stmForm_eq` (Eq. (1.3)), unmodified lattice charge-form convergence `T_a k -> Tmu_k k` (Prop. 3.1 and §4), and 3D thermodynamic limit existence + free upper bound `ThermodynamicLimit3D` (Thm. 1.4).
  - Weyl's asymptotic law for the Dirichlet Laplacian on a fixed bounded open `Lambda` (`WeylUpperLimit3D.weyl_asymp`, used for the fixed-domain part of Theorem 1.3; the minority `C M^(5/3)` bound is derived from `weyl_asymp` in `MainBounds.lean`).
- **Steps of this paper's own proof assumed in Lean inside the interfaces:**
  1. `STMSystem3D/2D.stm_decomp`: (a) Hilbert-space operator-domain realization of Lemma 3.1's form-shift equations and continuity (Lemma 3.1 contributes the unconditional algebraic identity `lem_domain_shift_identity`), (b) compatible smooth-charge approximation (`Tmu_k - resShift_k -> chargeForm - resShift` and `chargeSq_k -> chargeSq`, from the proof of Theorem 3.3), (c) multi-particle resolvent-difference continuum limit `D_a k -> resShift_k k` (Proposition 3.2; `Proofs/ContinuumMaster.lean` gives supporting 3D one-variable estimates only), and (d) finite-spacing lattice Birman–Schwinger comparison with sampled charge norms `chargeSq_a` (proof of Theorem 3.3; diagonal resolvent DCT is proved in `Proofs/ContinuumMaster.lean`).
  2. `STMSystem3D/2D.momDensity_pauli`: application of Pauli exclusion and Plancherel's theorem to the normalized one-particle momentum densities (`0 <= rho_sigma(p) <= vol(Lambda)/(2 pi)^d` and `int rho_sigma = N_sigma`, from the proof of Lemma 4.1). The density inequality (`lem_bly_3d`, `lem_bly_2d`) is proved from these bounds and masses in Lean.
  3. `WeylUpperLimit3D.exists_free_trial`: supplies a supported normalized state with `chargeSq = 0` and exact STM energy `EfreeD N + EfreeD M` (without encoding the free Dirichlet product-state construction itself).

### Outside this formalization

The infinite-lattice `a Z^d` statements of Propositions 2.1 and 2.2, the §1.2 remark extending finite-volume lower bounds to arbitrary measurable finite-volume sets beyond nonempty bounded open `Lambda`, and the ten-decimal numerical values in Remark 4.3 are outside this formalization.

## Verification commands

Run `bash scripts/check.sh` to check source hygiene, frozen statement hashes, build `BertschFermiGas` and `RegistrySolution`, and run `PrintAxioms.lean`. Run `lake --no-cache comparator --config=comparator.json` to compare all seventeen declarations in `RegistryChallenge.lean` against `RegistrySolution.lean` (and `--paranoid` on Linux for independent kernel checks).

Copyright (C) Dave Goel 2026–now. All rights reserved.
