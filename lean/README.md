<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Five of seventeen compared declarations are proved unconditionally, and twelve are proved given cited results from the literature and steps of this paper's own proof (listed below; zero custom Lean axioms). The physical continuum claim and Bertsch positivity remain conditional, and the infinite-lattice passages of Propositions 2.1 and 2.2 are outside this formalization.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean on type checking | passed |
| Comparator | the 17 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_zero_range_fermi_gas_fermi_pressure/
<!-- LIVE-LINKS-END -->

# Zero-Range Attractive Fermi Gas — Lean 4 Formalization

Dave Goel

Theorem numbers as in version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_zero_range_fermi_gas_fermi_pressure/tree/main/lean (checked with lake comparator and nanoda). This directory contains the Lean 4 (`v4.37.1`) formalization and Comparator verification package for version 1 of *Strongly Polarized Unitary Fermi Gases Keep Their Full Fermi Pressure, and the Bertsch Parameter Exceeds 1/5* (published December 29, 2026; Zenodo concept DOI [10.5281/zenodo.25748033](https://doi.org/10.5281/zenodo.25748033), version 1 DOI [10.5281/zenodo.25748034](https://doi.org/10.5281/zenodo.25748034); paper source: [v1](https://github.com/david44hello/paper_zero_range_fermi_gas_fermi_pressure/tree/v1/paper)). Of 17 checked statements, 5 are proved unconditionally and 12 are proved from explicit typed interfaces packaging cited results from the literature and steps of this paper's own proof (not custom Lean axioms).

## Scope of the proofs

All seventeen compared declarations in `BertschFermiGas/Paper/Statements.lean` (matched against `RegistryChallenge.lean`) are machine-checked with zero custom Lean axioms and zero open proofs in the library.

**Five compared declarations are completely unconditional (zero external structures):**

| Lean declaration | Paper place | Scope |
| --- | --- | --- |
| `BertschFermiGas.Paper.theorem_1_6` | Theorem 1.6 | Unconditional (`PROVED`). For `N >= 1` and nonempty bounded open `Lambda` in `R^3`, proves attainment at `cutoff3 kappa_*`, global optimality `BLYFunctional3 <= t_*^(10/3) E_free^TF(N, N; Lambda)` over all Borel-measurable admissible pairs `(h_up, eta_up)`, `(h_down, eta_down)` and positive shifts `lambda_up, lambda_down > 0` obeying `(1/2)(J_3[h_up, lambda_up] + J_3[h_down, lambda_down]) >= 0`, and exact uniqueness `h_up =^ae h^*`, `h_down =^ae h^*`, `eta_up = eta_down = kappa_*^2`, `lambda_up = lambda_down = lambda_*`. |
| `BertschFermiGas.Paper.proposition_2_1` | Eq. (2.6), Step 1 of Proposition 2.1 | Unconditional (`PROVED`, finite-lattice step). Abstract finite-lattice `(N+1)+(N+1)` energy stability for real symmetric positive semidefinite hopping `T`, shift `mu > 0`, resolvent `(T + mu I) G = I`, and `U >= 0` with `U G(x, x) <= 2` at every site (proved from scratch via CAR, exterior powers, Cauchy–Binet, Laplace expansion, and Lieb reflection positivity). The infinite-lattice `a Z^d` large-torus and general-`h` passages are outside this statement. |
| `BertschFermiGas.Paper.proposition_2_2` | Finite-torus step of Proposition 2.2 | Unconditional (`PROVED`, finite-lattice step). Abstract finite-lattice `(N+1)+(M+1)` species-dependent energy stability via SVD decoupling for positive semidefinite `T_up, T_down`, diagonal resolvent bounds `g_up, g_down > 0`, and sufficient geometric-mean coupling condition `0 <= U <= 2 / sqrt(g_up g_down)`. The infinite-lattice `a Z^d` large-torus and general-`h` passages are outside this statement. |
| `BertschFermiGas.Paper.lemma_4_2` | Lemma 4.2 | Unconditional (`PROVED`). Exact evaluation of `J_3(kappa, lambda)` across all four regimes (`kappa >= 0`, `lambda > 0`, with `kappa > 0` when `lambda <= kappa^2`), shift monotonicity (`kappa >= 0`, `lambda_0 > 0`, `mu >= 0`), unique root `t_*` in `(0, 1)` of `Phi(t_*) = 1` with `Phi(t_*) = 1`, and elementary rational bounds `31/50 < t_* < 5/8` and `t_*^(10/3) > 1/5`. |
| `BertschFermiGas.Paper.proposition_5_1_and_lemma_5_2` | Proposition 5.1 & Lemma 5.2 | Unconditional (`PROVED`). For Borel-measurable splittings with `G(h) <= 0`: when `1 < eta <= (1 - t_*^2)^(-1)`, proves `Xi(h, eta) <= (1 - 1/eta)^(5/3) <= t_*^(10/3)` with exact equality characterization; when `eta > (1 - t_*^2)^(-1)`, proves a unique cutoff parameter `c > 0` solves `G(h_c) = 0` (paper multiplier `nu = (1 + c)^2`) and `h_c` uniquely minimizes `I` and maximizes `Xi` up to equality almost everywhere; plus strict 1D suboptimality of `s > 0`. |

**Twelve compared declarations are conditional on typed interfaces (`PROVED GIVEN`):**

`theorem_1_1`, `corollary_1_2`, `theorem_1_3_uniform`, `theorem_1_3_fixed_domain`, `theorem_1_3_td` (three editorial subdivisions of the single unlettered Theorem 1.3 in Section 1), `theorem_1_4_i`, `theorem_1_4_ii`, `theorem_1_4_iii`, `theorem_1_5_i`, `theorem_1_5_ii`, `theorem_3_3_3d`, and `theorem_3_3_2d` take typed interface structures (`STMSystem3D` / `STMSystem2D`, plus `ThermodynamicLimit3D` for Corollary 1.2 and the thermodynamic part of Theorem 1.3, and `WeylUpperLimit3D` for the fixed-domain part of Theorem 1.3).

These interfaces package:
1. **Cited external inputs:** Goto (*Stability and thermodynamic limit of N+M fermion systems with point interactions*, arXiv:2612.22150v2, Eq. (1.3), Prop. 3.1, §4, Thm. 1.4) for the STM quadratic form representation `stmForm_eq`, unmodified lattice charge-form convergence `T_a k -> Tmu_k k`, and 3D thermodynamic limit existence with free upper bound `ThermodynamicLimit3D`; and Weyl's asymptotic law `weyl_asymp` for the Dirichlet Laplacian on a fixed bounded open `Lambda` (from which the minority `C M^(5/3)` bound is derived in Lean).
2. **Steps of this paper's own proof assumed in Lean inside the interfaces:**
   - `STMSystem3D/2D.stm_decomp`: (a) Hilbert-space realization of the Lemma 3.1 shifted-form expansion and continuity (Lemma 3.1 contributes the algebraic identity `lem_domain_shift_identity`), (b) compatible smooth-charge approximation (`Tmu_k - resShift_k -> chargeForm - resShift`, `chargeSq_k -> chargeSq`, from the proof of Theorem 3.3), (c) multi-particle resolvent-difference continuum limit `D_a k -> resShift_k k` (Proposition 3.2; `Proofs/ContinuumMaster.lean` gives supporting 3D one-variable estimates only), and (d) finite-spacing lattice Birman–Schwinger comparison with sampled charge norms `chargeSq_a` (proof of Theorem 3.3; diagonal resolvent DCT is proved in `Proofs/ContinuumMaster.lean`).
   - `STMSystem3D/2D.momDensity_pauli`: application of Pauli exclusion and Plancherel's theorem to the normalized one-particle momentum densities (`0 <= rho_sigma <= vol(Lambda)/(2 pi)^d`, `int rho_sigma = N_sigma`, from the proof of Lemma 4.1; the density inequality is proved from these bounds and masses in `ContinuumMaster.lean`).
   - `WeylUpperLimit3D.exists_free_trial` (fixed-domain part of Theorem 1.3 only): supplies a supported normalized state with `chargeSq = 0` and exact energy `EfreeD N + EfreeD M` (without encoding the product-state construction itself).

**Outside this formalization:** the infinite-lattice `a Z^d` statements of Propositions 2.1 and 2.2, the §1.2 remark extending finite-volume lower bounds to arbitrary measurable finite-volume sets beyond nonempty bounded open domains, and the ten-decimal numerical evaluations in Remark 4.3.

Non-vacuous semiclassical Thomas–Fermi witnesses (`exists_nonvacuous_witness_3d`, `exists_nonvacuous_witness_2d` in `BertschFermiGas/Inputs/Witness.lean`) confirm that all typed interfaces are jointly consistent with strictly positive ground-state energies on every nonempty bounded open domain and all `N, M >= 1`.

See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the full declaration table and [WHAT_TO_READ.md](WHAT_TO_READ.md) for the library structure and proof methods.

## How to verify

Install [elan](https://github.com/leanprover/elan), Git, Bash, and Python 3. From this directory, run:

```bash
bash scripts/check.sh
lake --no-cache comparator --config=comparator.json
```

`scripts/check.sh` runs source hygiene checks, frozen statement hash verification, builds `BertschFermiGas` and `RegistrySolution`, and runs `PrintAxioms.lean`. Its final line is `PASS Build, source checks and mapped axiom reports.` `lake comparator` compares the seventeen declarations in `comparator.json` against `RegistrySolution` and ends with `Your solution is okay!` The seventeen open proof placeholders in `RegistryChallenge.lean` are intentional comparator targets.

Copyright (C) Dave Goel 2026–now. All rights reserved.
