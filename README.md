# Strongly Polarized Unitary Fermi Gases Keep Their Full Fermi Pressure, and the Bertsch Parameter Exceeds 1/5

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/XFZFV.CBDQC  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25748034  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25748033

## Abstract

Two species of fermions of equal mass that attract each other at zero range are a standard model of ultracold atomic gases. Goto (2026) proved that these systems are stable in two and three dimensions. In three dimensions at infinite scattering length (unitarity) the lower bound obtained there is zero, so it does not show how much Fermi pressure survives the attraction. We prove explicit lower bounds on the Dirichlet ground-state energy E for all particle numbers N, M ≥ 1 and every nonempty bounded open set, and compare them with the free Thomas–Fermi energy E_free. In three dimensions at unitarity and for M ≤ N we show that E / E_free ≥ 1 − (5 / (9π²)^(1/3)) (M/N)^(1/3) − (M/N)^(2/3) ln(2 + N/M), so a strongly polarized gas keeps the full Fermi pressure of its majority species. For all N and M we show E ≥ t_*^(10/3) E_free with an explicit constant t_*^(10/3) = 0.2067..., and hence the Bertsch parameter satisfies ξ_B ≥ t_*^(10/3) > 1/5. Explicit lower bounds hold across the whole BCS–BEC crossover, and for N = M they stay positive up to an explicit point beyond unitarity. In two dimensions the ultraviolet logarithm cancels exactly, and for N = M the ratio E / E_free is at least 1 − (2 + o(1)) / ln(2 k_F² / |E_b|) at high density, where k_F is the Fermi momentum and E_b the two-body binding energy. The proof splits off a bounded part of the kinetic energy, chosen separately for each species, applies Goto's lattice reflection-positivity method to the rest, and turns the bounded part into Fermi pressure by the Berezin–Li–Yau inequality. We also prove that for N = M at unitarity no splitting of this kind, even with different choices for the two species, gives a constant larger than t_*^(10/3). Given Goto's results, all proofs are elementary and computer-free.

## Contents

- `paper/zero_range_fermi_gas_fermi_pressure_v1.pdf`: the paper (v1, 25 pages).
- `paper/zero_range_fermi_gas_fermi_pressure_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 (`v4.37.1`) formalization for version 1 of this paper (see `lean/README.md`).
- `SHA256SUMS`: checksums of the files.

## Lean 4

Lean 4 source: https://github.com/david44hello/paper_zero_range_fermi_gas_fermi_pressure/tree/main/lean (checked with lake comparator and nanoda). Of 17 checked statements in `lean/BertschFermiGas/Paper/Statements.lean` (matched against `lean/RegistryChallenge.lean`), 5 are proved unconditionally and 12 are proved given explicit typed interfaces packaging cited results from the literature and steps of this paper's own proof (not custom Lean axioms), with zero `sorry` (and zero compiler warnings in the proved library):

- **Completely unconditional (zero external structures):**
  - **Theorem 1.6** (`theorem_1_6`): for `N >= 1` and nonempty bounded open `Lambda` in `R^3`, proves attainment, global variational optimality, and almost-everywhere uniqueness of `h^*(p) = min(norm(p)^2, kappa_*^2)` over all Borel-measurable admissible species-dependent pairs `(h_up, eta_up)`, `(h_down, eta_down)` and positive shifts `lambda_up, lambda_down > 0` obeying `(1/2)(J_3[h_up, lambda_up] + J_3[h_down, lambda_down]) >= 0`, establishing `t_*^(10/3) E_free^TF(N, N; Lambda)` as the exact maximum of `BLYFunctional3`.
  - **Finite-lattice steps of Propositions 2.1 and 2.2** (`proposition_2_1`, `proposition_2_2`): abstract finite-lattice energy stability for `(N+1)+(N+1)` fermions with real symmetric positive semidefinite hopping `T`, shift `mu > 0`, and `U >= 0` obeying `U G(x, x) <= 2` at every site (Eq. (2.6) in Step 1 of Proposition 2.1), and for `(N+1)+(M+1)` fermions with independent positive semidefinite `T_up, T_down`, diagonal resolvent bounds `g_up, g_down > 0`, and sufficient geometric-mean coupling condition `0 <= U <= 2 / sqrt(g_up g_down)` (finite-torus step of Proposition 2.2). The paper states Propositions 2.1 and 2.2 on the infinite lattice `a Z^d`; the large-torus and general-`h` approximation passages to `a Z^d` are not formalized here.
  - **Lemma 4.2** (`lemma_4_2`): exact four-regime evaluation of `J_3(kappa, lambda)` (`kappa >= 0`, `lambda > 0`, with `kappa > 0` for `lambda <= kappa^2`), shift monotonicity (`kappa >= 0`, `lambda_0 > 0`, `mu >= 0`), unique root `t_*` in `(0, 1)` of `Phi(t_*) = 1`, and elementary rational bounds `31/50 < t_* < 5/8` and `t_*^(10/3) > 1/5`.
  - **Proposition 5.1 and Lemma 5.2** (`proposition_5_1_and_lemma_5_2`): flat-bottomed convex duality reduction for Borel-measurable splittings in both regimes (`1 < eta <= (1 - t_*^2)^(-1)` and, for `eta > (1 - t_*^2)^(-1)`, unique cutoff parameter `c > 0` solving `G(h_c) = 0`, where `h_c` uniquely minimizes `I` and maximizes `Xi` up to equality almost everywhere), plus strict 1D suboptimality of `s > 0`.
- **Conditional on typed interfaces (`STMSystem3D`, `STMSystem2D`, `ThermodynamicLimit3D`, `WeylUpperLimit3D`):**
  - **Theorem 1.1**, **Corollary 1.2**, **Theorem 1.3** (split editorially into three declarations `theorem_1_3_uniform`, `theorem_1_3_fixed_domain`, and `theorem_1_3_td`; the paper prints one unlettered Theorem 1.3), **Theorem 1.4(i)–(iii)**, **Theorem 1.5(i)–(ii) & Remark 4.4**, and **Theorem 3.3 (3D and 2D)**.
  - These interfaces package cited external results (Goto, *Stability and thermodynamic limit of N+M fermion systems with point interactions*, arXiv:2612.22150v2, Eq. (1.3), Prop. 3.1, §4, Thm. 1.4; and Weyl's asymptotic law for the Dirichlet Laplacian) **together with steps of this paper's own proof assumed in Lean**:
    1. `stm_decomp` (`STMSystem3D` and `STMSystem2D`): Hilbert-space realization of Lemma 3.1's form-shift equations and continuity (Lemma 3.1 contributes the algebraic identity `lem_domain_shift_identity`), compatible smooth-charge approximation from the proof of Theorem 3.3, multi-particle resolvent-difference convergence from Proposition 3.2 (`ContinuumMaster.lean` gives supporting 3D one-variable estimates only), and finite-spacing lattice Birman–Schwinger comparison with sampled charge norms from the proof of Theorem 3.3.
    2. `momDensity_pauli` (`STMSystem3D` and `STMSystem2D`): application of Pauli exclusion and Plancherel's theorem to the normalized one-particle momentum densities (`0 <= rho_sigma <= vol(Lambda)/(2 pi)^d`, `int rho_sigma = N_sigma`, from the proof of Lemma 4.1; the density inequality is then proved from these bounds and masses).
    3. `WeylUpperLimit3D.exists_free_trial` (fixed-domain part of Theorem 1.3 only): supplies a supported normalized state with `chargeSq = 0` and exact energy `EfreeD N + EfreeD M` (without encoding the product-state construction itself).
  - Finite-volume lower bounds are formalized for nonempty bounded open `Lambda` in `R^d`; the §1.2 remark extending them to arbitrary measurable finite-volume sets and the ten-decimal numerical values in Remark 4.3 are outside this formalization.
  - Concrete semiclassical Thomas–Fermi witnesses (`exists_nonvacuous_witness_3d`, `exists_nonvacuous_witness_2d`) verify that all typed interfaces are jointly consistent and non-vacuous with strictly positive ground-state energies.

See `lean/README.md` for complete declaration-by-declaration scope notes and verification instructions.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_zero_range_fermi_gas_fermi_pressure/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_zero_range_fermi_gas_fermi_pressure/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 10:25:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982146** (`2026-12-29 10:37:27 UTC`)

- **`lean` (for `v1`)** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_zero_range_fermi_gas_fermi_pressure/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_zero_range_fermi_gas_fermi_pressure/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (24 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 11:06:18 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 11:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
