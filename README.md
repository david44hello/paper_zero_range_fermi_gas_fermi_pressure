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
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 10:25:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982146** (`2026-12-29 10:37:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
