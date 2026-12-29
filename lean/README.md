Theorem numbers as in version 1 of the paper.

# Finite-Lattice Stability and Variational Optimality for the Zero-Range Attractive Fermi Gas

Dave Goel

## Scope of the proofs

This minimal comparison package covers three completely unconditional declarations from version 1 of *Strongly Polarized Unitary Fermi Gases Keep Their Full Fermi Pressure, and the Bertsch Parameter Exceeds 1/5*: Theorem 1.6 (global variational optimality, attainment, and a.e. uniqueness of the cutoff splitting for `BLYFunctional3`, where admissible means Borel-measurable even `h` with `0 <= h(p) <= min(norm(p)^2, eta)` pointwise and `eta - h` integrable, forcing `eta = ess sup h`) and the finite-lattice energy stability steps of Propositions 2.1 and 2.2 (Eq. (2.6) and the finite-lattice SVD decoupling step). All three declarations use zero external structures and rely only on Lean's three standard axioms. The paper states Proposition 2.1 for every bounded measurable even `h` with `0 <= h <= E_a` a.e., and Proposition 2.2 for every pair `h_up, h_down` of such functions, on the infinite lattice `a Z^d`; that the paper's torus matrix is real symmetric and positive semidefinite with constant resolvent diagonal, and the large-torus and general-`h` passages to `a Z^d`, are not formalized here. Lemma 4.2, Proposition 5.1, and Lemma 5.2 are proved in the library and are not compared as standalone targets here; the proof of Theorem 1.6 uses Proposition 5.1, Lemma 5.2, and parts (i) and (iii) of Lemma 4.2, but not part (ii).

| Lean declaration | Paper place | What Lean proves and exact scope |
| --- | --- | --- |
| `BertschFermiGas.Paper.theorem_1_6` | Theorem 1.6 | Unconditional (`PROVED`). For every `N >= 1` and nonempty bounded open `Lambda` in `R^3`, with `t_*` the unique root in `(0, 1)` of `Phi(t) = 1`, proves attainment at `cutoff3 kappa_*` (`min(norm(p)^2, kappa_*^2)`) with `kappa_* = t_*^(2/3) k_F(N, vol(Lambda))` and `lambda_* = (1 - t_*^2) kappa_*^2 > 0`, global optimality `BLYFunctional3 <= t_*^(10/3) E_free^TF(N, N; Lambda)` over all Borel-measurable admissible pairs `(h_up, eta_up)`, `(h_down, eta_down)` and all positive shifts `lambda_up, lambda_down > 0` obeying `(1/2)(J_3[h_up, lambda_up] + J_3[h_down, lambda_down]) >= 0`, and that equality holds in this bound if and only if `h_up = cutoff3 kappa_*` and `h_down = cutoff3 kappa_*` almost everywhere, `eta_up = eta_down = kappa_*^2`, and `lambda_up = lambda_down = lambda_*`. That `BLYFunctional3` bounds the continuum STM ground-state energy (Theorem 3.3, Lemma 4.1) is outside this minimal copy. |
| `BertschFermiGas.Paper.proposition_2_1` | Eq. (2.6), Step 1 of the proof of Proposition 2.1 | Unconditional (`PROVED`, finite-lattice step). Finite-lattice `(N+1)+(N+1)` energy stability for any finite linearly ordered site set `S`, `N : Nat`, real symmetric positive semidefinite hopping matrix `T`, shift `mu > 0`, resolvent `G` solving `(T + mu I) G = I`, and `U >= 0` obeying `U G(x, x) <= 2` at every site `x`, giving `-2(N+1) mu Tr(W^* W) <= latticeEnergy T T U W`. The infinite-lattice `a Z^d` large-torus and general-`h` passages of Proposition 2.1 are not formalized here. |
| `BertschFermiGas.Paper.proposition_2_2` | Finite-torus bound in the proof of Proposition 2.2 | Unconditional (`PROVED`, finite-lattice step). Finite-lattice `(N+1)+(M+1)` species-dependent energy stability for any finite linearly ordered site set `S`, `N, M : Nat`, real symmetric positive semidefinite `T_up, T_down`, shifts `mu_up, mu_down > 0`, resolvents `G_up, G_down` solving `(T_sigma + mu_sigma I) G_sigma = I` with positive diagonal resolvent bounds `G_sigma(x, x) <= g_sigma`, and sufficient geometric-mean coupling condition `0 <= U <= 2 / sqrt(g_up g_down)`, giving `-((N+1) mu_up + (M+1) mu_down) Tr(W^* W) <= latticeEnergy T_up T_down U W`. The infinite-lattice `a Z^d` large-torus and general-`h` passages of Proposition 2.2 are not formalized here. |

**Outside this minimal comparison copy:** the continuum Skornyakov–Ter-Martirosyan (STM) quadratic-form theorems of the paper (Theorem 1.1, Corollary 1.2, Theorems 1.3–1.5, Remark 4.4, Lemma 3.1, Proposition 3.2, Theorem 3.3, and Lemma 4.1), the infinite-lattice `a Z^d` forms of Propositions 2.1 and 2.2, and the ten-decimal numerical values in Remark 4.3.

The [claim map](CLAIM_MAP.tsv) has one row per compared declaration, and the [reading guide](WHAT_TO_READ.md) explains the proofs, scope boundaries, and verification commands.

## How to verify

Install [elan](https://github.com/leanprover/elan), Git, Bash, and Python 3. From this directory, run:

```bash
bash scripts/check.sh
lake --no-cache comparator --config=comparator.json
```

`scripts/check.sh` checks source hygiene, frozen statement hashes, builds `BertschFermiGas` and `RegistrySolution`, and runs `PrintAxioms.lean`. Its final line is `PASS Build, source checks and mapped axiom reports.` `lake comparator` compares the three declarations in `comparator.json` against `RegistrySolution` and ends with `Your solution is okay!` The three open proof placeholders in `RegistryChallenge.lean` are intentional comparator targets.

Copyright (C) Dave Goel 2026–now. The material in this copy is licensed under [CC BY-NC-SA 4.0](../LICENSE).
