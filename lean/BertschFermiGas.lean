-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BertschFermiGas.Defs
public import BertschFermiGas.Proofs.PhiAndTStar
public import BertschFermiGas.Proofs.RadialIntegrals
public import BertschFermiGas.Proofs.LatticeStability
public import BertschFermiGas.Proofs.Optimality
public import BertschFermiGas.Paper.Statements

/-!
# BertschFermiGas — Unconditional Core Library Module

Minimal unconditional Lean 4 (`v4.37.1`) library containing three compared declarations
(`theorem_1_6` for Theorem 1.6, and `proposition_2_1`, `proposition_2_2` for the
finite-lattice energy stability steps of Propositions 2.1 (Eq. (2.6)) and 2.2) together
with two supporting library declarations (`lemma_4_2` and `proposition_5_1_and_lemma_5_2`,
not compared as standalone targets) from *Strongly Polarized Unitary Fermi Gases Keep
Their Full Fermi Pressure, and the Bertsch Parameter Exceeds 1/5* (version 1).
The infinite-lattice `a ℤ^d` passages of Propositions 2.1–2.2 and the continuum STM
theorems are outside this minimal copy.
-/

@[expose] public section

end
