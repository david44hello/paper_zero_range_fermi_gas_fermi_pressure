-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BertschFermiGas.Defs
public import BertschFermiGas.Proofs.PhiAndTStar
public import BertschFermiGas.Proofs.RadialIntegrals
public import BertschFermiGas.Proofs.LatticeStability
public import BertschFermiGas.Proofs.Optimality

/-!
# Unconditional Paper Statements — Zero-Range Attractive Fermi Gas (Version 1)

Maps three unconditional compared declarations (`theorem_1_6` and the finite-lattice energy
stability steps `proposition_2_1`, `proposition_2_2`) and two supporting library declarations
(`lemma_4_2`, `proposition_5_1_and_lemma_5_2`, not compared as standalone targets) of
*Strongly Polarized Unitary Fermi Gases Keep Their Full Fermi Pressure, and the Bertsch
Parameter Exceeds 1/5* (version 1) to their machine-checked proofs (zero external
structures, zero assumed steps of the paper).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Matrix

namespace BertschFermiGas.Paper

/-- Theorem 1.6: For equal positive populations `N ≥ 1` and any nonempty bounded open region
`Λ ⊂ ℝ³`, attainment, global variational optimality, and uniqueness (profiles equal a.e.;
both heights `η_↑ = η_↓ = κ_*²` and both shifts `λ_↑ = λ_↓ = λ_*` equal exactly) over all
admissible species-dependent pairs `(h_↑, η_↑)`, `(h_↓, η_↓)` (`AdmissibleSplitting3`) and
strictly positive shifts `λ_↑, λ_↓ > 0` obeying the averaged unitary Birman--Schwinger
constraint `(1/2)(J₃[h_↑, λ_↑] + J₃[h_↓, λ_↓]) ≥ 0`. -/
theorem theorem_1_6 {N : ℕ} (hN : 1 ≤ N)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty) :
    let κStar := tStar ^ ((2 : ℝ) / 3) * kF3 N (volume.real Λ)
    let lamStar := (1 - tStar ^ 2) * κStar ^ 2
    (AdmissibleSplitting3 (cutoff3 κStar) (κStar ^ 2) ∧
      0 < lamStar ∧
      (1 / 2) * (J3Gen (cutoff3 κStar) lamStar + J3Gen (cutoff3 κStar) lamStar) = 0 ∧
      BLYFunctional3 N N (volume.real Λ)
          (cutoff3 κStar) (cutoff3 κStar) (κStar ^ 2) (κStar ^ 2) lamStar lamStar =
        tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N N (volume.real Λ)) ∧
    ∀ {hUp hDown : E3 → ℝ} {ηUp ηDown lamUp lamDown : ℝ},
      AdmissibleSplitting3 hUp ηUp → AdmissibleSplitting3 hDown ηDown →
      0 < lamUp → 0 < lamDown →
      0 ≤ (1 / 2) * (J3Gen hUp lamUp + J3Gen hDown lamDown) →
      BLYFunctional3 N N (volume.real Λ) hUp hDown ηUp ηDown lamUp lamDown ≤
          tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N N (volume.real Λ) ∧
        (BLYFunctional3 N N (volume.real Λ) hUp hDown ηUp ηDown lamUp lamDown =
            tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N N (volume.real Λ) ↔
          hUp =ᵐ[volume] cutoff3 κStar ∧ hDown =ᵐ[volume] cutoff3 κStar ∧
          ηUp = κStar ^ 2 ∧ ηDown = κStar ^ 2 ∧
          lamUp = lamStar ∧ lamDown = lamStar) := by
  refine ⟨thm_optimality_attainment hN hopen hbd hne, ?_⟩
  intro hUp hDown ηUp ηDown lamUp lamDown hhUp hhDown hlamUp hlamDown hBS
  exact thm_optimality hN hopen hbd hne hhUp hhDown hlamUp hlamDown hBS

/-- Finite-lattice step of Proposition 2.1 (Eq. (2.6)): `(N+1)+(N+1)` modified spin-reflection positivity. -/
theorem proposition_2_1 {S : Type*} [Fintype S] [LinearOrder S] (N : ℕ)
    (T G : Matrix S S ℝ) (μ U : ℝ)
    (hTsym : T.IsSymm) (hTpsd : T.PosSemidef) (hμ : 0 < μ)
    (hG : (T + μ • (1 : Matrix S S ℝ)) * G = 1)
    (hU0 : 0 ≤ U) (hUG : ∀ x : S, U * G x x ≤ 2)
    (W : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ) :
    -(2 * ((N + 1 : ℕ) : ℝ) * μ) * (Wᴴ * W).trace.re ≤ latticeEnergy T T U W :=
  prop_lattice_NN N T G μ U hTsym hTpsd hμ hG hU0 hUG W

/-- Finite-lattice step of Proposition 2.2: `(N+1)+(M+1)` species-dependent SVD decoupling stability. -/
theorem proposition_2_2 {S : Type*} [Fintype S] [LinearOrder S] (N M : ℕ)
    (TUp TDown GUp GDown : Matrix S S ℝ) (μUp μDown gUp gDown U : ℝ)
    (hTUpSym : TUp.IsSymm) (hTUpPsd : TUp.PosSemidef) (hμUp : 0 < μUp)
    (hGUp : (TUp + μUp • (1 : Matrix S S ℝ)) * GUp = 1)
    (hTDownSym : TDown.IsSymm) (hTDownPsd : TDown.PosSemidef) (hμDown : 0 < μDown)
    (hGDown : (TDown + μDown • (1 : Matrix S S ℝ)) * GDown = 1)
    (hgUp : 0 < gUp) (hgDown : 0 < gDown)
    (hGUpDiag : ∀ x : S, GUp x x ≤ gUp) (hGDownDiag : ∀ x : S, GDown x x ≤ gDown)
    (hU0 : 0 ≤ U) (hU : U ≤ 2 / Real.sqrt (gUp * gDown))
    (W : Matrix (FockBasis S (N + 1)) (FockBasis S (M + 1)) ℂ) :
    -(((N + 1 : ℕ) : ℝ) * μUp + ((M + 1 : ℕ) : ℝ) * μDown) * (Wᴴ * W).trace.re ≤
      latticeEnergy TUp TDown U W :=
  prop_lattice_NM N M TUp TDown GUp GDown μUp μDown gUp gDown U
    hTUpSym hTUpPsd hμUp hGUp hTDownSym hTDownPsd hμDown hGDown
    hgUp hgDown hGUpDiag hGDownDiag hU0 hU W

/-- Lemma 4.2: Exact 3D Birman--Schwinger integral evaluation, shift monotonicity, unique root
`t_* ∈ (0, 1)` of `Φ(t_*) = 1`, and elementary rational bracket `31/50 < t_* < 5/8`, `t_*^{10/3} > 1/5`. -/
theorem lemma_4_2 :
    (∀ {κ lam : ℝ}, 0 < κ → 0 < lam → lam < κ ^ 2 →
      J3 κ lam = (κ / (4 * Real.pi ^ 2)) * (1 - Phi (Real.sqrt (1 - lam / κ ^ 2)))) ∧
    (∀ {κ lam : ℝ}, 0 ≤ κ → κ ^ 2 < lam →
      J3 κ lam = (1 / (4 * Real.pi ^ 2)) *
        (κ - κ ^ 3 / (3 * lam) + Real.sqrt (lam - κ ^ 2) *
          (Real.pi / 2 - Real.arctan (κ / Real.sqrt (lam - κ ^ 2))))) ∧
    (∀ {κ : ℝ}, 0 < κ → J3 κ (κ ^ 2) = κ / (6 * Real.pi ^ 2)) ∧
    (∀ {lam : ℝ}, 0 < lam → J3 0 lam = Real.sqrt lam / (8 * Real.pi)) ∧
    (∀ {κ lam0 μ : ℝ}, 0 ≤ κ → 0 < lam0 → 0 ≤ μ →
      J3 κ lam0 + (Real.sqrt (lam0 + μ) - Real.sqrt lam0) / (8 * Real.pi) ≤
        J3 κ (lam0 + μ)) ∧
    ((∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ Phi t = 1) ∧ Phi tStar = 1 ∧
      (31 : ℝ) / 50 < tStar ∧ tStar < (5 : ℝ) / 8 ∧ (1 : ℝ) / 5 < tStar ^ ((10 : ℝ) / 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    ⟨existsUnique_Phi_eq_one, Phi_tStar, tStar_gt_31_div_50, tStar_lt_5_div_8,
      tStar_rpow_gt_one_fifth⟩⟩
  · intro κ lam hκ hlam0 hlam; exact J3_exact_sub hκ hlam0 hlam
  · intro κ lam hκ hlam; exact J3_exact_sup hκ hlam
  · intro κ hκ; exact J3_exact_eq hκ
  · intro lam hlam; exact J3_exact_zero hlam
  · intro κ lam0 μ hκ hlam0 hμ; exact J3_shift_monotone hκ hlam0 hμ

/-- Proposition 5.1 & Lemma 5.2: Flat-bottomed convex duality reduction (including standalone
uniqueness of the cutoff parameter `c > 0` solving `G(h_c) = 0` for `η > (1 - t_*²)⁻¹`, and
both `I` and `Ξ` a.e. equality characterizations) and strict suboptimality of `s > 0`. -/
theorem proposition_5_1_and_lemma_5_2 :
    (∀ {h : E3 → ℝ} {η : ℝ}, MeasurableSplitting3 h η → 1 < η → η ≤ (1 - tStar ^ 2)⁻¹ →
      optG h ≤ 0 →
      optXi h η ≤ (1 - η⁻¹) ^ ((5 : ℝ) / 3) ∧
        (1 - η⁻¹) ^ ((5 : ℝ) / 3) ≤ tStar ^ ((10 : ℝ) / 3) ∧
        (optXi h η = tStar ^ ((10 : ℝ) / 3) ↔
          η = (1 - tStar ^ 2)⁻¹ ∧ h =ᵐ[volume] cutoff3 (Real.sqrt η))) ∧
    (∀ {η : ℝ}, (1 - tStar ^ 2)⁻¹ < η →
      (∃! c : ℝ, 0 < c ∧ optG (flatBottomCutoff3 η c) = 0) ∧
      ∀ {c : ℝ}, 0 < c → optG (flatBottomCutoff3 η c) = 0 →
        ∀ {h : E3 → ℝ}, MeasurableSplitting3 h η → optG h ≤ 0 →
          optI (flatBottomCutoff3 η c) η ≤ optI h η ∧
          optXi h η ≤ optXi (flatBottomCutoff3 η c) η ∧
          (optI h η = optI (flatBottomCutoff3 η c) η ↔
            h =ᵐ[volume] flatBottomCutoff3 η c) ∧
          (optXi h η = optXi (flatBottomCutoff3 η c) η ↔
            h =ᵐ[volume] flatBottomCutoff3 η c)) ∧
    (∀ {t s : ℝ}, 0 < t → t < tStar → 0 < s → s < 1 - t ^ 2 → 1 - Phi t = optDelta s t →
      t ^ ((10 : ℝ) / 3) / (1 - s ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 3) < tStar ^ ((10 : ℝ) / 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h η hh hη1 hηle hG; exact prop_opt_fixed_eta_le hh hη1 hηle hG
  · intro η hη
    obtain ⟨huniq, hmain⟩ := prop_opt_fixed_eta_gt hη
    refine ⟨huniq, fun {c} hc hGc {h} hh hG => ?_⟩
    obtain ⟨hI, hXi, hIeq⟩ := hmain hc hGc hh hG
    refine ⟨hI, hXi, hIeq, ?_⟩
    rw [← hIeq]
    have ht0 : 0 < tStar := tStar_mem_Ioo.1
    have ht1 : tStar < 1 := tStar_mem_Ioo.2
    have h1mt2 : 0 < 1 - tStar ^ 2 := by nlinarith
    have hη1 : 1 < η := by
      have hge1 : 1 < (1 - tStar ^ 2)⁻¹ := (one_lt_inv₀ h1mt2).mpr (by nlinarith)
      linarith
    have hIhc_pos : 0 < optI (flatBottomCutoff3 η c) η := by
      rw [optI_flatBottomCutoff3 (by linarith) (le_of_lt hc)]
      exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow (le_of_lt hc) (by linarith) (by norm_num)))
        (by positivity)
    have hIh_pos : 0 < optI h η := lt_of_lt_of_le hIhc_pos hI
    constructor
    · intro hXieq
      unfold optXi at hXieq
      have hnum : 0 < (η - 1) ^ ((5 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
      have hd1 : 0 < (15 * Real.pi ^ 2 * optI h η) ^ ((2 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hd2 : 0 < (15 * Real.pi ^ 2 * optI (flatBottomCutoff3 η c) η) ^ ((2 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hdeq : (15 * Real.pi ^ 2 * optI h η) ^ ((2 : ℝ) / 3) =
          (15 * Real.pi ^ 2 * optI (flatBottomCutoff3 η c) η) ^ ((2 : ℝ) / 3) := by
        have h := (div_eq_div_iff (ne_of_gt hd1) (ne_of_gt hd2)).mp hXieq
        exact (mul_left_cancel₀ (ne_of_gt hnum) h).symm
      have h1 := congrArg (fun x : ℝ => x ^ ((3 : ℝ) / 2)) hdeq
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    · intro hEq; unfold optXi; rw [hEq]
  · intro t s ht0 ht hs0 hs heq; exact lem_opt_1d ht0 ht hs0 hs heq

end BertschFermiGas.Paper
