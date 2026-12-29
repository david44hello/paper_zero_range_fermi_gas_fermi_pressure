-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BertschFermiGas.Defs
public import BertschFermiGas.Proofs.RadialIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Concrete Non-Vacuous Consistency Witness (Semiclassical Thomas--Fermi Realization in 3D and 2D)

Constructs concrete, strictly positive, non-degenerate consistency witnesses inhabiting:
- `STMSystem3D` (`freeTFWitness3D`),
- `ThermodynamicLimit3D freeTFWitness3D` (`freeTFThermoLimit3D`),
- `WeylUpperLimit3D freeTFWitness3D Λ` (`freeTFWeylLimit3D`),
- `STMSystem2D B` (`freeTFWitness2D`),

for arbitrary nonempty bounded open domains `Λ` and all particle numbers `N, M ≥ 1`,
with strictly positive ground-state energy `dirichletEnergy3 = EfreeTF3 N M |Λ| > 0`
and `dirichletEnergy2 = EfreeTF2 N M |Λ| > 0`.

This is an abstract semiclassical consistency model (sharp Fermi-ball momentum densities
cannot arise from a nonzero compactly supported `L²` wavefunction by Paley--Wiener),
verifying that all typed external interfaces are jointly consistent and non-vacuous
with strictly positive energies across all domains and particle counts.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace BertschFermiGas

/-- Concrete 3D free-fermion Thomas--Fermi state: a nonempty bounded open support domain `Ω`
together with a nonnegative squared norm `s ≥ 0`. -/
abbrev FreeTFState3D :=
  {Ω : Set E3 // IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty} × {s : ℝ // 0 ≤ s}

/-- Concrete 2D free-fermion Thomas--Fermi state. -/
abbrev FreeTFState2D :=
  {Ω : Set E2 // IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty} × {s : ℝ // 0 ≤ s}

/-- Fermi-sea one-particle momentum density in 3D:
`(|Ω| / (2π)³) * 1_{|p| ≤ k_F(N, |Ω|)} * ‖ψ‖²`. -/
noncomputable def fermiSeaDensity3 (N : ℕ) (ψ : FreeTFState3D) (p : E3) : ℝ :=
  if ‖p‖ ≤ kF3 N (volume.real ψ.1.1) then
    (volume.real ψ.1.1 / (2 * Real.pi) ^ 3) * ψ.2.1
  else 0

/-- Fermi-sea one-particle momentum density in 2D:
`(|Ω| / (2π)²) * 1_{|p| ≤ k_F(N, |Ω|)} * ‖ψ‖²`. -/
noncomputable def fermiSeaDensity2 (N : ℕ) (ψ : FreeTFState2D) (p : E2) : ℝ :=
  if ‖p‖ ≤ kF2 N (volume.real ψ.1.1) then
    (volume.real ψ.1.1 / (2 * Real.pi) ^ 2) * ψ.2.1
  else 0

private lemma volume_real_pos_of_open_bounded_nonempty_E3 {Λ : Set E3}
    (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty) :
    0 < volume.real Λ := by
  have hpos : 0 < volume Λ := hopen.measure_pos volume hne
  have hfin : volume Λ < ⊤ := hbd.measure_lt_top
  exact ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hfin)

private lemma volume_real_pos_of_open_bounded_nonempty_E2 {Λ : Set E2}
    (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty) :
    0 < volume.real Λ := by
  have hpos : 0 < volume Λ := hopen.measure_pos volume hne
  have hfin : volume Λ < ⊤ := hbd.measure_lt_top
  exact ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hfin)

private lemma kF3_nonneg (N : ℕ) {vol : ℝ} (hvol : 0 ≤ vol) : 0 ≤ kF3 N vol := by
  unfold kF3
  exact Real.rpow_nonneg (by positivity) _

private lemma kF3_pos {N : ℕ} (hN : 1 ≤ N) {vol : ℝ} (hvol : 0 < vol) : 0 < kF3 N vol := by
  unfold kF3
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma kF3_cube {N : ℕ} {vol : ℝ} (hvol : 0 < vol) :
    kF3 N vol ^ 3 = 6 * Real.pi ^ 2 * (N : ℝ) / vol := by
  unfold kF3
  have hnn : 0 ≤ 6 * Real.pi ^ 2 * (N : ℝ) / vol := by positivity
  rw [show ((6 * Real.pi ^ 2 * (N : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ 3 =
      ((6 * Real.pi ^ 2 * (N : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) by norm_cast,
      ← Real.rpow_mul hnn]
  norm_num

private lemma fermiSeaDensity3_measurable (N : ℕ) (ψ : FreeTFState3D) :
    Measurable (fermiSeaDensity3 N ψ) := by
  unfold fermiSeaDensity3
  have hset : MeasurableSet {p : E3 | ‖p‖ ≤ kF3 N (volume.real ψ.1.1)} :=
    measurableSet_le continuous_norm.measurable measurable_const
  exact Measurable.ite hset measurable_const measurable_const

private lemma fermiSeaDensity3_nonneg (N : ℕ) (ψ : FreeTFState3D) (p : E3) :
    0 ≤ fermiSeaDensity3 N ψ p := by
  unfold fermiSeaDensity3
  split_ifs
  · have h1 : 0 ≤ volume.real ψ.1.1 := ENNReal.toReal_nonneg
    have h2 : 0 ≤ ψ.2.1 := ψ.2.2
    positivity
  · exact le_rfl

private lemma fermiSeaDensity3_integrable (N : ℕ) (ψ : FreeTFState3D) :
    Integrable (fermiSeaDensity3 N ψ) volume := by
  have heq : fermiSeaDensity3 N ψ =
      (Metric.closedBall (0 : E3) (kF3 N (volume.real ψ.1.1))).indicator
        (fun _ => (volume.real ψ.1.1 / (2 * Real.pi) ^ 3) * ψ.2.1) := by
    ext p
    simp [fermiSeaDensity3, Set.indicator, Metric.mem_closedBall, dist_zero_right]
  rw [heq, integrable_indicator_iff measurableSet_closedBall]
  exact integrableOn_const (hs := measure_closedBall_lt_top.ne)

private lemma integral_fermiSeaDensity3 (N : ℕ) (ψ : FreeTFState3D) :
    (∫ p : E3, fermiSeaDensity3 N ψ p) = (N : ℝ) * ψ.2.1 := by
  have hvol : 0 < volume.real ψ.1.1 :=
    volume_real_pos_of_open_bounded_nonempty_E3 ψ.1.2.1 ψ.1.2.2.1 ψ.1.2.2.2
  have hk_nn : 0 ≤ kF3 N (volume.real ψ.1.1) := kF3_nonneg N (le_of_lt hvol)
  have heq : fermiSeaDensity3 N ψ =
      (Metric.closedBall (0 : E3) (kF3 N (volume.real ψ.1.1))).indicator
        (fun _ => (volume.real ψ.1.1 * ψ.2.1) * (1 / (2 * Real.pi) ^ 3) * (1 : ℝ)) := by
    ext p
    simp only [fermiSeaDensity3, Set.indicator, Metric.mem_closedBall, dist_zero_right]
    split_ifs <;> ring
  rw [heq, integral_indicator measurableSet_closedBall]
  have hpull : (∫ p in Metric.closedBall (0 : E3) (kF3 N (volume.real ψ.1.1)),
      volume.real ψ.1.1 * ψ.2.1 * (1 / (2 * Real.pi) ^ 3) * (1 : ℝ)) =
      (volume.real ψ.1.1 * ψ.2.1) *
        ((1 / (2 * Real.pi) ^ 3) * ∫ p in Metric.closedBall (0 : E3) (kF3 N (volume.real ψ.1.1)), (1 : ℝ)) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    congr 1; ext p; ring
  rw [hpull, integral_ball_one_E3 hk_nn, kF3_cube hvol]
  field_simp [ne_of_gt hvol, ne_of_gt Real.pi_pos]

private lemma integral_h_mul_fermiSeaDensity3 {N : ℕ} (ψ : FreeTFState3D)
    {h : E3 → ℝ} {η : ℝ} (hh : BoundedSplitting3 h η) :
    (∫ p : E3, h p * fermiSeaDensity3 N ψ p) ≤
      (3 / 5) * (N : ℝ) * kF3 N (volume.real ψ.1.1) ^ 2 * ψ.2.1 := by
  have hvol : 0 < volume.real ψ.1.1 :=
    volume_real_pos_of_open_bounded_nonempty_E3 ψ.1.2.1 ψ.1.2.2.1 ψ.1.2.2.2
  have hk_nn : 0 ≤ kF3 N (volume.real ψ.1.1) := kF3_nonneg N (le_of_lt hvol)
  have hint_sq : Integrable (fun p : E3 => ‖p‖ ^ 2 * fermiSeaDensity3 N ψ p) volume := by
    have heq : (fun p : E3 => ‖p‖ ^ 2 * fermiSeaDensity3 N ψ p) =
        (Metric.closedBall (0 : E3) (kF3 N (volume.real ψ.1.1))).indicator
          (fun p => ‖p‖ ^ 2 * ((volume.real ψ.1.1 / (2 * Real.pi) ^ 3) * ψ.2.1)) := by
      ext p; simp [fermiSeaDensity3, Set.indicator, Metric.mem_closedBall, dist_zero_right]
    rw [heq, integrable_indicator_iff measurableSet_closedBall]
    exact (by fun_prop : Continuous (fun p : E3 => ‖p‖ ^ 2 * ((volume.real ψ.1.1 / (2 * Real.pi) ^ 3) * ψ.2.1))).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hint_h : Integrable (fun p : E3 => h p * fermiSeaDensity3 N ψ p) volume := by
    refine hint_sq.mono' ?_ ?_
    · exact (hh.1.mul (fermiSeaDensity3_measurable N ψ)).aestronglyMeasurable
    · filter_upwards with p
      have hρ := fermiSeaDensity3_nonneg N ψ p
      have h0 := (hh.2.2.2 p).1
      have hle := (hh.2.2.2 p).2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hρ)]
      exact mul_le_mul_of_nonneg_right hle hρ
  have hmono : (∫ p : E3, h p * fermiSeaDensity3 N ψ p) ≤
      ∫ p : E3, ‖p‖ ^ 2 * fermiSeaDensity3 N ψ p := by
    refine integral_mono hint_h hint_sq ?_
    intro p
    exact mul_le_mul_of_nonneg_right (hh.2.2.2 p).2.1 (fermiSeaDensity3_nonneg N ψ p)
  have heval : (∫ p : E3, ‖p‖ ^ 2 * fermiSeaDensity3 N ψ p) =
      (3 / 5) * (N : ℝ) * kF3 N (volume.real ψ.1.1) ^ 2 * ψ.2.1 := by
    have heq : (fun p : E3 => ‖p‖ ^ 2 * fermiSeaDensity3 N ψ p) =
        (Metric.closedBall (0 : E3) (kF3 N (volume.real ψ.1.1))).indicator
          (fun p => (volume.real ψ.1.1 * ψ.2.1) * ((1 / (2 * Real.pi) ^ 3) * ‖p‖ ^ 2)) := by
      ext p
      simp only [fermiSeaDensity3, Set.indicator, Metric.mem_closedBall, dist_zero_right]
      split_ifs <;> ring
    rw [heq, integral_indicator measurableSet_closedBall, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, integral_ball_norm_sq_E3 hk_nn]
    have hk5 : kF3 N (volume.real ψ.1.1) ^ 5 =
        kF3 N (volume.real ψ.1.1) ^ 3 * kF3 N (volume.real ψ.1.1) ^ 2 := by ring
    rw [hk5, kF3_cube hvol]
    field_simp [ne_of_gt hvol, ne_of_gt Real.pi_pos]
    ring
  linarith

private noncomputable def freeTFWitness3D : STMSystem3D where
  State _ _ := FreeTFState3D
  normSq ψ := ψ.2.1
  normSq_nonneg ψ := ψ.2.2
  supportedIn Λ ψ := ψ.1.1 = Λ
  exists_normalized := by
    intro _ _ _ _ _ hopen hbd hne
    exact ⟨(⟨_, hopen, hbd, hne⟩, ⟨1, zero_le_one⟩), rfl, rfl⟩
  stmForm {N M} _ ψ := EfreeTF3 N M (volume.real ψ.1.1) * ψ.2.1
  regOrig {N M} ψ μ := EfreeTF3 N M (volume.real ψ.1.1) * ψ.2.1 + μ * ψ.2.1
  chargeForm _ _ := 0
  chargeSq _ := 0
  chargeSq_nonneg _ := le_rfl
  stmForm_eq := by intro _ _ _ _ _ _; ring
  momDensityUp {N _} ψ := fermiSeaDensity3 N ψ
  momDensityDown {_ M} ψ := fermiSeaDensity3 M ψ
  momDensity_basic {N M} ψ :=
    ⟨fermiSeaDensity3_measurable N ψ, fermiSeaDensity3_measurable M ψ,
     fermiSeaDensity3_nonneg N ψ, fermiSeaDensity3_nonneg M ψ,
     fermiSeaDensity3_integrable N ψ, fermiSeaDensity3_integrable M ψ⟩
  momDensity_pauli {N M} _ _ {Λ} _ _ _ ψ hsupp hnorm := by
    refine ⟨fermiSeaDensity3_measurable N ψ, fermiSeaDensity3_measurable M ψ, ?_, ?_,
      fermiSeaDensity3_integrable N ψ, fermiSeaDensity3_integrable M ψ, ?_, ?_⟩
    · intro p
      refine ⟨fermiSeaDensity3_nonneg N ψ p, ?_⟩
      unfold fermiSeaDensity3
      rw [hsupp, hnorm]
      split_ifs
      · linarith
      · have : 0 ≤ volume.real Λ := ENNReal.toReal_nonneg; positivity
    · intro p
      refine ⟨fermiSeaDensity3_nonneg M ψ p, ?_⟩
      unfold fermiSeaDensity3
      rw [hsupp, hnorm]
      split_ifs
      · linarith
      · have : 0 ≤ volume.real Λ := ENNReal.toReal_nonneg; positivity
    · rw [integral_fermiSeaDensity3, hnorm, mul_one]
    · rw [integral_fermiSeaDensity3, hnorm, mul_one]
  stm_decomp {N M} _ _ ψ hUp hDown ηUp ηDown hhUp hhDown lamUp lamDown μ hlamUp hlamDown hμ := by
    set phiH1 := (∫ p : E3, hUp p * fermiSeaDensity3 N ψ p) +
      (∫ p : E3, hDown p * fermiSeaDensity3 M ψ p)
    refine ⟨EfreeTF3 N M (volume.real ψ.1.1) * ψ.2.1 + μ * ψ.2.1 - phiH1,
      phiH1, 0, 0, 0, 0,
      fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := integral_h_mul_fermiSeaDensity3 (N := N) ψ hhUp
      have h2 := integral_h_mul_fermiSeaDensity3 (N := M) ψ hhDown
      have hμ_pos : 0 < μ := by
        have : 0 ≤ (N : ℝ) * lamUp + (M : ℝ) * lamDown := by positivity
        linarith
      have hμs : 0 ≤ μ * ψ.2.1 := mul_nonneg (le_of_lt hμ_pos) ψ.2.2
      unfold EfreeTF3
      linarith
    · ring
    · simp [phiH1]
    · ring
    · simp
    · simp
    · intro _; exact tendsto_const_nhds
    · intro _; exact tendsto_const_nhds
    · intro _; exact tendsto_const_nhds
    · intro _ _ _; exact le_rfl
    · intro _ _ _ _ _ _; simp

private lemma dirichletEnergy3_freeTFWitness {Λ : Set E3}
    (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    {N M : ℕ} (α : ℝ) :
    dirichletEnergy3 freeTFWitness3D Λ N M α = EfreeTF3 N M (volume.real Λ) := by
  unfold dirichletEnergy3
  have hset : {E : ℝ | ∃ ψ : freeTFWitness3D.State N M,
      freeTFWitness3D.supportedIn Λ ψ ∧ freeTFWitness3D.normSq ψ = 1 ∧
      freeTFWitness3D.stmForm α ψ = E} = {EfreeTF3 N M (volume.real Λ)} := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ψ, hsupp, hnorm, hform⟩
      dsimp [freeTFWitness3D] at hsupp hnorm hform
      rw [hsupp, hnorm, mul_one] at hform
      exact hform.symm
    · rintro rfl
      exact ⟨(⟨Λ, hopen, hbd, hne⟩, ⟨1, zero_le_one⟩), rfl, rfl, by simp [freeTFWitness3D]⟩
  rw [hset, csInf_singleton]

private lemma volume_real_openCube3 {L : ℝ} (hL : 0 < L) :
    volume.real (openCube3 L) = L ^ 3 := by
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) ⁻¹' openCube3 L =
      Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (0 : ℝ) L) := by
    ext x
    simp [openCube3, Set.mem_pi]
  have hmeas : MeasurableSet (openCube3 L) := by
    unfold openCube3
    have : {x : E3 | ∀ ν : Fin 3, 0 < x ν ∧ x ν < L} =
        ⋂ ν : Fin 3, {x : E3 | 0 < x ν ∧ x ν < L} := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun ν =>
      (measurableSet_lt measurable_const (EuclideanSpace.proj ν).continuous.measurable).inter
        (measurableSet_lt (EuclideanSpace.proj ν).continuous.measurable measurable_const)
  rw [Measure.real, ← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hmeas.nullMeasurableSet,
      hpre, Real.volume_pi_Ioo]
  simp [ENNReal.toReal_ofReal (le_of_lt hL)]

private lemma EfreeTF3_div_vol_eq_eFree3Spin (N M : ℕ) {vol : ℝ} (hvol : 0 < vol) :
    EfreeTF3 N M vol / vol = eFree3Spin ((N : ℝ) / vol) ((M : ℝ) / vol) := by
  unfold EfreeTF3 eFree3Spin kF3
  have hterm : ∀ K : ℕ,
      (K : ℝ) * ((6 * Real.pi ^ 2 * (K : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ 2 / vol =
        (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * ((K : ℝ) / vol) ^ ((5 : ℝ) / 3) := by
    intro K
    have hK : 0 ≤ (K : ℝ) / vol := by positivity
    have hpi : 0 ≤ 6 * Real.pi ^ 2 := by positivity
    have hrew : 6 * Real.pi ^ 2 * (K : ℝ) / vol = (6 * Real.pi ^ 2) * ((K : ℝ) / vol) := by ring
    rw [hrew, Real.mul_rpow hpi hK, mul_pow]
    have hp1 : ((6 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) ^ 2 = (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) := by
      rw [show ((6 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) ^ 2 =
          ((6 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hpi]
      norm_num
    have hp2 : (((K : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ 2 = ((K : ℝ) / vol) ^ ((2 : ℝ) / 3) := by
      rw [show (((K : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ 2 =
          (((K : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hK]
      norm_num
    rw [hp1, hp2]
    rcases eq_or_lt_of_le hK with h0 | hpos
    · rw [← h0]; simp [show (K : ℝ) = 0 by
        have := div_eq_zero_iff.mp h0.symm
        exact this.resolve_right (ne_of_gt hvol)]
    · have hmul : ((K : ℝ) / vol) * ((K : ℝ) / vol) ^ ((2 : ℝ) / 3) =
          ((K : ℝ) / vol) ^ ((5 : ℝ) / 3) := by
        calc ((K : ℝ) / vol) * ((K : ℝ) / vol) ^ ((2 : ℝ) / 3)
            = ((K : ℝ) / vol) ^ (1 : ℝ) * ((K : ℝ) / vol) ^ ((2 : ℝ) / 3) := by
              rw [Real.rpow_one]
          _ = ((K : ℝ) / vol) ^ ((1 : ℝ) + 2 / 3) := (Real.rpow_add hpos _ _).symm
          _ = ((K : ℝ) / vol) ^ ((5 : ℝ) / 3) := by norm_num
      calc (K : ℝ) * ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * ((K : ℝ) / vol) ^ ((2 : ℝ) / 3)) / vol
          = (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * (((K : ℝ) / vol) * ((K : ℝ) / vol) ^ ((2 : ℝ) / 3)) := by
            ring
        _ = (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * ((K : ℝ) / vol) ^ ((5 : ℝ) / 3) := by rw [hmul]
  calc (3 / 5) * ((N : ℝ) * ((6 * Real.pi ^ 2 * (N : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ 2 +
        (M : ℝ) * ((6 * Real.pi ^ 2 * (M : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ 2) / vol
      = (3 / 5) * ((N : ℝ) * ((6 * Real.pi ^ 2 * (N : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ 2 / vol +
        (M : ℝ) * ((6 * Real.pi ^ 2 * (M : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ 2 / vol) := by ring
    _ = (3 / 5) * ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * ((N : ℝ) / vol) ^ ((5 : ℝ) / 3) +
        (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * ((M : ℝ) / vol) ^ ((5 : ℝ) / 3)) := by
        rw [hterm N, hterm M]
    _ = (3 / 5) * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) *
        (((N : ℝ) / vol) ^ ((5 : ℝ) / 3) + ((M : ℝ) / vol) ^ ((5 : ℝ) / 3)) := by ring

private lemma tendsto_natFloor_div {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun k : ℕ => ((max 1 ⌊ρ * ((k : ℝ) + 1) ^ 3⌋₊ : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 3)
      atTop (𝓝 ρ) := by
  have hL : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
      (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hinv : Tendsto (fun k : ℕ => ρ - 1 / ((k : ℝ) + 1) ^ 3) atTop (𝓝 ρ))
    (by simpa using tendsto_const_nhds.add hinv : Tendsto (fun k : ℕ => ρ + 1 / ((k : ℝ) + 1) ^ 3) atTop (𝓝 ρ))
    ?_ ?_
  · filter_upwards with k
    have hV : 0 < ((k : ℝ) + 1) ^ 3 := by positivity
    have hle : ρ * ((k : ℝ) + 1) ^ 3 - 1 ≤ (max 1 ⌊ρ * ((k : ℝ) + 1) ^ 3⌋₊ : ℕ) := by
      have hfl : ρ * ((k : ℝ) + 1) ^ 3 - 1 ≤ (⌊ρ * ((k : ℝ) + 1) ^ 3⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (ρ * ((k : ℝ) + 1) ^ 3)]
      have hmax : (⌊ρ * ((k : ℝ) + 1) ^ 3⌋₊ : ℝ) ≤ ((max 1 ⌊ρ * ((k : ℝ) + 1) ^ 3⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast le_max_right 1 _
      linarith
    rw [le_div_iff₀ hV]
    have : (ρ - 1 / ((k : ℝ) + 1) ^ 3) * ((k : ℝ) + 1) ^ 3 = ρ * ((k : ℝ) + 1) ^ 3 - 1 := by
      field_simp [ne_of_gt hV]
    linarith
  · filter_upwards with k
    have hV : 0 < ((k : ℝ) + 1) ^ 3 := by positivity
    have hge : ((max 1 ⌊ρ * ((k : ℝ) + 1) ^ 3⌋₊ : ℕ) : ℝ) ≤ ρ * ((k : ℝ) + 1) ^ 3 + 1 := by
      have hfl : (⌊ρ * ((k : ℝ) + 1) ^ 3⌋₊ : ℝ) ≤ ρ * ((k : ℝ) + 1) ^ 3 :=
        Nat.floor_le (by positivity)
      rcases le_total 1 ⌊ρ * ((k : ℝ) + 1) ^ 3⌋₊ with h1 | h1
      · rw [max_eq_right h1]; linarith
      · rw [max_eq_left h1]; norm_num; positivity
    rw [div_le_iff₀ hV]
    have : (ρ + 1 / ((k : ℝ) + 1) ^ 3) * ((k : ℝ) + 1) ^ 3 = ρ * ((k : ℝ) + 1) ^ 3 + 1 := by
      field_simp [ne_of_gt hV]
    linarith

private noncomputable def freeTFThermoLimit3D : ThermodynamicLimit3D freeTFWitness3D where
  E0 := eFree3Spin
  td_limit {ρUp ρDown} hUp hDown := by
    refine ⟨fun k => (k : ℝ) + 1,
      fun k => max 1 ⌊ρUp * ((k : ℝ) + 1) ^ 3⌋₊,
      fun k => max 1 ⌊ρDown * ((k : ℝ) + 1) ^ 3⌋₊,
      fun k => by positivity,
      Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop,
      fun _ => le_max_left _ _,
      fun _ => le_max_left _ _,
      tendsto_natFloor_div hUp,
      tendsto_natFloor_div hDown, ?_⟩
    have hrew : (fun k : ℕ => dirichletEnergy3 freeTFWitness3D (openCube3 ((k : ℝ) + 1))
        (max 1 ⌊ρUp * ((k : ℝ) + 1) ^ 3⌋₊) (max 1 ⌊ρDown * ((k : ℝ) + 1) ^ 3⌋₊) 0 /
        ((k : ℝ) + 1) ^ 3) =
      fun k : ℕ => eFree3Spin
        (((max 1 ⌊ρUp * ((k : ℝ) + 1) ^ 3⌋₊ : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 3)
        (((max 1 ⌊ρDown * ((k : ℝ) + 1) ^ 3⌋₊ : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 3) := by
      ext k
      have hL : 0 < (k : ℝ) + 1 := by positivity
      have hopen : IsOpen (openCube3 ((k : ℝ) + 1)) := by
        unfold openCube3
        have : {x : E3 | ∀ ν : Fin 3, 0 < x ν ∧ x ν < (k : ℝ) + 1} =
            ⋂ ν : Fin 3, {x : E3 | 0 < x ν ∧ x ν < (k : ℝ) + 1} := by
          ext x; simp
        rw [this]
        refine isOpen_iInter_of_finite fun ν => ?_
        exact (isOpen_lt continuous_const (EuclideanSpace.proj ν).continuous).inter
          (isOpen_lt (EuclideanSpace.proj ν).continuous continuous_const)
      have hbd : Bornology.IsBounded (openCube3 ((k : ℝ) + 1)) := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : E3)]
        refine ⟨3 * ((k : ℝ) + 1), fun x hx => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖x‖ ^ 2 ≤ (3 * ((k : ℝ) + 1)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hle : ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, ((k : ℝ) + 1) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.norm_eq_abs, abs_of_pos (hx i).1]
            nlinarith [(hx i).1, (hx i).2]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hle
          nlinarith
        nlinarith [norm_nonneg x]
      have hne : (openCube3 ((k : ℝ) + 1)).Nonempty := by
        refine ⟨WithLp.toLp 2 (fun _ : Fin 3 => ((k : ℝ) + 1) / 2), fun ν => ?_⟩
        change 0 < ((k : ℝ) + 1) / 2 ∧ ((k : ℝ) + 1) / 2 < (k : ℝ) + 1
        constructor <;> linarith
      rw [dirichletEnergy3_freeTFWitness hopen hbd hne, volume_real_openCube3 hL,
          EfreeTF3_div_vol_eq_eFree3Spin _ _ (by positivity)]
    rw [hrew]
    unfold eFree3Spin
    have hc1 := ((Real.continuousAt_rpow_const ρUp ((5 : ℝ) / 3) (Or.inl (ne_of_gt hUp))).tendsto).comp
      (tendsto_natFloor_div hUp)
    have hc2 := ((Real.continuousAt_rpow_const ρDown ((5 : ℝ) / 3) (Or.inl (ne_of_gt hDown))).tendsto).comp
      (tendsto_natFloor_div hDown)
    exact (hc1.add hc2).const_mul _
  free_upper _ _ := le_rfl

private noncomputable def freeTFWeylLimit3D {Λ : Set E3}
    (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty) :
    WeylUpperLimit3D freeTFWitness3D Λ where
  EfreeD N := EfreeTF3 N 0 (volume.real Λ)
  exists_free_trial {N M} _ _ := by
    refine ⟨(⟨Λ, hopen, hbd, hne⟩, ⟨1, zero_le_one⟩), rfl, rfl, rfl, ?_⟩
    simp [freeTFWitness3D, EfreeTF3]
    ring
  weyl_asymp := by
    have hvol : 0 < volume.real Λ := volume_real_pos_of_open_bounded_nonempty_E3 hopen hbd hne
    have hev : ∀ᶠ N : ℕ in atTop, EfreeTF3 N 0 (volume.real Λ) / EfreeTF3 N 0 (volume.real Λ) = 1 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hpos : 0 < EfreeTF3 N 0 (volume.real Λ) := by
        unfold EfreeTF3
        have hk := kF3_pos hN hvol
        have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
        simp only [Nat.cast_zero, zero_mul, add_zero]
        positivity
      exact div_self (ne_of_gt hpos)
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

theorem exists_nonvacuous_witness_3d :
    ∃ (S : STMSystem3D) (_T : ThermodynamicLimit3D S),
      ∀ (Λ : Set E3), IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
        Nonempty (WeylUpperLimit3D S Λ) ∧
        ∀ (N M : ℕ), 1 ≤ N → 1 ≤ M → ∀ (α : ℝ),
          dirichletEnergy3 S Λ N M α = EfreeTF3 N M (volume.real Λ) ∧
          0 < dirichletEnergy3 S Λ N M α := by
  refine ⟨freeTFWitness3D, freeTFThermoLimit3D, fun Λ hopen hbd hne => ?_⟩
  refine ⟨⟨freeTFWeylLimit3D hopen hbd hne⟩, fun N M hN hM α => ?_⟩
  rw [dirichletEnergy3_freeTFWitness hopen hbd hne]
  refine ⟨rfl, ?_⟩
  have hvol := volume_real_pos_of_open_bounded_nonempty_E3 hopen hbd hne
  have hkN := kF3_pos hN hvol
  have hkM := kF3_pos hM hvol
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hM
  unfold EfreeTF3
  positivity

private lemma kF2_sq {N : ℕ} {vol : ℝ} (hvol : 0 < vol) :
    kF2 N vol ^ 2 = 4 * Real.pi * (N : ℝ) / vol := by
  unfold kF2
  exact Real.sq_sqrt (by positivity)

private lemma fermiSeaDensity2_measurable (N : ℕ) (ψ : FreeTFState2D) :
    Measurable (fermiSeaDensity2 N ψ) := by
  unfold fermiSeaDensity2
  have hset : MeasurableSet {p : E2 | ‖p‖ ≤ kF2 N (volume.real ψ.1.1)} :=
    measurableSet_le continuous_norm.measurable measurable_const
  exact Measurable.ite hset measurable_const measurable_const

private lemma fermiSeaDensity2_nonneg (N : ℕ) (ψ : FreeTFState2D) (p : E2) :
    0 ≤ fermiSeaDensity2 N ψ p := by
  unfold fermiSeaDensity2
  split_ifs
  · have h1 : 0 ≤ volume.real ψ.1.1 := ENNReal.toReal_nonneg
    have h2 : 0 ≤ ψ.2.1 := ψ.2.2
    positivity
  · exact le_rfl

private lemma fermiSeaDensity2_integrable (N : ℕ) (ψ : FreeTFState2D) :
    Integrable (fermiSeaDensity2 N ψ) volume := by
  have heq : fermiSeaDensity2 N ψ =
      (Metric.closedBall (0 : E2) (kF2 N (volume.real ψ.1.1))).indicator
        (fun _ => (volume.real ψ.1.1 / (2 * Real.pi) ^ 2) * ψ.2.1) := by
    ext p
    simp [fermiSeaDensity2, Set.indicator, Metric.mem_closedBall, dist_zero_right]
  rw [heq, integrable_indicator_iff measurableSet_closedBall]
  exact integrableOn_const (hs := measure_closedBall_lt_top.ne)

private lemma integral_fermiSeaDensity2 (N : ℕ) (ψ : FreeTFState2D) :
    (∫ p : E2, fermiSeaDensity2 N ψ p) = (N : ℝ) * ψ.2.1 := by
  have hvol : 0 < volume.real ψ.1.1 :=
    volume_real_pos_of_open_bounded_nonempty_E2 ψ.1.2.1 ψ.1.2.2.1 ψ.1.2.2.2
  have hk_nn : 0 ≤ kF2 N (volume.real ψ.1.1) := Real.sqrt_nonneg _
  have heq : fermiSeaDensity2 N ψ =
      (Metric.closedBall (0 : E2) (kF2 N (volume.real ψ.1.1))).indicator
        (fun _ => (volume.real ψ.1.1 * ψ.2.1) * (1 / (2 * Real.pi) ^ 2) * (1 : ℝ)) := by
    ext p
    simp only [fermiSeaDensity2, Set.indicator, Metric.mem_closedBall, dist_zero_right]
    split_ifs <;> ring
  rw [heq, integral_indicator measurableSet_closedBall]
  have hpull : (∫ p in Metric.closedBall (0 : E2) (kF2 N (volume.real ψ.1.1)),
      volume.real ψ.1.1 * ψ.2.1 * (1 / (2 * Real.pi) ^ 2) * (1 : ℝ)) =
      (volume.real ψ.1.1 * ψ.2.1) *
        ((1 / (2 * Real.pi) ^ 2) * ∫ p in Metric.closedBall (0 : E2) (kF2 N (volume.real ψ.1.1)), (1 : ℝ)) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    congr 1; ext p; ring
  rw [hpull, integral_ball_one_E2 hk_nn, kF2_sq hvol]
  field_simp [ne_of_gt hvol, ne_of_gt Real.pi_pos]

private lemma integral_h_mul_fermiSeaDensity2 {N : ℕ} (ψ : FreeTFState2D)
    {h : E2 → ℝ} {η : ℝ} (hh : BoundedSplitting2 h η) :
    (∫ p : E2, h p * fermiSeaDensity2 N ψ p) ≤
      (1 / 2) * (N : ℝ) * kF2 N (volume.real ψ.1.1) ^ 2 * ψ.2.1 := by
  have hvol : 0 < volume.real ψ.1.1 :=
    volume_real_pos_of_open_bounded_nonempty_E2 ψ.1.2.1 ψ.1.2.2.1 ψ.1.2.2.2
  have hk_nn : 0 ≤ kF2 N (volume.real ψ.1.1) := Real.sqrt_nonneg _
  have hint_sq : Integrable (fun p : E2 => ‖p‖ ^ 2 * fermiSeaDensity2 N ψ p) volume := by
    have heq : (fun p : E2 => ‖p‖ ^ 2 * fermiSeaDensity2 N ψ p) =
        (Metric.closedBall (0 : E2) (kF2 N (volume.real ψ.1.1))).indicator
          (fun p => ‖p‖ ^ 2 * ((volume.real ψ.1.1 / (2 * Real.pi) ^ 2) * ψ.2.1)) := by
      ext p; simp [fermiSeaDensity2, Set.indicator, Metric.mem_closedBall, dist_zero_right]
    rw [heq, integrable_indicator_iff measurableSet_closedBall]
    exact (by fun_prop : Continuous (fun p : E2 => ‖p‖ ^ 2 * ((volume.real ψ.1.1 / (2 * Real.pi) ^ 2) * ψ.2.1))).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hint_h : Integrable (fun p : E2 => h p * fermiSeaDensity2 N ψ p) volume := by
    refine hint_sq.mono' ?_ ?_
    · exact (hh.1.mul (fermiSeaDensity2_measurable N ψ)).aestronglyMeasurable
    · filter_upwards with p
      have hρ := fermiSeaDensity2_nonneg N ψ p
      have h0 := (hh.2.2.2 p).1
      have hle := (hh.2.2.2 p).2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hρ)]
      exact mul_le_mul_of_nonneg_right hle hρ
  have hmono : (∫ p : E2, h p * fermiSeaDensity2 N ψ p) ≤
      ∫ p : E2, ‖p‖ ^ 2 * fermiSeaDensity2 N ψ p := by
    refine integral_mono hint_h hint_sq ?_
    intro p
    exact mul_le_mul_of_nonneg_right (hh.2.2.2 p).2.1 (fermiSeaDensity2_nonneg N ψ p)
  have heval : (∫ p : E2, ‖p‖ ^ 2 * fermiSeaDensity2 N ψ p) =
      (1 / 2) * (N : ℝ) * kF2 N (volume.real ψ.1.1) ^ 2 * ψ.2.1 := by
    have heq : (fun p : E2 => ‖p‖ ^ 2 * fermiSeaDensity2 N ψ p) =
        (Metric.closedBall (0 : E2) (kF2 N (volume.real ψ.1.1))).indicator
          (fun p => (volume.real ψ.1.1 * ψ.2.1) * ((1 / (2 * Real.pi) ^ 2) * ‖p‖ ^ 2)) := by
      ext p
      simp only [fermiSeaDensity2, Set.indicator, Metric.mem_closedBall, dist_zero_right]
      split_ifs <;> ring
    rw [heq, integral_indicator measurableSet_closedBall, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, integral_ball_norm_sq_E2 hk_nn]
    have hk4 : kF2 N (volume.real ψ.1.1) ^ 4 =
        kF2 N (volume.real ψ.1.1) ^ 2 * kF2 N (volume.real ψ.1.1) ^ 2 := by ring
    rw [hk4, kF2_sq hvol]
    field_simp [ne_of_gt hvol, ne_of_gt Real.pi_pos]
    ring
  linarith

private noncomputable def freeTFWitness2D {B : ℝ} (hB : 0 < B) : STMSystem2D B where
  B_pos := hB
  State _ _ := FreeTFState2D
  normSq ψ := ψ.2.1
  normSq_nonneg ψ := ψ.2.2
  supportedIn Λ ψ := ψ.1.1 = Λ
  exists_normalized := by
    intro _ _ _ _ _ hopen hbd hne
    exact ⟨(⟨_, hopen, hbd, hne⟩, ⟨1, zero_le_one⟩), rfl, rfl⟩
  stmForm {N M} _ ψ := EfreeTF2 N M (volume.real ψ.1.1) * ψ.2.1
  regOrig {N M} ψ μ := EfreeTF2 N M (volume.real ψ.1.1) * ψ.2.1 + μ * ψ.2.1
  chargeForm _ _ := 0
  chargeSq _ := 0
  chargeSq_nonneg _ := le_rfl
  stmForm_eq := by intro _ _ _ _ _ _; ring
  momDensityUp {N _} ψ := fermiSeaDensity2 N ψ
  momDensityDown {_ M} ψ := fermiSeaDensity2 M ψ
  momDensity_basic {N M} ψ :=
    ⟨fermiSeaDensity2_measurable N ψ, fermiSeaDensity2_measurable M ψ,
     fermiSeaDensity2_nonneg N ψ, fermiSeaDensity2_nonneg M ψ,
     fermiSeaDensity2_integrable N ψ, fermiSeaDensity2_integrable M ψ⟩
  momDensity_pauli {N M} _ _ {Λ} _ _ _ ψ hsupp hnorm := by
    refine ⟨fermiSeaDensity2_measurable N ψ, fermiSeaDensity2_measurable M ψ, ?_, ?_,
      fermiSeaDensity2_integrable N ψ, fermiSeaDensity2_integrable M ψ, ?_, ?_⟩
    · intro p
      refine ⟨fermiSeaDensity2_nonneg N ψ p, ?_⟩
      unfold fermiSeaDensity2
      rw [hsupp, hnorm]
      split_ifs
      · linarith
      · have : 0 ≤ volume.real Λ := ENNReal.toReal_nonneg; positivity
    · intro p
      refine ⟨fermiSeaDensity2_nonneg M ψ p, ?_⟩
      unfold fermiSeaDensity2
      rw [hsupp, hnorm]
      split_ifs
      · linarith
      · have : 0 ≤ volume.real Λ := ENNReal.toReal_nonneg; positivity
    · rw [integral_fermiSeaDensity2, hnorm, mul_one]
    · rw [integral_fermiSeaDensity2, hnorm, mul_one]
  stm_decomp {N M} _ _ ψ hUp hDown ηUp ηDown hhUp hhDown lamUp lamDown μ hlamUp hlamDown hμ := by
    set phiH1 := (∫ p : E2, hUp p * fermiSeaDensity2 N ψ p) +
      (∫ p : E2, hDown p * fermiSeaDensity2 M ψ p)
    refine ⟨EfreeTF2 N M (volume.real ψ.1.1) * ψ.2.1 + μ * ψ.2.1 - phiH1,
      phiH1, 0, 0, 0, 0,
      fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := integral_h_mul_fermiSeaDensity2 (N := N) ψ hhUp
      have h2 := integral_h_mul_fermiSeaDensity2 (N := M) ψ hhDown
      have hμ_pos : 0 < μ := by
        have : 0 ≤ (N : ℝ) * lamUp + (M : ℝ) * lamDown := by positivity
        linarith
      have hμs : 0 ≤ μ * ψ.2.1 := mul_nonneg (le_of_lt hμ_pos) ψ.2.2
      unfold EfreeTF2
      linarith
    · ring
    · simp [phiH1]
    · ring
    · simp
    · simp
    · intro _; exact tendsto_const_nhds
    · intro _; exact tendsto_const_nhds
    · intro _; exact tendsto_const_nhds
    · intro _ _ _; exact le_rfl
    · intro _ _ _ _ _ _; simp

theorem exists_nonvacuous_witness_2d {B : ℝ} (hB : 0 < B) :
    ∃ (S : STMSystem2D B),
      ∀ (Λ : Set E2), IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
        ∀ (N M : ℕ), 1 ≤ N → 1 ≤ M → ∀ (α : ℝ),
          dirichletEnergy2 S Λ N M α = EfreeTF2 N M (volume.real Λ) ∧
          0 < dirichletEnergy2 S Λ N M α := by
  refine ⟨freeTFWitness2D hB, fun Λ hopen hbd hne N M hN hM α => ?_⟩
  have heq : dirichletEnergy2 (freeTFWitness2D hB) Λ N M α = EfreeTF2 N M (volume.real Λ) := by
    unfold dirichletEnergy2
    have hset : {E : ℝ | ∃ ψ : (freeTFWitness2D hB).State N M,
        (freeTFWitness2D hB).supportedIn Λ ψ ∧ (freeTFWitness2D hB).normSq ψ = 1 ∧
        (freeTFWitness2D hB).stmForm α ψ = E} = {EfreeTF2 N M (volume.real Λ)} := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ψ, hsupp, hnorm, hform⟩
        dsimp [freeTFWitness2D] at hsupp hnorm hform
        rw [hsupp, hnorm, mul_one] at hform
        exact hform.symm
      · rintro rfl
        exact ⟨(⟨Λ, hopen, hbd, hne⟩, ⟨1, zero_le_one⟩), rfl, rfl, by simp [freeTFWitness2D]⟩
    rw [hset, csInf_singleton]
  rw [heq]
  refine ⟨rfl, ?_⟩
  have hvol := volume_real_pos_of_open_bounded_nonempty_E2 hopen hbd hne
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hM
  unfold EfreeTF2
  rw [kF2_sq hvol, kF2_sq hvol]
  positivity

end BertschFermiGas
