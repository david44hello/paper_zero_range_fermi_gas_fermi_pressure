-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BertschFermiGas.Defs
public import BertschFermiGas.Proofs.PhiAndTStar
public import BertschFermiGas.Proofs.RadialIntegrals
public import BertschFermiGas.Proofs.ContinuumMaster
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Explicit Fermi-Pressure Bounds in 3D and 2D (Theorems 1.1, 1.3, 1.4, 1.5, Corollary 1.2, Remark 4.4)

Formalizes Section 4 of the paper:
- Theorem 1.1 (`thm_bertsch`): 3D unitary finite-volume bound `E_Λ^D(N, M; 0) ≥ t_*^{10/3} E_free^TF > (1/5) E_free^TF`.
- Corollary 1.2 (`cor_bertsch_td`, `cor_bertsch_parameter`): thermodynamic limit and `ξ_B ≥ t_*^{10/3} > 1/5`.
- Theorem 1.3 (`thm_polarized_bound`, `thm_polarized_uniform_liminf`,
  `thm_polarized_fixed_domain_limit`, `thm_polarized_td_limit`): strongly polarized 3D unitary
  majority Fermi-pressure recovery `= 1`.
- Theorem 1.4 (`thm_crossover_parametric`, `thm_crossover_bcs_explicit`,
  `thm_crossover_bcs_balanced`, `thm_crossover_bec_window`, `thm_crossover_superstability`,
  `thm_crossover_bec_high_density`): 3D BCS--BEC crossover, weak-coupling Huang--Yang linear term
  `-10/(9π) k_F |a_s|`, BEC positivity window `0 ≤ α < α_* k_F` (`α_* > 0.211 > 1/5`),
  and global Pauli superstability.
- Theorem 1.5 (`thm_2d_parametric`, `thm_2d_lambert`, `thm_2d_high_density`,
  `thm_2d_high_density_asymp`, `thm_2d_lambert_positivity`, `rem_2d_positivity_threshold`):
  complete 2D Lambert `W` bound, high-density logarithmic bound, Lambert `e²` positivity threshold,
  and sharpened Remark 4.4 threshold `(√2 + 1) exp(√2) / 2 < 5`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace BertschFermiGas

private lemma vol_pos_E3 {Λ : Set E3}
    (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty) :
    0 < volume.real Λ :=
  ENNReal.toReal_pos (ne_of_gt (hopen.measure_pos volume hne)) (ne_of_lt hbd.measure_lt_top)

private lemma vol_pos_E2 {Λ : Set E2}
    (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty) :
    0 < volume.real Λ :=
  ENNReal.toReal_pos (ne_of_gt (hopen.measure_pos volume hne)) (ne_of_lt hbd.measure_lt_top)

private lemma kF3_pos_mb {N : ℕ} (hN : 1 ≤ N) {vol : ℝ} (hvol : 0 < vol) : 0 < kF3 N vol := by
  unfold kF3
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma kF3_cube_mb (N : ℕ) {vol : ℝ} (hvol : 0 < vol) :
    kF3 N vol ^ 3 = 6 * Real.pi ^ 2 * (N : ℝ) / vol := by
  unfold kF3
  have hnn : 0 ≤ 6 * Real.pi ^ 2 * (N : ℝ) / vol := by positivity
  rw [show ((6 * Real.pi ^ 2 * (N : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ 3 =
      ((6 * Real.pi ^ 2 * (N : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) by norm_cast,
      ← Real.rpow_mul hnn]
  norm_num

private lemma vol_mul_kF3_pow_five {N : ℕ} (hN : 1 ≤ N) {vol : ℝ} (hvol : 0 < vol) :
    (vol / (15 * Real.pi ^ 2)) * kF3 N vol ^ 5 = (2 / 5) * (N : ℝ) * kF3 N vol ^ 2 := by
  have h5 : kF3 N vol ^ 5 = kF3 N vol ^ 3 * kF3 N vol ^ 2 := by ring
  rw [h5, kF3_cube_mb N hvol]
  field_simp [ne_of_gt hvol, ne_of_gt Real.pi_pos]
  ring

private lemma vol_eq_of_kF3 {N : ℕ} (hN : 1 ≤ N) {vol : ℝ} (hvol : 0 < vol) :
    vol = 6 * Real.pi ^ 2 * (N : ℝ) / kF3 N vol ^ 3 := by
  have hk := kF3_pos_mb hN hvol
  have hcube := kF3_cube_mb N hvol
  rw [eq_div_iff (pow_ne_zero 3 (ne_of_gt hk))]
  have := (eq_div_iff (ne_of_gt hvol)).mp hcube
  linarith

private lemma EfreeTF3_pos_mb {N M : ℕ} (hN : 1 ≤ N) {vol : ℝ} (hvol : 0 < vol) :
    0 < EfreeTF3 N M vol := by
  unfold EfreeTF3
  have hk := kF3_pos_mb hN hvol
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  have hM : 0 ≤ (M : ℝ) * kF3 M vol ^ 2 := by positivity
  have h1 : 0 < (N : ℝ) * kF3 N vol ^ 2 := by positivity
  linarith

private lemma kF2_sq_mb (N : ℕ) {vol : ℝ} (hvol : 0 < vol) :
    kF2 N vol ^ 2 = 4 * Real.pi * (N : ℝ) / vol := by
  unfold kF2; exact Real.sq_sqrt (by positivity)

private lemma vol_mul_kF2_pow_four (N : ℕ) {vol : ℝ} (hvol : 0 < vol) :
    (vol / (8 * Real.pi)) * kF2 N vol ^ 4 = (1 / 2) * (N : ℝ) * kF2 N vol ^ 2 := by
  have h4 : kF2 N vol ^ 4 = kF2 N vol ^ 2 * kF2 N vol ^ 2 := by ring
  rw [h4, kF2_sq_mb N hvol]
  field_simp [ne_of_gt hvol, ne_of_gt Real.pi_pos]
  ring

private lemma kF2_pos_mb {N : ℕ} (hN : 1 ≤ N) {vol : ℝ} (hvol : 0 < vol) : 0 < kF2 N vol := by
  unfold kF2
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  exact Real.sqrt_pos.mpr (by positivity)

private lemma openCube3_props {L : ℝ} (hL : 0 < L) :
    IsOpen (openCube3 L) ∧ Bornology.IsBounded (openCube3 L) ∧ (openCube3 L).Nonempty ∧
      volume.real (openCube3 L) = L ^ 3 := by
  have hopen : IsOpen (openCube3 L) := by
    unfold openCube3
    have : {x : E3 | ∀ ν : Fin 3, 0 < x ν ∧ x ν < L} =
        ⋂ ν : Fin 3, {x : E3 | 0 < x ν ∧ x ν < L} := by ext x; simp
    rw [this]
    exact isOpen_iInter_of_finite fun ν =>
      (isOpen_lt continuous_const (EuclideanSpace.proj ν).continuous).inter
        (isOpen_lt (EuclideanSpace.proj ν).continuous continuous_const)
  have hbd : Bornology.IsBounded (openCube3 L) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E3)]
    refine ⟨3 * L, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (3 * L) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hle : ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, L ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs, abs_of_pos (hx i).1]
        nlinarith [(hx i).1, (hx i).2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hle
      nlinarith
    nlinarith [norm_nonneg x]
  have hne : (openCube3 L).Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 3 => L / 2), fun ν => ?_⟩
    change 0 < L / 2 ∧ L / 2 < L
    constructor <;> linarith
  have hvol : volume.real (openCube3 L) = L ^ 3 := by
    have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) ⁻¹' openCube3 L =
        Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (0 : ℝ) L) := by
      ext x; simp [openCube3, Set.mem_pi]
    rw [Measure.real, ← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
        hopen.measurableSet.nullMeasurableSet, hpre, Real.volume_pi_Ioo]
    simp [ENNReal.toReal_ofReal (le_of_lt hL)]
  exact ⟨hopen, hbd, hne, hvol⟩

private lemma EfreeTF3_div_vol_mb (N M : ℕ) {vol : ℝ} (hvol : 0 < vol) :
    EfreeTF3 N M vol / vol = eFree3Spin ((N : ℝ) / vol) ((M : ℝ) / vol) := by
  unfold EfreeTF3 eFree3Spin kF3
  have hterm : ∀ K : ℕ,
      (K : ℝ) * ((6 * Real.pi ^ 2 * (K : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ 2 / vol =
        (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * ((K : ℝ) / vol) ^ ((5 : ℝ) / 3) := by
    intro K
    have hK : 0 ≤ (K : ℝ) / vol := by positivity
    have hpi : 0 ≤ 6 * Real.pi ^ 2 := by positivity
    rw [show 6 * Real.pi ^ 2 * (K : ℝ) / vol = (6 * Real.pi ^ 2) * ((K : ℝ) / vol) by ring,
        Real.mul_rpow hpi hK, mul_pow]
    have hp1 : ((6 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) ^ 2 = (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) := by
      rw [show ((6 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) ^ 2 =
          ((6 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hpi]
      norm_num
    have hp2 : (((K : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ 2 = ((K : ℝ) / vol) ^ ((2 : ℝ) / 3) := by
      rw [show (((K : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ 2 =
          (((K : ℝ) / vol) ^ ((1 : ℝ) / 3)) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hK]
      norm_num
    rw [hp1, hp2]
    rcases eq_or_lt_of_le hK with h0 | hpos
    · rw [← h0]; simp [show (K : ℝ) = 0 by
        exact (div_eq_zero_iff.mp h0.symm).resolve_right (ne_of_gt hvol)]
    · have hmul : ((K : ℝ) / vol) * ((K : ℝ) / vol) ^ ((2 : ℝ) / 3) =
          ((K : ℝ) / vol) ^ ((5 : ℝ) / 3) := by
        calc ((K : ℝ) / vol) * ((K : ℝ) / vol) ^ ((2 : ℝ) / 3)
            = ((K : ℝ) / vol) ^ (1 : ℝ) * ((K : ℝ) / vol) ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
          _ = ((K : ℝ) / vol) ^ ((1 : ℝ) + 2 / 3) := (Real.rpow_add hpos _ _).symm
          _ = ((K : ℝ) / vol) ^ ((5 : ℝ) / 3) := by norm_num
      calc (K : ℝ) * ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * ((K : ℝ) / vol) ^ ((2 : ℝ) / 3)) / vol
          = (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * (((K : ℝ) / vol) * ((K : ℝ) / vol) ^ ((2 : ℝ) / 3)) := by ring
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

private lemma single_species_tStar_contrib {N : ℕ} (hN : 1 ≤ N) {vol : ℝ} (hvol : 0 < vol) :
    let κ := tStar ^ ((2 : ℝ) / 3) * kF3 N vol
    let lam := (1 - tStar ^ 2) * κ ^ 2
    (N : ℝ) * (κ ^ 2 - lam) - (vol / (15 * Real.pi ^ 2)) * κ ^ 5 =
      tStar ^ ((10 : ℝ) / 3) * ((3 / 5) * (N : ℝ) * kF3 N vol ^ 2) := by
  intro κ lam
  have ht0 : 0 < tStar := tStar_mem_Ioo.1
  have hk0 : 0 < kF3 N vol := kF3_pos_mb hN hvol
  have h1 : tStar ^ 2 * (tStar ^ ((2 : ℝ) / 3)) ^ 2 = tStar ^ ((10 : ℝ) / 3) := by
    calc tStar ^ 2 * (tStar ^ ((2 : ℝ) / 3)) ^ 2
        = tStar ^ (2 : ℝ) * (tStar ^ ((2 : ℝ) / 3)) ^ (2 : ℝ) := by norm_cast
      _ = tStar ^ (2 : ℝ) * tStar ^ ((2 : ℝ) / 3 * 2) := by rw [← Real.rpow_mul (le_of_lt ht0)]
      _ = tStar ^ ((2 : ℝ) + (2 : ℝ) / 3 * 2) := (Real.rpow_add ht0 _ _).symm
      _ = tStar ^ ((10 : ℝ) / 3) := by norm_num
  have h2 : (tStar ^ ((2 : ℝ) / 3)) ^ 5 = tStar ^ ((10 : ℝ) / 3) := by
    calc (tStar ^ ((2 : ℝ) / 3)) ^ 5
        = (tStar ^ ((2 : ℝ) / 3)) ^ (5 : ℝ) := by norm_cast
      _ = tStar ^ ((2 : ℝ) / 3 * 5) := (Real.rpow_mul (le_of_lt ht0) _ _).symm
      _ = tStar ^ ((10 : ℝ) / 3) := by norm_num
  have hvol_eq := vol_eq_of_kF3 hN hvol
  have hterm1 : (N : ℝ) * (κ ^ 2 - lam) = tStar ^ ((10 : ℝ) / 3) * ((N : ℝ) * kF3 N vol ^ 2) := by
    dsimp only [κ, lam]
    calc (N : ℝ) * ((tStar ^ ((2 : ℝ) / 3) * kF3 N vol) ^ 2 -
          (1 - tStar ^ 2) * (tStar ^ ((2 : ℝ) / 3) * kF3 N vol) ^ 2)
        = (tStar ^ 2 * (tStar ^ ((2 : ℝ) / 3)) ^ 2) * ((N : ℝ) * kF3 N vol ^ 2) := by ring
      _ = tStar ^ ((10 : ℝ) / 3) * ((N : ℝ) * kF3 N vol ^ 2) := by rw [h1]
  have hterm2 : (vol / (15 * Real.pi ^ 2)) * κ ^ 5 =
      (2 / 5) * tStar ^ ((10 : ℝ) / 3) * ((N : ℝ) * kF3 N vol ^ 2) := by
    dsimp only [κ]
    rw [mul_pow, h2]
    calc (vol / (15 * Real.pi ^ 2)) * (tStar ^ ((10 : ℝ) / 3) * kF3 N vol ^ 5)
        = tStar ^ ((10 : ℝ) / 3) * ((vol / (15 * Real.pi ^ 2)) * kF3 N vol ^ 5) := by ring
      _ = tStar ^ ((10 : ℝ) / 3) * ((2 / 5) * (N : ℝ) * kF3 N vol ^ 2) := by
          rw [vol_mul_kF3_pow_five hN hvol]
      _ = (2 / 5) * tStar ^ ((10 : ℝ) / 3) * ((N : ℝ) * kF3 N vol ^ 2) := by ring
  linarith

/-- Theorem 1.1: 3D unitary Fermi gas finite-volume lower bound and strict `> 1/5` inequality. -/
theorem thm_bertsch (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty) :
    tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) ≤ dirichletEnergy3 S Λ N M 0 ∧
      (1 / 5 : ℝ) * EfreeTF3 N M (volume.real Λ) <
        tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) := by
  have hvol := vol_pos_E3 hopen hbd hne
  have ht0 := tStar_mem_Ioo.1
  have ht1 := tStar_mem_Ioo.2
  have h1mt2 : 0 < 1 - tStar ^ 2 := by nlinarith
  set κUp := tStar ^ ((2 : ℝ) / 3) * kF3 N (volume.real Λ)
  set κDown := tStar ^ ((2 : ℝ) / 3) * kF3 M (volume.real Λ)
  set lamUp := (1 - tStar ^ 2) * κUp ^ 2
  set lamDown := (1 - tStar ^ 2) * κDown ^ 2
  have hκUp : 0 < κUp := mul_pos (Real.rpow_pos_of_pos ht0 _) (kF3_pos_mb hN hvol)
  have hκDown : 0 < κDown := mul_pos (Real.rpow_pos_of_pos ht0 _) (kF3_pos_mb hM hvol)
  have hlamUp : 0 < lamUp := mul_pos h1mt2 (sq_pos_of_pos hκUp)
  have hlamDown : 0 < lamDown := mul_pos h1mt2 (sq_pos_of_pos hκDown)
  have hlamUp_lt : lamUp < κUp ^ 2 := by
    have : 0 < tStar ^ 2 * κUp ^ 2 := by positivity
    dsimp only [lamUp]; linarith
  have hlamDown_lt : lamDown < κDown ^ 2 := by
    have : 0 < tStar ^ 2 * κDown ^ 2 := by positivity
    dsimp only [lamDown]; linarith
  have hJUp : J3 κUp lamUp = 0 := by
    rw [J3_exact_sub hκUp hlamUp hlamUp_lt]
    have harg : 1 - lamUp / κUp ^ 2 = tStar ^ 2 := by
      dsimp only [lamUp]; field_simp [ne_of_gt hκUp]; ring
    rw [harg, Real.sqrt_sq (le_of_lt ht0), Phi_tStar]
    ring
  have hJDown : J3 κDown lamDown = 0 := by
    rw [J3_exact_sub hκDown hlamDown hlamDown_lt]
    have harg : 1 - lamDown / κDown ^ 2 = tStar ^ 2 := by
      dsimp only [lamDown]; field_simp [ne_of_gt hκDown]; ring
    rw [harg, Real.sqrt_sq (le_of_lt ht0), Phi_tStar]
    ring
  have hBS : (0 : ℝ) / (8 * Real.pi) ≤ (1 / 2) * (J3 κUp lamUp + J3 κDown lamDown) := by
    rw [hJUp, hJDown]; norm_num
  have hmaster := eq_master_bly_3d S hN hM 0 hopen hbd hne (le_of_lt hκUp) (le_of_lt hκDown)
    hlamUp hlamDown hBS
  have hcUp := single_species_tStar_contrib hN hvol
  have hcDown := single_species_tStar_contrib hM hvol
  have hsum : (N : ℝ) * (κUp ^ 2 - lamUp) + (M : ℝ) * (κDown ^ 2 - lamDown) -
      (volume.real Λ / (15 * Real.pi ^ 2)) * (κUp ^ 5 + κDown ^ 5) =
      tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) := by
    unfold EfreeTF3
    linarith
  refine ⟨by linarith, ?_⟩
  exact mul_lt_mul_of_pos_right tStar_rpow_gt_one_fifth (EfreeTF3_pos_mb hN hvol)

/-- Corollary 1.2 (spin-resolved thermodynamic bound): for all `ρ_↑, ρ_↓ > 0`,
`E₀(ρ_↑, ρ_↓) ≥ t_*^{10/3} * (3/5)(6π²)^{2/3} (ρ_↑^{5/3} + ρ_↓^{5/3})`. -/
theorem cor_bertsch_td (S : STMSystem3D) (T : ThermodynamicLimit3D S)
    {ρUp ρDown : ℝ} (hUp : 0 < ρUp) (hDown : 0 < ρDown) :
    tStar ^ ((10 : ℝ) / 3) * eFree3Spin ρUp ρDown ≤ T.E0 ρUp ρDown := by
  obtain ⟨L, N, M, hLpos, _, hN1, hM1, hNlim, hMlim, hElim⟩ := T.td_limit hUp hDown
  have hcont_lhs : Tendsto
      (fun k : ℕ => tStar ^ ((10 : ℝ) / 3) *
        eFree3Spin ((N k : ℝ) / L k ^ 3) ((M k : ℝ) / L k ^ 3))
      atTop (𝓝 (tStar ^ ((10 : ℝ) / 3) * eFree3Spin ρUp ρDown)) := by
    unfold eFree3Spin
    have hc1 := ((Real.continuousAt_rpow_const ρUp ((5 : ℝ) / 3) (Or.inl (ne_of_gt hUp))).tendsto).comp hNlim
    have hc2 := ((Real.continuousAt_rpow_const ρDown ((5 : ℝ) / 3) (Or.inl (ne_of_gt hDown))).tendsto).comp hMlim
    exact ((hc1.add hc2).const_mul _).const_mul _
  refine le_of_tendsto_of_tendsto hcont_lhs hElim (Eventually.of_forall fun k => ?_)
  obtain ⟨hopen, hbd, hne, hvol⟩ := openCube3_props (hLpos k)
  have hb := (thm_bertsch S (hN1 k) (hM1 k) hopen hbd hne).1
  rw [hvol] at hb
  have hL3 : 0 < L k ^ 3 := pow_pos (hLpos k) 3
  have hdiv := div_le_div_of_nonneg_right hb (le_of_lt hL3)
  rw [mul_div_assoc, EfreeTF3_div_vol_mb (N k) (M k) hL3] at hdiv
  exact hdiv

/-- Corollary 1.2 (Bertsch parameter): for all `ρ > 0`,
`ξ_B := E₀(ρ/2, ρ/2) / e_free(ρ) ≥ t_*^{10/3} > 1/5`. -/
theorem cor_bertsch_parameter (S : STMSystem3D) (T : ThermodynamicLimit3D S)
    {ρ : ℝ} (hρ : 0 < ρ) :
    tStar ^ ((10 : ℝ) / 3) ≤ T.E0 (ρ / 2) (ρ / 2) / eFree3 ρ ∧
      (1 / 5 : ℝ) < tStar ^ ((10 : ℝ) / 3) := by
  have heq : eFree3Spin (ρ / 2) (ρ / 2) = eFree3 ρ := by
    unfold eFree3Spin eFree3
    have h6 : (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) =
        (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) := by
      rw [show 6 * Real.pi ^ 2 = 2 * (3 * Real.pi ^ 2) by ring,
          Real.mul_rpow (by norm_num) (by positivity)]
    have hρ2 : (ρ / 2) ^ ((5 : ℝ) / 3) = ρ ^ ((5 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3) :=
      Real.div_rpow (le_of_lt hρ) (by norm_num) ((5 : ℝ) / 3)
    rw [h6, hρ2]
    have h2 : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 / (2 : ℝ) ^ ((5 : ℝ) / 3)) = 1 := by
      rw [mul_div_assoc', div_eq_one_iff_eq (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _))]
      calc (2 : ℝ) ^ ((2 : ℝ) / 3) * 2
          = (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ ((2 : ℝ) / 3 + 1) := (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ ((5 : ℝ) / 3) := by norm_num
    calc (3 / 5) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * (3 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) *
          (ρ ^ ((5 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3) + ρ ^ ((5 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3))
        = (3 / 5) * (3 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * ρ ^ ((5 : ℝ) / 3) *
            ((2 : ℝ) ^ ((2 : ℝ) / 3) * (2 / (2 : ℝ) ^ ((5 : ℝ) / 3))) := by ring
      _ = (3 / 5) * (3 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * ρ ^ ((5 : ℝ) / 3) := by rw [h2, mul_one]
  have htd := cor_bertsch_td S T (half_pos hρ) (half_pos hρ)
  rw [heq] at htd
  have heFree_pos : 0 < eFree3 ρ := by
    unfold eFree3
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _))
      (Real.rpow_pos_of_pos hρ _)
  exact ⟨(le_div_iff₀ heFree_pos).mpr htd, tStar_rpow_gt_one_fifth⟩

private lemma log_le_div_exp_one {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at h
  linarith

private lemma exp_le_of_six_terms {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤
      (∑ k ∈ Finset.range 6, x ^ k / (Nat.factorial k : ℝ)) +
        x ^ 6 * ((6 + 1 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) := by
  have h := Real.exp_bound (x := x) (n := 6) (by rw [abs_of_nonneg hx0]; exact hx1) (by positivity)
  have hsub := (abs_le.mp h).2
  rw [abs_of_nonneg hx0] at hsub
  linarith

private lemma log_twelve_gt : (24 : ℝ) / 10 < Real.log 12 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hq : Real.exp (6 / 10) < 183 / 100 := by
    have hb := exp_le_of_six_terms (x := 6 / 10) (by norm_num) (by norm_num)
    have hn : (∑ k ∈ Finset.range 6, ((6 : ℝ) / 10) ^ k / (Nat.factorial k : ℝ)) +
        ((6 : ℝ) / 10) ^ 6 * ((6 + 1 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) < 183 / 100 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hpow : Real.exp (24 / 10) = (Real.exp (6 / 10)) ^ 4 := by
    rw [← Real.exp_natCast_mul]; congr 1; norm_num
  rw [hpow]
  have h2 : (Real.exp (6 / 10)) ^ 2 < (183 / 100 : ℝ) ^ 2 := by nlinarith [Real.exp_pos (6 / 10)]
  have h4 : (Real.exp (6 / 10)) ^ 4 < ((183 / 100 : ℝ) ^ 2) ^ 2 := by nlinarith
  linarith [show ((183 / 100 : ℝ) ^ 2) ^ 2 < 12 by norm_num]

private lemma exp_225_gt : (4 : ℝ) / (44 / 100) < Real.exp (225 / 100) := by
  have hthird : (211 : ℝ) / 100 < Real.exp (75 / 100) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 75 / 100 by norm_num) 5
    have hn : (211 : ℝ) / 100 <
        ∑ i ∈ Finset.range 5, ((75 : ℝ) / 100) ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hcube : Real.exp (225 / 100) = (Real.exp (75 / 100)) ^ 3 := by
    rw [← Real.exp_natCast_mul]; congr 1; norm_num
  rw [hcube]
  have hsq : ((211 : ℝ) / 100) ^ 2 < (Real.exp (75 / 100)) ^ 2 := by nlinarith [Real.exp_pos (75 / 100)]
  have hc : ((211 : ℝ) / 100) ^ 3 < (Real.exp (75 / 100)) ^ 3 := by nlinarith [Real.exp_pos (75 / 100)]
  linarith [show (4 : ℝ) / (44 / 100) < ((211 : ℝ) / 100) ^ 3 by norm_num]

private lemma polarized_case1_neg {r : ℝ} (hr : (1 : ℝ) / 10 < r) (hr1 : r ≤ 1) :
    1 - (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) -
      r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r) ≤ 0 := by
  have hr0 : 0 < r := by linarith
  have hmono_log : ((1 : ℝ) / 10) ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / ((1 : ℝ) / 10)) ≤
      r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r) := by
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 2,
        HasDerivAt (fun t : ℝ => t ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / t))
          (x ^ (-(1 : ℝ) / 3) * ((2 / 3) * Real.log (2 + 1 / x) - 1 / (2 * x + 1))) x := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have harg : 0 < 2 + 1 / x := by positivity
      have hd1 : HasDerivAt (fun t : ℝ => t ^ ((2 : ℝ) / 3))
          (((2 : ℝ) / 3) * x ^ (((2 : ℝ) / 3) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx0))
      have hd_inv : HasDerivAt (fun t : ℝ => 2 + 1 / t) (-(1 / x ^ 2)) x := by
        have h := ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) (ne_of_gt hx0)).const_add 2
        exact h.congr_deriv (by simp only [id_eq]; ring)
      have hd2 := hd_inv.log (ne_of_gt harg)
      refine (hd1.mul hd2).congr_deriv ?_
      have hsub_pow : x ^ ((2 : ℝ) / 3) * (1 / x) = x ^ (-(1 : ℝ) / 3) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hx0]; norm_num
      have hpow_eq : x ^ (((2 : ℝ) / 3) - 1) = x ^ (-(1 : ℝ) / 3) := by norm_num
      rw [hpow_eq]
      have h2x1 : 2 * x + 1 ≠ 0 := by linarith
      have h21x : 2 + 1 / x = (2 * x + 1) / x := by field_simp [ne_of_gt hx0]
      rw [h21x]
      calc (2 / 3) * x ^ (-(1 : ℝ) / 3) * Real.log ((2 * x + 1) / x) +
            x ^ ((2 : ℝ) / 3) * (-(1 / x ^ 2) / ((2 * x + 1) / x))
          = (2 / 3) * x ^ (-(1 : ℝ) / 3) * Real.log ((2 * x + 1) / x) -
            (x ^ ((2 : ℝ) / 3) * (1 / x)) * (1 / (2 * x + 1)) := by
              field_simp [ne_of_gt hx0, h2x1]; ring
        _ = x ^ (-(1 : ℝ) / 3) * ((2 / 3) * Real.log ((2 * x + 1) / x) - 1 / (2 * x + 1)) := by
              rw [hsub_pow]; ring
    have hcont : ContinuousOn (fun t : ℝ => t ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / t))
        (Set.Icc ((1 : ℝ) / 10) r) := fun x hx =>
      (hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    have hmono : MonotoneOn (fun t : ℝ => t ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / t))
        (Set.Icc ((1 : ℝ) / 10) r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).deriv]
        have hx0 : 0 < x := by linarith [hx.1]
        have hx1 : x ≤ 1 := by linarith [hx.2]
        have h3 : (3 : ℝ) ≤ 2 + 1 / x := by
          have : 1 ≤ 1 / x := (one_le_div hx0).mpr hx1
          linarith
        have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          linarith [Real.exp_one_lt_d9]
        have hlog_ge : (1 : ℝ) ≤ Real.log (2 + 1 / x) :=
          le_trans hlog3 (Real.log_le_log (by norm_num) h3)
        have hden_ge : 1 / (2 * x + 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        have hlog_ge2 : (2 / 3) * Real.log (2 + 1 / x) - 1 / (2 * x + 1) ≥ 0 := by
          by_cases hx_half : (1 : ℝ) / 4 ≤ x
          · have : 1 / (2 * x + 1) ≤ 2 / 3 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            linarith
          · push Not at hx_half
            have h6 : (6 : ℝ) ≤ 2 + 1 / x := by
              have : 4 ≤ 1 / x := (le_div_iff₀ hx0).mpr (by linarith)
              linarith
            have hlog6 : (3 : ℝ) / 2 ≤ Real.log 6 := by
              rw [Real.le_log_iff_exp_le (by norm_num)]
              have hhalf : Real.exp (3 / 4) < 22 / 10 := by
                have hb := exp_le_of_six_terms (x := 3 / 4) (by norm_num) (by norm_num)
                have hn : (∑ k ∈ Finset.range 6, ((3 : ℝ) / 4) ^ k / (Nat.factorial k : ℝ)) +
                    ((3 : ℝ) / 4) ^ 6 * ((6 + 1 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) < 22 / 10 := by
                  simp [Finset.sum_range_succ, Nat.factorial]; norm_num
                linarith
              have hsq : Real.exp (3 / 2) = Real.exp (3 / 4) * Real.exp (3 / 4) := by
                rw [← Real.exp_add]; norm_num
              rw [hsq]; nlinarith [Real.exp_pos (3 / 4)]
            have hlog_g : (3 : ℝ) / 2 ≤ Real.log (2 + 1 / x) :=
              le_trans hlog6 (Real.log_le_log (by norm_num) h6)
            linarith
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt hx0) _) hlog_ge2
    exact hmono ⟨le_rfl, le_of_lt hr⟩ ⟨le_of_lt hr, le_rfl⟩ (le_of_lt hr)
  have hrpow_mono : ((1 : ℝ) / 10) ^ ((1 : ℝ) / 3) ≤ r ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by norm_num) (le_of_lt hr) (by norm_num)
  have hterm1 : (52 : ℝ) / 100 ≤ (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * ((1 : ℝ) / 10) ^ ((1 : ℝ) / 3) := by
    have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
    have hden_pos : 0 < (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
    have hcube : ((52 : ℝ) / 100) ^ (3 : ℝ) ≤
        ((5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * ((1 : ℝ) / 10) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
          Real.div_rpow (by norm_num) (le_of_lt hden_pos),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num)]
      norm_num
      have h9pi : 9 * Real.pi ^ 2 < 9 * (31416 / 10000 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
      rw [show (125 : ℝ) / (9 * Real.pi ^ 2) * (1 / 10) = 25 / (18 * Real.pi ^ 2) by ring,
          le_div_iff₀ (by positivity)]
      nlinarith
    by_contra hlt
    push Not at hlt
    have hnn : 0 ≤ (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * ((1 : ℝ) / 10) ^ ((1 : ℝ) / 3) := by
      positivity
    have := Real.rpow_lt_rpow hnn hlt (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hlog12 : (24 : ℝ) / 10 < Real.log (2 + 1 / ((1 : ℝ) / 10)) := by
    rw [show 2 + 1 / ((1 : ℝ) / 10) = 12 by norm_num, Real.lt_log_iff_exp_lt (by norm_num)]
    have hq : Real.exp (6 / 10) < 183 / 100 := by
      have hb := exp_le_of_six_terms (x := 6 / 10) (by norm_num) (by norm_num)
      have hn : (∑ k ∈ Finset.range 6, ((6 : ℝ) / 10) ^ k / (Nat.factorial k : ℝ)) +
          ((6 : ℝ) / 10) ^ 6 * ((6 + 1 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) < 183 / 100 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      linarith
    have hpow : Real.exp (24 / 10) = (Real.exp (6 / 10)) ^ 4 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    rw [hpow]
    have hp : 0 < Real.exp (6 / 10) := Real.exp_pos _
    have h2 : (Real.exp (6 / 10)) ^ 2 < (183 / 100 : ℝ) ^ 2 := by nlinarith
    have h4 : (Real.exp (6 / 10)) ^ 4 < ((183 / 100 : ℝ) ^ 2) ^ 2 := by nlinarith
    linarith [show ((183 / 100 : ℝ) ^ 2) ^ 2 < 12 by norm_num]
  have hterm2 : (50 : ℝ) / 100 ≤ ((1 : ℝ) / 10) ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / ((1 : ℝ) / 10)) := by
    have h1 : ((1 : ℝ) / 10) ^ ((2 : ℝ) / 3) * (24 / 10) ≤
        ((1 : ℝ) / 10) ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / ((1 : ℝ) / 10)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hlog12) (by positivity)
    have h2 : (50 : ℝ) / 100 ≤ ((1 : ℝ) / 10) ^ ((2 : ℝ) / 3) * (24 / 10) := by
      have hcube : ((50 : ℝ) / 100) ^ (3 : ℝ) ≤ (((1 : ℝ) / 10) ^ ((2 : ℝ) / 3) * (24 / 10)) ^ (3 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hlt
      push Not at hlt
      have := Real.rpow_lt_rpow (by positivity) hlt (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith
  have hmul1 : (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * ((1 : ℝ) / 10) ^ ((1 : ℝ) / 3) ≤
      (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_left hrpow_mono (by positivity)
  linarith

private lemma polarized_c0_bounds :
    (44 : ℝ) / 100 < (8 / (9 * Real.pi ^ 2)) ^ ((1 : ℝ) / 3) ∧
      (8 / (9 * Real.pi ^ 2)) ^ ((1 : ℝ) / 3) < (45 : ℝ) / 100 := by
  set c0 : ℝ := (8 / (9 * Real.pi ^ 2)) ^ ((1 : ℝ) / 3)
  have hc0_pos : 0 < c0 := Real.rpow_pos_of_pos (by positivity) _
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hpi_lo : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d2]
  constructor
  · have hcube : ((44 : ℝ) / 100) ^ (3 : ℝ) < c0 ^ (3 : ℝ) := by
      dsimp only [c0]; rw [← Real.rpow_mul (by positivity)]; norm_num
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    by_contra hle; push Not at hle
    have := Real.rpow_le_rpow (le_of_lt hc0_pos) hle (show (0 : ℝ) ≤ 3 by norm_num)
    linarith
  · have hcube : c0 ^ (3 : ℝ) < ((45 : ℝ) / 100) ^ (3 : ℝ) := by
      dsimp only [c0]; rw [← Real.rpow_mul (by positivity)]; norm_num
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    by_contra hle; push Not at hle
    have := Real.rpow_le_rpow (by norm_num) hle (show (0 : ℝ) ≤ 3 by norm_num)
    linarith

private lemma polarized_case2_L_bounds {r c0 : ℝ} (hr0 : 0 < r) (hr_le : r ≤ 1 / 10)
    (hc0_lo : (44 : ℝ) / 100 < c0) (hc0_hi : c0 < (45 : ℝ) / 100) :
    let L : ℝ := (1 / 2) * Real.log (4 / (c0 * r ^ ((1 : ℝ) / 3))) - 1
    0 < L ∧ L ≤ (1 / 4) * Real.log (2 + 1 / r) ∧ r ^ ((1 : ℝ) / 3) * L ≤ 1 / 2 ∧
      (24 : ℝ) / 10 < Real.log (2 + 1 / r) := by
  intro L
  have hc0_pos : 0 < c0 := by linarith
  have hε0 : 0 < c0 * r ^ ((1 : ℝ) / 3) := mul_pos hc0_pos (Real.rpow_pos_of_pos hr0 _)
  have hr13_le : r ^ ((1 : ℝ) / 3) ≤ 47 / 100 := by
    have hcube : (r ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) ≤ ((47 : ℝ) / 100) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul (le_of_lt hr0)]; norm_num; linarith
    by_contra hlt; push Not at hlt
    have := Real.rpow_lt_rpow (by norm_num) hlt (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hε_lt : c0 * r ^ ((1 : ℝ) / 3) < 1 / 4 := by nlinarith
  have hL_pos : 0 < L := by
    have h16 : Real.exp 2 < 4 / (c0 * r ^ ((1 : ℝ) / 3)) := by
      have he2 : Real.exp 2 < 8 := by
        have h1 : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      have h16' : (16 : ℝ) < 4 / (c0 * r ^ ((1 : ℝ) / 3)) := by rw [lt_div_iff₀ hε0]; linarith
      linarith
    have hlog : (2 : ℝ) < Real.log (4 / (c0 * r ^ ((1 : ℝ) / 3))) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr h16
    dsimp only [L]; linarith
  have hlog_ge : (24 : ℝ) / 10 < Real.log (2 + 1 / r) := by
    have h12 : (12 : ℝ) ≤ 2 + 1 / r := by
      have : 10 ≤ 1 / r := (le_div_iff₀ hr0).mpr (by linarith)
      linarith
    exact lt_of_lt_of_le log_twelve_gt (Real.log_le_log (by norm_num) h12)
  have hlog_c0 : Real.log (4 / c0) < 225 / 100 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have hlt : 4 / c0 < 4 / (44 / 100) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hc0_lo
    exact lt_trans hlt exp_225_gt
  have hL_le : L ≤ (1 / 4) * Real.log (2 + 1 / r) := by
    have hL_eq : L = (1 / 6) * Real.log (1 / r) + (1 / 2) * Real.log (4 / c0) - 1 := by
      dsimp only [L]
      rw [show 4 / (c0 * r ^ ((1 : ℝ) / 3)) = (4 / c0) * (1 / r) ^ ((1 : ℝ) / 3) by
            rw [Real.div_rpow zero_le_one (le_of_lt hr0) ((1 : ℝ) / 3), Real.one_rpow]; ring,
          Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
      ring
    have hlog_mono : Real.log (1 / r) ≤ Real.log (2 + 1 / r) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [hL_eq]; linarith
  have hr13L_le : r ^ ((1 : ℝ) / 3) * L ≤ 1 / 2 := by
    have h3r : Real.log (2 + 1 / r) ≤ Real.log (3 / r) := by
      refine Real.log_le_log (by positivity) ?_
      have : (2 : ℝ) ≤ 2 / r := by rw [le_div_iff₀ hr0]; linarith
      have hrew : 2 / r + 1 / r = 3 / r := by ring
      linarith
    have hlog3r : r ^ ((1 : ℝ) / 3) * Real.log (3 / r) ≤ 2 := by
      have hpow : Real.log (3 / r) = 3 * Real.log ((3 / r) ^ ((1 : ℝ) / 3)) := by
        rw [Real.log_rpow (by positivity)]; ring
      rw [hpow]
      have hle := log_le_div_exp_one (Real.rpow_pos_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) hr0) ((1 : ℝ) / 3))
      have hmul_r : r ^ ((1 : ℝ) / 3) * (3 / r) ^ ((1 : ℝ) / 3) = (3 : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.mul_rpow (le_of_lt hr0) (by positivity)]
        congr 1; field_simp [ne_of_gt hr0]
      have h3_13 : (3 : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 / 2 := by
        have hcube : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) ≤ ((3 : ℝ) / 2) ^ (3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        by_contra hlt; push Not at hlt
        have := Real.rpow_lt_rpow (by norm_num) hlt (show (0 : ℝ) < 3 by norm_num)
        linarith
      have he1 : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc r ^ ((1 : ℝ) / 3) * (3 * Real.log ((3 / r) ^ ((1 : ℝ) / 3)))
          ≤ r ^ ((1 : ℝ) / 3) * (3 * ((3 / r) ^ ((1 : ℝ) / 3) / Real.exp 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by norm_num)) (by positivity)
        _ = 3 * (r ^ ((1 : ℝ) / 3) * (3 / r) ^ ((1 : ℝ) / 3)) / Real.exp 1 := by ring
        _ = 3 * (3 : ℝ) ^ ((1 : ℝ) / 3) / Real.exp 1 := by rw [hmul_r]
        _ ≤ 3 * (3 / 2) / (27 / 10) := by
            rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; nlinarith
        _ ≤ 2 := by norm_num
    have h1 : r ^ ((1 : ℝ) / 3) * L ≤ (1 / 4) * (r ^ ((1 : ℝ) / 3) * Real.log (2 + 1 / r)) := by
      have : 0 ≤ r ^ ((1 : ℝ) / 3) := by positivity
      calc r ^ ((1 : ℝ) / 3) * L ≤ r ^ ((1 : ℝ) / 3) * ((1 / 4) * Real.log (2 + 1 / r)) :=
            mul_le_mul_of_nonneg_left hL_le this
        _ = (1 / 4) * (r ^ ((1 : ℝ) / 3) * Real.log (2 + 1 / r)) := by ring
    have h2 : r ^ ((1 : ℝ) / 3) * Real.log (2 + 1 / r) ≤ r ^ ((1 : ℝ) / 3) * Real.log (3 / r) :=
      mul_le_mul_of_nonneg_left h3r (by positivity)
    linarith
  exact ⟨hL_pos, hL_le, hr13L_le, hlog_ge⟩

private lemma polarized_case2_rem_bound {r : ℝ} (hr0 : 0 < r) (hr_le : r ≤ 1 / 10) :
    let c0 : ℝ := (8 / (9 * Real.pi ^ 2)) ^ ((1 : ℝ) / 3)
    let ε : ℝ := c0 * r ^ ((1 : ℝ) / 3)
    let L : ℝ := (1 / 2) * Real.log (4 / ε) - 1
    let B : ℝ := (5 / 3) * ε + (20 / (3 * Real.pi ^ 2)) * r * (1 / (3 * ε) + L) ^ 2
    B + r ^ ((5 : ℝ) / 3) ≤
      (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) +
        r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r) := by
  intro c0 ε L B
  obtain ⟨hc0_lo, hc0_hi⟩ := polarized_c0_bounds
  have hc0_pos : 0 < c0 := by linarith
  have hε0 : 0 < ε := mul_pos hc0_pos (Real.rpow_pos_of_pos hr0 _)
  obtain ⟨hL_pos, hL_le, hr13L_le, hlog_ge⟩ := polarized_case2_L_bounds hr0 hr_le hc0_lo hc0_hi
  have hc0_cube : c0 ^ 3 = 8 / (9 * Real.pi ^ 2) := by
    dsimp only [c0]
    rw [show ((8 / (9 * Real.pi ^ 2)) ^ ((1 : ℝ) / 3)) ^ 3 =
        ((8 / (9 * Real.pi ^ 2)) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) by norm_cast,
        ← Real.rpow_mul (by positivity)]
    norm_num
  have hr_cube : (r ^ ((1 : ℝ) / 3)) ^ 3 = r := by
    rw [show (r ^ ((1 : ℝ) / 3)) ^ 3 = (r ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) by norm_cast,
        ← Real.rpow_mul (le_of_lt hr0)]
    norm_num
  have hlead : (5 / 3) * ε + (20 / (27 * Real.pi ^ 2)) * (r / ε ^ 2) =
      (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) := by
    have h20 : (20 / (27 * Real.pi ^ 2)) * (r / ε ^ 2) = (5 / 6) * ε := by
      have hε3 : ε ^ 3 = (8 / (9 * Real.pi ^ 2)) * r := by
        dsimp only [ε]; rw [mul_pow, hc0_cube, hr_cube]
      have hε2_ne : ε ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hε0)
      rw [show (20 / (27 * Real.pi ^ 2)) * (r / ε ^ 2) =
          (5 / 6) * (((8 / (9 * Real.pi ^ 2)) * r) / ε ^ 2) by ring, ← hε3]
      field_simp [hε2_ne, ne_of_gt hε0]
    have h52 : (5 / 2) * c0 = 5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3) := by
      dsimp only [c0]
      rw [Real.div_rpow (by norm_num) (by positivity)]
      have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
        have : (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
        rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h8]; ring
    calc (5 / 3) * ε + (20 / (27 * Real.pi ^ 2)) * (r / ε ^ 2)
        = (5 / 3) * ε + (5 / 6) * ε := by rw [h20]
      _ = ((5 / 2) * c0) * r ^ ((1 : ℝ) / 3) := by dsimp only [ε]; ring
      _ = (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) := by rw [h52]
  have hB_split : B + r ^ ((5 : ℝ) / 3) =
      (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) +
      ((40 / (9 * Real.pi ^ 2 * c0)) * r ^ ((2 : ℝ) / 3) * L +
       (20 / (3 * Real.pi ^ 2)) * r * L ^ 2 + r ^ ((5 : ℝ) / 3)) := by
    have hr23 : r / r ^ ((1 : ℝ) / 3) = r ^ ((2 : ℝ) / 3) := by
      rw [div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hr0 _)), ← Real.rpow_add hr0]; norm_num
    have hmid : (20 / (3 * Real.pi ^ 2)) * r * (2 * L / (3 * ε)) =
        (40 / (9 * Real.pi ^ 2 * c0)) * r ^ ((2 : ℝ) / 3) * L := by
      dsimp only [ε]
      calc (20 / (3 * Real.pi ^ 2)) * r * (2 * L / (3 * (c0 * r ^ ((1 : ℝ) / 3))))
          = (40 / (9 * Real.pi ^ 2 * c0)) * (r / r ^ ((1 : ℝ) / 3)) * L := by ring
        _ = (40 / (9 * Real.pi ^ 2 * c0)) * r ^ ((2 : ℝ) / 3) * L := by rw [hr23]
    have hsq_exp : (1 / (3 * ε) + L) ^ 2 = 1 / (9 * ε ^ 2) + 2 * L / (3 * ε) + L ^ 2 := by ring
    dsimp only [B]
    rw [hsq_exp]
    have h1 : (20 / (3 * Real.pi ^ 2)) * r * (1 / (9 * ε ^ 2)) =
        (20 / (27 * Real.pi ^ 2)) * (r / ε ^ 2) := by ring
    linarith only [hlead, hmid, h1]
  have hpi_lo : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi2 : (314 / 100 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hr23_nn : 0 ≤ r ^ ((2 : ℝ) / 3) := by positivity
  have hlog_nn : 0 ≤ r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r) := mul_nonneg hr23_nn (by linarith)
  have htermA : (40 / (9 * Real.pi ^ 2 * c0)) * r ^ ((2 : ℝ) / 3) * L ≤
      (30 / 100) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) := by
    have hcoeff : 40 / (9 * Real.pi ^ 2 * c0) * (1 / 4) ≤ 30 / 100 := by
      rw [show 40 / (9 * Real.pi ^ 2 * c0) * (1 / 4) = 10 / (9 * Real.pi ^ 2 * c0) by ring,
          div_le_iff₀ (by positivity)]
      have hprod : (314 / 100 : ℝ) ^ 2 * (44 / 100) < Real.pi ^ 2 * c0 :=
        mul_lt_mul'' hpi2 hc0_lo (by norm_num) (by norm_num)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hL_le hr23_nn
    calc (40 / (9 * Real.pi ^ 2 * c0)) * r ^ ((2 : ℝ) / 3) * L
        = (40 / (9 * Real.pi ^ 2 * c0)) * (r ^ ((2 : ℝ) / 3) * L) := by ring
      _ ≤ (40 / (9 * Real.pi ^ 2 * c0)) * (r ^ ((2 : ℝ) / 3) * ((1 / 4) * Real.log (2 + 1 / r))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (40 / (9 * Real.pi ^ 2 * c0) * (1 / 4)) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) := by ring
      _ ≤ (30 / 100) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) :=
          mul_le_mul_of_nonneg_right hcoeff hlog_nn
  have htermB : (20 / (3 * Real.pi ^ 2)) * r * L ^ 2 ≤
      (15 / 100) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) := by
    have hr_split : r * L ^ 2 = (r ^ ((1 : ℝ) / 3) * L) * (r ^ ((2 : ℝ) / 3) * L) := by
      have : r ^ ((1 : ℝ) / 3) * r ^ ((2 : ℝ) / 3) = r := by
        rw [← Real.rpow_add hr0]; norm_num
      calc r * L ^ 2 = (r ^ ((1 : ℝ) / 3) * r ^ ((2 : ℝ) / 3)) * L ^ 2 := by rw [this]
        _ = (r ^ ((1 : ℝ) / 3) * L) * (r ^ ((2 : ℝ) / 3) * L) := by ring
    rw [mul_assoc, hr_split]
    have hcoeff : (20 / (3 * Real.pi ^ 2)) * (1 / 2) * (1 / 4) ≤ 15 / 100 := by
      rw [show (20 / (3 * Real.pi ^ 2)) * (1 / 2) * (1 / 4) = 20 / (24 * Real.pi ^ 2) by ring,
          div_le_iff₀ (by positivity)]
      linarith
    have h1 : 0 ≤ r ^ ((2 : ℝ) / 3) * L := mul_nonneg hr23_nn (le_of_lt hL_pos)
    have h2 : r ^ ((2 : ℝ) / 3) * L ≤ (1 / 4) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) := by
      calc r ^ ((2 : ℝ) / 3) * L ≤ r ^ ((2 : ℝ) / 3) * ((1 / 4) * Real.log (2 + 1 / r)) :=
            mul_le_mul_of_nonneg_left hL_le hr23_nn
        _ = (1 / 4) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) := by ring
    have hprod := mul_le_mul hr13L_le h2 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc (20 / (3 * Real.pi ^ 2)) * ((r ^ ((1 : ℝ) / 3) * L) * (r ^ ((2 : ℝ) / 3) * L))
        ≤ (20 / (3 * Real.pi ^ 2)) * ((1 / 2) * ((1 / 4) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = ((20 / (3 * Real.pi ^ 2)) * (1 / 2) * (1 / 4)) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) := by ring
      _ ≤ (15 / 100) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) :=
          mul_le_mul_of_nonneg_right hcoeff hlog_nn
  have htermC : r ^ ((5 : ℝ) / 3) ≤ (10 / 100) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) := by
    have hr53 : r ^ ((5 : ℝ) / 3) = r * r ^ ((2 : ℝ) / 3) := by
      calc r ^ ((5 : ℝ) / 3) = r ^ ((1 : ℝ) + 2 / 3) := by norm_num
        _ = r ^ (1 : ℝ) * r ^ ((2 : ℝ) / 3) := Real.rpow_add hr0 _ _
        _ = r * r ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
    rw [hr53]
    calc r * r ^ ((2 : ℝ) / 3)
        ≤ ((10 / 100) * Real.log (2 + 1 / r)) * r ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (by linarith) hr23_nn
      _ = (10 / 100) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) := by ring
  rw [hB_split]
  have hsum_rem : (40 / (9 * Real.pi ^ 2 * c0)) * r ^ ((2 : ℝ) / 3) * L +
      (20 / (3 * Real.pi ^ 2)) * r * L ^ 2 + r ^ ((5 : ℝ) / 3) ≤
      r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r) := by
    have h1 := add_le_add (add_le_add htermA htermB) htermC
    have h2 : (30 / 100) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) +
        (15 / 100) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) +
        (10 / 100) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) =
        (55 / 100) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) := by ring
    have h3 : (55 / 100) * (r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r)) ≤
        r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r) := by
      have : (55 : ℝ) / 100 ≤ 1 := by norm_num
      simpa using mul_le_mul_of_nonneg_right this hlog_nn
    exact le_trans h1 (h2 ▸ h3)
  exact add_le_add le_rfl hsum_rem

/-- Theorem 1.3 (part 1, Eq. (1.8)): explicit uniform finite-volume bound for `1 ≤ M ≤ N`
with explicit constant `C₁ = 1`. -/
theorem thm_polarized_bound (S : STMSystem3D) {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty) :
    (1 - (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * ((M : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 3) -
        ((M : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3) * Real.log (2 + (N : ℝ) / (M : ℝ))) *
      EfreeTF3 N M (volume.real Λ) ≤
      dirichletEnergy3 S Λ N M 0 := by
  have hN : 1 ≤ N := le_trans hM hMN
  have hvol := vol_pos_E3 hopen hbd hne
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hM
  set r : ℝ := (M : ℝ) / (N : ℝ)
  have hr0 : 0 < r := div_pos hMpos hNpos
  have hr1 : r ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hMN)
  have h1r : 1 / r = (N : ℝ) / (M : ℝ) := by dsimp only [r]; rw [one_div_div]
  have hE_pos : 0 < EfreeTF3 N M (volume.real Λ) := EfreeTF3_pos_mb hN hvol
  by_cases hr_big : (1 : ℝ) / 10 < r
  · have hneg := polarized_case1_neg hr_big hr1
    rw [h1r] at hneg
    have h0_le : 0 ≤ dirichletEnergy3 S Λ N M 0 := by
      have hb := (thm_bertsch S hN hM hopen hbd hne).1
      have hnn : 0 ≤ tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) := by
        have := tStar_mem_Ioo.1; positivity
      linarith
    have hmul_le : (1 - (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) -
        r ^ ((2 : ℝ) / 3) * Real.log (2 + (N : ℝ) / (M : ℝ))) * EfreeTF3 N M (volume.real Λ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hE_pos)
    linarith
  · push Not at hr_big
    set c0 : ℝ := (8 / (9 * Real.pi ^ 2)) ^ ((1 : ℝ) / 3)
    have hc0_pos : 0 < c0 := Real.rpow_pos_of_pos (by positivity) _
    have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hpi_lo : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d2]
    have hc0_lo : (44 : ℝ) / 100 < c0 := by
      have hcube : ((44 : ℝ) / 100) ^ (3 : ℝ) < c0 ^ (3 : ℝ) := by
        dsimp only [c0]; rw [← Real.rpow_mul (by positivity)]; norm_num
        rw [lt_div_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      by_contra hle; push Not at hle
      have := Real.rpow_le_rpow (le_of_lt hc0_pos) hle (show (0 : ℝ) ≤ 3 by norm_num)
      linarith
    have hc0_hi : c0 < (45 : ℝ) / 100 := by
      have hcube : c0 ^ (3 : ℝ) < ((45 : ℝ) / 100) ^ (3 : ℝ) := by
        dsimp only [c0]; rw [← Real.rpow_mul (by positivity)]; norm_num
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      by_contra hle; push Not at hle
      have := Real.rpow_le_rpow (by norm_num) hle (show (0 : ℝ) ≤ 3 by norm_num)
      linarith
    set ε : ℝ := c0 * r ^ ((1 : ℝ) / 3)
    have hε0 : 0 < ε := mul_pos hc0_pos (Real.rpow_pos_of_pos hr0 _)
    have hr13_le : r ^ ((1 : ℝ) / 3) ≤ 47 / 100 := by
      have hcube : (r ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) ≤ ((47 : ℝ) / 100) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul (le_of_lt hr0)]; norm_num; linarith
      by_contra hlt; push Not at hlt
      have := Real.rpow_lt_rpow (by norm_num) hlt (show (0 : ℝ) < 3 by norm_num)
      linarith
    have hε_lt : ε < 1 / 4 := by
      have : c0 * r ^ ((1 : ℝ) / 3) < (45 / 100) * (47 / 100) := by nlinarith
      linarith
    set L : ℝ := (1 / 2) * Real.log (4 / ε) - 1
    have hL_pos : 0 < L := by
      have h16 : Real.exp 2 < 4 / ε := by
        have he2 : Real.exp 2 < 8 := by
          have h1 : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_pos 1]
        have h16' : (16 : ℝ) < 4 / ε := by rw [lt_div_iff₀ hε0]; linarith
        linarith
      have hlog : (2 : ℝ) < Real.log (4 / ε) := (Real.lt_log_iff_exp_lt (by positivity)).mpr h16
      dsimp only [L]; linarith
    set kF := kF3 N (volume.real Λ)
    have hkF : 0 < kF := kF3_pos_mb hN hvol
    set lamUp := ε * kF ^ 2
    set lamDown := ((2 * kF / Real.pi) * (1 / (3 * ε) + L)) ^ 2
    have hlamUp0 : 0 < lamUp := mul_pos hε0 (sq_pos_of_pos hkF)
    have hlamUp_lt : lamUp < kF ^ 2 := by dsimp only [lamUp]; nlinarith [sq_pos_of_pos hkF]
    have hsqrt_lamDown : Real.sqrt lamDown = (2 * kF / Real.pi) * (1 / (3 * ε) + L) :=
      Real.sqrt_sq (by positivity)
    have hlamDown0 : 0 < lamDown := by positivity
    have hJUp_bound : -(kF / (4 * Real.pi ^ 2)) * (1 / (3 * ε) + L) < J3 kF lamUp := by
      rw [J3_exact_sub hkF hlamUp0 hlamUp_lt]
      set t : ℝ := Real.sqrt (1 - lamUp / kF ^ 2)
      have ht_sq : 1 - t ^ 2 = ε := by
        have harg : 1 - lamUp / kF ^ 2 = 1 - ε := by
          dsimp only [lamUp]; field_simp [ne_of_gt hkF]
        rw [show t ^ 2 = 1 - lamUp / kF ^ 2 from Real.sq_sqrt (by rw [harg]; linarith), harg]
        ring
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by
        have : lamUp / kF ^ 2 = ε := by dsimp only [lamUp]; field_simp [ne_of_gt hkF]
        linarith)
      have ht_lt1 : t < 1 := by
        have : t ^ 2 < 1 := by linarith
        nlinarith
      have hlog_lt : Real.log ((1 + t) / (1 - t)) < Real.log (4 / ε) := by
        refine Real.log_lt_log (by positivity) ?_
        have hq : (1 + t) / (1 - t) = (1 + t) ^ 2 / ε := by
          have h1mt2 : (1 - t) * (1 + t) = ε := by linarith
          field_simp [ne_of_gt (sub_pos.mpr ht_lt1), ne_of_gt hε0]
          nlinarith
        rw [hq]
        exact div_lt_div_of_pos_right (by nlinarith) hε0
      have hPhi_lt : Phi t - 1 < 1 / (3 * ε) + L := by
        unfold Phi
        rw [ht_sq]
        have hlog_pos : 0 < Real.log (4 / ε) := by dsimp only [L] at hL_pos; linarith
        have hmul : (t / 2) * Real.log ((1 + t) / (1 - t)) < (1 / 2) * Real.log (4 / ε) := by
          have h1 : (t / 2) * Real.log ((1 + t) / (1 - t)) < (t / 2) * Real.log (4 / ε) :=
            mul_lt_mul_of_pos_left hlog_lt (by positivity)
          have h2 : (t / 2) * Real.log (4 / ε) < (1 / 2) * Real.log (4 / ε) := by nlinarith
          linarith
        dsimp only [L]; linarith
      have hc_pos : 0 < kF / (4 * Real.pi ^ 2) := by positivity
      nlinarith
    have hJDown_eq : J3 0 lamDown = (kF / (4 * Real.pi ^ 2)) * (1 / (3 * ε) + L) := by
      rw [J3_exact_zero hlamDown0, hsqrt_lamDown]
      field_simp [ne_of_gt Real.pi_pos]
      ring
    have hBS : (0 : ℝ) / (8 * Real.pi) ≤ (1 / 2) * (J3 kF lamUp + J3 0 lamDown) := by
      rw [zero_div, hJDown_eq]; linarith
    have hmaster := eq_master_bly_3d S hN hM 0 hopen hbd hne (le_of_lt hkF) le_rfl
      hlamUp0 hlamDown0 hBS
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 5 ≠ 0), zero_sub,
      add_zero] at hmaster
    have hvol_kF : (volume.real Λ / (15 * Real.pi ^ 2)) * kF ^ 5 =
        (2 / 5) * (N : ℝ) * kF ^ 2 := vol_mul_kF3_pow_five hN hvol
    set EN : ℝ := EfreeTF3 N 0 (volume.real Λ)
    have hEN_eq : EN = (3 / 5) * (N : ℝ) * kF ^ 2 := by
      unfold EN EfreeTF3; simp only [Nat.cast_zero, zero_mul, add_zero]; dsimp only [kF]; ring
    have hEN_pos : 0 < EN := EfreeTF3_pos_mb hN hvol
    have hE_rel : EfreeTF3 N M (volume.real Λ) = (1 + r ^ ((5 : ℝ) / 3)) * EN := by
      have hkM_eq : kF3 M (volume.real Λ) = r ^ ((1 : ℝ) / 3) * kF := by
        unfold kF kF3
        rw [show 6 * Real.pi ^ 2 * (M : ℝ) / volume.real Λ =
            r * (6 * Real.pi ^ 2 * (N : ℝ) / volume.real Λ) by
              dsimp only [r]; field_simp [ne_of_gt hNpos, ne_of_gt hvol]]
        exact Real.mul_rpow (le_of_lt hr0) (by positivity)
      have hM_term : (M : ℝ) * kF3 M (volume.real Λ) ^ 2 = r ^ ((5 : ℝ) / 3) * ((N : ℝ) * kF ^ 2) := by
        rw [hkM_eq, mul_pow]
        have hM_eq : (M : ℝ) = r * (N : ℝ) := by dsimp only [r]; field_simp [ne_of_gt hNpos]
        rw [hM_eq]
        have hr53 : r * (r ^ ((1 : ℝ) / 3)) ^ 2 = r ^ ((5 : ℝ) / 3) := by
          calc r * (r ^ ((1 : ℝ) / 3)) ^ 2
              = r ^ (1 : ℝ) * (r ^ ((1 : ℝ) / 3)) ^ (2 : ℝ) := by rw [Real.rpow_one]; norm_cast
            _ = r ^ (1 : ℝ) * r ^ ((1 : ℝ) / 3 * 2) := by rw [← Real.rpow_mul (le_of_lt hr0)]
            _ = r ^ ((1 : ℝ) + (1 : ℝ) / 3 * 2) := (Real.rpow_add hr0 _ _).symm
            _ = r ^ ((5 : ℝ) / 3) := by norm_num
        calc r * (N : ℝ) * ((r ^ ((1 : ℝ) / 3)) ^ 2 * kF ^ 2)
            = (r * (r ^ ((1 : ℝ) / 3)) ^ 2) * ((N : ℝ) * kF ^ 2) := by ring
          _ = r ^ ((5 : ℝ) / 3) * ((N : ℝ) * kF ^ 2) := by rw [hr53]
      unfold EfreeTF3
      rw [hM_term, hEN_eq]
      change (3 / 5) * ((N : ℝ) * kF ^ 2 + r ^ ((5 : ℝ) / 3) * ((N : ℝ) * kF ^ 2)) = _
      ring
    set B : ℝ := (5 / 3) * ε + (20 / (3 * Real.pi ^ 2)) * r * (1 / (3 * ε) + L) ^ 2
    have hB_nn : 0 ≤ B := by positivity
    have hEN_bound : (1 - B) * EN ≤ dirichletEnergy3 S Λ N M 0 := by
      have hM_eq : (M : ℝ) = r * (N : ℝ) := by dsimp only [r]; field_simp [ne_of_gt hNpos]
      have hlhs : (N : ℝ) * (kF ^ 2 - lamUp) + (M : ℝ) * (-lamDown) -
          (volume.real Λ / (15 * Real.pi ^ 2)) * kF ^ 5 = (1 - B) * EN := by
        rw [hvol_kF, hEN_eq, hM_eq]
        dsimp only [lamUp, lamDown, B]
        ring
      linarith
    have hB_bound : B + r ^ ((5 : ℝ) / 3) ≤
        (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) +
          r ^ ((2 : ℝ) / 3) * Real.log (2 + 1 / r) :=
      polarized_case2_rem_bound hr0 hr_big
    have hfrac : (1 - B - r ^ ((5 : ℝ) / 3)) * (1 + r ^ ((5 : ℝ) / 3)) ≤ 1 - B := by
      have hdiff : (1 - B) - (1 - B - r ^ ((5 : ℝ) / 3)) * (1 + r ^ ((5 : ℝ) / 3)) =
          B * r ^ ((5 : ℝ) / 3) + (r ^ ((5 : ℝ) / 3)) ^ 2 := by ring
      have hnn : 0 ≤ B * r ^ ((5 : ℝ) / 3) + (r ^ ((5 : ℝ) / 3)) ^ 2 := by positivity
      linarith only [hdiff, hnn]
    have hcomb : (1 - (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) -
        r ^ ((2 : ℝ) / 3) * Real.log (2 + (N : ℝ) / (M : ℝ))) ≤ 1 - B - r ^ ((5 : ℝ) / 3) := by
      rw [← h1r]; linarith only [hB_bound]
    calc (1 - (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) -
          r ^ ((2 : ℝ) / 3) * Real.log (2 + (N : ℝ) / (M : ℝ))) * EfreeTF3 N M (volume.real Λ)
        ≤ (1 - B - r ^ ((5 : ℝ) / 3)) * ((1 + r ^ ((5 : ℝ) / 3)) * EN) := by
          rw [hE_rel]; exact mul_le_mul_of_nonneg_right hcomb (by positivity)
      _ = ((1 - B - r ^ ((5 : ℝ) / 3)) * (1 + r ^ ((5 : ℝ) / 3))) * EN := by ring
      _ ≤ (1 - B) * EN := mul_le_mul_of_nonneg_right hfrac (le_of_lt hEN_pos)
      _ ≤ dirichletEnergy3 S Λ N M 0 := hEN_bound

/-- Theorem 1.3 (part 2, uniform `liminf ≥ 1`): for every `ε > 0`, there is `δ > 0` independent
of `Λ` such that `E_Λ^D(N, M; 0) / E_free^TF(N, M; Λ) ≥ 1 - ε` whenever `1 ≤ M ≤ N` and
`M / N < δ`. -/
theorem thm_polarized_uniform_liminf (S : STMSystem3D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Λ : Set E3}, IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
        ∀ {N M : ℕ}, 1 ≤ M → M ≤ N → (M : ℝ) / (N : ℝ) < δ →
          1 - ε ≤ dirichletEnergy3 S Λ N M 0 / EfreeTF3 N M (volume.real Λ) := by
  set K : ℝ := 5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3) + 2
  have hK : 0 < K := by positivity
  refine ⟨min 1 ((ε / K) ^ 3), lt_min zero_lt_one (by positivity), ?_⟩
  intro Λ hopen hbd hne N M hM hMN hr_lt
  have hN : 1 ≤ N := le_trans hM hMN
  have hvol := vol_pos_E3 hopen hbd hne
  have hEpos : 0 < EfreeTF3 N M (volume.real Λ) := EfreeTF3_pos_mb hN hvol
  set r : ℝ := (M : ℝ) / (N : ℝ)
  have hr0 : 0 < r := by
    have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hM
    have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
    exact div_pos hM' hN'
  have hr1 : r ≤ 1 := (div_le_one (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN : (0 : ℝ) < (N : ℝ))).mpr (by exact_mod_cast hMN)
  have hlog_bound : r ^ ((1 : ℝ) / 3) * Real.log (2 + (N : ℝ) / (M : ℝ)) ≤ 2 := by
    have h1r : (N : ℝ) / (M : ℝ) = 1 / r := by dsimp only [r]; rw [one_div_div]
    rw [h1r]
    have h3r : Real.log (2 + 1 / r) ≤ Real.log (3 / r) := by
      refine Real.log_le_log (by positivity) ?_
      have : (2 : ℝ) ≤ 2 / r := by rw [le_div_iff₀ hr0]; linarith
      have : 2 / r + 1 / r = 3 / r := by ring
      linarith
    have hpow : Real.log (3 / r) = 3 * Real.log ((3 / r) ^ ((1 : ℝ) / 3)) := by
      rw [Real.log_rpow (by positivity)]; ring
    have hle := log_le_div_exp_one (Real.rpow_pos_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) hr0) ((1 : ℝ) / 3))
    have hmul_r : r ^ ((1 : ℝ) / 3) * (3 / r) ^ ((1 : ℝ) / 3) = (3 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.mul_rpow (le_of_lt hr0) (by positivity)]
      congr 1; field_simp [ne_of_gt hr0]
    have h3_13 : (3 : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 / 2 := by
      have hcube : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) ≤ ((3 : ℝ) / 2) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hlt; push Not at hlt
      have := Real.rpow_lt_rpow (by norm_num) hlt (show (0 : ℝ) < 3 by norm_num)
      linarith
    have he1 : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc r ^ ((1 : ℝ) / 3) * Real.log (2 + 1 / r)
        ≤ r ^ ((1 : ℝ) / 3) * Real.log (3 / r) := mul_le_mul_of_nonneg_left h3r (by positivity)
      _ = r ^ ((1 : ℝ) / 3) * (3 * Real.log ((3 / r) ^ ((1 : ℝ) / 3))) := by rw [hpow]
      _ ≤ r ^ ((1 : ℝ) / 3) * (3 * ((3 / r) ^ ((1 : ℝ) / 3) / Real.exp 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by norm_num)) (by positivity)
      _ = 3 * (r ^ ((1 : ℝ) / 3) * (3 / r) ^ ((1 : ℝ) / 3)) / Real.exp 1 := by ring
      _ = 3 * (3 : ℝ) ^ ((1 : ℝ) / 3) / Real.exp 1 := by rw [hmul_r]
      _ ≤ 3 * (3 / 2) / (27 / 10) := by
          rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; nlinarith
      _ ≤ 2 := by norm_num
  have hr23_bound : r ^ ((2 : ℝ) / 3) * Real.log (2 + (N : ℝ) / (M : ℝ)) ≤ 2 * r ^ ((1 : ℝ) / 3) := by
    have hsplit : r ^ ((2 : ℝ) / 3) = r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hr0]; norm_num
    rw [hsplit, mul_assoc]
    calc r ^ ((1 : ℝ) / 3) * (r ^ ((1 : ℝ) / 3) * Real.log (2 + (N : ℝ) / (M : ℝ)))
        ≤ r ^ ((1 : ℝ) / 3) * 2 := mul_le_mul_of_nonneg_left hlog_bound (by positivity)
      _ = 2 * r ^ ((1 : ℝ) / 3) := by ring
  have hr13_lt : r ^ ((1 : ℝ) / 3) ≤ ε / K := by
    have hr_le : r ≤ (ε / K) ^ 3 := le_of_lt (lt_of_lt_of_le hr_lt (min_le_right _ _))
    have hcube : (r ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) ≤ (ε / K) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul (le_of_lt hr0)]; norm_num; exact hr_le
    by_contra hlt; push Not at hlt
    have := Real.rpow_lt_rpow (by positivity) hlt (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hKmul : K * r ^ ((1 : ℝ) / 3) ≤ ε := by
    have := mul_le_mul_of_nonneg_left hr13_lt (le_of_lt hK)
    rwa [mul_div_cancel₀ _ (ne_of_gt hK)] at this
  have hpol := thm_polarized_bound S hM hMN hopen hbd hne
  have hdiv := (le_div_iff₀ hEpos).mpr hpol
  dsimp only [K, r] at hKmul hdiv hr23_bound ⊢
  linarith

/-- Theorem 1.3 (part 3, fixed-domain limit `= 1`): for each fixed nonempty bounded open `Λ ⊂ ℝ³`
satisfying Weyl's asymptotic law, `E_Λ^D(N, M; 0) / E_free^TF(N, M; Λ) → 1` as `M / N → 0`. -/
theorem thm_polarized_fixed_domain_limit (S : STMSystem3D)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    (W : WeylUpperLimit3D S Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {N M : ℕ}, 1 ≤ M → M ≤ N → (M : ℝ) / (N : ℝ) < δ →
        |dirichletEnergy3 S Λ N M 0 / EfreeTF3 N M (volume.real Λ) - 1| < ε := by
  have hvol := vol_pos_E3 hopen hbd hne
  obtain ⟨δ1, hδ1, hlo⟩ := thm_polarized_uniform_liminf S (half_pos hε)
  have hweyl := Metric.tendsto_atTop.mp W.weyl_asymp (ε / 2) (half_pos hε)
  obtain ⟨N0, hN0⟩ := hweyl
  set cTF : ℝ := (3 / 5) * (6 * Real.pi ^ 2 / volume.real Λ) ^ ((2 : ℝ) / 3)
  have hcTF_pos : 0 < cTF := by positivity
  have hEfreeTF3_eq : ∀ K : ℕ, 1 ≤ K → EfreeTF3 K 0 (volume.real Λ) = cTF * (K : ℝ) ^ ((5 : ℝ) / 3) := by
    intro K hK
    have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK
    have hvol_eq := EfreeTF3_div_vol_mb K 0 hvol
    have hE : EfreeTF3 K 0 (volume.real Λ) = eFree3Spin ((K : ℝ) / volume.real Λ) 0 * volume.real Λ := by
      have h := congrArg (· * volume.real Λ) hvol_eq
      simp only [div_mul_cancel₀ _ (ne_of_gt hvol), Nat.cast_zero, zero_div] at h
      exact h
    rw [hE]
    unfold eFree3Spin cTF
    rw [Real.zero_rpow (by norm_num), add_zero,
        Real.div_rpow (le_of_lt hK') (le_of_lt hvol),
        Real.div_rpow (by positivity) (le_of_lt hvol)]
    have hv : volume.real Λ / volume.real Λ ^ ((5 : ℝ) / 3) =
        1 / volume.real Λ ^ ((2 : ℝ) / 3) := by
      rw [div_eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hvol _)) (ne_of_gt (Real.rpow_pos_of_pos hvol _))]
      calc volume.real Λ * volume.real Λ ^ ((2 : ℝ) / 3)
          = volume.real Λ ^ (1 : ℝ) * volume.real Λ ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = volume.real Λ ^ ((1 : ℝ) + 2 / 3) := (Real.rpow_add hvol _ _).symm
        _ = 1 * volume.real Λ ^ ((5 : ℝ) / 3) := by norm_num
    have hrew : (3 / 5) * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) *
        ((K : ℝ) ^ ((5 : ℝ) / 3) / volume.real Λ ^ ((5 : ℝ) / 3)) * volume.real Λ =
        (3 / 5) * ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * (volume.real Λ / volume.real Λ ^ ((5 : ℝ) / 3))) *
          (K : ℝ) ^ ((5 : ℝ) / 3) := by ring
    rw [hrew, hv]
    have hrew2 : (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * (1 / volume.real Λ ^ ((2 : ℝ) / 3)) =
        (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) / volume.real Λ ^ ((2 : ℝ) / 3) := by ring
    rw [hrew2]
  have hcube_exists : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → W.EfreeD M ≤ C * (M : ℝ) ^ ((5 : ℝ) / 3) := by
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp W.weyl_asymp 1 zero_lt_one
    set Cfin : ℝ := ∑ k ∈ Finset.Icc 1 (max 1 N1), |W.EfreeD k|
    have hCfin_nn : 0 ≤ Cfin := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨max (2 * cTF) (Cfin + 1), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
    intro M hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hMrpow : (1 : ℝ) ≤ (M : ℝ) ^ ((5 : ℝ) / 3) := Real.one_le_rpow hM1 (by norm_num)
    by_cases hle : max 1 N1 ≤ M
    · have hN1M := hN1 M (le_trans (le_max_right _ _) hle)
      rw [Real.dist_eq] at hN1M
      have hratio : W.EfreeD M / EfreeTF3 M 0 (volume.real Λ) ≤ 2 := by linarith [(abs_lt.mp hN1M).2]
      have hEMpos : 0 < EfreeTF3 M 0 (volume.real Λ) := EfreeTF3_pos_mb hM hvol
      have h1 : W.EfreeD M ≤ 2 * EfreeTF3 M 0 (volume.real Λ) := (div_le_iff₀ hEMpos).mp hratio
      rw [hEfreeTF3_eq M hM] at h1
      calc W.EfreeD M ≤ (2 * cTF) * (M : ℝ) ^ ((5 : ℝ) / 3) := by linarith
        _ ≤ max (2 * cTF) (Cfin + 1) * (M : ℝ) ^ ((5 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hlt_N1 : M < max 1 N1 := lt_of_not_ge hle
      have hmem : M ∈ Finset.Icc 1 (max 1 N1) := Finset.mem_Icc.mpr ⟨hM, le_of_lt hlt_N1⟩
      have h1 : W.EfreeD M ≤ |W.EfreeD M| := le_abs_self _
      have h2 : |W.EfreeD M| ≤ Cfin := Finset.single_le_sum (fun k _ => abs_nonneg (W.EfreeD k)) hmem
      have h3 : Cfin + 1 ≤ (Cfin + 1) * (M : ℝ) ^ ((5 : ℝ) / 3) := by nlinarith
      calc W.EfreeD M ≤ Cfin + 1 := by linarith
        _ ≤ (Cfin + 1) * (M : ℝ) ^ ((5 : ℝ) / 3) := h3
        _ ≤ max (2 * cTF) (Cfin + 1) * (M : ℝ) ^ ((5 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨C, hCpos, hcube⟩ := hcube_exists
  set δ2 : ℝ := 1 / ((N0 : ℝ) + 1)
  set δ3 : ℝ := min 1 ((ε * cTF) / (2 * C + 1))
  refine ⟨min δ1 (min δ2 δ3), lt_min hδ1 (lt_min (by positivity) (lt_min zero_lt_one (by positivity))), ?_⟩
  intro N M hM hMN hlt
  have hN : 1 ≤ N := le_trans hM hMN
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hM
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  have hEpos : 0 < EfreeTF3 N M (volume.real Λ) := EfreeTF3_pos_mb hN hvol
  have hENpos : 0 < EfreeTF3 N 0 (volume.real Λ) := EfreeTF3_pos_mb hN hvol
  have hlow := hlo hopen hbd hne hM hMN (lt_of_lt_of_le hlt (min_le_left _ _))
  obtain ⟨ψ, hsupp, hnorm, _, hform⟩ := W.exists_free_trial hN hM
  have hbdd : BddBelow {E : ℝ | ∃ ψ : S.State N M, S.supportedIn Λ ψ ∧ S.normSq ψ = 1 ∧ S.stmForm 0 ψ = E} := by
    refine ⟨0, ?_⟩
    rintro E ⟨ψ', hsupp', hnorm', rfl⟩
    have ht0 := tStar_mem_Ioo.1
    have ht1 := tStar_mem_Ioo.2
    set κUp := tStar ^ ((2 : ℝ) / 3) * kF3 N (volume.real Λ)
    set κDown := tStar ^ ((2 : ℝ) / 3) * kF3 M (volume.real Λ)
    set lamUp := (1 - tStar ^ 2) * κUp ^ 2
    set lamDown := (1 - tStar ^ 2) * κDown ^ 2
    have hκUp : 0 < κUp := mul_pos (Real.rpow_pos_of_pos ht0 _) (kF3_pos_mb hN hvol)
    have hκDown : 0 < κDown := mul_pos (Real.rpow_pos_of_pos ht0 _) (kF3_pos_mb hM hvol)
    have h1mt2 : 0 < 1 - tStar ^ 2 := by nlinarith
    have hlamUp : 0 < lamUp := mul_pos h1mt2 (sq_pos_of_pos hκUp)
    have hlamDown : 0 < lamDown := mul_pos h1mt2 (sq_pos_of_pos hκDown)
    have hJUp : J3 κUp lamUp = 0 := by
      rw [J3_exact_sub hκUp hlamUp (by dsimp only [lamUp]; nlinarith [sq_pos_of_pos hκUp, sq_pos_of_pos ht0])]
      have harg : 1 - lamUp / κUp ^ 2 = tStar ^ 2 := by dsimp only [lamUp]; field_simp [ne_of_gt hκUp]; ring
      rw [harg, Real.sqrt_sq (le_of_lt ht0), Phi_tStar]; ring
    have hJDown : J3 κDown lamDown = 0 := by
      rw [J3_exact_sub hκDown hlamDown (by dsimp only [lamDown]; nlinarith [sq_pos_of_pos hκDown, sq_pos_of_pos ht0])]
      have harg : 1 - lamDown / κDown ^ 2 = tStar ^ 2 := by dsimp only [lamDown]; field_simp [ne_of_gt hκDown]; ring
      rw [harg, Real.sqrt_sq (le_of_lt ht0), Phi_tStar]; ring
    have hmaster := thm_master_3d S hN hM 0 (admissible_cutoff3 (le_of_lt hκUp)).1
      (admissible_cutoff3 (le_of_lt hκDown)).1 hlamUp hlamDown
      (by change (0 : ℝ) / (8 * Real.pi) ≤ (1 / 2) * (J3 κUp lamUp + J3 κDown lamDown); rw [hJUp, hJDown]; norm_num) ψ'
    have hbly := lem_bly_cutoff_3d S hN hM hopen hbd hne ψ' hsupp' hnorm' (le_of_lt hκUp) (le_of_lt hκDown)
    rw [hnorm', mul_one] at hmaster
    have hcUp := single_species_tStar_contrib hN hvol
    have hcDown := single_species_tStar_contrib hM hvol
    have hnn : 0 ≤ tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) := by positivity
    unfold EfreeTF3 at hnn
    have hrew : volume.real Λ * (κUp ^ 5 / (15 * Real.pi ^ 2) + κDown ^ 5 / (15 * Real.pi ^ 2)) =
        (volume.real Λ / (15 * Real.pi ^ 2)) * κUp ^ 5 + (volume.real Λ / (15 * Real.pi ^ 2)) * κDown ^ 5 := by ring
    linarith
  have hup_raw : dirichletEnergy3 S Λ N M 0 ≤ W.EfreeD N + W.EfreeD M := by
    unfold dirichletEnergy3
    exact csInf_le hbdd ⟨ψ, hsupp, hnorm, hform⟩
  have hN_ge : N0 ≤ N := by
    have h1 : (M : ℝ) / (N : ℝ) < δ2 :=
      lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2 : 1 / (N : ℝ) < 1 / ((N0 : ℝ) + 1) := by
      calc 1 / (N : ℝ) ≤ (M : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hM1 (le_of_lt hN')
        _ < 1 / ((N0 : ℝ) + 1) := h1
    have h3 : (N0 : ℝ) + 1 < (N : ℝ) := by
      rw [div_lt_div_iff₀ hN' (by positivity)] at h2; linarith
    exact_mod_cast (by linarith : (N0 : ℝ) ≤ (N : ℝ))
  have hweyl_N : W.EfreeD N / EfreeTF3 N 0 (volume.real Λ) < 1 + ε / 2 := by
    have hd := hN0 N hN_ge
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hEN_eq : EfreeTF3 N 0 (volume.real Λ) = cTF * (N : ℝ) ^ ((5 : ℝ) / 3) := by
    have hvol_eq := EfreeTF3_div_vol_mb N 0 hvol
    have hE : EfreeTF3 N 0 (volume.real Λ) = eFree3Spin ((N : ℝ) / volume.real Λ) 0 * volume.real Λ := by
      have h := congrArg (· * volume.real Λ) hvol_eq
      simp only [div_mul_cancel₀ _ (ne_of_gt hvol), Nat.cast_zero, zero_div] at h
      exact h
    rw [hE]
    unfold eFree3Spin cTF
    rw [Real.zero_rpow (by norm_num), add_zero,
        Real.div_rpow (le_of_lt hN') (le_of_lt hvol),
        Real.div_rpow (by positivity) (le_of_lt hvol)]
    have hv : volume.real Λ / volume.real Λ ^ ((5 : ℝ) / 3) =
        1 / volume.real Λ ^ ((2 : ℝ) / 3) := by
      rw [div_eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hvol _)) (ne_of_gt (Real.rpow_pos_of_pos hvol _))]
      calc volume.real Λ * volume.real Λ ^ ((2 : ℝ) / 3)
          = volume.real Λ ^ (1 : ℝ) * volume.real Λ ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = volume.real Λ ^ ((1 : ℝ) + 2 / 3) := (Real.rpow_add hvol _ _).symm
        _ = 1 * volume.real Λ ^ ((5 : ℝ) / 3) := by norm_num
    calc (3 / 5) * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) *
          ((N : ℝ) ^ ((5 : ℝ) / 3) / volume.real Λ ^ ((5 : ℝ) / 3)) * volume.real Λ
        = (3 / 5) * ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) *
            (volume.real Λ / volume.real Λ ^ ((5 : ℝ) / 3))) * (N : ℝ) ^ ((5 : ℝ) / 3) := by ring
      _ = (3 / 5) * ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) / volume.real Λ ^ ((2 : ℝ) / 3)) *
            (N : ℝ) ^ ((5 : ℝ) / 3) := by rw [hv]; ring
  have hM_small : W.EfreeD M / EfreeTF3 N 0 (volume.real Λ) < ε / 2 := by
    have h1 := hcube M hM
    have hr_lt3 : (M : ℝ) / (N : ℝ) < (ε * cTF) / (2 * C + 1) :=
      lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hr_le1 : (M : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast hMN)
    have hpow_le : ((M : ℝ) / (N : ℝ)) ^ ((5 : ℝ) / 3) ≤ (M : ℝ) / (N : ℝ) := by
      have h1' : ((M : ℝ) / (N : ℝ)) ^ ((5 : ℝ) / 3) ≤ ((M : ℝ) / (N : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hM' hN') hr_le1 (by norm_num)
      rwa [Real.rpow_one] at h1'
    calc W.EfreeD M / EfreeTF3 N 0 (volume.real Λ)
        ≤ (C * (M : ℝ) ^ ((5 : ℝ) / 3)) / (cTF * (N : ℝ) ^ ((5 : ℝ) / 3)) := by
          rw [← hEN_eq]; exact div_le_div_of_nonneg_right h1 (le_of_lt hENpos)
      _ = (C / cTF) * ((M : ℝ) / (N : ℝ)) ^ ((5 : ℝ) / 3) := by
          rw [Real.div_rpow (le_of_lt hM') (le_of_lt hN')]; ring
      _ ≤ (C / cTF) * ((M : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ < (C / cTF) * ((ε * cTF) / (2 * C + 1)) := mul_lt_mul_of_pos_left hr_lt3 (by positivity)
      _ = (C / (2 * C + 1)) * ε := by field_simp [ne_of_gt hcTF_pos]
      _ < (1 / 2) * ε := by
          refine mul_lt_mul_of_pos_right ?_ hε
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      _ = ε / 2 := by ring
  have hEN_le_E : EfreeTF3 N 0 (volume.real Λ) ≤ EfreeTF3 N M (volume.real Λ) := by
    unfold EfreeTF3
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have : 0 ≤ (M : ℝ) * kF3 M (volume.real Λ) ^ 2 := by positivity
    linarith
  have hup_ratio : dirichletEnergy3 S Λ N M 0 / EfreeTF3 N M (volume.real Λ) < 1 + ε := by
    have hnn : 0 ≤ W.EfreeD N + W.EfreeD M := by
      have h0 : 0 ≤ dirichletEnergy3 S Λ N M 0 := by
        have := (thm_bertsch S hN hM hopen hbd hne).1
        have hpos : 0 ≤ tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) := by
          have := tStar_mem_Ioo.1; positivity
        linarith
      linarith
    calc dirichletEnergy3 S Λ N M 0 / EfreeTF3 N M (volume.real Λ)
        ≤ (W.EfreeD N + W.EfreeD M) / EfreeTF3 N M (volume.real Λ) :=
          div_le_div_of_nonneg_right hup_raw (le_of_lt hEpos)
      _ ≤ (W.EfreeD N + W.EfreeD M) / EfreeTF3 N 0 (volume.real Λ) :=
          div_le_div_of_nonneg_left hnn hENpos hEN_le_E
      _ = W.EfreeD N / EfreeTF3 N 0 (volume.real Λ) + W.EfreeD M / EfreeTF3 N 0 (volume.real Λ) :=
          add_div _ _ _
      _ < (1 + ε / 2) + ε / 2 := add_lt_add hweyl_N hM_small
      _ = 1 + ε := by ring
  rw [abs_lt]
  constructor <;> linarith

/-- Theorem 1.3 (part 4, thermodynamic limit `= 1`): as `ρ_↓ / ρ_↑ → 0`,
`E₀(ρ_↑, ρ_↓) / e_free(ρ_↑, ρ_↓) → 1`. -/
theorem thm_polarized_td_limit (S : STMSystem3D) (T : ThermodynamicLimit3D S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {ρUp ρDown : ℝ}, 0 < ρUp → 0 < ρDown → ρDown / ρUp < δ →
        |T.E0 ρUp ρDown / eFree3Spin ρUp ρDown - 1| < ε := by
  obtain ⟨δ0, hδ0, hlo⟩ := thm_polarized_uniform_liminf S (half_pos hε)
  refine ⟨min (1 / 2) (δ0 / 2), lt_min (by norm_num) (half_pos hδ0), ?_⟩
  intro ρUp ρDown hUp hDown hlt
  have heFree_pos : 0 < eFree3Spin ρUp ρDown := by
    unfold eFree3Spin
    have h1 := Real.rpow_pos_of_pos hUp ((5 : ℝ) / 3)
    have h2 := Real.rpow_pos_of_pos hDown ((5 : ℝ) / 3)
    have h3 := Real.rpow_pos_of_pos (show 0 < 6 * Real.pi ^ 2 by positivity) ((2 : ℝ) / 3)
    positivity
  have hup : T.E0 ρUp ρDown / eFree3Spin ρUp ρDown ≤ 1 :=
    (div_le_one heFree_pos).mpr (T.free_upper hUp hDown)
  obtain ⟨L, N, M, hLpos, _, hN1, hM1, hNlim, hMlim, hElim⟩ := T.td_limit hUp hDown
  have hratio_lim : Tendsto (fun k : ℕ => (M k : ℝ) / (N k : ℝ)) atTop (𝓝 (ρDown / ρUp)) := by
    have hrew : ∀ k : ℕ, (M k : ℝ) / (N k : ℝ) = ((M k : ℝ) / L k ^ 3) / ((N k : ℝ) / L k ^ 3) := by
      intro k
      exact (div_div_div_cancel_right₀ (a := (M k : ℝ)) (b := (N k : ℝ))
        (pow_ne_zero 3 (ne_of_gt (hLpos k)))).symm
    simp_rw [hrew]
    exact hMlim.div hNlim (ne_of_gt hUp)
  have hlim_Efree : Tendsto
      (fun k : ℕ => (1 - ε / 2) * eFree3Spin ((N k : ℝ) / L k ^ 3) ((M k : ℝ) / L k ^ 3))
      atTop (𝓝 ((1 - ε / 2) * eFree3Spin ρUp ρDown)) := by
    unfold eFree3Spin
    have hc1 := ((Real.continuousAt_rpow_const ρUp ((5 : ℝ) / 3) (Or.inl (ne_of_gt hUp))).tendsto).comp hNlim
    have hc2 := ((Real.continuousAt_rpow_const ρDown ((5 : ℝ) / 3) (Or.inl (ne_of_gt hDown))).tendsto).comp hMlim
    exact ((hc1.add hc2).const_mul _).const_mul _
  have hev_lt : ∀ᶠ k : ℕ in atTop, (M k : ℝ) / (N k : ℝ) < min 1 δ0 := by
    have hlt_min : ρDown / ρUp < min 1 δ0 :=
      lt_min (lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (by norm_num)))
        (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (by linarith)))
    exact hratio_lim.eventually (gt_mem_nhds hlt_min)
  have hlow_td : (1 - ε / 2) * eFree3Spin ρUp ρDown ≤ T.E0 ρUp ρDown := by
    refine le_of_tendsto_of_tendsto hlim_Efree hElim ?_
    filter_upwards [hev_lt] with k hk
    obtain ⟨hopen, hbd, hne, hvol⟩ := openCube3_props (hLpos k)
    have hNpos : (0 : ℝ) < (N k : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hN1 k)
    have hMN : M k ≤ N k := by
      have h1 : (M k : ℝ) / (N k : ℝ) < 1 := lt_of_lt_of_le hk (min_le_left _ _)
      have h2 : (M k : ℝ) < (N k : ℝ) := (div_lt_one hNpos).mp h1
      exact_mod_cast le_of_lt h2
    have hδk : (M k : ℝ) / (N k : ℝ) < δ0 := lt_of_lt_of_le hk (min_le_right _ _)
    have hb := hlo hopen hbd hne (hM1 k) hMN hδk
    rw [hvol] at hb
    have hL3 : 0 < L k ^ 3 := pow_pos (hLpos k) 3
    have hEpos := EfreeTF3_pos_mb (M := M k) (hN1 k) hL3
    have hmul := (le_div_iff₀ hEpos).mp hb
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hL3)
    rw [mul_div_assoc, EfreeTF3_div_vol_mb (N k) (M k) hL3] at hdiv
    exact hdiv
  have hlow_ratio : 1 - ε / 2 ≤ T.E0 ρUp ρDown / eFree3Spin ρUp ρDown :=
    (le_div_iff₀ heFree_pos).mpr hlow_td
  rw [abs_lt]
  constructor <;> linarith

/-- Theorem 1.4(i): master parametric 3D BCS--BEC crossover lower bound. -/
theorem thm_crossover_parametric (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    {κUp κDown lamUp lamDown : ℝ} (hκUp : 0 ≤ κUp) (hκDown : 0 ≤ κDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hBS : α / (8 * Real.pi) ≤ (1 / 2) * (J3 κUp lamUp + J3 κDown lamDown)) :
    (N : ℝ) * (κUp ^ 2 - lamUp) + (M : ℝ) * (κDown ^ 2 - lamDown) -
        (volume.real Λ / (15 * Real.pi ^ 2)) * (κUp ^ 5 + κDown ^ 5) ≤
      dirichletEnergy3 S Λ N M α :=
  eq_master_bly_3d S hN hM α hopen hbd hne hκUp hκDown hlamUp hlamDown hBS

private lemma bcs_species_params {g : ℝ} (hg0 : 0 < g) (hg : g ≤ 1 / 4) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      Phi (Real.sqrt (1 - ε)) - 1 < Real.pi / (2 * g) ∧
      (5 / 3) * ε ≤ (10 / (9 * Real.pi)) * g +
        (20 / (9 * Real.pi ^ 2)) * g ^ 2 * Real.log (6 * Real.pi / g) := by
  set δ : ℝ := (2 / (3 * Real.pi)) * g
  have hδ0 : 0 < δ := by positivity
  have hpi_lo : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d2]
  have hδ_hi : δ ≤ 531 / 10000 := by
    dsimp only [δ]
    have h1 : 2 / (3 * Real.pi) * g ≤ 2 / (3 * Real.pi) * (1 / 4) := by nlinarith [Real.pi_pos]
    have h2 : 2 / (3 * Real.pi) * (1 / 4) ≤ 531 / 10000 := by
      rw [show 2 / (3 * Real.pi) * (1 / 4) = 1 / (6 * Real.pi) by ring,
          div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  set u : ℝ := (3 / 2) * δ * Real.log (4 / δ)
  have hu0 : 0 < u := by
    have h1 : 1 < 4 / δ := by rw [one_lt_div hδ0]; linarith
    have hlog := Real.log_pos h1
    dsimp only [u]; positivity
  have hu_lt : u < 1 / 2 := by
    have hpow : Real.log (4 / δ) = 3 * Real.log ((4 / δ) ^ ((1 : ℝ) / 3)) := by
      rw [Real.log_rpow (by positivity)]; ring
    have hle := log_le_div_exp_one (Real.rpow_pos_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) hδ0) ((1 : ℝ) / 3))
    have hmul : δ * (4 / δ) ^ ((1 : ℝ) / 3) = (4 : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
      rw [Real.div_rpow (by norm_num) (le_of_lt hδ0)]
      have : δ / δ ^ ((1 : ℝ) / 3) = δ ^ ((2 : ℝ) / 3) := by
        rw [div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hδ0 _)), ← Real.rpow_add hδ0]; norm_num
      calc δ * ((4 : ℝ) ^ ((1 : ℝ) / 3) / δ ^ ((1 : ℝ) / 3))
          = (4 : ℝ) ^ ((1 : ℝ) / 3) * (δ / δ ^ ((1 : ℝ) / 3)) := by ring
        _ = (4 : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by rw [this]
    have h4_13 : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 16 / 10 := by
      have hcube : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) ≤ ((16 : ℝ) / 10) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hlt; push Not at hlt
      have := Real.rpow_lt_rpow (by norm_num) hlt (show (0 : ℝ) < 3 by norm_num)
      linarith
    have hδ23 : δ ^ ((2 : ℝ) / 3) ≤ 15 / 100 := by
      have hcube : (δ ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) ≤ ((15 : ℝ) / 100) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul (le_of_lt hδ0)]; norm_num
        nlinarith [hδ_hi, hδ0]
      by_contra hlt; push Not at hlt
      have := Real.rpow_lt_rpow (by norm_num) hlt (show (0 : ℝ) < 3 by norm_num)
      linarith
    have he1 : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hu_bound : u ≤ (9 / 2) * ((16 / 10) * (15 / 100)) / (27 / 10) := by
      calc u = (9 / 2) * (δ * Real.log ((4 / δ) ^ ((1 : ℝ) / 3))) := by
              dsimp only [u]; rw [hpow]; ring
        _ ≤ (9 / 2) * (δ * ((4 / δ) ^ ((1 : ℝ) / 3) / Real.exp 1)) := by
              have : 0 ≤ δ := le_of_lt hδ0; nlinarith
        _ = (9 / 2) * ((4 : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3)) / Real.exp 1 := by
              rw [show δ * ((4 / δ) ^ ((1 : ℝ) / 3) / Real.exp 1) =
                (δ * (4 / δ) ^ ((1 : ℝ) / 3)) / Real.exp 1 by ring, hmul]; ring
        _ ≤ (9 / 2) * ((16 / 10) * (15 / 100)) / (27 / 10) := by
              rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
              have hprod : (4 : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) ≤ (16 / 10) * (15 / 100) :=
                mul_le_mul h4_13 hδ23 (by positivity) (by norm_num)
              have hnn : 0 ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by positivity
              nlinarith
    linarith
  set ε : ℝ := δ / (1 - u)
  have h1mu : 0 < 1 - u := by linarith
  have hε0 : 0 < ε := div_pos hδ0 h1mu
  have hε_gt_δ : δ < ε := by
    dsimp only [ε]; rw [lt_div_iff₀ h1mu]; nlinarith
  have hε_lt : ε < 1 / 2 := by
    dsimp only [ε]; rw [div_lt_iff₀ h1mu]; linarith
  refine ⟨ε, hε0, hε_lt, ?_, ?_⟩
  · set t : ℝ := Real.sqrt (1 - ε)
    have ht_sq : 1 - t ^ 2 = ε := by rw [Real.sq_sqrt (by linarith)]; ring
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
    have ht_lt1 : t < 1 := by
      have : t ^ 2 < 1 := by linarith
      nlinarith [ht_pos]
    have hlog1 : Real.log ((1 + t) / (1 - t)) < Real.log (4 / ε) := by
      refine Real.log_lt_log (by positivity) ?_
      have hq : (1 + t) / (1 - t) = (1 + t) ^ 2 / ε := by
        have h1mt2 : (1 - t) * (1 + t) = ε := by linarith
        field_simp [ne_of_gt (sub_pos.mpr ht_lt1), ne_of_gt hε0]; nlinarith
      rw [hq]
      exact div_lt_div_of_pos_right (by nlinarith) hε0
    have hlog2 : Real.log (4 / ε) < Real.log (4 / δ) :=
      Real.log_lt_log (by positivity) (div_lt_div_of_pos_left (by norm_num) hδ0 hε_gt_δ)
    have hlog_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    have hPhi_lt : Phi t - 1 < 1 / (3 * ε) + (1 / 2) * Real.log (4 / δ) := by
      unfold Phi
      rw [ht_sq]
      have hmul : (t / 2) * Real.log ((1 + t) / (1 - t)) < (1 / 2) * Real.log (4 / δ) := by
        have h1 : (t / 2) * Real.log ((1 + t) / (1 - t)) < (t / 2) * Real.log (4 / δ) :=
          mul_lt_mul_of_pos_left (lt_trans hlog1 hlog2) (by positivity)
        have h2 : (t / 2) * Real.log (4 / δ) < (1 / 2) * Real.log (4 / δ) := by nlinarith
        linarith
      linarith
    have hEq : 1 / (3 * ε) + (1 / 2) * Real.log (4 / δ) = Real.pi / (2 * g) := by
      dsimp only [ε, u, δ]
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hg0, ne_of_gt h1mu]
      ring
    linarith
  · have hinv : 1 / (1 - u) ≤ 1 + 2 * u := by
      rw [div_le_iff₀ h1mu]; nlinarith
    have hε_le : ε ≤ δ + 3 * δ ^ 2 * Real.log (4 / δ) := by
      calc ε = δ * (1 / (1 - u)) := by dsimp only [ε]; ring
        _ ≤ δ * (1 + 2 * u) := mul_le_mul_of_nonneg_left hinv (le_of_lt hδ0)
        _ = δ + 3 * δ ^ 2 * Real.log (4 / δ) := by dsimp only [u]; ring
    have h4δ : 4 / δ = 6 * Real.pi / g := by
      dsimp only [δ]; field_simp [ne_of_gt Real.pi_pos, ne_of_gt hg0]; ring
    rw [h4δ] at hε_le
    calc (5 / 3) * ε ≤ (5 / 3) * (δ + 3 * δ ^ 2 * Real.log (6 * Real.pi / g)) := by linarith
      _ = (10 / (9 * Real.pi)) * g +
            (20 / (9 * Real.pi ^ 2)) * g ^ 2 * Real.log (6 * Real.pi / g) := by
          dsimp only [δ]; ring

/-- Theorem 1.4(ii) (explicit non-asymptotic spin-resolved BCS bound, Eq. (4.9)):
for `α < 0` (`|a_s| = (-α)⁻¹`) with `k_{F,σ} |a_s| ≤ 1/4`. -/
theorem thm_crossover_bcs_explicit (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {α : ℝ} (hα : α < 0)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    (hSmallUp : kF3 N (volume.real Λ) / (-α) ≤ 1 / 4)
    (hSmallDown : kF3 M (volume.real Λ) / (-α) ≤ 1 / 4) :
    let aAbs := 1 / (-α)
    let gUp := kF3 N (volume.real Λ) * aAbs
    let gDown := kF3 M (volume.real Λ) * aAbs
    (1 - (10 / (9 * Real.pi)) * gUp -
        (20 / (9 * Real.pi ^ 2)) * gUp ^ 2 * Real.log (6 * Real.pi / gUp)) *
        EfreeTF3 N 0 (volume.real Λ) +
      (1 - (10 / (9 * Real.pi)) * gDown -
        (20 / (9 * Real.pi ^ 2)) * gDown ^ 2 * Real.log (6 * Real.pi / gDown)) *
        EfreeTF3 0 M (volume.real Λ) ≤
      dirichletEnergy3 S Λ N M α := by
  intro aAbs gUp gDown
  have hvol := vol_pos_E3 hopen hbd hne
  have hkUp := kF3_pos_mb hN hvol
  have hkDown := kF3_pos_mb hM hvol
  have hna : 0 < -α := by linarith
  have hgUp_eq : gUp = kF3 N (volume.real Λ) / (-α) := by dsimp only [gUp, aAbs]; ring
  have hgDown_eq : gDown = kF3 M (volume.real Λ) / (-α) := by dsimp only [gDown, aAbs]; ring
  obtain ⟨εUp, hεUp0, hεUp_lt, hPhiUp, h53Up⟩ :=
    bcs_species_params (g := gUp) (by rw [hgUp_eq]; exact div_pos hkUp hna) (by rwa [hgUp_eq])
  obtain ⟨εDown, hεDown0, hεDown_lt, hPhiDown, h53Down⟩ :=
    bcs_species_params (g := gDown) (by rw [hgDown_eq]; exact div_pos hkDown hna) (by rwa [hgDown_eq])
  set κUp := kF3 N (volume.real Λ)
  set κDown := kF3 M (volume.real Λ)
  set lamUp := εUp * κUp ^ 2
  set lamDown := εDown * κDown ^ 2
  have hlamUp_pos : 0 < lamUp := mul_pos hεUp0 (sq_pos_of_pos hkUp)
  have hlamDown_pos : 0 < lamDown := mul_pos hεDown0 (sq_pos_of_pos hkDown)
  have hJUp : α / (8 * Real.pi) ≤ J3 κUp lamUp := by
    rw [J3_exact_sub hkUp hlamUp_pos (by dsimp only [lamUp]; nlinarith [sq_pos_of_pos hkUp])]
    have harg : 1 - lamUp / κUp ^ 2 = 1 - εUp := by dsimp only [lamUp]; field_simp [ne_of_gt hkUp]
    rw [harg]
    have h1 : α / (8 * Real.pi) = -(κUp / (4 * Real.pi ^ 2)) * (Real.pi / (2 * gUp)) := by
      rw [hgUp_eq]; have hkUp' : kF3 N (volume.real Λ) ≠ 0 := ne_of_gt hkUp
      dsimp only [κUp]; field_simp [ne_of_gt Real.pi_pos, hkUp', ne_of_gt hna]; ring
    rw [h1]
    have hc : 0 < κUp / (4 * Real.pi ^ 2) := by positivity
    nlinarith
  have hJDown : α / (8 * Real.pi) ≤ J3 κDown lamDown := by
    rw [J3_exact_sub hkDown hlamDown_pos (by dsimp only [lamDown]; nlinarith [sq_pos_of_pos hkDown])]
    have harg : 1 - lamDown / κDown ^ 2 = 1 - εDown := by dsimp only [lamDown]; field_simp [ne_of_gt hkDown]
    rw [harg]
    have h1 : α / (8 * Real.pi) = -(κDown / (4 * Real.pi ^ 2)) * (Real.pi / (2 * gDown)) := by
      rw [hgDown_eq]; have hkDown' : kF3 M (volume.real Λ) ≠ 0 := ne_of_gt hkDown
      dsimp only [κDown]; field_simp [ne_of_gt Real.pi_pos, hkDown', ne_of_gt hna]; ring
    rw [h1]
    have hc : 0 < κDown / (4 * Real.pi ^ 2) := by positivity
    nlinarith
  have hmaster := eq_master_bly_3d S hN hM α hopen hbd hne (le_of_lt hkUp) (le_of_lt hkDown)
    hlamUp_pos hlamDown_pos (by linarith)
  have hvolUp : (volume.real Λ / (15 * Real.pi ^ 2)) * κUp ^ 5 = (2 / 5) * (N : ℝ) * κUp ^ 2 :=
    vol_mul_kF3_pow_five hN hvol
  have hvolDown : (volume.real Λ / (15 * Real.pi ^ 2)) * κDown ^ 5 = (2 / 5) * (M : ℝ) * κDown ^ 2 :=
    vol_mul_kF3_pow_five hM hvol
  have hEUp : EfreeTF3 N 0 (volume.real Λ) = (3 / 5) * (N : ℝ) * κUp ^ 2 := by
    unfold EfreeTF3; simp only [Nat.cast_zero, zero_mul, add_zero]; dsimp only [κUp]; ring
  have hEDown : EfreeTF3 0 M (volume.real Λ) = (3 / 5) * (M : ℝ) * κDown ^ 2 := by
    unfold EfreeTF3; simp only [Nat.cast_zero, zero_mul, zero_add]; dsimp only [κDown]; ring
  have hEUp_pos : 0 ≤ EfreeTF3 N 0 (volume.real Λ) := le_of_lt (EfreeTF3_pos_mb hN hvol)
  have hEDown_pos : 0 ≤ EfreeTF3 0 M (volume.real Λ) := by
    rw [hEDown]; positivity
  have hlhs_eq : (N : ℝ) * (κUp ^ 2 - lamUp) + (M : ℝ) * (κDown ^ 2 - lamDown) -
      (volume.real Λ / (15 * Real.pi ^ 2)) * (κUp ^ 5 + κDown ^ 5) =
      (1 - (5 / 3) * εUp) * EfreeTF3 N 0 (volume.real Λ) +
      (1 - (5 / 3) * εDown) * EfreeTF3 0 M (volume.real Λ) := by
    rw [mul_add, hvolUp, hvolDown, hEUp, hEDown]
    dsimp only [lamUp, lamDown]; ring
  have hstep1 := mul_le_mul_of_nonneg_right (by linarith : 1 - (10 / (9 * Real.pi)) * gUp -
      (20 / (9 * Real.pi ^ 2)) * gUp ^ 2 * Real.log (6 * Real.pi / gUp) ≤ 1 - (5 / 3) * εUp) hEUp_pos
  have hstep2 := mul_le_mul_of_nonneg_right (by linarith : 1 - (10 / (9 * Real.pi)) * gDown -
      (20 / (9 * Real.pi ^ 2)) * gDown ^ 2 * Real.log (6 * Real.pi / gDown) ≤ 1 - (5 / 3) * εDown) hEDown_pos
  linarith

/-- Theorem 1.4(ii) (spin-balanced weak-coupling BCS bound): for `N = M ≥ 1`, `α < 0`,
and `γ = k_F / |α| ≤ 1/4`, the ratio satisfies the uniform Huang--Yang linear lower bound
`1 - (10 / (9π)) γ - (20 / (9π²)) γ² ln(6π / γ)`. -/
theorem thm_crossover_bcs_balanced (S : STMSystem3D) {N : ℕ} (hN : 1 ≤ N)
    {α : ℝ} (hα : α < 0)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    (hSmall : kF3 N (volume.real Λ) / (-α) ≤ 1 / 4) :
    let γ := kF3 N (volume.real Λ) / (-α)
    1 - (10 / (9 * Real.pi)) * γ -
        (20 / (9 * Real.pi ^ 2)) * γ ^ 2 * Real.log (6 * Real.pi / γ) ≤
      dirichletEnergy3 S Λ N N α / EfreeTF3 N N (volume.real Λ) := by
  intro γ
  have hvol := vol_pos_E3 hopen hbd hne
  have hEpos := EfreeTF3_pos_mb (M := N) hN hvol
  have h := thm_crossover_bcs_explicit S hN hN hα hopen hbd hne hSmall hSmall
  have hγ : kF3 N (volume.real Λ) * (1 / -α) = γ := by dsimp only [γ]; ring
  have hsumE : EfreeTF3 N 0 (volume.real Λ) + EfreeTF3 0 N (volume.real Λ) =
      EfreeTF3 N N (volume.real Λ) := by
    unfold EfreeTF3; simp; ring
  rw [le_div_iff₀ hEpos]
  change (1 - 10 / (9 * Real.pi) * (kF3 N (volume.real Λ) * (1 / -α)) -
        20 / (9 * Real.pi ^ 2) * (kF3 N (volume.real Λ) * (1 / -α)) ^ 2 *
          Real.log (6 * Real.pi / (kF3 N (volume.real Λ) * (1 / -α)))) *
        EfreeTF3 N 0 (volume.real Λ) +
      (1 - 10 / (9 * Real.pi) * (kF3 N (volume.real Λ) * (1 / -α)) -
        20 / (9 * Real.pi ^ 2) * (kF3 N (volume.real Λ) * (1 / -α)) ^ 2 *
          Real.log (6 * Real.pi / (kF3 N (volume.real Λ) * (1 / -α)))) *
        EfreeTF3 0 N (volume.real Λ) ≤ dirichletEnergy3 S Λ N N α at h
  rw [hγ, ← mul_add, hsumE] at h
  exact h

/-- Theorem 1.4(iii) (BEC positive-energy window): `α_* > 211/1000 > 1/5` and
`E_Λ^D(N, M; α) > 0` whenever `0 ≤ α < α_* min(k_{F,↑}, k_{F,↓})`. -/
theorem thm_crossover_bec_window (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < alphaStar * min (kF3 N (volume.real Λ)) (kF3 M (volume.real Λ))) :
    0 < dirichletEnergy3 S Λ N M α := by
  have hvol := vol_pos_E3 hopen hbd hne
  have hkUp := kF3_pos_mb hN hvol
  have hkDown := kF3_pos_mb hM hvol
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · have hb := thm_bertsch S hN hM hopen hbd hne
    have hEpos := EfreeTF3_pos_mb (M := M) hN hvol
    linarith
  · have hmin_pos : 0 < min (kF3 N (volume.real Λ)) (kF3 M (volume.real Λ)) := lt_min hkUp hkDown
    set r : ℝ := α / min (kF3 N (volume.real Λ)) (kF3 M (volume.real Λ))
    have hr0 : 0 < r := div_pos hα_pos hmin_pos
    have hr_lt : r < alphaStar := (div_lt_iff₀ hmin_pos).mpr hα
    obtain ⟨t, ht, hrt⟩ := exists_t_lt_alphaStar hr0 hr_lt
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_trans ht.2 tStar_mem_Ioo.2
    have hPhi_lt : Phi t < 1 := by
      rw [← Phi_tStar]
      exact strictMonoOn_Phi ⟨le_of_lt ht0, ht1⟩ ⟨le_of_lt tStar_mem_Ioo.1, tStar_mem_Ioo.2⟩ ht.2
    have h1mPhi : 0 < 1 - Phi t := by linarith
    set κ : ℝ := Real.pi * α / (2 * (1 - Phi t))
    set lam : ℝ := (1 - t ^ 2) * κ ^ 2
    have hκ : 0 < κ := by positivity
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    have hlam : 0 < lam := mul_pos h1mt2 (sq_pos_of_pos hκ)
    have hlam_lt : lam < κ ^ 2 := by
      have : 0 < t ^ 2 * κ ^ 2 := by positivity
      dsimp only [lam]; linarith
    have hJ : J3 κ lam = α / (8 * Real.pi) := by
      rw [J3_exact_sub hκ hlam hlam_lt]
      have harg : 1 - lam / κ ^ 2 = t ^ 2 := by dsimp only [lam]; field_simp [ne_of_gt hκ]; ring
      rw [harg, Real.sqrt_sq (le_of_lt ht0)]
      dsimp only [κ]
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt h1mPhi]
      ring
    have hmaster := eq_master_bly_3d S hN hM α hopen hbd hne (le_of_lt hκ) (le_of_lt hκ)
      hlam hlam (by rw [hJ]; linarith)
    have hκ_lt_of : ∀ {K : ℕ}, 1 ≤ K → min (kF3 N (volume.real Λ)) (kF3 M (volume.real Λ)) ≤ kF3 K (volume.real Λ) →
        0 < (K : ℝ) * (κ ^ 2 - lam) - (volume.real Λ / (15 * Real.pi ^ 2)) * κ ^ 5 := by
      intro K hK hKge
      have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK
      have hkK := kF3_pos_mb hK hvol
      have hκ_lt_bound : κ < ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * kF3 K (volume.real Λ) := by
        have h1 : α / kF3 K (volume.real Λ) ≤ r := div_le_div_of_nonneg_left (le_of_lt hα_pos) hmin_pos hKge
        have h2 : α / kF3 K (volume.real Λ) <
            (2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) * (t ^ ((2 : ℝ) / 3) * (1 - Phi t)) :=
          lt_of_le_of_lt h1 hrt
        have h3 := (div_lt_iff₀ hkK).mp h2
        dsimp only [κ]
        rw [div_lt_iff₀ (by positivity)]
        have hrew : Real.pi * α < (2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) *
            (t ^ ((2 : ℝ) / 3) * (1 - Phi t)) * kF3 K (volume.real Λ) * Real.pi := by
          have := mul_lt_mul_of_pos_right h3 Real.pi_pos
          linarith
        have hcancel : (2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) *
            (t ^ ((2 : ℝ) / 3) * (1 - Phi t)) * kF3 K (volume.real Λ) * Real.pi =
            ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * kF3 K (volume.real Λ) * (2 * (1 - Phi t)) := by
          field_simp [ne_of_gt Real.pi_pos]
        linarith
      have hκ3 : κ ^ 3 < (5 / 2) * t ^ 2 * kF3 K (volume.real Λ) ^ 3 := by
        have hcube := Real.rpow_lt_rpow (le_of_lt hκ) hκ_lt_bound (show (0 : ℝ) < 3 by norm_num)
        rw [Real.mul_rpow (by positivity) (le_of_lt hkK),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (le_of_lt ht0)] at hcube
        norm_num at hcube
        exact hcube
      have hvol_kK := vol_mul_kF3_pow_five hK hvol
      have hrew : (K : ℝ) * (κ ^ 2 - lam) - (volume.real Λ / (15 * Real.pi ^ 2)) * κ ^ 5 =
          (K : ℝ) * κ ^ 2 * (t ^ 2 - (2 / 5) * (κ ^ 3 / kF3 K (volume.real Λ) ^ 3)) := by
        have h5 : (volume.real Λ / (15 * Real.pi ^ 2)) * κ ^ 5 =
            ((volume.real Λ / (15 * Real.pi ^ 2)) * kF3 K (volume.real Λ) ^ 5) *
              (κ ^ 5 / kF3 K (volume.real Λ) ^ 5) := by
          field_simp [ne_of_gt hkK]
        rw [h5, hvol_kK]
        dsimp only [lam]
        field_simp [ne_of_gt hkK]
        ring
      rw [hrew]
      have hpos_brack : 0 < t ^ 2 - (2 / 5) * (κ ^ 3 / kF3 K (volume.real Λ) ^ 3) := by
        have hdiv : κ ^ 3 / kF3 K (volume.real Λ) ^ 3 < (5 / 2) * t ^ 2 := by
          rw [div_lt_iff₀ (pow_pos hkK 3)]; linarith
        linarith
      positivity
    have hcUp := hκ_lt_of hN (min_le_left _ _)
    have hcDown := hκ_lt_of hM (min_le_right _ _)
    linarith

/-- Theorem 1.4(iii) (global high-density Pauli superstability, Eq. (4.11)):
valid for all `α ≥ 0`, `N, M ≥ 1`, and nonempty bounded open `Λ ⊂ ℝ³`. -/
theorem thm_crossover_superstability (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) :
    tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) -
        2 * α * tStar ^ ((2 : ℝ) / 3) * Real.sqrt (1 - tStar ^ 2) *
          ((N : ℝ) * kF3 N (volume.real Λ) + (M : ℝ) * kF3 M (volume.real Λ)) -
        ((N : ℝ) + (M : ℝ)) * α ^ 2 ≤
      dirichletEnergy3 S Λ N M α := by
  have hvol := vol_pos_E3 hopen hbd hne
  have ht0 := tStar_mem_Ioo.1
  have ht1 := tStar_mem_Ioo.2
  have h1mt2 : 0 < 1 - tStar ^ 2 := by nlinarith
  set κUp := tStar ^ ((2 : ℝ) / 3) * kF3 N (volume.real Λ)
  set κDown := tStar ^ ((2 : ℝ) / 3) * kF3 M (volume.real Λ)
  set lam0Up := (1 - tStar ^ 2) * κUp ^ 2
  set lam0Down := (1 - tStar ^ 2) * κDown ^ 2
  set lamUp := (Real.sqrt lam0Up + α) ^ 2
  set lamDown := (Real.sqrt lam0Down + α) ^ 2
  have hκUp : 0 < κUp := mul_pos (Real.rpow_pos_of_pos ht0 _) (kF3_pos_mb hN hvol)
  have hκDown : 0 < κDown := mul_pos (Real.rpow_pos_of_pos ht0 _) (kF3_pos_mb hM hvol)
  have hlam0Up : 0 < lam0Up := mul_pos h1mt2 (sq_pos_of_pos hκUp)
  have hlam0Down : 0 < lam0Down := mul_pos h1mt2 (sq_pos_of_pos hκDown)
  have hsqUp : Real.sqrt lam0Up = Real.sqrt (1 - tStar ^ 2) * κUp := by
    dsimp only [lam0Up]; rw [Real.sqrt_mul (le_of_lt h1mt2), Real.sqrt_sq (le_of_lt hκUp)]
  have hsqDown : Real.sqrt lam0Down = Real.sqrt (1 - tStar ^ 2) * κDown := by
    dsimp only [lam0Down]; rw [Real.sqrt_mul (le_of_lt h1mt2), Real.sqrt_sq (le_of_lt hκDown)]
  have hlamUp_eq : lamUp = lam0Up + (2 * α * Real.sqrt lam0Up + α ^ 2) := by
    dsimp only [lamUp]; rw [add_sq, Real.sq_sqrt (le_of_lt hlam0Up)]; ring
  have hlamDown_eq : lamDown = lam0Down + (2 * α * Real.sqrt lam0Down + α ^ 2) := by
    dsimp only [lamDown]; rw [add_sq, Real.sq_sqrt (le_of_lt hlam0Down)]; ring
  have hJ0Up : J3 κUp lam0Up = 0 := by
    rw [J3_exact_sub hκUp hlam0Up (by dsimp only [lam0Up]; nlinarith [sq_pos_of_pos hκUp, sq_pos_of_pos ht0])]
    have harg : 1 - lam0Up / κUp ^ 2 = tStar ^ 2 := by dsimp only [lam0Up]; field_simp [ne_of_gt hκUp]; ring
    rw [harg, Real.sqrt_sq (le_of_lt ht0), Phi_tStar]; ring
  have hJ0Down : J3 κDown lam0Down = 0 := by
    rw [J3_exact_sub hκDown hlam0Down (by dsimp only [lam0Down]; nlinarith [sq_pos_of_pos hκDown, sq_pos_of_pos ht0])]
    have harg : 1 - lam0Down / κDown ^ 2 = tStar ^ 2 := by dsimp only [lam0Down]; field_simp [ne_of_gt hκDown]; ring
    rw [harg, Real.sqrt_sq (le_of_lt ht0), Phi_tStar]; ring
  have hJUp : α / (8 * Real.pi) ≤ J3 κUp lamUp := by
    have hsh := J3_shift_monotone (le_of_lt hκUp) hlam0Up (by positivity : 0 ≤ 2 * α * Real.sqrt lam0Up + α ^ 2)
    rw [← hlamUp_eq, hJ0Up, zero_add] at hsh
    have hsq : Real.sqrt lamUp = Real.sqrt lam0Up + α := Real.sqrt_sq (by positivity)
    rw [hsq] at hsh
    simpa [add_sub_cancel_left] using hsh
  have hJDown : α / (8 * Real.pi) ≤ J3 κDown lamDown := by
    have hsh := J3_shift_monotone (le_of_lt hκDown) hlam0Down (by positivity : 0 ≤ 2 * α * Real.sqrt lam0Down + α ^ 2)
    rw [← hlamDown_eq, hJ0Down, zero_add] at hsh
    have hsq : Real.sqrt lamDown = Real.sqrt lam0Down + α := Real.sqrt_sq (by positivity)
    rw [hsq] at hsh
    simpa [add_sub_cancel_left] using hsh
  have hlamUp_pos : 0 < lamUp := by
    dsimp only [lamUp]; exact sq_pos_of_pos (by positivity)
  have hlamDown_pos : 0 < lamDown := by
    dsimp only [lamDown]; exact sq_pos_of_pos (by positivity)
  have hmaster := eq_master_bly_3d S hN hM α hopen hbd hne (le_of_lt hκUp) (le_of_lt hκDown)
    hlamUp_pos hlamDown_pos (by linarith)
  have hcUp := single_species_tStar_contrib hN hvol
  have hcDown := single_species_tStar_contrib hM hvol
  have hrew : (N : ℝ) * (κUp ^ 2 - lamUp) + (M : ℝ) * (κDown ^ 2 - lamDown) -
      (volume.real Λ / (15 * Real.pi ^ 2)) * (κUp ^ 5 + κDown ^ 5) =
      tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) -
        2 * α * tStar ^ ((2 : ℝ) / 3) * Real.sqrt (1 - tStar ^ 2) *
          ((N : ℝ) * kF3 N (volume.real Λ) + (M : ℝ) * kF3 M (volume.real Λ)) -
        ((N : ℝ) + (M : ℝ)) * α ^ 2 := by
    rw [hlamUp_eq, hlamDown_eq, hsqUp, hsqDown]
    unfold EfreeTF3
    dsimp only [κUp, κDown] at hcUp hcDown ⊢
    linarith
  linarith

/-- Theorem 1.4(iii) (balanced high-density `o(1)` corollary): as `α / k_F → 0⁺` (`α ≥ 0`),
`E_Λ^D(N, N; α) / E_free^TF(N, N; Λ) ≥ t_*^{10/3} - ε`. -/
theorem thm_crossover_bec_high_density (S : STMSystem3D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Λ : Set E3}, IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
        ∀ {N : ℕ}, 1 ≤ N → ∀ {α : ℝ}, 0 ≤ α → α / kF3 N (volume.real Λ) < δ →
          tStar ^ ((10 : ℝ) / 3) - ε ≤
            dirichletEnergy3 S Λ N N α / EfreeTF3 N N (volume.real Λ) := by
  set C1 : ℝ := (10 / 3) * tStar ^ ((2 : ℝ) / 3) * Real.sqrt (1 - tStar ^ 2)
  set C2 : ℝ := 5 / 3
  have hC1 : 0 ≤ C1 := by have := tStar_mem_Ioo.1; positivity
  have hC2 : 0 ≤ C2 := by dsimp only [C2]; norm_num
  have hCsum : 0 < C1 + C2 + 1 := by linarith
  refine ⟨min 1 (ε / (C1 + C2 + 1)), lt_min zero_lt_one (div_pos hε hCsum), ?_⟩
  intro Λ hopen hbd hne N hN α hα hlt
  have hvol := vol_pos_E3 hopen hbd hne
  have hkF := kF3_pos_mb hN hvol
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  have hEpos := EfreeTF3_pos_mb (M := N) hN hvol
  have hE_eq : EfreeTF3 N N (volume.real Λ) = (6 / 5) * (N : ℝ) * kF3 N (volume.real Λ) ^ 2 := by
    unfold EfreeTF3; ring
  have hsup := thm_crossover_superstability S hN hN hopen hbd hne hα
  have hdiv := div_le_div_of_nonneg_right hsup (le_of_lt hEpos)
  set x : ℝ := α / kF3 N (volume.real Λ)
  have hx0 : 0 ≤ x := div_nonneg hα (le_of_lt hkF)
  have hx1 : x ≤ 1 := le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _))
  have hx_lt : x < ε / (C1 + C2 + 1) := lt_of_lt_of_le hlt (min_le_right _ _)
  have hlhs_eq : (tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N N (volume.real Λ) -
        2 * α * tStar ^ ((2 : ℝ) / 3) * Real.sqrt (1 - tStar ^ 2) *
          ((N : ℝ) * kF3 N (volume.real Λ) + (N : ℝ) * kF3 N (volume.real Λ)) -
        ((N : ℝ) + (N : ℝ)) * α ^ 2) / EfreeTF3 N N (volume.real Λ) =
      tStar ^ ((10 : ℝ) / 3) - C1 * x - C2 * x ^ 2 := by
    rw [hE_eq]
    dsimp only [C1, C2, x]
    field_simp [ne_of_gt hN', ne_of_gt hkF]
    ring
  rw [hlhs_eq] at hdiv
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have herr : C1 * x + C2 * x ^ 2 ≤ ε := by
    calc C1 * x + C2 * x ^ 2 ≤ (C1 + C2 + 1) * x := by nlinarith
      _ ≤ (C1 + C2 + 1) * (ε / (C1 + C2 + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hx_lt) (le_of_lt hCsum)
      _ = ε := mul_div_cancel₀ _ (ne_of_gt hCsum)
  calc tStar ^ ((10 : ℝ) / 3) - ε
      ≤ tStar ^ ((10 : ℝ) / 3) - (C1 * x + C2 * x ^ 2) := sub_le_sub_left herr _
    _ = tStar ^ ((10 : ℝ) / 3) - C1 * x - C2 * x ^ 2 := by ring
    _ ≤ dirichletEnergy3 S Λ N N α / EfreeTF3 N N (volume.real Λ) := hdiv

/-- Theorem 1.5(i): exact 2D finite-volume parametric lower bound (`|E_b| = B e^α`). -/
theorem thm_2d_parametric {B : ℝ} (S : STMSystem2D B) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (α : ℝ) {Λ : Set E2} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    {κUp κDown lamUp lamDown : ℝ} (hκUp : 0 ≤ κUp) (hκDown : 0 ≤ κDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hCond : 0 ≤ (1 / 2) *
      (Real.log (2 * lamUp / (B * Real.exp α)) - κUp ^ 2 / lamUp +
       Real.log (2 * lamDown / (B * Real.exp α)) - κDown ^ 2 / lamDown)) :
    (N : ℝ) * (κUp ^ 2 - lamUp) + (M : ℝ) * (κDown ^ 2 - lamDown) -
        (volume.real Λ / (8 * Real.pi)) * (κUp ^ 4 + κDown ^ 4) ≤
      dirichletEnergy2 S Λ N M α := by
  have hB := S.B_pos
  have hlog_eq : ∀ lam : ℝ, 0 < lam →
      Real.log (2 * lam / (B * Real.exp α)) = Real.log (2 * lam / B) - α := by
    intro lam hlam
    rw [show 2 * lam / (B * Real.exp α) = (2 * lam / B) / Real.exp α by ring,
        Real.log_div (by positivity) (ne_of_gt (Real.exp_pos α)), Real.log_exp]
  have hBS : α / (8 * Real.pi) ≤ (1 / 2) * (J2 B κUp lamUp + J2 B κDown lamDown) := by
    rw [J2_exact hB hκUp hlamUp, J2_exact hB hκDown hlamDown]
    rw [hlog_eq lamUp hlamUp, hlog_eq lamDown hlamDown] at hCond
    have hpi : 0 < 8 * Real.pi := by positivity
    have hmul := mul_le_mul_of_nonneg_left hCond (le_of_lt (one_div_pos.mpr hpi))
    have hrew : (1 / (8 * Real.pi)) * ((1 / 2) *
        (Real.log (2 * lamUp / B) - α - κUp ^ 2 / lamUp +
         (Real.log (2 * lamDown / B) - α) - κDown ^ 2 / lamDown)) =
        (1 / 2) * ((1 / (8 * Real.pi)) * (Real.log (2 * lamUp / B) - κUp ^ 2 / lamUp) +
          (1 / (8 * Real.pi)) * (Real.log (2 * lamDown / B) - κDown ^ 2 / lamDown)) -
        α / (8 * Real.pi) := by ring
    linarith
  exact eq_master_bly_2d S hN hM α hopen hbd hne hκUp hκDown hlamUp hlamDown hBS

/-- Theorem 1.5(ii) (Eq. (1.10)): 2D Lambert `W` lower bound for all `N, M ≥ 1`. -/
theorem thm_2d_lambert {B : ℝ} (S : STMSystem2D B) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (α : ℝ) {Λ : Set E2} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty) :
    let Eb := B * Real.exp α
    (1 - 2 / lambertW (2 * kF2 N (volume.real Λ) ^ 2 / Eb)) *
        ((1 / 2 : ℝ) * (N : ℝ) * kF2 N (volume.real Λ) ^ 2) +
      (1 - 2 / lambertW (2 * kF2 M (volume.real Λ) ^ 2 / Eb)) *
        ((1 / 2 : ℝ) * (M : ℝ) * kF2 M (volume.real Λ) ^ 2) ≤
      dirichletEnergy2 S Λ N M α := by
  intro Eb
  have hB := S.B_pos
  have hEb : 0 < Eb := mul_pos hB (Real.exp_pos α)
  have hvol := vol_pos_E2 hopen hbd hne
  have hkUp := kF2_pos_mb hN hvol
  have hkDown := kF2_pos_mb hM hvol
  set DUp := 2 * kF2 N (volume.real Λ) ^ 2 / Eb
  set DDown := 2 * kF2 M (volume.real Λ) ^ 2 / Eb
  have hDUp : 0 < DUp := by positivity
  have hDDown : 0 < DDown := by positivity
  have hWUp : 0 < lambertW DUp := lambertW_pos hDUp
  have hWDown : 0 < lambertW DDown := lambertW_pos hDDown
  set lamUp := kF2 N (volume.real Λ) ^ 2 / lambertW DUp
  set lamDown := kF2 M (volume.real Λ) ^ 2 / lambertW DDown
  have hlamUp : 0 < lamUp := div_pos (sq_pos_of_pos hkUp) hWUp
  have hlamDown : 0 < lamDown := div_pos (sq_pos_of_pos hkDown) hWDown
  have hlogUp : Real.log (2 * lamUp / Eb) = kF2 N (volume.real Λ) ^ 2 / lamUp := by
    have hq : 2 * lamUp / Eb = Real.exp (lambertW DUp) := by
      have hWeq := lambertW_mul_exp hDUp
      dsimp only [lamUp, DUp] at hWeq ⊢
      rw [div_eq_iff (ne_of_gt hEb), mul_div_assoc', div_eq_iff (ne_of_gt hWUp)]
      have h2 := (div_eq_iff (ne_of_gt hEb)).mp hWeq.symm
      linarith
    rw [hq, Real.log_exp]
    dsimp only [lamUp]; field_simp [ne_of_gt hkUp, ne_of_gt hWUp]
  have hlogDown : Real.log (2 * lamDown / Eb) = kF2 M (volume.real Λ) ^ 2 / lamDown := by
    have hq : 2 * lamDown / Eb = Real.exp (lambertW DDown) := by
      have hWeq := lambertW_mul_exp hDDown
      dsimp only [lamDown, DDown] at hWeq ⊢
      rw [div_eq_iff (ne_of_gt hEb), mul_div_assoc', div_eq_iff (ne_of_gt hWDown)]
      have h2 := (div_eq_iff (ne_of_gt hEb)).mp hWeq.symm
      linarith
    rw [hq, Real.log_exp]
    dsimp only [lamDown]; field_simp [ne_of_gt hkDown, ne_of_gt hWDown]
  have hpar := thm_2d_parametric S hN hM α hopen hbd hne (le_of_lt hkUp) (le_of_lt hkDown)
    hlamUp hlamDown (by rw [hlogUp, hlogDown]; norm_num)
  have hvolUp : (volume.real Λ / (8 * Real.pi)) * kF2 N (volume.real Λ) ^ 4 =
      (1 / 2) * (N : ℝ) * kF2 N (volume.real Λ) ^ 2 := by
    have h4 : kF2 N (volume.real Λ) ^ 4 = kF2 N (volume.real Λ) ^ 2 * kF2 N (volume.real Λ) ^ 2 := by ring
    rw [h4, kF2_sq_mb N hvol]; field_simp [ne_of_gt hvol, ne_of_gt Real.pi_pos]; ring
  have hvolDown : (volume.real Λ / (8 * Real.pi)) * kF2 M (volume.real Λ) ^ 4 =
      (1 / 2) * (M : ℝ) * kF2 M (volume.real Λ) ^ 2 := by
    have h4 : kF2 M (volume.real Λ) ^ 4 = kF2 M (volume.real Λ) ^ 2 * kF2 M (volume.real Λ) ^ 2 := by ring
    rw [h4, kF2_sq_mb M hvol]; field_simp [ne_of_gt hvol, ne_of_gt Real.pi_pos]; ring
  have hrew : (N : ℝ) * (kF2 N (volume.real Λ) ^ 2 - lamUp) +
      (M : ℝ) * (kF2 M (volume.real Λ) ^ 2 - lamDown) -
      (volume.real Λ / (8 * Real.pi)) * (kF2 N (volume.real Λ) ^ 4 + kF2 M (volume.real Λ) ^ 4) =
      (1 - 2 / lambertW DUp) * ((1 / 2 : ℝ) * (N : ℝ) * kF2 N (volume.real Λ) ^ 2) +
      (1 - 2 / lambertW DDown) * ((1 / 2 : ℝ) * (M : ℝ) * kF2 M (volume.real Λ) ^ 2) := by
    rw [mul_add, hvolUp, hvolDown]
    dsimp only [lamUp, lamDown]
    ring
  linarith

/-- Theorem 1.5(ii) (high-density logarithmic bound): for `N = M` and `2 k_F² / |E_b| ≥ e`,
`E_Λ^D(N, N; α) / E_free^TF(N, N; Λ) ≥ 1 - 2 / (ln D - ln ln D)`. -/
theorem thm_2d_high_density {B : ℝ} (S : STMSystem2D B) {N : ℕ} (hN : 1 ≤ N)
    (α : ℝ) {Λ : Set E2} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    (hD : Real.exp 1 ≤ 2 * kF2 N (volume.real Λ) ^ 2 / (B * Real.exp α)) :
    let D := 2 * kF2 N (volume.real Λ) ^ 2 / (B * Real.exp α)
    1 - 2 / (Real.log D - Real.log (Real.log D)) ≤
      dirichletEnergy2 S Λ N N α / EfreeTF2 N N (volume.real Λ) := by
  intro D
  have hvol := vol_pos_E2 hopen hbd hne
  have hk := kF2_pos_mb hN hvol
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  have hEpos : 0 < EfreeTF2 N N (volume.real Λ) := by unfold EfreeTF2; positivity
  have hlam := thm_2d_lambert S hN hN α hopen hbd hne
  have hW_ge := lambertW_ge_log_sub_log_log hD
  have hlog_ge : 1 ≤ Real.log D := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hD
  have hdiff_pos : 0 < Real.log D - Real.log (Real.log D) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log D)
    linarith
  have hinv : 2 / lambertW D ≤ 2 / (Real.log D - Real.log (Real.log D)) :=
    div_le_div_of_nonneg_left (by norm_num) hdiff_pos hW_ge
  have hlhs_eq : (1 - 2 / lambertW D) * ((1 / 2 : ℝ) * (N : ℝ) * kF2 N (volume.real Λ) ^ 2) +
      (1 - 2 / lambertW D) * ((1 / 2 : ℝ) * (N : ℝ) * kF2 N (volume.real Λ) ^ 2) =
      (1 - 2 / lambertW D) * EfreeTF2 N N (volume.real Λ) := by
    unfold EfreeTF2; ring
  rw [le_div_iff₀ hEpos]
  dsimp only at hlam
  rw [hlhs_eq] at hlam
  have h1 := mul_le_mul_of_nonneg_right (by linarith : 1 - 2 / (Real.log D - Real.log (Real.log D)) ≤ 1 - 2 / lambertW D)
    (le_of_lt hEpos)
  linarith

/-- Theorem 1.5(ii) (asymptotic constant `2 + o(1)` as `D = 2 k_F² / |E_b| → ∞`):
`[2 / (ln D - ln ln D)] * ln D → 2`. -/
theorem thm_2d_high_density_asymp :
    Tendsto (fun D : ℝ => (2 / (Real.log D - Real.log (Real.log D))) * Real.log D)
      atTop (𝓝 (2 : ℝ)) := by
  have hlog_div : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp : Tendsto (fun D : ℝ => Real.log (Real.log D) / Real.log D) atTop (𝓝 0) :=
    hlog_div.comp Real.tendsto_log_atTop
  have hrew : ∀ᶠ D : ℝ in atTop,
      (2 / (Real.log D - Real.log (Real.log D))) * Real.log D =
        2 / (1 - Real.log (Real.log D) / Real.log D) := by
    filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with D hD
    have hlogD : 1 < Real.log D := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hD
    have hlog0 : Real.log D ≠ 0 := by linarith
    field_simp [hlog0]
  rw [Filter.tendsto_congr' hrew]
  have hden : Tendsto (fun D : ℝ => 1 - Real.log (Real.log D) / Real.log D) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcomp
  have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div hden one_ne_zero
  simpa only [Pi.div_def, div_one] using hdiv

/-- Remark 4.4 (first part): the Lambert `W` bound Eq. (1.10) alone gives strict positivity
whenever `k_{F,σ}² / |E_b| > e²` for both spins. -/
theorem thm_2d_lambert_positivity {B : ℝ} (S : STMSystem2D B) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (α : ℝ) {Λ : Set E2} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    (hUp : Real.exp 2 < kF2 N (volume.real Λ) ^ 2 / (B * Real.exp α))
    (hDown : Real.exp 2 < kF2 M (volume.real Λ) ^ 2 / (B * Real.exp α)) :
    0 < dirichletEnergy2 S Λ N M α := by
  have hB := S.B_pos
  have hvol := vol_pos_E2 hopen hbd hne
  have hkUp := kF2_pos_mb hN hvol
  have hkDown := kF2_pos_mb hM hvol
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hM
  set Eb := B * Real.exp α
  have hEb : 0 < Eb := mul_pos hB (Real.exp_pos α)
  have hWUp : 2 < lambertW (2 * kF2 N (volume.real Λ) ^ 2 / Eb) := by
    rw [lambertW_gt_two_iff (by positivity)]
    have : 2 * kF2 N (volume.real Λ) ^ 2 / Eb = 2 * (kF2 N (volume.real Λ) ^ 2 / Eb) := by ring
    linarith
  have hWDown : 2 < lambertW (2 * kF2 M (volume.real Λ) ^ 2 / Eb) := by
    rw [lambertW_gt_two_iff (by positivity)]
    have : 2 * kF2 M (volume.real Λ) ^ 2 / Eb = 2 * (kF2 M (volume.real Λ) ^ 2 / Eb) := by ring
    linarith
  have hcUp : 0 < 1 - 2 / lambertW (2 * kF2 N (volume.real Λ) ^ 2 / Eb) := by
    have : 2 / lambertW (2 * kF2 N (volume.real Λ) ^ 2 / Eb) < 1 :=
      (div_lt_one (by linarith)).mpr hWUp
    linarith
  have hcDown : 0 < 1 - 2 / lambertW (2 * kF2 M (volume.real Λ) ^ 2 / Eb) := by
    have : 2 / lambertW (2 * kF2 M (volume.real Λ) ^ 2 / Eb) < 1 :=
      (div_lt_one (by linarith)).mpr hWDown
    linarith
  have hlam := thm_2d_lambert S hN hM α hopen hbd hne
  have hpos1 : 0 < (1 - 2 / lambertW (2 * kF2 N (volume.real Λ) ^ 2 / Eb)) *
      ((1 / 2 : ℝ) * (N : ℝ) * kF2 N (volume.real Λ) ^ 2) := by positivity
  have hpos2 : 0 < (1 - 2 / lambertW (2 * kF2 M (volume.real Λ) ^ 2 / Eb)) *
      ((1 / 2 : ℝ) * (M : ℝ) * kF2 M (volume.real Λ) ^ 2) := by positivity
  linarith

/-- Remark 4.4 (sharpened threshold from optimizing Theorem 1.5(i) at `r = √2`):
strict positivity whenever `k_{F,σ}² / |E_b| > (√2 + 1) e^{√2} / 2` (which is `< 5`). -/
theorem rem_2d_positivity_threshold {B : ℝ} (S : STMSystem2D B) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (α : ℝ) {Λ : Set E2} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    (hUp : (Real.sqrt 2 + 1) * Real.exp (Real.sqrt 2) / 2 <
      kF2 N (volume.real Λ) ^ 2 / (B * Real.exp α))
    (hDown : (Real.sqrt 2 + 1) * Real.exp (Real.sqrt 2) / 2 <
      kF2 M (volume.real Λ) ^ 2 / (B * Real.exp α)) :
    0 < dirichletEnergy2 S Λ N M α := by
  have hB := S.B_pos
  have hvol := vol_pos_E2 hopen hbd hne
  set Eb := B * Real.exp α
  have hEb : 0 < Eb := mul_pos hB (Real.exp_pos α)
  set r : ℝ := Real.sqrt 2
  have hr_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_gt1 : 1 < r := by rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set lam : ℝ := (1 / 2) * Eb * Real.exp r
  set κ : ℝ := Real.sqrt (r * lam)
  have hlam : 0 < lam := by positivity
  have hκ_sq : κ ^ 2 = r * lam := Real.sq_sqrt (by positivity)
  have hlog : Real.log (2 * lam / Eb) = r := by
    have hq : 2 * lam / Eb = Real.exp r := by dsimp only [lam]; field_simp [ne_of_gt hEb]
    rw [hq, Real.log_exp]
  have hcond : 0 ≤ (1 / 2) *
      (Real.log (2 * lam / Eb) - κ ^ 2 / lam +
       Real.log (2 * lam / Eb) - κ ^ 2 / lam) := by
    rw [hlog, hκ_sq, mul_div_cancel_right₀ _ (ne_of_gt hlam)]; norm_num
  have hpar := thm_2d_parametric S hN hM α hopen hbd hne (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hlam hlam hcond
  have hspecies : ∀ {K : ℕ}, 1 ≤ K →
      (Real.sqrt 2 + 1) * Real.exp (Real.sqrt 2) / 2 < kF2 K (volume.real Λ) ^ 2 / Eb →
      0 < (K : ℝ) * (κ ^ 2 - lam) - (volume.real Λ / (8 * Real.pi)) * κ ^ 4 := by
    intro K hK hKgt
    have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK
    have hkK := kF2_pos_mb hK hvol
    have hvol_kK := vol_mul_kF2_pow_four K hvol
    have hκ4 : κ ^ 4 = r ^ 2 * lam ^ 2 := by
      calc κ ^ 4 = (κ ^ 2) ^ 2 := by ring
        _ = (r * lam) ^ 2 := by rw [hκ_sq]
        _ = r ^ 2 * lam ^ 2 := by ring
    have hrew : (K : ℝ) * (κ ^ 2 - lam) - (volume.real Λ / (8 * Real.pi)) * κ ^ 4 =
        (K : ℝ) * lam * ((r - 1) - r ^ 2 * lam / (2 * kF2 K (volume.real Λ) ^ 2)) := by
      have h4 : (volume.real Λ / (8 * Real.pi)) * κ ^ 4 =
          ((volume.real Λ / (8 * Real.pi)) * kF2 K (volume.real Λ) ^ 4) *
            (κ ^ 4 / kF2 K (volume.real Λ) ^ 4) := by
        field_simp [ne_of_gt hkK]
      rw [h4, hvol_kK, hκ_sq, hκ4]
      field_simp [ne_of_gt hkK]
    rw [hrew]
    have hpos_brack : 0 < (r - 1) - r ^ 2 * lam / (2 * kF2 K (volume.real Λ) ^ 2) := by
      have h1 : r ^ 2 * lam / (2 * kF2 K (volume.real Λ) ^ 2) =
          (Real.exp r / 2) / (kF2 K (volume.real Λ) ^ 2 / Eb) := by
        rw [hr_sq]; dsimp only [lam]; field_simp [ne_of_gt hEb, ne_of_gt hkK]
      rw [h1]
      have hprod : Real.exp r / 2 < (r - 1) * (kF2 K (volume.real Λ) ^ 2 / Eb) := by
        have hmul := mul_lt_mul_of_pos_left hKgt (sub_pos.mpr hr_gt1)
        have hdiff_sq : (r - 1) * ((r + 1) * Real.exp r / 2) = Real.exp r / 2 := by
          have : (r - 1) * (r + 1) = 1 := by nlinarith [hr_sq]
          calc (r - 1) * ((r + 1) * Real.exp r / 2) = ((r - 1) * (r + 1)) * (Real.exp r / 2) := by ring
            _ = Real.exp r / 2 := by rw [this, one_mul]
        linarith
      have hdiv : (Real.exp r / 2) / (kF2 K (volume.real Λ) ^ 2 / Eb) < r - 1 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    positivity
  have hcUp := hspecies hN hUp
  have hcDown := hspecies hM hDown
  linarith

end BertschFermiGas
