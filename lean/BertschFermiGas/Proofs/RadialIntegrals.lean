-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BertschFermiGas.Defs
public import BertschFermiGas.Proofs.PhiAndTStar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Exact 3D and 2D Radial Integrals (Lemma 4.1 cutoff integrals, Lemma 4.2(i)–(ii), Eq. (4.12))

Unconditional Mathlib evaluations of the 3D and 2D Lebesgue integrals over `E3` and `E2`:
1. Spherical/polar integration formulas `integral_radial_E3`, `integral_radial_E2`.
2. Cutoff Berezin--Li--Yau integrals:
   - `(1/(2π)³) ∫_{ℝ³} (κ² - min(|p|², κ²)) = κ⁵ / (15π²)`
   - `(1/(2π)²) ∫_{ℝ²} (κ² - min(|p|², κ²)) = κ⁴ / (8π)`
3. Exact closed-form evaluation of `J3 κ lam` (Lemma 4.2(i)) in all 4 regimes:
   `0 < lam < κ²`, `lam > κ²`, `lam = κ²`, `κ = 0`.
4. Shift monotonicity `J3 κ (lam0 + μ) ≥ J3 κ lam0 + (√(lam0 + μ) - √lam0) / (8π)` for
   `κ ≥ 0`, `lam0 > 0`, `μ ≥ 0` (Lemma 4.2(ii)).
5. Exact 2D UV-logarithm cancellation `J2 B κ lam = (1/(8π)) (log (2 lam / B) - κ² / lam)`
   for `B > 0`, `κ ≥ 0`, `lam > 0` (Eq. (4.12)).
6. Bathtub integrals on momentum balls `{p | ‖p‖ ≤ R}` in 3D and 2D.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace BertschFermiGas

private lemma volume_real_ball_E3_one :
    volume.real (Metric.ball (0 : E3) 1) = 4 * Real.pi / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma volume_real_ball_E2_one :
    volume.real (Metric.ball (0 : E2) 1) = Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
  simp [ENNReal.toReal_ofReal (le_of_lt Real.pi_pos)]

theorem integral_radial_E3 (f : ℝ → ℝ) :
    (∫ p : E3, f ‖p‖) = 4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r := by
  have h := MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure E3)) f
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [h, hdim, volume_real_ball_E3_one]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

theorem integrable_radial_E3_iff (f : ℝ → ℝ) :
    Integrable (fun p : E3 => f ‖p‖) ↔
      IntegrableOn (fun r : ℝ => r ^ 2 * f r) (Set.Ioi (0 : ℝ)) := by
  have h := MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure E3)) (f := f)
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  simpa [hdim, smul_eq_mul] using h

theorem integral_radial_E2 (f : ℝ → ℝ) :
    (∫ p : E2, f ‖p‖) = 2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r * f r := by
  have h := MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure E2)) f
  have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
  rw [h, hdim, volume_real_ball_E2_one]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem integrable_radial_E2_iff (f : ℝ → ℝ) :
    Integrable (fun p : E2 => f ‖p‖) ↔
      IntegrableOn (fun r : ℝ => r * f r) (Set.Ioi (0 : ℝ)) := by
  have h := MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure E2)) (f := f)
  have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
  simpa [hdim, smul_eq_mul, pow_one] using h

private lemma integral_Ioi_indicator_Iic {κ : ℝ} (hκ : 0 ≤ κ) (g : ℝ → ℝ) :
    (∫ r in Set.Ioi (0 : ℝ), if r ≤ κ then g r else 0) = ∫ r in (0 : ℝ)..κ, g r := by
  have hrew : (fun r : ℝ => if r ≤ κ then g r else 0) = (Set.Iic κ).indicator g := by
    ext r; simp [Set.indicator]
  rw [hrew, MeasureTheory.setIntegral_indicator measurableSet_Iic,
      Set.Ioi_inter_Iic, intervalIntegral.integral_of_le hκ]

private lemma integrableOn_Ioi_indicator_Iic {κ : ℝ} (_hκ : 0 ≤ κ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 κ)) :
    IntegrableOn (fun r : ℝ => if r ≤ κ then g r else 0) (Set.Ioi (0 : ℝ)) := by
  have hrew : (fun r : ℝ => if r ≤ κ then g r else 0) = (Set.Iic κ).indicator g := by
    ext r; simp [Set.indicator]
  rw [hrew, MeasureTheory.integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,
      Set.inter_comm, Set.Ioi_inter_Iic]
  exact (hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

theorem admissible_cutoff3 {κ : ℝ} (hκ : 0 ≤ κ) :
    AdmissibleSplitting3 (cutoff3 κ) (κ ^ 2) := by
  refine ⟨⟨?_, ?_, sq_nonneg κ, ?_⟩, ?_⟩
  · unfold cutoff3; fun_prop
  · intro p; simp [cutoff3]
  · intro p
    unfold cutoff3
    exact ⟨le_min (sq_nonneg ‖p‖) (sq_nonneg κ), min_le_left _ _, min_le_right _ _⟩
  · have heq : (fun p : E3 => κ ^ 2 - cutoff3 κ p) =
        fun p : E3 => (fun r : ℝ => if r ≤ κ then κ ^ 2 - r ^ 2 else 0) ‖p‖ := by
      ext p
      unfold cutoff3
      by_cases h : ‖p‖ ≤ κ
      · have hsq : ‖p‖ ^ 2 ≤ κ ^ 2 := by nlinarith [norm_nonneg p]
        simp [h, min_eq_left hsq]
      · have hsq : κ ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
        simp [h, min_eq_right hsq]
    rw [heq, integrable_radial_E3_iff (fun r : ℝ => if r ≤ κ then κ ^ 2 - r ^ 2 else 0)]
    have hmul : (fun r : ℝ => r ^ 2 * (if r ≤ κ then κ ^ 2 - r ^ 2 else 0)) =
        fun r : ℝ => if r ≤ κ then r ^ 2 * (κ ^ 2 - r ^ 2) else 0 := by
      ext r; split_ifs <;> ring
    rw [hmul]
    exact integrableOn_Ioi_indicator_Iic hκ (by fun_prop)

theorem admissible_cutoff2 {κ : ℝ} (hκ : 0 ≤ κ) :
    AdmissibleSplitting2 (cutoff2 κ) (κ ^ 2) := by
  refine ⟨⟨?_, ?_, sq_nonneg κ, ?_⟩, ?_⟩
  · unfold cutoff2; fun_prop
  · intro p; simp [cutoff2]
  · intro p
    unfold cutoff2
    exact ⟨le_min (sq_nonneg ‖p‖) (sq_nonneg κ), min_le_left _ _, min_le_right _ _⟩
  · have heq : (fun p : E2 => κ ^ 2 - cutoff2 κ p) =
        fun p : E2 => (fun r : ℝ => if r ≤ κ then κ ^ 2 - r ^ 2 else 0) ‖p‖ := by
      ext p
      unfold cutoff2
      by_cases h : ‖p‖ ≤ κ
      · have hsq : ‖p‖ ^ 2 ≤ κ ^ 2 := by nlinarith [norm_nonneg p]
        simp [h, min_eq_left hsq]
      · have hsq : κ ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
        simp [h, min_eq_right hsq]
    rw [heq, integrable_radial_E2_iff (fun r : ℝ => if r ≤ κ then κ ^ 2 - r ^ 2 else 0)]
    have hmul : (fun r : ℝ => r * (if r ≤ κ then κ ^ 2 - r ^ 2 else 0)) =
        fun r : ℝ => if r ≤ κ then r * (κ ^ 2 - r ^ 2) else 0 := by
      ext r; split_ifs <;> ring
    rw [hmul]
    exact integrableOn_Ioi_indicator_Iic hκ (by fun_prop)

theorem integral_cutoff3_eq {κ : ℝ} (hκ : 0 ≤ κ) :
    (1 / (2 * Real.pi) ^ 3) * ∫ p : E3, (κ ^ 2 - cutoff3 κ p) =
      κ ^ 5 / (15 * Real.pi ^ 2) := by
  have heq : (fun p : E3 => κ ^ 2 - cutoff3 κ p) =
      fun p : E3 => (fun r : ℝ => if r ≤ κ then κ ^ 2 - r ^ 2 else 0) ‖p‖ := by
    ext p
    unfold cutoff3
    by_cases h : ‖p‖ ≤ κ
    · have hsq : ‖p‖ ^ 2 ≤ κ ^ 2 := by nlinarith [norm_nonneg p]
      simp [h, min_eq_left hsq]
    · have hsq : κ ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
      simp [h, min_eq_right hsq]
  rw [heq, integral_radial_E3 (fun r : ℝ => if r ≤ κ then κ ^ 2 - r ^ 2 else 0)]
  have hmul : (fun r : ℝ => r ^ 2 * (if r ≤ κ then κ ^ 2 - r ^ 2 else 0)) =
      fun r : ℝ => if r ≤ κ then r ^ 2 * (κ ^ 2 - r ^ 2) else 0 := by
    ext r; split_ifs <;> ring
  rw [hmul, integral_Ioi_indicator_Iic hκ]
  have hint : (∫ r in (0 : ℝ)..κ, r ^ 2 * (κ ^ 2 - r ^ 2)) = 2 * κ ^ 5 / 15 := by
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) κ,
        HasDerivAt (fun r : ℝ => κ ^ 2 * r ^ 3 / 3 - r ^ 5 / 5) (x ^ 2 * (κ ^ 2 - x ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun r : ℝ => κ ^ 2 * r ^ 3 / 3) (κ ^ 2 * (3 * x ^ 2) / 3) x := by
        simpa using ((hasDerivAt_pow 3 x).const_mul (κ ^ 2)).div_const 3
      have h2 : HasDerivAt (fun r : ℝ => r ^ 5 / 5) (5 * x ^ 4 / 5) x := by
        simpa using (hasDerivAt_pow 5 x).div_const 5
      exact (h1.sub h2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous (fun r : ℝ => r ^ 2 * (κ ^ 2 - r ^ 2))).intervalIntegrable 0 κ)]
    ring
  rw [hint]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

theorem integral_cutoff2_eq {κ : ℝ} (hκ : 0 ≤ κ) :
    (1 / (2 * Real.pi) ^ 2) * ∫ p : E2, (κ ^ 2 - cutoff2 κ p) =
      κ ^ 4 / (8 * Real.pi) := by
  have heq : (fun p : E2 => κ ^ 2 - cutoff2 κ p) =
      fun p : E2 => (fun r : ℝ => if r ≤ κ then κ ^ 2 - r ^ 2 else 0) ‖p‖ := by
    ext p
    unfold cutoff2
    by_cases h : ‖p‖ ≤ κ
    · have hsq : ‖p‖ ^ 2 ≤ κ ^ 2 := by nlinarith [norm_nonneg p]
      simp [h, min_eq_left hsq]
    · have hsq : κ ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
      simp [h, min_eq_right hsq]
  rw [heq, integral_radial_E2 (fun r : ℝ => if r ≤ κ then κ ^ 2 - r ^ 2 else 0)]
  have hmul : (fun r : ℝ => r * (if r ≤ κ then κ ^ 2 - r ^ 2 else 0)) =
      fun r : ℝ => if r ≤ κ then r * (κ ^ 2 - r ^ 2) else 0 := by
    ext r; split_ifs <;> ring
  rw [hmul, integral_Ioi_indicator_Iic hκ]
  have hint : (∫ r in (0 : ℝ)..κ, r * (κ ^ 2 - r ^ 2)) = κ ^ 4 / 4 := by
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) κ,
        HasDerivAt (fun r : ℝ => κ ^ 2 * r ^ 2 / 2 - r ^ 4 / 4) (x * (κ ^ 2 - x ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun r : ℝ => κ ^ 2 * r ^ 2 / 2) (κ ^ 2 * (2 * x) / 2) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul (κ ^ 2)).div_const 2
      have h2 : HasDerivAt (fun r : ℝ => r ^ 4 / 4) (4 * x ^ 3 / 4) x := by
        simpa using (hasDerivAt_pow 4 x).div_const 4
      exact (h1.sub h2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous (fun r : ℝ => r * (κ ^ 2 - r ^ 2))).intervalIntegrable 0 κ)]
    ring
  rw [hint]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

private lemma integrableOn_inv_sq_Ioi {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Set.Ioi R) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) hR

private lemma integrableOn_inv_cube_Ioi {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => r ^ (-3 : ℝ)) (Set.Ioi R) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) hR

theorem integrable_J3Gen_integrand {h : E3 → ℝ} {η lam : ℝ}
    (hh : BoundedSplitting3 h η) (hlam : 0 < lam) :
    Integrable (fun p : E3 => 1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - h p + lam)) volume := by
  rcases hh with ⟨hm, _, hη, hbd⟩
  set R : ℝ := max 1 (Real.sqrt (2 * η))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  set dom : ℝ → ℝ := fun r =>
    if r ≤ R then 1 / r ^ 2 + 1 / lam else 2 * (lam + η) / r ^ 4
  have hdom_int : Integrable (fun p : E3 => dom ‖p‖) := by
    rw [integrable_radial_E3_iff]
    have hsplit : IntegrableOn (fun r : ℝ => r ^ 2 * dom r) (Set.Ioc 0 R ∪ Set.Ioi R) := by
      refine IntegrableOn.union ?_ ?_
      · have hcongr : Set.EqOn (fun r : ℝ => r ^ 2 * dom r)
            (fun r : ℝ => 1 + r ^ 2 / lam) (Set.Ioc 0 R) := by
          intro r hr
          simp only [dom, hr.2, ↓reduceIte]
          have hr0 : r ≠ 0 := ne_of_gt hr.1
          field_simp [hr0]
        refine (IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioc)
        exact ((by fun_prop : ContinuousOn (fun r : ℝ => 1 + r ^ 2 / lam) (Set.Icc 0 R)).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      · have hcongr : Set.EqOn (fun r : ℝ => r ^ 2 * dom r)
            (fun r : ℝ => (2 * (lam + η)) * r ^ (-2 : ℝ)) (Set.Ioi R) := by
          intro r hr
          have hnot : ¬ r ≤ R := not_le.mpr hr
          simp only [dom, hnot, ↓reduceIte]
          have hrpos : 0 < r := lt_trans hR0 hr
          rw [Real.rpow_neg (le_of_lt hrpos)]
          norm_cast
          field_simp [ne_of_gt hrpos]
        refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioi
        exact (integrableOn_inv_sq_Ioi hR0).const_mul (2 * (lam + η))
    have hunion : Set.Ioc (0 : ℝ) R ∪ Set.Ioi R = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hR0)
    rwa [hunion] at hsplit
  refine hdom_int.mono' ?_ ?_
  · exact (by fun_prop : Measurable (fun p : E3 => 1 / ‖p‖ ^ 2)).sub
      ((by fun_prop : Measurable (fun p : E3 => 1 : E3 → ℝ)).div
        (((by fun_prop : Measurable (fun p : E3 => ‖p‖ ^ 2)).sub hm).add measurable_const))
      |>.aestronglyMeasurable
  · filter_upwards with p
    rcases hbd p with ⟨h0, hle_p, hle_η⟩
    have hden_pos : 0 < ‖p‖ ^ 2 - h p + lam := by linarith
    rw [Real.norm_eq_abs]
    by_cases hpR : ‖p‖ ≤ R
    · simp only [dom, hpR, ↓reduceIte]
      have h1 : 0 ≤ 1 / ‖p‖ ^ 2 := by positivity
      have h2 : 0 ≤ 1 / (‖p‖ ^ 2 - h p + lam) := by positivity
      have h3 : 1 / (‖p‖ ^ 2 - h p + lam) ≤ 1 / lam := by
        rw [one_div_le_one_div hden_pos hlam]; linarith
      rw [abs_le]
      constructor <;> linarith
    · push Not at hpR
      simp only [dom, not_le.mpr hpR, ↓reduceIte]
      have hp0 : 0 < ‖p‖ := lt_trans hR0 hpR
      have hp2_ge : 2 * η ≤ ‖p‖ ^ 2 := by
        have hsq : Real.sqrt (2 * η) ≤ ‖p‖ := le_trans (le_max_right _ _) (le_of_lt hpR)
        calc 2 * η = (Real.sqrt (2 * η)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
          _ ≤ ‖p‖ ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * η)]
      have hden_half : ‖p‖ ^ 2 / 2 ≤ ‖p‖ ^ 2 - h p + lam := by linarith
      have hdiff : 1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - h p + lam) =
          (lam - h p) / (‖p‖ ^ 2 * (‖p‖ ^ 2 - h p + lam)) := by
        field_simp [ne_of_gt hp0, ne_of_gt hden_pos]
        ring
      rw [hdiff, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hp0) hden_pos)]
      have hnum : |lam - h p| ≤ lam + η := by
        rw [abs_le]; constructor <;> linarith
      have hden_prod : ‖p‖ ^ 4 / 2 ≤ ‖p‖ ^ 2 * (‖p‖ ^ 2 - h p + lam) := by
        have : 0 < ‖p‖ ^ 2 := sq_pos_of_pos hp0
        nlinarith
      calc |lam - h p| / (‖p‖ ^ 2 * (‖p‖ ^ 2 - h p + lam))
          ≤ (lam + η) / (‖p‖ ^ 2 * (‖p‖ ^ 2 - h p + lam)) :=
            div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos (sq_pos_of_pos hp0) hden_pos))
        _ ≤ (lam + η) / (‖p‖ ^ 4 / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hden_prod
        _ = 2 * (lam + η) / ‖p‖ ^ 4 := by ring

theorem integrable_J2Gen_integrand {B : ℝ} (hB : 0 < B) {h : E2 → ℝ} {η lam : ℝ}
    (hh : BoundedSplitting2 h η) (hlam : 0 < lam) :
    Integrable (fun p : E2 => 1 / (‖p‖ ^ 2 + B / 2) - 1 / (‖p‖ ^ 2 - h p + lam)) volume := by
  rcases hh with ⟨hm, _, hη, hbd⟩
  set R : ℝ := max 1 (Real.sqrt (2 * η))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  set dom : ℝ → ℝ := fun r =>
    if r ≤ R then 2 / B + 1 / lam else 2 * (lam + η + B / 2) / r ^ 4
  have hdom_int : Integrable (fun p : E2 => dom ‖p‖) := by
    rw [integrable_radial_E2_iff]
    have hsplit : IntegrableOn (fun r : ℝ => r * dom r) (Set.Ioc 0 R ∪ Set.Ioi R) := by
      refine IntegrableOn.union ?_ ?_
      · have hcongr : Set.EqOn (fun r : ℝ => r * dom r)
            (fun r : ℝ => r * (2 / B + 1 / lam)) (Set.Ioc 0 R) := by
          intro r hr
          simp only [dom, hr.2, ↓reduceIte]
        refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioc
        exact ((by fun_prop : ContinuousOn (fun r : ℝ => r * (2 / B + 1 / lam)) (Set.Icc 0 R)).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      · have hcongr : Set.EqOn (fun r : ℝ => r * dom r)
            (fun r : ℝ => (2 * (lam + η + B / 2)) * r ^ (-3 : ℝ)) (Set.Ioi R) := by
          intro r hr
          have hnot : ¬ r ≤ R := not_le.mpr hr
          simp only [dom, hnot, ↓reduceIte]
          have hrpos : 0 < r := lt_trans hR0 hr
          rw [Real.rpow_neg (le_of_lt hrpos)]
          norm_cast
          field_simp [ne_of_gt hrpos]
        refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioi
        exact (integrableOn_inv_cube_Ioi hR0).const_mul (2 * (lam + η + B / 2))
    have hunion : Set.Ioc (0 : ℝ) R ∪ Set.Ioi R = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hR0)
    rwa [hunion] at hsplit
  refine hdom_int.mono' ?_ ?_
  · exact (by fun_prop : Measurable (fun p : E2 => 1 / (‖p‖ ^ 2 + B / 2))).sub
      ((by fun_prop : Measurable (fun p : E2 => 1 : E2 → ℝ)).div
        (((by fun_prop : Measurable (fun p : E2 => ‖p‖ ^ 2)).sub hm).add measurable_const))
      |>.aestronglyMeasurable
  · filter_upwards with p
    rcases hbd p with ⟨h0, hle_p, hle_η⟩
    have hden1 : 0 < ‖p‖ ^ 2 + B / 2 := by positivity
    have hden2 : 0 < ‖p‖ ^ 2 - h p + lam := by linarith
    rw [Real.norm_eq_abs]
    by_cases hpR : ‖p‖ ≤ R
    · simp only [dom, hpR, ↓reduceIte]
      have h1 : 0 ≤ 1 / (‖p‖ ^ 2 + B / 2) := by positivity
      have h1b : 1 / (‖p‖ ^ 2 + B / 2) ≤ 2 / B := by
        rw [div_le_div_iff₀ hden1 hB]; nlinarith [sq_nonneg ‖p‖]
      have h2 : 0 ≤ 1 / (‖p‖ ^ 2 - h p + lam) := by positivity
      have h2b : 1 / (‖p‖ ^ 2 - h p + lam) ≤ 1 / lam := by
        rw [one_div_le_one_div hden2 hlam]; linarith
      rw [abs_le]
      constructor <;> linarith
    · push Not at hpR
      simp only [dom, not_le.mpr hpR, ↓reduceIte]
      have hp0 : 0 < ‖p‖ := lt_trans hR0 hpR
      have hp2_ge : 2 * η ≤ ‖p‖ ^ 2 := by
        have hsq : Real.sqrt (2 * η) ≤ ‖p‖ := le_trans (le_max_right _ _) (le_of_lt hpR)
        calc 2 * η = (Real.sqrt (2 * η)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
          _ ≤ ‖p‖ ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * η)]
      have hden_half : ‖p‖ ^ 2 / 2 ≤ ‖p‖ ^ 2 - h p + lam := by linarith
      have hdiff : 1 / (‖p‖ ^ 2 + B / 2) - 1 / (‖p‖ ^ 2 - h p + lam) =
          (lam - h p - B / 2) / ((‖p‖ ^ 2 + B / 2) * (‖p‖ ^ 2 - h p + lam)) := by
        field_simp [ne_of_gt hden1, ne_of_gt hden2]
        ring
      rw [hdiff, abs_div, abs_of_pos (mul_pos hden1 hden2)]
      have hnum : |lam - h p - B / 2| ≤ lam + η + B / 2 := by
        rw [abs_le]; constructor <;> linarith
      have hden_prod : ‖p‖ ^ 4 / 2 ≤ (‖p‖ ^ 2 + B / 2) * (‖p‖ ^ 2 - h p + lam) := by
        have : 0 < ‖p‖ ^ 2 := sq_pos_of_pos hp0
        nlinarith
      calc |lam - h p - B / 2| / ((‖p‖ ^ 2 + B / 2) * (‖p‖ ^ 2 - h p + lam))
          ≤ (lam + η + B / 2) / ((‖p‖ ^ 2 + B / 2) * (‖p‖ ^ 2 - h p + lam)) :=
            div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hden1 hden2))
        _ ≤ (lam + η + B / 2) / (‖p‖ ^ 4 / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hden_prod
        _ = 2 * (lam + η + B / 2) / ‖p‖ ^ 4 := by ring

private lemma J3_radial_split {κ lam : ℝ} (hκ : 0 ≤ κ) (hlam : 0 < lam) :
    J3 κ lam =
      (1 / (4 * Real.pi ^ 2)) *
        ((κ - κ ^ 3 / (3 * lam)) +
          ∫ r in Set.Ioi κ, (lam - κ ^ 2) / (r ^ 2 + (lam - κ ^ 2))) := by
  unfold J3 J3Gen
  have hint : Integrable (fun p : E3 => 1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - cutoff3 κ p + lam)) volume :=
    integrable_J3Gen_integrand (admissible_cutoff3 hκ).1 hlam
  have hrad_eq : (fun p : E3 => 1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - cutoff3 κ p + lam)) =
      fun p : E3 => (fun r : ℝ => 1 / r ^ 2 - 1 / (r ^ 2 - min (r ^ 2) (κ ^ 2) + lam)) ‖p‖ := by
    ext p; simp [cutoff3]
  rw [hrad_eq] at hint ⊢
  rw [integrable_radial_E3_iff (fun r : ℝ => 1 / r ^ 2 - 1 / (r ^ 2 - min (r ^ 2) (κ ^ 2) + lam))] at hint
  rw [integral_radial_E3 (fun r : ℝ => 1 / r ^ 2 - 1 / (r ^ 2 - min (r ^ 2) (κ ^ 2) + lam))]
  have hconst : (1 / 2) * (1 / (2 * Real.pi) ^ 3) * (4 * Real.pi) = 1 / (4 * Real.pi ^ 2) := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]; ring
  rw [← mul_assoc, hconst]
  congr 1
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 κ ∪ Set.Ioi κ :=
    (Set.Ioc_union_Ioi_eq_Ioi hκ).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) κ) (Set.Ioi κ) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    have h1 : x ≤ κ := hx1.2
    have h2 : κ < x := hx2
    linarith
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self)
    (hint.mono_set (Set.Ioi_subset_Ioi hκ))]
  congr 1
  · have hcongr : Set.EqOn
        (fun r : ℝ => r ^ 2 * (1 / r ^ 2 - 1 / (r ^ 2 - min (r ^ 2) (κ ^ 2) + lam)))
        (fun r : ℝ => 1 - r ^ 2 / lam) (Set.Ioc 0 κ) := by
      intro r hr
      dsimp only
      have hr0 : r ≠ 0 := ne_of_gt hr.1
      have hmin : min (r ^ 2) (κ ^ 2) = r ^ 2 := min_eq_left (by nlinarith [hr.1, hr.2])
      rw [hmin]
      field_simp [hr0, ne_of_gt hlam]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le hκ]
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) κ,
        HasDerivAt (fun r : ℝ => r - r ^ 3 / (3 * lam)) (1 - x ^ 2 / lam) x := by
      intro x _
      have h1 : HasDerivAt (fun r : ℝ => r) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun r : ℝ => r ^ 3 / (3 * lam)) (3 * x ^ 2 / (3 * lam)) x := by
        simpa using (hasDerivAt_pow 3 x).div_const (3 * lam)
      exact (h1.sub h2).congr_deriv (by field_simp [ne_of_gt hlam])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous (fun r : ℝ => 1 - r ^ 2 / lam)).intervalIntegrable 0 κ)]
    ring
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
    intro r hr
    dsimp only
    have hr' : κ < r := hr
    have hrpos : 0 < r := lt_of_le_of_lt hκ hr'
    have hr0 : r ≠ 0 := ne_of_gt hrpos
    have hmin : min (r ^ 2) (κ ^ 2) = κ ^ 2 := min_eq_right (by nlinarith)
    have hden : r ^ 2 + (lam - κ ^ 2) ≠ 0 := by nlinarith
    rw [hmin]
    have hrew : r ^ 2 - κ ^ 2 + lam = r ^ 2 + (lam - κ ^ 2) := by ring
    rw [hrew]
    field_simp [hr0, hden]
    ring

theorem J3_exact_sub {κ lam : ℝ} (hκ : 0 < κ) (hlam0 : 0 < lam) (hlam : lam < κ ^ 2) :
    J3 κ lam = (κ / (4 * Real.pi ^ 2)) * (1 - Phi (Real.sqrt (1 - lam / κ ^ 2))) := by
  rw [J3_radial_split (le_of_lt hκ) hlam0]
  set c : ℝ := Real.sqrt (κ ^ 2 - lam)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = κ ^ 2 - lam := Real.sq_sqrt (by linarith)
  have hc_lt_κ : c < κ := by
    rw [Real.sqrt_lt' hκ]; linarith
  have htail : (∫ r in Set.Ioi κ, (lam - κ ^ 2) / (r ^ 2 + (lam - κ ^ 2))) =
      -(c / 2) * Real.log ((κ + c) / (κ - c)) := by
    have hF : ∀ r ∈ Set.Ici κ,
        HasDerivAt (fun x : ℝ => (c / 2) * Real.log ((x + c) / (x - c)))
          ((lam - κ ^ 2) / (r ^ 2 + (lam - κ ^ 2))) r := by
      intro r hr
      have hrmc : 0 < r - c := by linarith [Set.mem_Ici.mp hr]
      have hrpc : 0 < r + c := by linarith [Set.mem_Ici.mp hr]
      have hq : (r + c) / (r - c) ≠ 0 := div_ne_zero (ne_of_gt hrpc) (ne_of_gt hrmc)
      have hd1 : HasDerivAt (fun x : ℝ => x + c) 1 r := by simpa using (hasDerivAt_id r).add_const c
      have hd2 : HasDerivAt (fun x : ℝ => x - c) 1 r := by simpa using (hasDerivAt_id r).sub_const c
      have hdq := (hd1.div hd2 (ne_of_gt hrmc)).log hq
      refine (hdq.const_mul (c / 2)).congr_deriv ?_
      dsimp only [Pi.div_apply]
      have hden : r ^ 2 + (lam - κ ^ 2) = (r - c) * (r + c) := by nlinarith [hc_sq]
      rw [hden]
      field_simp [ne_of_gt hrmc, ne_of_gt hrpc]
      nlinarith [hc_sq]
    have htend : Tendsto (fun x : ℝ => (c / 2) * Real.log ((x + c) / (x - c))) atTop (𝓝 0) := by
      have hq : Tendsto (fun x : ℝ => (x + c) / (x - c)) atTop (𝓝 1) := by
        have hrew : ∀ᶠ x : ℝ in atTop, (x + c) / (x - c) = 1 + 2 * c / (x - c) := by
          filter_upwards [Filter.eventually_gt_atTop c] with x hx
          field_simp [ne_of_gt (sub_pos.mpr hx)]; ring
        rw [Filter.tendsto_congr' hrew]
        have hsub : Tendsto (fun x : ℝ => x - c) atTop atTop :=
          Filter.tendsto_atTop_add_const_right atTop (-c) tendsto_id
        have hdiv : Tendsto (fun x : ℝ => 2 * c / (x - c)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hsub
        simpa using tendsto_const_nhds.add hdiv
      have hlog : Tendsto (fun x : ℝ => Real.log ((x + c) / (x - c))) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hq
      simpa using hlog.const_mul (c / 2)
    have hint : IntegrableOn (fun r : ℝ => (lam - κ ^ 2) / (r ^ 2 + (lam - κ ^ 2))) (Set.Ioi κ) := by
      have hdom : IntegrableOn (fun r : ℝ => (κ ^ 2 - lam) / lam * (κ ^ 2 * r ^ (-2 : ℝ))) (Set.Ioi κ) :=
        ((integrableOn_inv_sq_Ioi hκ).const_mul (κ ^ 2)).const_mul ((κ ^ 2 - lam) / lam)
      refine hdom.mono' ?_ ?_
      · have hcont : ContinuousOn (fun r : ℝ => (lam - κ ^ 2) / (r ^ 2 + (lam - κ ^ 2))) (Set.Ioi κ) :=
          continuousOn_const.div (by fun_prop) (fun r hr => ne_of_gt (by
            have hr' : κ < r := hr
            nlinarith))
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr' : κ < r := hr
        have hrpos : 0 < r := lt_trans hκ hr'
        have hden_pos : 0 < r ^ 2 + (lam - κ ^ 2) := by nlinarith
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, abs_of_neg (by linarith)]
        have hratio : r ^ 2 * lam ≤ κ ^ 2 * (r ^ 2 + (lam - κ ^ 2)) := by
          have hsq : κ ^ 2 ≤ r ^ 2 := by nlinarith
          have : (κ ^ 2 - lam) * κ ^ 2 ≤ (κ ^ 2 - lam) * r ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by linarith)
          linarith
        rw [Real.rpow_neg (le_of_lt hrpos)]
        norm_cast
        rw [show -(lam - κ ^ 2) = κ ^ 2 - lam by ring]
        have hrew : (κ ^ 2 - lam) / lam * (κ ^ 2 * (r ^ 2)⁻¹) =
            (κ ^ 2 - lam) * κ ^ 2 / (lam * r ^ 2) := by
          field_simp [ne_of_gt hlam0, ne_of_gt hrpos]
        rw [hrew, div_le_div_iff₀ hden_pos (by positivity)]
        nlinarith [hratio, hlam]
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF hint htend
    linarith
  rw [htail]
  set t : ℝ := Real.sqrt (1 - lam / κ ^ 2)
  have ht_eq : c = κ * t := by
    have h1 : κ ^ 2 - lam = κ ^ 2 * (1 - lam / κ ^ 2) := by
      field_simp [ne_of_gt hκ]
    rw [show c = Real.sqrt (κ ^ 2 - lam) from rfl, h1, Real.sqrt_mul (sq_nonneg κ),
        Real.sqrt_sq (le_of_lt hκ)]
  have ht_sq : 1 - t ^ 2 = lam / κ ^ 2 := by
    have hnn : 0 ≤ 1 - lam / κ ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hκ)]; exact le_of_lt hlam
    rw [show t ^ 2 = 1 - lam / κ ^ 2 from Real.sq_sqrt hnn]; ring
  have hlog_eq : (κ + c) / (κ - c) = (1 + t) / (1 - t) := by
    rw [ht_eq]
    have h1mt : 1 - t ≠ 0 := by
      have : t < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]
        have : 0 < lam / κ ^ 2 := div_pos hlam0 (sq_pos_of_pos hκ)
        linarith
      linarith
    field_simp [ne_of_gt hκ, h1mt]
  unfold Phi
  rw [hlog_eq, ht_eq, ht_sq]
  field_simp [ne_of_gt hκ, ne_of_gt hlam0, ne_of_gt Real.pi_pos]
  ring

theorem J3_exact_sup {κ lam : ℝ} (hκ : 0 ≤ κ) (hlam : κ ^ 2 < lam) :
    J3 κ lam =
      (1 / (4 * Real.pi ^ 2)) *
        (κ - κ ^ 3 / (3 * lam) +
          Real.sqrt (lam - κ ^ 2) *
            (Real.pi / 2 - Real.arctan (κ / Real.sqrt (lam - κ ^ 2)))) := by
  have hlam0 : 0 < lam := lt_of_le_of_lt (sq_nonneg κ) hlam
  rw [J3_radial_split hκ hlam0]
  set b : ℝ := Real.sqrt (lam - κ ^ 2)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_sq : b ^ 2 = lam - κ ^ 2 := Real.sq_sqrt (by linarith)
  have htail : (∫ r in Set.Ioi κ, (lam - κ ^ 2) / (r ^ 2 + (lam - κ ^ 2))) =
      b * (Real.pi / 2 - Real.arctan (κ / b)) := by
    have hF : ∀ r ∈ Set.Ici κ,
        HasDerivAt (fun x : ℝ => b * Real.arctan (x / b))
          ((lam - κ ^ 2) / (r ^ 2 + (lam - κ ^ 2))) r := by
      intro r _
      have hd1 : HasDerivAt (fun x : ℝ => x / b) (1 / b) r := by
        simpa using (hasDerivAt_id r).div_const b
      have hd2 := (hd1.arctan).const_mul b
      refine hd2.congr_deriv ?_
      have hden : r ^ 2 + (lam - κ ^ 2) = r ^ 2 + b ^ 2 := by linarith [hb_sq]
      rw [hden, ← hb_sq]
      have h1 : 1 + (r / b) ^ 2 ≠ 0 := by positivity
      have h2 : r ^ 2 + b ^ 2 ≠ 0 := by positivity
      field_simp [ne_of_gt hb_pos, h1, h2]
      ring
    have htend : Tendsto (fun x : ℝ => b * Real.arctan (x / b)) atTop (𝓝 (b * (Real.pi / 2))) := by
      have hdiv : Tendsto (fun x : ℝ => x / b) atTop atTop :=
        Filter.Tendsto.atTop_div_const hb_pos tendsto_id
      exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv).const_mul b
    have hint : IntegrableOn (fun r : ℝ => (lam - κ ^ 2) / (r ^ 2 + (lam - κ ^ 2))) (Set.Ioi κ) := by
      have hcont : Continuous (fun r : ℝ => (lam - κ ^ 2) / (r ^ 2 + (lam - κ ^ 2))) := by
        refine continuous_const.div (by fun_prop) (fun r => ne_of_gt (by nlinarith [sq_nonneg r]))
      have h1 : IntegrableOn (fun r : ℝ => (lam - κ ^ 2) / (r ^ 2 + (lam - κ ^ 2))) (Set.Ioc κ (κ + 1)) :=
        (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have h2 : IntegrableOn (fun r : ℝ => (lam - κ ^ 2) / (r ^ 2 + (lam - κ ^ 2))) (Set.Ioi (κ + 1)) := by
        have hdom : IntegrableOn (fun r : ℝ => (lam - κ ^ 2) * r ^ (-2 : ℝ)) (Set.Ioi (κ + 1)) :=
          (integrableOn_inv_sq_Ioi (by linarith)).const_mul (lam - κ ^ 2)
        refine hdom.mono' (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hrpos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by positivity))]
        rw [Real.rpow_neg (le_of_lt hrpos)]
        norm_cast
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hrpos) (by linarith)
      have hunion : Set.Ioc κ (κ + 1) ∪ Set.Ioi (κ + 1) = Set.Ioi κ :=
        Set.Ioc_union_Ioi_eq_Ioi (by linarith)
      rw [← hunion]
      exact h1.union h2
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF hint htend
    linarith
  rw [htail]

theorem J3_exact_eq {κ : ℝ} (hκ : 0 < κ) :
    J3 κ (κ ^ 2) = κ / (6 * Real.pi ^ 2) := by
  rw [J3_radial_split (le_of_lt hκ) (sq_pos_of_pos hκ)]
  simp only [sub_self, zero_div, integral_zero, add_zero]
  field_simp [ne_of_gt hκ, ne_of_gt Real.pi_pos]
  ring

theorem J3_exact_zero {lam : ℝ} (hlam : 0 < lam) :
    J3 0 lam = Real.sqrt lam / (8 * Real.pi) := by
  have h := J3_exact_sup (κ := 0) le_rfl (by simpa using hlam)
  rw [h]
  simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero, zero_add,
    Real.arctan_zero, sq, mul_zero]
  field_simp [ne_of_gt Real.pi_pos]
  ring

theorem J3_shift_monotone {κ lam0 μ : ℝ} (hκ : 0 ≤ κ) (hlam0 : 0 < lam0) (hμ : 0 ≤ μ) :
    J3 κ lam0 + (Real.sqrt (lam0 + μ) - Real.sqrt lam0) / (8 * Real.pi) ≤
      J3 κ (lam0 + μ) := by
  have hlam1 : 0 < lam0 + μ := by linarith
  have hdiff_zero : (Real.sqrt (lam0 + μ) - Real.sqrt lam0) / (8 * Real.pi) =
      J3 0 (lam0 + μ) - J3 0 lam0 := by
    rw [J3_exact_zero hlam1, J3_exact_zero hlam0]; ring
  rw [hdiff_zero]
  suffices h : J3 0 (lam0 + μ) - J3 0 lam0 ≤ J3 κ (lam0 + μ) - J3 κ lam0 by linarith
  unfold J3 J3Gen
  have hint_κ1 := integrable_J3Gen_integrand (admissible_cutoff3 hκ).1 hlam1
  have hint_κ0 := integrable_J3Gen_integrand (admissible_cutoff3 hκ).1 hlam0
  have hint_01 := integrable_J3Gen_integrand (admissible_cutoff3 (le_rfl : (0 : ℝ) ≤ 0)).1 hlam1
  have hint_00 := integrable_J3Gen_integrand (admissible_cutoff3 (le_rfl : (0 : ℝ) ≤ 0)).1 hlam0
  rw [← mul_sub, ← mul_sub, ← integral_sub hint_01 hint_00, ← integral_sub hint_κ1 hint_κ0]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono (hint_01.sub hint_00) (hint_κ1.sub hint_κ0) ?_
  intro p
  have h0 : cutoff3 0 p = 0 := by
    unfold cutoff3; simp
  have hκ_nn : 0 ≤ cutoff3 κ p := by
    unfold cutoff3; exact le_min (sq_nonneg ‖p‖) (sq_nonneg κ)
  have hκ_le : cutoff3 κ p ≤ ‖p‖ ^ 2 := by
    unfold cutoff3; exact min_le_left _ _
  simp only [h0, sub_zero]
  have hd0 : 0 < ‖p‖ ^ 2 + lam0 := by positivity
  have hd1 : 0 < ‖p‖ ^ 2 + (lam0 + μ) := by positivity
  have hk0 : 0 < ‖p‖ ^ 2 - cutoff3 κ p + lam0 := by linarith
  have hk1 : 0 < ‖p‖ ^ 2 - cutoff3 κ p + (lam0 + μ) := by linarith
  have hlhs : 1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 + (lam0 + μ)) - (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 + lam0)) =
      μ / ((‖p‖ ^ 2 + lam0) * (‖p‖ ^ 2 + (lam0 + μ))) := by
    field_simp [ne_of_gt hd0, ne_of_gt hd1]; ring
  have hrhs : 1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - cutoff3 κ p + (lam0 + μ)) -
        (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - cutoff3 κ p + lam0)) =
      μ / ((‖p‖ ^ 2 - cutoff3 κ p + lam0) * (‖p‖ ^ 2 - cutoff3 κ p + (lam0 + μ))) := by
    field_simp [ne_of_gt hk0, ne_of_gt hk1]; ring
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_left hμ (mul_pos hk0 hk1)
    (mul_le_mul (by linarith) (by linarith) (le_of_lt hk1) (le_of_lt hd0))

theorem J2_exact {B κ lam : ℝ} (hB : 0 < B) (hκ : 0 ≤ κ) (hlam : 0 < lam) :
    J2 B κ lam = (1 / (8 * Real.pi)) * (Real.log (2 * lam / B) - κ ^ 2 / lam) := by
  unfold J2 J2Gen
  have hint := integrable_J2Gen_integrand hB (admissible_cutoff2 hκ).1 hlam
  have hrad_eq : (fun p : E2 => 1 / (‖p‖ ^ 2 + B / 2) - 1 / (‖p‖ ^ 2 - cutoff2 κ p + lam)) =
      fun p : E2 => (fun r : ℝ => 1 / (r ^ 2 + B / 2) - 1 / (r ^ 2 - min (r ^ 2) (κ ^ 2) + lam)) ‖p‖ := by
    ext p; simp [cutoff2]
  rw [hrad_eq] at hint ⊢
  rw [integrable_radial_E2_iff (fun r : ℝ => 1 / (r ^ 2 + B / 2) - 1 / (r ^ 2 - min (r ^ 2) (κ ^ 2) + lam))] at hint
  rw [integral_radial_E2 (fun r : ℝ => 1 / (r ^ 2 + B / 2) - 1 / (r ^ 2 - min (r ^ 2) (κ ^ 2) + lam))]
  have hconst : (1 / 2) * (1 / (2 * Real.pi) ^ 2) * (2 * Real.pi) = 1 / (4 * Real.pi) := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]; ring
  rw [← mul_assoc, hconst]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 κ ∪ Set.Ioi κ :=
    (Set.Ioc_union_Ioi_eq_Ioi hκ).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) κ) (Set.Ioi κ) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    have h1 : x ≤ κ := hx1.2
    have h2 : κ < x := hx2
    linarith
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self)
    (hint.mono_set (Set.Ioi_subset_Ioi hκ))]
  have hpart1 : (∫ r in Set.Ioc 0 κ,
      r * (1 / (r ^ 2 + B / 2) - 1 / (r ^ 2 - min (r ^ 2) (κ ^ 2) + lam))) =
      (1 / 2) * Real.log (κ ^ 2 + B / 2) - (1 / 2) * Real.log (B / 2) - κ ^ 2 / (2 * lam) := by
    have hcongr : Set.EqOn
        (fun r : ℝ => r * (1 / (r ^ 2 + B / 2) - 1 / (r ^ 2 - min (r ^ 2) (κ ^ 2) + lam)))
        (fun r : ℝ => r / (r ^ 2 + B / 2) - r / lam) (Set.Ioc 0 κ) := by
      intro r hr
      dsimp only
      have hmin : min (r ^ 2) (κ ^ 2) = r ^ 2 := min_eq_left (by nlinarith [hr.1, hr.2])
      rw [hmin]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le hκ]
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) κ,
        HasDerivAt (fun r : ℝ => (1 / 2) * Real.log (r ^ 2 + B / 2) - r ^ 2 / (2 * lam))
          (x / (x ^ 2 + B / 2) - x / lam) x := by
      intro x _
      have hpos : x ^ 2 + B / 2 ≠ 0 := ne_of_gt (by positivity)
      have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + B / 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (B / 2)
      have h1l := (h1.log hpos).const_mul (1 / 2)
      have h2 : HasDerivAt (fun r : ℝ => r ^ 2 / (2 * lam)) (2 * x / (2 * lam)) x := by
        simpa using (hasDerivAt_pow 2 x).div_const (2 * lam)
      exact (h1l.sub h2).congr_deriv (by field_simp [hpos, ne_of_gt hlam])
    have hcont : Continuous (fun r : ℝ => r / (r ^ 2 + B / 2) - r / lam) :=
      (continuous_id.div (by fun_prop) (fun r => ne_of_gt (by positivity))).sub
        (continuous_id.div_const lam)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 κ)]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, zero_div, sub_zero]
    ring
  have hpart2 : (∫ r in Set.Ioi κ,
      r * (1 / (r ^ 2 + B / 2) - 1 / (r ^ 2 - min (r ^ 2) (κ ^ 2) + lam))) =
      (1 / 2) * Real.log (lam / (κ ^ 2 + B / 2)) := by
    have hcongr : Set.EqOn
        (fun r : ℝ => r * (1 / (r ^ 2 + B / 2) - 1 / (r ^ 2 - min (r ^ 2) (κ ^ 2) + lam)))
        (fun r : ℝ => r / (r ^ 2 + B / 2) - r / (r ^ 2 - κ ^ 2 + lam)) (Set.Ioi κ) := by
      intro r hr
      dsimp only
      have hr' : κ < r := hr
      have hmin : min (r ^ 2) (κ ^ 2) = κ ^ 2 := min_eq_right (by nlinarith)
      rw [hmin]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hF : ∀ r ∈ Set.Ici κ,
        HasDerivAt (fun x : ℝ => (1 / 2) * Real.log ((x ^ 2 + B / 2) / (x ^ 2 - κ ^ 2 + lam)))
          (r / (r ^ 2 + B / 2) - r / (r ^ 2 - κ ^ 2 + lam)) r := by
      intro r hr
      have hd1 : 0 < r ^ 2 + B / 2 := by positivity
      have hd2 : 0 < r ^ 2 - κ ^ 2 + lam := by nlinarith [Set.mem_Ici.mp hr, hκ, hlam]
      have hq : (r ^ 2 + B / 2) / (r ^ 2 - κ ^ 2 + lam) ≠ 0 :=
        div_ne_zero (ne_of_gt hd1) (ne_of_gt hd2)
      have ha : HasDerivAt (fun x : ℝ => x ^ 2 + B / 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (B / 2)
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 - κ ^ 2 + lam) (2 * r) r := by
        simpa using ((hasDerivAt_pow 2 r).sub_const (κ ^ 2)).add_const lam
      refine (((ha.div hb (ne_of_gt hd2)).log hq).const_mul (1 / 2)).congr_deriv ?_
      dsimp only [Pi.div_apply]
      field_simp [ne_of_gt hd1, ne_of_gt hd2]
    have htend : Tendsto
        (fun x : ℝ => (1 / 2) * Real.log ((x ^ 2 + B / 2) / (x ^ 2 - κ ^ 2 + lam))) atTop (𝓝 0) := by
      have hq : Tendsto (fun x : ℝ => (x ^ 2 + B / 2) / (x ^ 2 - κ ^ 2 + lam)) atTop (𝓝 1) := by
        have hrew : ∀ᶠ x : ℝ in atTop,
            (x ^ 2 + B / 2) / (x ^ 2 - κ ^ 2 + lam) =
              1 + (B / 2 + κ ^ 2 - lam) / (x ^ 2 - κ ^ 2 + lam) := by
          filter_upwards [Filter.eventually_gt_atTop κ] with x hx
          have hd2 : 0 < x ^ 2 - κ ^ 2 + lam := by nlinarith [hx, hκ, hlam]
          field_simp [ne_of_gt hd2]; ring
        rw [Filter.tendsto_congr' hrew]
        have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        have hden : Tendsto (fun x : ℝ => x ^ 2 - κ ^ 2 + lam) atTop atTop := by
          have : (fun x : ℝ => x ^ 2 - κ ^ 2 + lam) = fun x => x ^ 2 + (-κ ^ 2 + lam) := by
            ext x; ring
          rw [this]
          exact Filter.tendsto_atTop_add_const_right atTop (-κ ^ 2 + lam) hsq
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
      have hmul := hlog.const_mul (1 / 2 : ℝ)
      rwa [Real.log_one, mul_zero] at hmul
    have hint2 : IntegrableOn (fun r : ℝ => r / (r ^ 2 + B / 2) - r / (r ^ 2 - κ ^ 2 + lam)) (Set.Ioi κ) := by
      refine (hint.mono_set (Set.Ioi_subset_Ioi hκ)).congr_fun hcongr measurableSet_Ioi
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF hint2 htend
    have hκ_eq : (κ ^ 2 + B / 2) / (κ ^ 2 - κ ^ 2 + lam) = (κ ^ 2 + B / 2) / lam := by ring
    rw [hκ_eq] at hval
    have hlog_inv : -Real.log ((κ ^ 2 + B / 2) / lam) = Real.log (lam / (κ ^ 2 + B / 2)) := by
      rw [← Real.log_inv, inv_div]
    linarith
  rw [hpart1, hpart2]
  have hlog_comb : Real.log (κ ^ 2 + B / 2) - Real.log (B / 2) + Real.log (lam / (κ ^ 2 + B / 2)) =
      Real.log (2 * lam / B) := by
    have h1 : 0 < κ ^ 2 + B / 2 := by positivity
    have h2 : 0 < B / 2 := by positivity
    rw [Real.log_div (ne_of_gt hlam) (ne_of_gt h1)]
    have h3 : Real.log (2 * lam / B) = Real.log lam - Real.log (B / 2) := by
      rw [show 2 * lam / B = lam / (B / 2) by ring, Real.log_div (ne_of_gt hlam) (ne_of_gt h2)]
    linarith
  calc 1 / (4 * Real.pi) *
        (1 / 2 * Real.log (κ ^ 2 + B / 2) - 1 / 2 * Real.log (B / 2) - κ ^ 2 / (2 * lam) +
          1 / 2 * Real.log (lam / (κ ^ 2 + B / 2)))
      = 1 / (8 * Real.pi) *
        ((Real.log (κ ^ 2 + B / 2) - Real.log (B / 2) + Real.log (lam / (κ ^ 2 + B / 2))) -
          κ ^ 2 / lam) := by ring
    _ = 1 / (8 * Real.pi) * (Real.log (2 * lam / B) - κ ^ 2 / lam) := by rw [hlog_comb]

theorem integral_ball_one_E3 {R : ℝ} (hR : 0 ≤ R) :
    (1 / (2 * Real.pi) ^ 3) * ∫ _p in Metric.closedBall (0 : E3) R, (1 : ℝ) =
      R ^ 3 / (6 * Real.pi ^ 2) := by
  have hset : (∫ _p in Metric.closedBall (0 : E3) R, (1 : ℝ)) =
      ∫ p : E3, (fun r : ℝ => if r ≤ R then (1 : ℝ) else 0) ‖p‖ := by
    rw [← MeasureTheory.integral_indicator measurableSet_closedBall]
    congr 1; ext p; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
  rw [hset, integral_radial_E3 (fun r : ℝ => if r ≤ R then (1 : ℝ) else 0)]
  have hmul : (fun r : ℝ => r ^ 2 * (if r ≤ R then (1 : ℝ) else 0)) =
      fun r : ℝ => if r ≤ R then r ^ 2 else 0 := by
    ext r; split_ifs <;> ring
  rw [hmul, integral_Ioi_indicator_Iic hR]
  have hint : (∫ r in (0 : ℝ)..R, r ^ 2) = R ^ 3 / 3 := by
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun r : ℝ => r ^ 3 / 3) (x ^ 2) x := by
      intro x _
      exact ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous (fun r : ℝ => r ^ 2)).intervalIntegrable 0 R)]
    ring
  rw [hint]
  field_simp [ne_of_gt Real.pi_pos]
  ring

theorem integral_ball_norm_sq_E3 {R : ℝ} (hR : 0 ≤ R) :
    (1 / (2 * Real.pi) ^ 3) * ∫ p in Metric.closedBall (0 : E3) R, ‖p‖ ^ 2 =
      R ^ 5 / (10 * Real.pi ^ 2) := by
  have hset : (∫ p in Metric.closedBall (0 : E3) R, ‖p‖ ^ 2) =
      ∫ p : E3, (fun r : ℝ => if r ≤ R then r ^ 2 else 0) ‖p‖ := by
    rw [← MeasureTheory.integral_indicator measurableSet_closedBall]
    congr 1; ext p; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
  rw [hset, integral_radial_E3 (fun r : ℝ => if r ≤ R then r ^ 2 else 0)]
  have hmul : (fun r : ℝ => r ^ 2 * (if r ≤ R then r ^ 2 else 0)) =
      fun r : ℝ => if r ≤ R then r ^ 4 else 0 := by
    ext r; split_ifs <;> ring
  rw [hmul, integral_Ioi_indicator_Iic hR]
  have hint : (∫ r in (0 : ℝ)..R, r ^ 4) = R ^ 5 / 5 := by
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun r : ℝ => r ^ 5 / 5) (x ^ 4) x := by
      intro x _
      exact ((hasDerivAt_pow 5 x).div_const 5).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous (fun r : ℝ => r ^ 4)).intervalIntegrable 0 R)]
    ring
  rw [hint]
  field_simp [ne_of_gt Real.pi_pos]
  ring

theorem integral_ball_one_E2 {R : ℝ} (hR : 0 ≤ R) :
    (1 / (2 * Real.pi) ^ 2) * ∫ _p in Metric.closedBall (0 : E2) R, (1 : ℝ) =
      R ^ 2 / (4 * Real.pi) := by
  have hset : (∫ _p in Metric.closedBall (0 : E2) R, (1 : ℝ)) =
      ∫ p : E2, (fun r : ℝ => if r ≤ R then (1 : ℝ) else 0) ‖p‖ := by
    rw [← MeasureTheory.integral_indicator measurableSet_closedBall]
    congr 1; ext p; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
  rw [hset, integral_radial_E2 (fun r : ℝ => if r ≤ R then (1 : ℝ) else 0)]
  have hmul : (fun r : ℝ => r * (if r ≤ R then (1 : ℝ) else 0)) =
      fun r : ℝ => if r ≤ R then r else 0 := by
    ext r; split_ifs <;> ring
  rw [hmul, integral_Ioi_indicator_Iic hR]
  have hint : (∫ r in (0 : ℝ)..R, r) = R ^ 2 / 2 := by
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun r : ℝ => r ^ 2 / 2) x x := by
      intro x _
      exact ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous (fun r : ℝ => r)).intervalIntegrable 0 R)]
    ring
  rw [hint]
  field_simp [ne_of_gt Real.pi_pos]
  ring

theorem integral_ball_norm_sq_E2 {R : ℝ} (hR : 0 ≤ R) :
    (1 / (2 * Real.pi) ^ 2) * ∫ p in Metric.closedBall (0 : E2) R, ‖p‖ ^ 2 =
      R ^ 4 / (8 * Real.pi) := by
  have hset : (∫ p in Metric.closedBall (0 : E2) R, ‖p‖ ^ 2) =
      ∫ p : E2, (fun r : ℝ => if r ≤ R then r ^ 2 else 0) ‖p‖ := by
    rw [← MeasureTheory.integral_indicator measurableSet_closedBall]
    congr 1; ext p; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
  rw [hset, integral_radial_E2 (fun r : ℝ => if r ≤ R then r ^ 2 else 0)]
  have hmul : (fun r : ℝ => r * (if r ≤ R then r ^ 2 else 0)) =
      fun r : ℝ => if r ≤ R then r ^ 3 else 0 := by
    ext r; split_ifs <;> ring
  rw [hmul, integral_Ioi_indicator_Iic hR]
  have hint : (∫ r in (0 : ℝ)..R, r ^ 3) = R ^ 4 / 4 := by
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun r : ℝ => r ^ 4 / 4) (x ^ 3) x := by
      intro x _
      exact ((hasDerivAt_pow 4 x).div_const 4).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous (fun r : ℝ => r ^ 3)).intervalIntegrable 0 R)]
    ring
  rw [hint]
  field_simp [ne_of_gt Real.pi_pos]
  ring

end BertschFermiGas
