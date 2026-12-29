-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BertschFermiGas.Defs
public import BertschFermiGas.Proofs.PhiAndTStar
public import BertschFermiGas.Proofs.RadialIntegrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Global Variational Optimality and Uniqueness (Section 5: Proposition 5.1, Lemma 5.2, Theorem 1.6)

Unconditional Mathlib proof of Section 5:
1. Proposition 5.1 (`prop_opt_fixed_eta_le`, `prop_opt_fixed_eta_gt`): exact convex Lagrange duality
   reducing fixed-`η` maximization to the flat-bottomed cutoff `h_c(q) = min(η, (|q|² - c)_+)`.
2. Lemma 5.2 (`lem_opt_1d`): exact ODE + tangent-line Jensen inequality + 3-interval rational
   verification proving `t^{10/3} / (1 - s^{5/2})^{2/3} < t_*^{10/3}` for all `0 < t < tStar`
   and `0 < s < 1 - t²` satisfying `1 - Φ(t) = Δ(s, t)`.
3. Theorem 1.6 (`thm_optimality_attainment`, `thm_optimality`): for equal positive populations
   `N ≥ 1` and any nonempty bounded open region `Λ ⊂ ℝ³`, attainment, global optimality, and
   uniqueness (profiles equal a.e.; both heights `η_↑, η_↓` and both shifts `λ_↑, λ_↓` equal
   exactly) over all admissible species-dependent pairs `(h_↑, η_↑)`, `(h_↓, η_↓)` and strictly
   positive shifts `λ_↑, λ_↓ > 0` satisfying the averaged unitary Birman--Schwinger constraint
   `(1/2)(J₃[h_↑, λ_↑] + J₃[h_↓, λ_↓]) ≥ 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace BertschFermiGas

section OptimalityHelpers

/-! ### Part 1: General integrability and cutoff helpers -/

private lemma integrable_J3Gen_of_measurable {h : E3 → ℝ} {η lam : ℝ}
    (hh : MeasurableSplitting3 h η) (hlam : 0 < lam) :
    Integrable (fun p : E3 => 1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - h p + lam)) volume := by
  rcases hh with ⟨hm, hη, hbd, _⟩
  let fLo : E3 → ℝ := fun p => 1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - cutoff3 (Real.sqrt η) p + lam)
  let fHi : E3 → ℝ := fun p => 1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - cutoff3 0 p + lam)
  have hLo : Integrable fLo volume :=
    integrable_J3Gen_integrand (admissible_cutoff3 (Real.sqrt_nonneg η)).1 hlam
  have hHi : Integrable fHi volume :=
    integrable_J3Gen_integrand (admissible_cutoff3 le_rfl).1 hlam
  have hdom : Integrable (fun p : E3 => |fLo p| + |fHi p|) volume := hLo.abs.add hHi.abs
  refine hdom.mono' ?_ ?_
  · exact ((by fun_prop : Measurable (fun p : E3 => 1 / ‖p‖ ^ 2)).sub
      ((by fun_prop : Measurable (fun _ : E3 => (1 : ℝ))).div
        (((by fun_prop : Measurable (fun p : E3 => ‖p‖ ^ 2)).sub hm).add measurable_const))).aestronglyMeasurable
  · filter_upwards with p
    rcases hbd p with ⟨h0, hle_p, hle_η⟩
    have hmax_eq : cutoff3 (Real.sqrt η) p = min (‖p‖ ^ 2) η := by
      simp [cutoff3, Real.sq_sqrt hη]
    have hzero_eq : cutoff3 0 p = 0 := by simp [cutoff3]
    have hle_max : h p ≤ cutoff3 (Real.sqrt η) p := by
      rw [hmax_eq]; exact le_min hle_p hle_η
    have hd_lo : 0 < ‖p‖ ^ 2 - cutoff3 (Real.sqrt η) p + lam := by
      rw [hmax_eq]; linarith [min_le_left (‖p‖ ^ 2) η]
    have hd_mid : 0 < ‖p‖ ^ 2 - h p + lam := by linarith
    have hd_hi : 0 < ‖p‖ ^ 2 - cutoff3 0 p + lam := by rw [hzero_eq, sub_zero]; positivity
    have hinv1 : 1 / (‖p‖ ^ 2 - h p + lam) ≤ 1 / (‖p‖ ^ 2 - cutoff3 (Real.sqrt η) p + lam) :=
      one_div_le_one_div_of_le hd_lo (by linarith)
    have hinv2 : 1 / (‖p‖ ^ 2 - cutoff3 0 p + lam) ≤ 1 / (‖p‖ ^ 2 - h p + lam) :=
      one_div_le_one_div_of_le hd_mid (by rw [hzero_eq]; linarith)
    have h1 : fLo p ≤ 1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - h p + lam) := by simp only [fLo]; linarith
    have h2 : 1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - h p + lam) ≤ fHi p := by simp only [fHi]; linarith
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (fLo p), abs_nonneg (fHi p)]
    · linarith [le_abs_self (fHi p), abs_nonneg (fLo p)]

private lemma integrable_optG_integrand {h : E3 → ℝ} {η : ℝ}
    (hh : MeasurableSplitting3 h η) :
    Integrable (fun q : E3 => 1 / (‖q‖ ^ 2 - h q + 1) - 1 / ‖q‖ ^ 2) volume := by
  refine (integrable_J3Gen_of_measurable hh zero_lt_one).neg.congr
    (Filter.Eventually.of_forall fun q => ?_)
  dsimp only [Pi.neg_apply]; ring

private lemma optG_eq_integral {h : E3 → ℝ} :
    optG h = (1 / (2 * Real.pi) ^ 3) *
      (∫ q : E3, (1 / (‖q‖ ^ 2 - h q + 1) - 1 / ‖q‖ ^ 2)) := by
  unfold optG J3Gen
  have hneg : (∫ q : E3, (1 / (‖q‖ ^ 2 - h q + 1) - 1 / ‖q‖ ^ 2)) =
      -(∫ q : E3, (1 / ‖q‖ ^ 2 - 1 / (‖q‖ ^ 2 - h q + 1))) := by
    rw [← integral_neg]
    congr 1; ext q; ring
  rw [hneg]
  ring

private lemma optI_cutoff3_sqrt {η : ℝ} (hη : 0 ≤ η) :
    optI (cutoff3 (Real.sqrt η)) η = η ^ ((5 : ℝ) / 2) / (15 * Real.pi ^ 2) := by
  unfold optI
  have h1 := integral_cutoff3_eq (Real.sqrt_nonneg η)
  rw [Real.sq_sqrt hη] at h1
  rw [h1]
  have h5 : Real.sqrt η ^ 5 = η ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hη]
    norm_num
  rw [h5]

private lemma integrable_Ioi_indicator_Iic {R : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 R)) :
    IntegrableOn (fun r : ℝ => if r ≤ R then g r else 0) (Set.Ioi (0 : ℝ)) := by
  have hrew : (fun r : ℝ => if r ≤ R then g r else 0) = (Set.Iic R).indicator g := by
    ext r; simp [Set.indicator]
  rw [hrew, MeasureTheory.integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,
    Set.inter_comm, Set.Ioi_inter_Iic]
  exact hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma integral_Ioi_indicator_Iic' {R : ℝ} (hR : 0 ≤ R) (g : ℝ → ℝ) :
    (∫ r in Set.Ioi (0 : ℝ), if r ≤ R then g r else 0) = ∫ r in (0 : ℝ)..R, g r := by
  have hrew : (fun r : ℝ => if r ≤ R then g r else 0) = (Set.Iic R).indicator g := by
    ext r; simp [Set.indicator]
  rw [hrew, MeasureTheory.setIntegral_indicator measurableSet_Iic,
    Set.Ioi_inter_Iic, intervalIntegral.integral_of_le hR]

private lemma measurableSplitting3_flatBottomCutoff3 {η c : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ c) :
    MeasurableSplitting3 (flatBottomCutoff3 η c) η := by
  refine ⟨?_, hη, ?_, ?_⟩
  · unfold flatBottomCutoff3; fun_prop
  · intro q
    unfold flatBottomCutoff3
    refine ⟨le_min hη (le_max_right _ _), ?_, min_le_left _ _⟩
    exact le_trans (min_le_right _ _) (max_le (by linarith) (sq_nonneg ‖q‖))
  · let R := Real.sqrt (η + c)
    have hrad : (fun q : E3 => η - flatBottomCutoff3 η c q) =
        fun q : E3 => (fun r : ℝ => if r ≤ R then η - min η (max (r ^ 2 - c) 0) else 0) ‖q‖ := by
      ext q
      unfold flatBottomCutoff3
      by_cases h : ‖q‖ ≤ R
      · simp [h]
      · push Not at h
        have hsq : η + c ≤ ‖q‖ ^ 2 := by
          have hR2 : R ^ 2 = η + c := Real.sq_sqrt (by linarith)
          have hRnn : 0 ≤ R := Real.sqrt_nonneg _
          nlinarith [norm_nonneg q, hR2, hRnn]
        have hmax : max (‖q‖ ^ 2 - c) 0 = ‖q‖ ^ 2 - c := max_eq_left (by linarith)
        have hmin : min η (‖q‖ ^ 2 - c) = η := min_eq_left (by linarith)
        simp [not_le.mpr h, hmax, hmin]
    rw [hrad, integrable_radial_E3_iff (fun r : ℝ => if r ≤ R then η - min η (max (r ^ 2 - c) 0) else 0)]
    have hmul : (fun r : ℝ => r ^ 2 * (if r ≤ R then η - min η (max (r ^ 2 - c) 0) else 0)) =
        fun r : ℝ => if r ≤ R then r ^ 2 * (η - min η (max (r ^ 2 - c) 0)) else 0 := by
      ext r; split_ifs <;> ring
    rw [hmul]
    exact integrable_Ioi_indicator_Iic (by fun_prop)

lemma optI_flatBottomCutoff3 {η c : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ c) :
    optI (flatBottomCutoff3 η c) η =
      ((η + c) ^ ((5 : ℝ) / 2) - c ^ ((5 : ℝ) / 2)) / (15 * Real.pi ^ 2) := by
  let R := Real.sqrt (η + c)
  let r0 := Real.sqrt c
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r0 := Real.sqrt_nonneg _
  have hr0R : r0 ≤ R := Real.sqrt_le_sqrt (by linarith)
  have hRsq : R ^ 2 = η + c := Real.sq_sqrt (by linarith)
  have hr0sq : r0 ^ 2 = c := Real.sq_sqrt hc
  unfold optI
  have hrad : (fun q : E3 => η - flatBottomCutoff3 η c q) =
      fun q : E3 => (fun r : ℝ => if r ≤ R then η - min η (max (r ^ 2 - c) 0) else 0) ‖q‖ := by
    ext q
    unfold flatBottomCutoff3
    by_cases h : ‖q‖ ≤ R
    · simp [h]
    · push Not at h
      have hsq : η + c ≤ ‖q‖ ^ 2 := by nlinarith [norm_nonneg q, hRsq]
      have hmax : max (‖q‖ ^ 2 - c) 0 = ‖q‖ ^ 2 - c := max_eq_left (by linarith)
      have hmin : min η (‖q‖ ^ 2 - c) = η := min_eq_left (by linarith)
      simp [not_le.mpr h, hmax, hmin]
  rw [hrad, integral_radial_E3 (fun r : ℝ => if r ≤ R then η - min η (max (r ^ 2 - c) 0) else 0)]
  have hmul : (fun r : ℝ => r ^ 2 * (if r ≤ R then η - min η (max (r ^ 2 - c) 0) else 0)) =
      fun r : ℝ => if r ≤ R then r ^ 2 * (η - min η (max (r ^ 2 - c) 0)) else 0 := by
    ext r; split_ifs <;> ring
  rw [hmul, integral_Ioi_indicator_Iic' hR]
  have hcont : Continuous (fun r : ℝ => r ^ 2 * (η - min η (max (r ^ 2 - c) 0))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 r0) (hcont.intervalIntegrable r0 R)]
  have h1 : (∫ r in (0 : ℝ)..r0, r ^ 2 * (η - min η (max (r ^ 2 - c) 0))) =
      η * r0 ^ 3 / 3 := by
    have hcongr : Set.EqOn (fun r : ℝ => r ^ 2 * (η - min η (max (r ^ 2 - c) 0)))
        (fun r : ℝ => η * r ^ 2) (Set.uIcc 0 r0) := by
      intro r hr
      rw [Set.uIcc_of_le hr0] at hr
      have hsq : r ^ 2 ≤ c := by nlinarith [hr.1, hr.2, hr0sq]
      have hmax : max (r ^ 2 - c) 0 = 0 := max_eq_right (by linarith)
      have hmin : min η 0 = 0 := min_eq_right hη
      simp [hmax, hmin, mul_comm]
    rw [intervalIntegral.integral_congr hcongr]
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) r0,
        HasDerivAt (fun r : ℝ => η * r ^ 3 / 3) (η * x ^ 2) x := by
      intro x _
      exact (((hasDerivAt_pow 3 x).const_mul η).div_const 3).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous (fun r : ℝ => η * r ^ 2)).intervalIntegrable 0 r0)]
    ring
  have h2 : (∫ r in r0..R, r ^ 2 * (η - min η (max (r ^ 2 - c) 0))) =
      ((η + c) * R ^ 3 / 3 - R ^ 5 / 5) - ((η + c) * r0 ^ 3 / 3 - r0 ^ 5 / 5) := by
    have hcongr : Set.EqOn (fun r : ℝ => r ^ 2 * (η - min η (max (r ^ 2 - c) 0)))
        (fun r : ℝ => (η + c) * r ^ 2 - r ^ 4) (Set.uIcc r0 R) := by
      intro r hr
      rw [Set.uIcc_of_le hr0R] at hr
      have hsq1 : c ≤ r ^ 2 := by nlinarith [hr.1, hr0, hr0sq]
      have hsq2 : r ^ 2 ≤ η + c := by nlinarith [hr.1, hr.2, hr0, hRsq]
      have hmax : max (r ^ 2 - c) 0 = r ^ 2 - c := max_eq_left (by linarith)
      have hmin : min η (r ^ 2 - c) = r ^ 2 - c := min_eq_right (by linarith)
      simp only [hmax, hmin]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hF : ∀ x ∈ Set.uIcc r0 R,
        HasDerivAt (fun r : ℝ => (η + c) * r ^ 3 / 3 - r ^ 5 / 5)
          ((η + c) * x ^ 2 - x ^ 4) x := by
      intro x _
      have ha : HasDerivAt (fun r : ℝ => (η + c) * r ^ 3 / 3) ((η + c) * (3 * x ^ 2) / 3) x := by
        simpa using ((hasDerivAt_pow 3 x).const_mul (η + c)).div_const 3
      have hb : HasDerivAt (fun r : ℝ => r ^ 5 / 5) (5 * x ^ 4 / 5) x := by
        simpa using (hasDerivAt_pow 5 x).div_const 5
      exact (ha.sub hb).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous (fun r : ℝ => (η + c) * r ^ 2 - r ^ 4)).intervalIntegrable r0 R)]
  rw [h1, h2]
  have hR5 : R ^ 5 = (η + c) ^ ((5 : ℝ) / 2) := by
    rw [show R = Real.sqrt (η + c) from rfl, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith)]
    norm_num
  have hr05 : r0 ^ 5 = c ^ ((5 : ℝ) / 2) := by
    rw [show r0 = Real.sqrt c from rfl, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hc]
    norm_num
  have hcomb :
      η * r0 ^ 3 / 3 + (((η + c) * R ^ 3 / 3 - R ^ 5 / 5) - ((η + c) * r0 ^ 3 / 3 - r0 ^ 5 / 5)) =
        (2 / 15) * (R ^ 5 - r0 ^ 5) := by
    have hR3 : (η + c) * R ^ 3 = R ^ 5 := by rw [← hRsq]; ring
    have hr03 : c * r0 ^ 3 = r0 ^ 5 := by rw [← hr0sq]; ring
    linarith [hR3, hr03]
  rw [hcomb, hR5, hr05]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

private lemma optG_flatBottomCutoff3_eq {η c : ℝ} (hη : 1 < η) (hc : 0 ≤ c) :
    let κ := Real.sqrt (η + c)
    let s := c / (η + c)
    let t := Real.sqrt ((η - 1) / (η + c))
    optG (flatBottomCutoff3 η c) = (κ / (2 * Real.pi ^ 2)) * (Phi t - 1 + optDelta s t) := by
  intro κ s t
  have hηc : 0 < η + c := by linarith
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hηc
  have hκ_sq : κ ^ 2 = η + c := Real.sq_sqrt (le_of_lt hηc)
  have hc1_pos : 0 < c + 1 := by linarith
  have hc1_lt : c + 1 < κ ^ 2 := by linarith
  have ht_eq : Real.sqrt (1 - (c + 1) / κ ^ 2) = t := by
    congr 1
    rw [hκ_sq]
    field_simp [ne_of_gt hηc]
    ring
  have hJ3 : -2 * J3 κ (c + 1) = (κ / (2 * Real.pi ^ 2)) * (Phi t - 1) := by
    rw [J3_exact_sub hκ_pos hc1_pos hc1_lt, ht_eq]
    ring
  have hint_hc := integrable_optG_integrand
    (measurableSplitting3_flatBottomCutoff3 (η := η) (by linarith) hc)
  have hint_cut : Integrable (fun p : E3 =>
      1 / (‖p‖ ^ 2 - cutoff3 κ p + (c + 1)) - 1 / ‖p‖ ^ 2) volume := by
    refine (integrable_J3Gen_integrand (admissible_cutoff3 (le_of_lt hκ_pos)).1 hc1_pos).neg.congr
      (Filter.Eventually.of_forall fun p => by dsimp; ring)
  have hdiff : optG (flatBottomCutoff3 η c) - (-2 * J3 κ (c + 1)) =
      (1 / (2 * Real.pi) ^ 3) *
        ∫ q : E3, (1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) -
          1 / (‖q‖ ^ 2 - cutoff3 κ q + (c + 1))) := by
    rw [optG_eq_integral]
    unfold J3 J3Gen
    have hneg : -2 * ((1 / 2) * (1 / (2 * Real.pi) ^ 3) *
        ∫ p : E3, (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - cutoff3 κ p + (c + 1)))) =
        (1 / (2 * Real.pi) ^ 3) *
        ∫ p : E3, (1 / (‖p‖ ^ 2 - cutoff3 κ p + (c + 1)) - 1 / ‖p‖ ^ 2) := by
      have : (∫ p : E3, (1 / (‖p‖ ^ 2 - cutoff3 κ p + (c + 1)) - 1 / ‖p‖ ^ 2)) =
          -(∫ p : E3, (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - cutoff3 κ p + (c + 1)))) := by
        rw [← integral_neg]; congr 1; ext p; ring
      rw [this]; ring
    rw [hneg, ← mul_sub, ← integral_sub hint_hc hint_cut]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => by ring)
  have hrad_diff :
      (fun q : E3 => 1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) -
        1 / (‖q‖ ^ 2 - cutoff3 κ q + (c + 1))) =
      fun q : E3 => (fun r : ℝ => if r ≤ Real.sqrt c then 1 / (r ^ 2 + 1) - 1 / (c + 1) else 0) ‖q‖ := by
    ext q
    unfold flatBottomCutoff3 cutoff3
    by_cases h1 : ‖q‖ ≤ Real.sqrt c
    · have hsq : ‖q‖ ^ 2 ≤ c := by nlinarith [norm_nonneg q, Real.sq_sqrt hc]
      have hmax : max (‖q‖ ^ 2 - c) 0 = 0 := max_eq_right (by linarith)
      have hmin1 : min η 0 = 0 := min_eq_right (by linarith)
      have hmin2 : min (‖q‖ ^ 2) (κ ^ 2) = ‖q‖ ^ 2 := min_eq_left (by linarith)
      simp [h1, hmax, hmin1, hmin2]
    · push Not at h1
      have hsq1 : c ≤ ‖q‖ ^ 2 := by nlinarith [norm_nonneg q, Real.sqrt_nonneg c, Real.sq_sqrt hc]
      have hmax : max (‖q‖ ^ 2 - c) 0 = ‖q‖ ^ 2 - c := max_eq_left (by linarith)
      simp only [not_le.mpr h1, ↓reduceIte, hmax]
      by_cases h2 : ‖q‖ ^ 2 ≤ η + c
      · have hmin1 : min η (‖q‖ ^ 2 - c) = ‖q‖ ^ 2 - c := min_eq_right (by linarith)
        have hmin2 : min (‖q‖ ^ 2) (κ ^ 2) = ‖q‖ ^ 2 := min_eq_left (by linarith)
        rw [hmin1, hmin2]; ring
      · push Not at h2
        have hmin1 : min η (‖q‖ ^ 2 - c) = η := min_eq_left (by linarith)
        have hmin2 : min (‖q‖ ^ 2) (κ ^ 2) = κ ^ 2 := min_eq_right (by linarith)
        rw [hmin1, hmin2, hκ_sq]; ring
  rw [hrad_diff, integral_radial_E3
    (fun r : ℝ => if r ≤ Real.sqrt c then 1 / (r ^ 2 + 1) - 1 / (c + 1) else 0)] at hdiff
  have hmul : (fun r : ℝ => r ^ 2 * (if r ≤ Real.sqrt c then 1 / (r ^ 2 + 1) - 1 / (c + 1) else 0)) =
      fun r : ℝ => if r ≤ Real.sqrt c then r ^ 2 * (1 / (r ^ 2 + 1) - 1 / (c + 1)) else 0 := by
    ext r; split_ifs <;> ring
  rw [hmul, integral_Ioi_indicator_Iic' (Real.sqrt_nonneg c)] at hdiff
  have hscale :
      (∫ r in (0 : ℝ)..Real.sqrt c, r ^ 2 * (1 / (r ^ 2 + 1) - 1 / (c + 1))) =
        κ * optDelta s t := by
    unfold optDelta
    rw [← intervalIntegral.integral_of_le (Real.sqrt_nonneg s)]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun r : ℝ => r ^ 2 * (1 / (r ^ 2 + 1) - 1 / (c + 1)))
      (a := 0) (b := Real.sqrt s) (c := κ)
    have hκs : κ * Real.sqrt s = Real.sqrt c := by
      rw [show s = c / (η + c) from rfl, Real.sqrt_div hc, show κ = Real.sqrt (η + c) from rfl]
      field_simp [ne_of_gt hκ_pos]
    rw [mul_zero, hκs] at hcomp
    have hκne : κ ≠ 0 := ne_of_gt hκ_pos
    have h1 : (∫ r in (0 : ℝ)..Real.sqrt c, r ^ 2 * (1 / (r ^ 2 + 1) - 1 / (c + 1))) =
        κ * ∫ u in (0 : ℝ)..Real.sqrt s, (κ * u) ^ 2 * (1 / ((κ * u) ^ 2 + 1) - 1 / (c + 1)) := by
      rw [hcomp hκne]
      simp [smul_eq_mul, mul_inv_cancel_left₀ hκne]
    rw [h1]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    have ht_sq : 1 - t ^ 2 = (c + 1) / (η + c) := by
      have : t ^ 2 = (η - 1) / (η + c) := Real.sq_sqrt (by positivity)
      rw [this]; field_simp [ne_of_gt hηc]; ring
    have ha_sq : 1 - t ^ 2 - s = 1 / (η + c) := by
      rw [ht_sq, show s = c / (η + c) from rfl]
      field_simp [ne_of_gt hηc]; ring
    have hd1 : (κ * u) ^ 2 + 1 ≠ 0 := by positivity
    have hd2 : c + 1 ≠ 0 := ne_of_gt hc1_pos
    rw [mul_pow, hκ_sq, ha_sq, ht_sq]
    have hs_def : s = c / (η + c) := rfl
    rw [hs_def]
    field_simp [ne_of_gt hηc, hd1, hd2]
    ring
  rw [hscale] at hdiff
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hconst : (1 / (2 * Real.pi) ^ 3) * (4 * Real.pi * (κ * optDelta s t)) =
      (κ / (2 * Real.pi ^ 2)) * optDelta s t := by
    field_simp [hpi]; ring
  rw [hconst] at hdiff
  linarith [hdiff, hJ3]

private lemma continuousOn_optG_flatBottom {η : ℝ} (hη : 1 < η) :
    ContinuousOn (fun c : ℝ => optG (flatBottomCutoff3 η c)) (Set.Ici 0) := by
  intro c0 hc0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let R := Real.sqrt (η + c0 + 1)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = η + c0 + 1 := Real.sq_sqrt (by linarith [Set.mem_Ici.mp hc0])
  let C : ℝ := R ^ 3 / (6 * Real.pi ^ 2) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), fun c hc hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hc_le : c ≤ c0 + 1 := by
    have : |c - c0| < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
    linarith [(abs_lt.mp this).2]
  have hint1 := integrable_optG_integrand
    (measurableSplitting3_flatBottomCutoff3 (η := η) (by linarith) hc)
  have hint0 := integrable_optG_integrand
    (measurableSplitting3_flatBottomCutoff3 (η := η) (by linarith) hc0)
  rw [optG_eq_integral, optG_eq_integral, ← mul_sub, ← integral_sub hint1 hint0]
  have hpt : ∀ q : E3,
      |1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) -
        1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1)| ≤
      if ‖q‖ ≤ R then |c - c0| else 0 := by
    intro q
    by_cases hq : ‖q‖ ≤ R
    · simp only [hq, ↓reduceIte]
      have hd1 : 1 ≤ ‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1 := by
        have := (measurableSplitting3_flatBottomCutoff3 (η := η) (by linarith) hc).2.2.1 q
        linarith
      have hd0 : 1 ≤ ‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1 := by
        have := (measurableSplitting3_flatBottomCutoff3 (η := η) (by linarith) hc0).2.2.1 q
        linarith
      have hdiff : 1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) -
            1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1) =
          (flatBottomCutoff3 η c q - flatBottomCutoff3 η c0 q) /
            ((‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) * (‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1)) := by
        field_simp [ne_of_gt (by linarith : 0 < ‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1),
          ne_of_gt (by linarith : 0 < ‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1)]
        ring
      have hd1p : 0 < ‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1 := by linarith
      have hd0p : 0 < ‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1 := by linarith
      rw [hdiff, abs_div, abs_of_pos (mul_pos hd1p hd0p)]
      have hlip : |flatBottomCutoff3 η c q - flatBottomCutoff3 η c0 q| ≤ |c - c0| := by
        unfold flatBottomCutoff3
        have hstep : ∀ x y : ℝ, |min η (max x 0) - min η (max y 0)| ≤ |x - y| := by
          intro x y
          rw [abs_le]
          have hxy : x - y ≤ |x - y| := le_abs_self _
          have hyx : y - x ≤ |x - y| := by linarith [neg_abs_le (x - y)]
          have h1 : min η (max x 0) ≤ min η (max y 0) + |x - y| := by
            have ha : min η (max x 0) ≤ η + |x - y| := by linarith [min_le_left η (max x 0), abs_nonneg (x - y)]
            have hb : min η (max x 0) ≤ max y 0 + |x - y| := by
              refine le_trans (min_le_right _ _) (max_le ?_ ?_)
              · linarith [le_max_left y 0]
              · linarith [le_max_right y 0, abs_nonneg (x - y)]
            rw [← min_add_add_right]; exact le_min ha hb
          have h2 : min η (max y 0) ≤ min η (max x 0) + |x - y| := by
            have ha : min η (max y 0) ≤ η + |x - y| := by linarith [min_le_left η (max y 0), abs_nonneg (x - y)]
            have hb : min η (max y 0) ≤ max x 0 + |x - y| := by
              refine le_trans (min_le_right _ _) (max_le ?_ ?_)
              · linarith [le_max_left x 0]
              · linarith [le_max_right x 0, abs_nonneg (x - y)]
            rw [← min_add_add_right]; exact le_min ha hb
          constructor <;> linarith
        have h := hstep (‖q‖ ^ 2 - c) (‖q‖ ^ 2 - c0)
        rw [show (‖q‖ ^ 2 - c) - (‖q‖ ^ 2 - c0) = -(c - c0) by ring, abs_neg] at h
        exact h
      have hden : 1 ≤ (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) *
          (‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1) := by nlinarith [hd1, hd0]
      calc |flatBottomCutoff3 η c q - flatBottomCutoff3 η c0 q| /
              ((‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) * (‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1))
          ≤ |flatBottomCutoff3 η c q - flatBottomCutoff3 η c0 q| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden
        _ = |flatBottomCutoff3 η c q - flatBottomCutoff3 η c0 q| := div_one _
        _ ≤ |c - c0| := hlip
    · push Not at hq
      simp only [not_le.mpr hq, ↓reduceIte]
      have hsq : η + c0 + 1 ≤ ‖q‖ ^ 2 := by nlinarith [norm_nonneg q, hR_sq]
      have hc_eq : flatBottomCutoff3 η c q = η := by
        unfold flatBottomCutoff3
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      have hc0_eq : flatBottomCutoff3 η c0 q = η := by
        unfold flatBottomCutoff3
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      rw [hc_eq, hc0_eq, sub_self, abs_zero]
  have hsub_eq : (fun q : E3 =>
      (1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) - 1 / ‖q‖ ^ 2) -
      (1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1) - 1 / ‖q‖ ^ 2)) =
      fun q : E3 => 1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) -
        1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1) := by
    ext q; ring
  have hbound_int :
      Integrable (fun q : E3 => if ‖q‖ ≤ R then |c - c0| else 0) volume := by
    have hset : (fun q : E3 => if ‖q‖ ≤ R then |c - c0| else 0) =
        (Metric.closedBall (0 : E3) R).indicator (fun _ => |c - c0|) := by
      ext q; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
    rw [hset]
    exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hball_val :
      (1 / (2 * Real.pi) ^ 3) * (∫ q : E3, if ‖q‖ ≤ R then |c - c0| else 0) =
        |c - c0| * (R ^ 3 / (6 * Real.pi ^ 2)) := by
    have h1 : (∫ q : E3, if ‖q‖ ≤ R then |c - c0| else 0) =
        |c - c0| * ∫ _q in Metric.closedBall (0 : E3) R, (1 : ℝ) := by
      have hset : (fun q : E3 => if ‖q‖ ≤ R then |c - c0| else 0) =
          (Metric.closedBall (0 : E3) R).indicator (fun _ => |c - c0| * (1 : ℝ)) := by
        ext q; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
      rw [hset, MeasureTheory.integral_indicator measurableSet_closedBall,
        MeasureTheory.integral_const_mul]
    rw [h1, ← mul_assoc, mul_comm (1 / (2 * Real.pi) ^ 3), mul_assoc, integral_ball_one_E3 hR_nn]
  have habs_int :
      |(1 / (2 * Real.pi) ^ 3) * ∫ q : E3,
          ((1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) - 1 / ‖q‖ ^ 2) -
           (1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1) - 1 / ‖q‖ ^ 2))| ≤
        |c - c0| * (R ^ 3 / (6 * Real.pi ^ 2)) := by
    rw [abs_mul, abs_of_pos (by positivity), ← hball_val]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle1 : |∫ q : E3,
        ((1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) - 1 / ‖q‖ ^ 2) -
         (1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1) - 1 / ‖q‖ ^ 2))| ≤
        ∫ q : E3, |1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) -
          1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1)| := by
      have h := MeasureTheory.abs_integral_le_integral_abs (μ := volume)
        (f := fun q : E3 => (1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) - 1 / ‖q‖ ^ 2) -
          (1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c0 q + 1) - 1 / ‖q‖ ^ 2))
      simpa [hsub_eq] using h
    refine le_trans hle1 (integral_mono ?_ hbound_int hpt)
    have hsub_int := (hint1.sub hint0).abs
    simpa [hsub_eq] using hsub_int
  have hlt : |c - c0| * (R ^ 3 / (6 * Real.pi ^ 2)) < ε := by
    have h1 : |c - c0| < ε / C := lt_of_lt_of_le hdist (min_le_right _ _)
    have h2 : |c - c0| * C < ε := (lt_div_iff₀ hC_pos).mp h1
    have h3 : R ^ 3 / (6 * Real.pi ^ 2) ≤ C := by dsimp [C]; linarith
    nlinarith [abs_nonneg (c - c0)]
  exact lt_of_le_of_lt habs_int hlt

private lemma strictAntiOn_optG_flatBottom {η : ℝ} (hη : 1 < η) :
    StrictAntiOn (fun c : ℝ => optG (flatBottomCutoff3 η c)) (Set.Ici 0) := by
  intro c1 hc1 c2 hc2 hlt
  have hint1 := integrable_optG_integrand
    (measurableSplitting3_flatBottomCutoff3 (η := η) (by linarith) hc1)
  have hint2 := integrable_optG_integrand
    (measurableSplitting3_flatBottomCutoff3 (η := η) (by linarith) hc2)
  suffices hpos : 0 < optG (flatBottomCutoff3 η c1) - optG (flatBottomCutoff3 η c2) by linarith
  rw [optG_eq_integral, optG_eq_integral, ← mul_sub, ← integral_sub hint1 hint2]
  refine mul_pos (by positivity) ?_
  let R := Real.sqrt (η + c2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = η + c2 := Real.sq_sqrt (by linarith [Set.mem_Ici.mp hc2])
  let g : ℝ → ℝ := fun r =>
    1 / (r ^ 2 - min η (max (r ^ 2 - c1) 0) + 1) - 1 / (r ^ 2 - min η (max (r ^ 2 - c2) 0) + 1)
  have heq : (fun q : E3 =>
      (1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c1 q + 1) - 1 / ‖q‖ ^ 2) -
      (1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c2 q + 1) - 1 / ‖q‖ ^ 2)) =
      fun q : E3 => (fun r : ℝ => if r ≤ R then g r else 0) ‖q‖ := by
    ext q
    unfold flatBottomCutoff3
    by_cases hq : ‖q‖ ≤ R
    · simp only [hq, ↓reduceIte, g]; ring
    · push Not at hq
      have hsq : η + c2 ≤ ‖q‖ ^ 2 := by nlinarith [norm_nonneg q, hR_sq]
      have h1 : min η (max (‖q‖ ^ 2 - c1) 0) = η := by
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      have h2 : min η (max (‖q‖ ^ 2 - c2) 0) = η := by
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      simp only [not_le.mpr hq, ↓reduceIte, h1, h2]
      ring
  rw [heq, integral_radial_E3 (fun r : ℝ => if r ≤ R then g r else 0)]
  refine mul_pos (by positivity) ?_
  have hmul : (fun r : ℝ => r ^ 2 * (if r ≤ R then g r else 0)) =
      fun r : ℝ => if r ≤ R then r ^ 2 * g r else 0 := by
    ext r; split_ifs <;> ring
  rw [hmul, integral_Ioi_indicator_Iic' hR_nn]
  have hcont : ContinuousOn (fun r : ℝ => r ^ 2 * g r) (Set.Icc 0 R) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.div (by fun_prop) (fun r _ => ne_of_gt ?_)
      have : min η (max (r ^ 2 - c1) 0) ≤ r ^ 2 :=
        le_trans (min_le_right _ _) (max_le (by linarith [Set.mem_Ici.mp hc1]) (sq_nonneg r))
      linarith
    · refine continuousOn_const.div (by fun_prop) (fun r _ => ne_of_gt ?_)
      have : min η (max (r ^ 2 - c2) 0) ≤ r ^ 2 :=
        le_trans (min_le_right _ _) (max_le (by linarith [Set.mem_Ici.mp hc2]) (sq_nonneg r))
      linarith
  have hnn : ∀ r ∈ Set.Icc (0 : ℝ) R, 0 ≤ r ^ 2 * g r := by
    intro r _
    refine mul_nonneg (sq_nonneg r) ?_
    have hle : min η (max (r ^ 2 - c2) 0) ≤ min η (max (r ^ 2 - c1) 0) :=
      min_le_min_left η (max_le_max_right 0 (by linarith))
    have hd1 : 0 < r ^ 2 - min η (max (r ^ 2 - c1) 0) + 1 := by
      have : min η (max (r ^ 2 - c1) 0) ≤ r ^ 2 :=
        le_trans (min_le_right _ _) (max_le (by linarith [Set.mem_Ici.mp hc1]) (sq_nonneg r))
      linarith
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hd1 (by linarith))
  let m := Real.sqrt (c1 + η / 2)
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp hc1])
  have hm_lt : m < R := Real.sqrt_lt_sqrt (by linarith [Set.mem_Ici.mp hc1]) (by linarith)
  have hm_sq : m ^ 2 = c1 + η / 2 := Real.sq_sqrt (by linarith [Set.mem_Ici.mp hc1])
  have hgm_pos : 0 < m ^ 2 * g m := by
    refine mul_pos (sq_pos_of_pos hm_pos) ?_
    have hval1 : min η (max (m ^ 2 - c1) 0) = η / 2 := by
      rw [hm_sq, show c1 + η / 2 - c1 = η / 2 by ring, max_eq_left (by linarith),
        min_eq_right (by linarith)]
    have hval2 : min η (max (m ^ 2 - c2) 0) < η / 2 := by
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      exact max_lt (by linarith [hm_sq]) (by linarith)
    have hd1 : 0 < m ^ 2 - min η (max (m ^ 2 - c1) 0) + 1 := by
      rw [hval1, hm_sq]; linarith [Set.mem_Ici.mp hc1]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hd1 (by linarith))
  exact intervalIntegral.integral_pos (lt_trans hm_pos hm_lt) hcont
    (fun r hr => hnn r (Set.Ioc_subset_Icc_self hr))
    ⟨m, ⟨le_of_lt hm_pos, le_of_lt hm_lt⟩, hgm_pos⟩

private lemma exists_optG_flatBottom_neg {η : ℝ} (hη : 1 < η) :
    ∃ c : ℝ, 0 < c ∧ optG (flatBottomCutoff3 η c) < 0 := by
  let c : ℝ := max (2 * η) ((16 * η) ^ 2)
  have hc_pos : 0 < c := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hc_ge2η : 2 * η ≤ c := le_max_left _ _
  have hc_ge16 : (16 * η) ^ 2 ≤ c := le_max_right _ _
  have hsqrtc_ge : 16 * η ≤ Real.sqrt c := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 16 * η)]
    exact Real.sqrt_le_sqrt hc_ge16
  refine ⟨c, hc_pos, ?_⟩
  have hG0 : optG (cutoff3 0) = -(1 / (4 * Real.pi)) := by
    unfold optG
    rw [show J3Gen (cutoff3 0) 1 = J3 0 1 from rfl, J3_exact_zero zero_lt_one]
    simp; ring
  have hint_c := integrable_optG_integrand
    (measurableSplitting3_flatBottomCutoff3 (η := η) (by linarith) (le_of_lt hc_pos))
  have hint_0 : Integrable (fun q : E3 =>
      1 / (‖q‖ ^ 2 - cutoff3 0 q + 1) - 1 / ‖q‖ ^ 2) volume := by
    refine (integrable_J3Gen_integrand (admissible_cutoff3 le_rfl).1 zero_lt_one).neg.congr
      (Filter.Eventually.of_forall fun q => by dsimp; ring)
  have hdiff : optG (flatBottomCutoff3 η c) - optG (cutoff3 0) =
      (1 / (2 * Real.pi) ^ 3) *
        ∫ q : E3, (1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) - 1 / (‖q‖ ^ 2 + 1)) := by
    rw [optG_eq_integral, optG_eq_integral, ← mul_sub, ← integral_sub hint_c hint_0]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp [cutoff3]
  let bnd : ℝ → ℝ := fun r => if r ≤ Real.sqrt c then 0 else 4 * η / r ^ 4
  have hbnd_int : Integrable (fun q : E3 => bnd ‖q‖) volume := by
    rw [integrable_radial_E3_iff bnd]
    have hsplit : IntegrableOn (fun r : ℝ => r ^ 2 * bnd r)
        (Set.Ioc 0 (Real.sqrt c) ∪ Set.Ioi (Real.sqrt c)) := by
      refine IntegrableOn.union ?_ ?_
      · have hzero : Set.EqOn (fun r : ℝ => r ^ 2 * bnd r) (fun _ => 0) (Set.Ioc 0 (Real.sqrt c)) := by
          intro r hr; simp [bnd, hr.2]
        exact integrableOn_zero.congr_fun hzero.symm measurableSet_Ioc
      · have hcongr : Set.EqOn (fun r : ℝ => r ^ 2 * bnd r)
            (fun r : ℝ => (4 * η) * r ^ (-2 : ℝ)) (Set.Ioi (Real.sqrt c)) := by
          intro r hr
          have hrpos : 0 < r := lt_trans (Real.sqrt_pos.mpr hc_pos) hr
          simp only [bnd, not_le.mpr hr, ↓reduceIte]
          rw [show (-2 : ℝ) = -(2 : ℝ) from rfl, Real.rpow_neg (le_of_lt hrpos)]
          norm_cast
          field_simp [ne_of_gt hrpos]
        exact IntegrableOn.congr_fun
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
            (Real.sqrt_pos.mpr hc_pos)).const_mul (4 * η))
          hcongr.symm measurableSet_Ioi
    rwa [Set.Ioc_union_Ioi_eq_Ioi (Real.sqrt_nonneg c)] at hsplit
  have hpt : ∀ q : E3,
      1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) - 1 / (‖q‖ ^ 2 + 1) ≤ bnd ‖q‖ := by
    intro q
    by_cases hq : ‖q‖ ≤ Real.sqrt c
    · have hsq : ‖q‖ ^ 2 ≤ c := by nlinarith [norm_nonneg q, Real.sq_sqrt (le_of_lt hc_pos)]
      have h0 : flatBottomCutoff3 η c q = 0 := by
        unfold flatBottomCutoff3
        rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      simp [bnd, hq, h0]
    · push Not at hq
      simp only [bnd, not_le.mpr hq, ↓reduceIte]
      have hq_pos : 0 < ‖q‖ := lt_trans (Real.sqrt_pos.mpr hc_pos) hq
      have hsq : c ≤ ‖q‖ ^ 2 := by nlinarith [norm_nonneg q, Real.sq_sqrt (le_of_lt hc_pos)]
      have hh := (measurableSplitting3_flatBottomCutoff3 (η := η) (by linarith) (le_of_lt hc_pos)).2.2.1 q
      have hd1 : ‖q‖ ^ 2 / 2 ≤ ‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1 := by linarith
      have hd1p : 0 < ‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1 := by nlinarith [sq_pos_of_pos hq_pos]
      have hd2p : 0 < ‖q‖ ^ 2 + 1 := by positivity
      have heq : 1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) - 1 / (‖q‖ ^ 2 + 1) =
          flatBottomCutoff3 η c q / ((‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) * (‖q‖ ^ 2 + 1)) := by
        field_simp [ne_of_gt hd1p, ne_of_gt hd2p]; ring
      rw [heq]
      have hden : ‖q‖ ^ 4 / 2 ≤ (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) * (‖q‖ ^ 2 + 1) := by
        have : 0 < ‖q‖ ^ 2 := sq_pos_of_pos hq_pos
        nlinarith
      calc flatBottomCutoff3 η c q / ((‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) * (‖q‖ ^ 2 + 1))
          ≤ η / ((‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) * (‖q‖ ^ 2 + 1)) :=
            div_le_div_of_nonneg_right hh.2.2 (le_of_lt (mul_pos hd1p hd2p))
        _ ≤ η / (‖q‖ ^ 4 / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hden
        _ ≤ 4 * η / ‖q‖ ^ 4 := by
            have : 0 < ‖q‖ ^ 4 := pow_pos hq_pos 4
            rw [div_le_div_iff₀ (by positivity) this]; nlinarith
  have hdiff_int : Integrable (fun q : E3 =>
      1 / (‖q‖ ^ 2 - flatBottomCutoff3 η c q + 1) - 1 / (‖q‖ ^ 2 + 1)) volume := by
    refine (hint_c.sub hint_0).congr (Filter.Eventually.of_forall fun q => ?_)
    simp [cutoff3]
  have hbnd_eval : (1 / (2 * Real.pi) ^ 3) * (∫ q : E3, bnd ‖q‖) =
      2 * η / (Real.pi ^ 2 * Real.sqrt c) := by
    rw [integral_radial_E3 bnd]
    have hsplit : (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * bnd r) =
        ∫ r in Set.Ioi (Real.sqrt c), 4 * η / r ^ 2 := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (Real.sqrt c) ∪ Set.Ioi (Real.sqrt c) :=
        (Set.Ioc_union_Ioi_eq_Ioi (Real.sqrt_nonneg c)).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (Real.sqrt c)) (Set.Ioi (Real.sqrt c)) := by
        rw [Set.disjoint_left]; intro r hr1 hr2; linarith [hr1.2, Set.mem_Ioi.mp hr2]
      have hint_rad : IntegrableOn (fun r : ℝ => r ^ 2 * bnd r) (Set.Ioi 0) :=
        (integrable_radial_E3_iff bnd).mp hbnd_int
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hint_rad.mono_set Set.Ioc_subset_Ioi_self)
        (hint_rad.mono_set (Set.Ioi_subset_Ioi (Real.sqrt_nonneg c)))]
      have h1 : (∫ r in Set.Ioc 0 (Real.sqrt c), r ^ 2 * bnd r) = 0 := by
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
        simp [bnd, hr.2]
      rw [h1, zero_add]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hrpos : 0 < r := lt_trans (Real.sqrt_pos.mpr hc_pos) hr
      simp only [bnd, not_le.mpr hr, ↓reduceIte]
      field_simp [ne_of_gt hrpos]
    rw [hsplit]
    have htail : (∫ r in Set.Ioi (Real.sqrt c), 4 * η / r ^ 2) = 4 * η / Real.sqrt c := by
      have hF : ∀ r ∈ Set.Ici (Real.sqrt c),
          HasDerivAt (fun x : ℝ => -(4 * η / x)) (4 * η / r ^ 2) r := by
        intro r hr
        have hrpos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr hc_pos) hr
        exact (((hasDerivAt_const r (4 * η)).div (hasDerivAt_id r) (ne_of_gt hrpos)).neg).congr_deriv
          (by dsimp only [id]; field_simp [ne_of_gt hrpos]; ring)
      have htend : Tendsto (fun x : ℝ => -(4 * η / x)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (4 * η : ℝ)).div_atTop tendsto_id).neg
      have hint_tail : IntegrableOn (fun r : ℝ => 4 * η / r ^ 2) (Set.Ioi (Real.sqrt c)) := by
        have hcongr : Set.EqOn (fun r : ℝ => 4 * η / r ^ 2)
            (fun r : ℝ => (4 * η) * r ^ (-2 : ℝ)) (Set.Ioi (Real.sqrt c)) := by
          intro r hr
          have hrpos : 0 < r := lt_trans (Real.sqrt_pos.mpr hc_pos) hr
          show 4 * η / r ^ 2 = (4 * η) * r ^ (-(2 : ℝ))
          rw [Real.rpow_neg (le_of_lt hrpos)]
          norm_cast
        exact IntegrableOn.congr_fun
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
            (Real.sqrt_pos.mpr hc_pos)).const_mul (4 * η))
          hcongr.symm measurableSet_Ioi
      have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF hint_tail htend
      linarith
    rw [htail]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hsc : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc_pos)
    field_simp [hpi, hsc]
    ring
  have hle : optG (flatBottomCutoff3 η c) - optG (cutoff3 0) ≤
      2 * η / (Real.pi ^ 2 * Real.sqrt c) := by
    rw [hdiff, ← hbnd_eval]
    exact mul_le_mul_of_nonneg_left (integral_mono hdiff_int hbnd_int hpt) (by positivity)
  have hsmall : 2 * η / (Real.pi ^ 2 * Real.sqrt c) < 1 / (4 * Real.pi) := by
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1a : 8 * η < Real.pi * (16 * η) := by nlinarith [hpi_gt, hη]
    have h1 : 8 * η * Real.pi < Real.pi ^ 2 * (16 * η) := by nlinarith [h1a, Real.pi_pos]
    have h2 : Real.pi ^ 2 * (16 * η) ≤ Real.pi ^ 2 * Real.sqrt c :=
      mul_le_mul_of_nonneg_left hsqrtc_ge (sq_nonneg Real.pi)
    linarith
  linarith [hle, hsmall, hG0]

/-! ### Part 2: Proposition 5.1 (`prop_opt_fixed_eta_le`, `prop_opt_fixed_eta_gt`) -/

/-- Proposition 5.1(i): for `1 < η ≤ (1 - t_*²)⁻¹`, every admissible `h` with `G(h) ≤ 0` obeys
`Ξ(h, η) ≤ (1 - η⁻¹)^{5/3} ≤ t_*^{10/3}`, with equality iff `η = (1 - t_*²)⁻¹` and
`h = min(|q|², η)` a.e. -/
theorem prop_opt_fixed_eta_le {h : E3 → ℝ} {η : ℝ}
    (hh : MeasurableSplitting3 h η) (hη1 : 1 < η) (hηle : η ≤ (1 - tStar ^ 2)⁻¹)
    (_hG : optG h ≤ 0) :
    optXi h η ≤ (1 - η⁻¹) ^ ((5 : ℝ) / 3) ∧
      (1 - η⁻¹) ^ ((5 : ℝ) / 3) ≤ tStar ^ ((10 : ℝ) / 3) ∧
      (optXi h η = tStar ^ ((10 : ℝ) / 3) ↔
        η = (1 - tStar ^ 2)⁻¹ ∧ h =ᵐ[volume] cutoff3 (Real.sqrt η)) := by
  have hη0 : 0 < η := by linarith
  have ht0 := tStar_mem_Ioo.1
  have ht1 := tStar_mem_Ioo.2
  let h0 := cutoff3 (Real.sqrt η)
  have hh0_int : Integrable (fun q : E3 => η - h0 q) volume := by
    have := (admissible_cutoff3 (Real.sqrt_nonneg η)).2
    rwa [Real.sq_sqrt (le_of_lt hη0)] at this
  have hpt : ∀ q : E3, η - h0 q ≤ η - h q := by
    intro q
    rcases hh.2.2.1 q with ⟨_, hle_p, hle_η⟩
    have : h q ≤ h0 q := by
      simp only [h0, cutoff3, Real.sq_sqrt (le_of_lt hη0)]
      exact le_min hle_p hle_η
    linarith
  have hI_le : optI h0 η ≤ optI h η := by
    unfold optI
    exact mul_le_mul_of_nonneg_left (integral_mono hh0_int hh.2.2.2 hpt) (by positivity)
  have hI0_eq : optI h0 η = η ^ ((5 : ℝ) / 2) / (15 * Real.pi ^ 2) :=
    optI_cutoff3_sqrt (le_of_lt hη0)
  have h15I0 : 15 * Real.pi ^ 2 * optI h0 η = η ^ ((5 : ℝ) / 2) := by
    rw [hI0_eq]; field_simp [ne_of_gt Real.pi_pos]
  have h15I_ge : η ^ ((5 : ℝ) / 2) ≤ 15 * Real.pi ^ 2 * optI h η := by
    rw [← h15I0]
    exact mul_le_mul_of_nonneg_left hI_le (by positivity)
  have hden_eq : (η ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = η ^ ((5 : ℝ) / 3) := by
    rw [← Real.rpow_mul (le_of_lt hη0)]; norm_num
  have hpow_le : η ^ ((5 : ℝ) / 3) ≤ (15 * Real.pi ^ 2 * optI h η) ^ ((2 : ℝ) / 3) := by
    rw [← hden_eq]
    exact Real.rpow_le_rpow (by positivity) h15I_ge (by norm_num)
  have hXi_eq_ratio : (η - 1) ^ ((5 : ℝ) / 3) / η ^ ((5 : ℝ) / 3) = (1 - η⁻¹) ^ ((5 : ℝ) / 3) := by
    rw [← Real.div_rpow (by linarith) (le_of_lt hη0)]
    congr 1; field_simp [ne_of_gt hη0]
  have hXi_le1 : optXi h η ≤ (1 - η⁻¹) ^ ((5 : ℝ) / 3) := by
    unfold optXi
    rw [← hXi_eq_ratio]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
  have h1mt2_pos : 0 < 1 - tStar ^ 2 := by nlinarith
  have hinv_ge : 1 - tStar ^ 2 ≤ η⁻¹ := by
    have := inv_anti₀ hη0 hηle
    rwa [inv_inv] at this
  have h1minv_le : 1 - η⁻¹ ≤ tStar ^ 2 := by linarith
  have h1minv_pos : 0 < 1 - η⁻¹ := by
    have : η⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη1
    linarith
  have htStar_pow : (tStar ^ 2) ^ ((5 : ℝ) / 3) = tStar ^ ((10 : ℝ) / 3) := by
    rw [← Real.rpow_natCast tStar 2, ← Real.rpow_mul (le_of_lt ht0)]
    norm_num
  have hXi_le2 : (1 - η⁻¹) ^ ((5 : ℝ) / 3) ≤ tStar ^ ((10 : ℝ) / 3) := by
    rw [← htStar_pow]
    exact Real.rpow_le_rpow (le_of_lt h1minv_pos) h1minv_le (by norm_num)
  refine ⟨hXi_le1, hXi_le2, ?_⟩
  constructor
  · intro heq
    have heq1 : optXi h η = (1 - η⁻¹) ^ ((5 : ℝ) / 3) := le_antisymm hXi_le1 (by linarith)
    have heq2 : (1 - η⁻¹) ^ ((5 : ℝ) / 3) = tStar ^ ((10 : ℝ) / 3) := le_antisymm hXi_le2 (by linarith)
    have hη_eq : η = (1 - tStar ^ 2)⁻¹ := by
      rw [← htStar_pow] at heq2
      have hbase : 1 - η⁻¹ = tStar ^ 2 := by
        have h1 := congrArg (fun x : ℝ => x ^ ((3 : ℝ) / 5)) heq2
        rw [← Real.rpow_mul (le_of_lt h1minv_pos), ← Real.rpow_mul (sq_nonneg tStar)] at h1
        norm_num at h1
        exact h1
      have hinv : η⁻¹ = 1 - tStar ^ 2 := by linarith
      rw [← inv_inv η, hinv]
    have hI_eq : optI h η = optI h0 η := by
      unfold optXi at heq1
      rw [← hXi_eq_ratio] at heq1
      have hnum_ne : (η - 1) ^ ((5 : ℝ) / 3) ≠ 0 := ne_of_gt (by positivity)
      have hden_eq' : (15 * Real.pi ^ 2 * optI h η) ^ ((2 : ℝ) / 3) = η ^ ((5 : ℝ) / 3) := by
        have h1 : (η - 1) ^ ((5 : ℝ) / 3) / (15 * Real.pi ^ 2 * optI h η) ^ ((2 : ℝ) / 3) =
            (η - 1) ^ ((5 : ℝ) / 3) / η ^ ((5 : ℝ) / 3) := heq1
        have hp1 : 0 < (15 * Real.pi ^ 2 * optI h η) ^ ((2 : ℝ) / 3) := lt_of_lt_of_le (by positivity) hpow_le
        have hp2 : 0 < η ^ ((5 : ℝ) / 3) := by positivity
        rw [div_eq_div_iff (ne_of_gt hp1) (ne_of_gt hp2)] at h1
        exact mul_left_cancel₀ hnum_ne h1.symm
      rw [← hden_eq] at hden_eq'
      have h15_eq : 15 * Real.pi ^ 2 * optI h η = η ^ ((5 : ℝ) / 2) := by
        have h1 := congrArg (fun x : ℝ => x ^ ((3 : ℝ) / 2)) hden_eq'
        have hnn : 0 ≤ 15 * Real.pi ^ 2 * optI h η := le_trans (by positivity) h15I_ge
        rw [← Real.rpow_mul hnn, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        exact h1
      rw [← h15I0] at h15_eq
      exact mul_left_cancel₀ (by positivity) h15_eq
    have hae : h =ᵐ[volume] h0 := by
      have hsub0 : (∫ q : E3, (h0 q - h q)) = 0 := by
        have h1 : (∫ q : E3, (η - h q)) - (∫ q : E3, (η - h0 q)) = 0 := by
          unfold optI at hI_eq
          have := mul_left_cancel₀ (by positivity : (1 / (2 * Real.pi) ^ 3 : ℝ) ≠ 0) hI_eq
          linarith
        rw [← integral_sub hh.2.2.2 hh0_int] at h1
        have hrew : (fun q : E3 => (η - h q) - (η - h0 q)) = fun q : E3 => h0 q - h q := by
          ext q; ring
        rwa [hrew] at h1
      have hsub_int : Integrable (fun q : E3 => h0 q - h q) volume := by
        have hrew : (fun q : E3 => h0 q - h q) = fun q : E3 => (η - h q) - (η - h0 q) := by
          ext q; ring
        rw [hrew]; exact hh.2.2.2.sub hh0_int
      have hsub_nn : 0 ≤ᵐ[volume] fun q : E3 => h0 q - h q :=
        Filter.Eventually.of_forall fun q => show (0 : ℝ) ≤ h0 q - h q by linarith [hpt q]
      have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae hsub_nn hsub_int).mp hsub0
      filter_upwards [hzero_ae] with q hq
      dsimp only [Pi.zero_apply] at hq
      linarith
    exact ⟨hη_eq, hae⟩
  · rintro ⟨rfl, hae⟩
    have hI_eq : optI h (1 - tStar ^ 2)⁻¹ = optI h0 (1 - tStar ^ 2)⁻¹ := by
      unfold optI
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hae] with q hq
      rw [hq]
    unfold optXi
    rw [hI_eq, h15I0, hden_eq, hXi_eq_ratio, inv_inv, sub_sub_cancel, htStar_pow]

/-- Proposition 5.1(ii): for `η > (1 - t_*²)⁻¹`, there is a unique `c > 0` such that
`G(h_c) = 0`, and for that `c`, every `h` satisfying `MeasurableSplitting3 h η` and `optG h ≤ 0`
obeys `I(h, η) ≥ I(h_c, η)` (with equality iff `h = h_c` a.e.) and `Ξ(h, η) ≤ Ξ(h_c, η)`. -/
theorem prop_opt_fixed_eta_gt {η : ℝ} (hη : (1 - tStar ^ 2)⁻¹ < η) :
    (∃! c : ℝ, 0 < c ∧ optG (flatBottomCutoff3 η c) = 0) ∧
    ∀ {c : ℝ}, 0 < c → optG (flatBottomCutoff3 η c) = 0 →
      ∀ {h : E3 → ℝ}, MeasurableSplitting3 h η → optG h ≤ 0 →
        optI (flatBottomCutoff3 η c) η ≤ optI h η ∧
        optXi h η ≤ optXi (flatBottomCutoff3 η c) η ∧
        (optI h η = optI (flatBottomCutoff3 η c) η ↔
          h =ᵐ[volume] flatBottomCutoff3 η c) := by
  have ht0 := tStar_mem_Ioo.1
  have ht1 := tStar_mem_Ioo.2
  have h1mt2_pos : 0 < 1 - tStar ^ 2 := by nlinarith
  have h1mt2_lt1 : 1 - tStar ^ 2 < 1 := by nlinarith
  have hη1 : 1 < η := by
    have h1 : 1 < (1 - tStar ^ 2)⁻¹ := (one_lt_inv₀ h1mt2_pos).mpr h1mt2_lt1
    linarith
  have hη0 : 0 < η := by linarith
  constructor
  · have hG0_pos : 0 < optG (flatBottomCutoff3 η 0) := by
      have heq := optG_flatBottomCutoff3_eq hη1 le_rfl
      dsimp only at heq
      rw [heq]
      have hΔ0 : optDelta (0 / (η + 0)) (Real.sqrt ((η - 1) / (η + 0))) = 0 := by
        unfold optDelta; simp
      rw [hΔ0, add_zero]
      have ht_gt : tStar < Real.sqrt ((η - 1) / (η + 0)) := by
        rw [Real.lt_sqrt (le_of_lt ht0)]
        have hinv := inv_strictAnti₀ (inv_pos.mpr h1mt2_pos) hη
        rw [inv_inv] at hinv
        have hrew : (η - 1) / (η + 0) = 1 - η⁻¹ := by
          rw [add_zero]; field_simp [ne_of_gt hη0]
        rw [hrew]; linarith
      have ht_lt1 : Real.sqrt ((η - 1) / (η + 0)) < 1 := by
        rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]
        linarith
      have hPhi_gt : 1 < Phi (Real.sqrt ((η - 1) / (η + 0))) := by
        conv_lhs => rw [← Phi_tStar]
        exact strictMonoOn_Phi ⟨le_of_lt ht0, ht1⟩ ⟨Real.sqrt_nonneg _, ht_lt1⟩ ht_gt
      have hκ_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
      have hPhi_gt' : 1 < Phi (Real.sqrt ((η - 1) / η)) := by simpa [add_zero] using hPhi_gt
      rw [add_zero]
      exact mul_pos (div_pos hκ_pos (by positivity)) (sub_pos.mpr hPhi_gt')
    obtain ⟨chi, hchi_pos, hGchi_neg⟩ := exists_optG_flatBottom_neg hη1
    have hcont : ContinuousOn (fun c : ℝ => optG (flatBottomCutoff3 η c)) (Set.Icc 0 chi) :=
      (continuousOn_optG_flatBottom hη1).mono (fun x hx => hx.1)
    have h0mem : (0 : ℝ) ∈ Set.Icc (optG (flatBottomCutoff3 η chi)) (optG (flatBottomCutoff3 η 0)) :=
      ⟨le_of_lt hGchi_neg, le_of_lt hG0_pos⟩
    obtain ⟨c0, hc0_mem, hc0_eq⟩ := intermediate_value_Icc' (le_of_lt hchi_pos) hcont h0mem
    have hc0_pos : 0 < c0 := by
      refine lt_of_le_of_ne hc0_mem.1 ?_
      intro h0; rw [← h0] at hc0_eq; linarith
    refine ⟨c0, ⟨hc0_pos, hc0_eq⟩, ?_⟩
    rintro c ⟨hc_pos, hc_eq⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := strictAntiOn_optG_flatBottom hη1 (le_of_lt hc_pos) (le_of_lt hc0_pos) hlt
      linarith
    · have := strictAntiOn_optG_flatBottom hη1 (le_of_lt hc0_pos) (le_of_lt hc_pos) hgt
      linarith
  · intro c hc hGc h hh hGh
    let hcFun := flatBottomCutoff3 η c
    have hGc' : optG hcFun = 0 := hGc
    have hhc_meas : MeasurableSplitting3 hcFun η :=
      measurableSplitting3_flatBottomCutoff3 (le_of_lt hη0) (le_of_lt hc)
    let ν : ℝ := (1 + c) ^ 2
    have hν_pos : 0 < ν := by positivity
    let L : E3 → ℝ → ℝ := fun q y => (η - y) + ν * (1 / (‖q‖ ^ 2 - y + 1) - 1 / ‖q‖ ^ 2)
    have hL_ge : ∀ q : E3, 0 ≤ L q (h q) - L q (hcFun q) ∧
        (L q (h q) - L q (hcFun q) = 0 → h q = hcFun q) := by
      intro q
      rcases hh.2.2.1 q with ⟨hh0, hh_p, hh_η⟩
      let d : ℝ := ‖q‖ ^ 2 - h q + 1
      let d0 : ℝ := ‖q‖ ^ 2 - hcFun q + 1
      have hd_pos : 0 < d := by dsimp [d]; linarith
      have hd0_pos : 0 < d0 := by
        have := hhc_meas.2.2.1 q; dsimp [d0]; linarith
      have hfac : L q (h q) - L q (hcFun q) =
          (d - d0) * (d * d0 - (1 + c) ^ 2) / (d * d0) := by
        have h1 : L q (h q) - L q (hcFun q) =
            (hcFun q - h q) + (1 + c) ^ 2 * (1 / d - 1 / d0) := by
          dsimp only [L, ν, d, d0]; ring
        rw [h1]
        have hdd : hcFun q - h q = d - d0 := by dsimp only [d, d0]; ring
        rw [hdd]
        field_simp [ne_of_gt hd_pos, ne_of_gt hd0_pos]
        ring
      rw [hfac]
      by_cases h1 : ‖q‖ ^ 2 ≤ c
      · have hy0 : hcFun q = 0 := by
          simp only [hcFun, flatBottomCutoff3, max_eq_right (by linarith : ‖q‖ ^ 2 - c ≤ 0),
            min_eq_right (le_of_lt hη0)]
        have hd_le : d ≤ d0 := by dsimp [d, d0]; rw [hy0]; linarith
        have hd0_le : d0 ≤ 1 + c := by dsimp [d0]; rw [hy0]; linarith
        have hd_le_c : d ≤ 1 + c := le_trans hd_le hd0_le
        have hprod_le : d * d0 ≤ (1 + c) ^ 2 := by nlinarith
        refine ⟨div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
          (le_of_lt (mul_pos hd_pos hd0_pos)), fun h0 => ?_⟩
        have hnum0 : (d - d0) * (d * d0 - (1 + c) ^ 2) = 0 :=
          (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt (mul_pos hd_pos hd0_pos))
        rcases mul_eq_zero.mp hnum0 with hdd | hdd2
        · dsimp [d, d0] at hdd; linarith
        · have hdeq : d = 1 + c ∧ d0 = 1 + c := by
            have h1' : d * d0 ≤ (1 + c) * d0 := mul_le_mul_of_nonneg_right hd_le_c (le_of_lt hd0_pos)
            have h2' : (1 + c) * d0 ≤ (1 + c) ^ 2 := by nlinarith
            constructor <;> nlinarith
          dsimp [d, d0] at hdeq; linarith
      · push Not at h1
        by_cases h2 : ‖q‖ ^ 2 < c + η
        · have hy0 : hcFun q = ‖q‖ ^ 2 - c := by
            simp only [hcFun, flatBottomCutoff3, max_eq_left (by linarith : 0 ≤ ‖q‖ ^ 2 - c),
              min_eq_right (by linarith : ‖q‖ ^ 2 - c ≤ η)]
          have hd0_eq : d0 = 1 + c := by dsimp [d0]; rw [hy0]; ring
          have hsimp : (d - d0) * (d * d0 - (1 + c) ^ 2) / (d * d0) =
              (d - (1 + c)) ^ 2 / d := by
            rw [hd0_eq]; field_simp [ne_of_gt hd_pos, ne_of_gt (by linarith : 0 < 1 + c)]
          rw [hsimp]
          refine ⟨div_nonneg (sq_nonneg _) (le_of_lt hd_pos), fun h0 => ?_⟩
          have hsq0 : (d - (1 + c)) ^ 2 = 0 :=
            (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hd_pos)
          have : d = 1 + c := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          dsimp [d] at this; rw [hy0]; linarith
        · push Not at h2
          have hy0 : hcFun q = η := by
            simp only [hcFun, flatBottomCutoff3, max_eq_left (by linarith : 0 ≤ ‖q‖ ^ 2 - c),
              min_eq_left (by linarith : η ≤ ‖q‖ ^ 2 - c)]
          have hd_ge : d0 ≤ d := by dsimp [d, d0]; rw [hy0]; linarith
          have hd0_ge : 1 + c ≤ d0 := by dsimp [d0]; rw [hy0]; linarith
          have hd_ge_c : 1 + c ≤ d := le_trans hd0_ge hd_ge
          have hprod_ge : (1 + c) ^ 2 ≤ d * d0 := by nlinarith
          refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith))
            (le_of_lt (mul_pos hd_pos hd0_pos)), fun h0 => ?_⟩
          have hnum0 : (d - d0) * (d * d0 - (1 + c) ^ 2) = 0 :=
            (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt (mul_pos hd_pos hd0_pos))
          rcases mul_eq_zero.mp hnum0 with hdd | hdd2
          · dsimp [d, d0] at hdd; linarith
          · have hdeq : d = 1 + c ∧ d0 = 1 + c := by
              have h1' : (1 + c) ^ 2 ≤ (1 + c) * d0 := by nlinarith
              have h2' : (1 + c) * d0 ≤ d * d0 := mul_le_mul_of_nonneg_right hd_ge_c (le_of_lt hd0_pos)
              constructor <;> nlinarith
            dsimp [d, d0] at hdeq; linarith
    have hint_Gh := (integrable_optG_integrand hh).const_mul ν
    have hint_Ghc := (integrable_optG_integrand hhc_meas).const_mul ν
    have hL_int_h : Integrable (fun q : E3 => L q (h q)) volume := hh.2.2.2.add hint_Gh
    have hL_int_hc : Integrable (fun q : E3 => L q (hcFun q)) volume := hhc_meas.2.2.2.add hint_Ghc
    have hL_eval_h : (1 / (2 * Real.pi) ^ 3) * (∫ q : E3, L q (h q)) = optI h η + ν * optG h := by
      dsimp only [L]
      rw [integral_add hh.2.2.2 hint_Gh, integral_const_mul, optG_eq_integral]
      unfold optI
      ring
    have hL_eval_hc : (1 / (2 * Real.pi) ^ 3) * (∫ q : E3, L q (hcFun q)) =
        optI hcFun η + ν * optG hcFun := by
      dsimp only [L]
      rw [integral_add hhc_meas.2.2.2 hint_Ghc, integral_const_mul, optG_eq_integral]
      unfold optI
      ring
    have hL_diff_nn : 0 ≤ (optI h η + ν * optG h) - (optI hcFun η + ν * optG hcFun) := by
      rw [← hL_eval_h, ← hL_eval_hc, ← mul_sub, ← integral_sub hL_int_h hL_int_hc]
      exact mul_nonneg (by positivity)
        (integral_nonneg fun q => (hL_ge q).1)
    have hL_diff_nn' : 0 ≤ (optI h η + ν * optG h) - optI hcFun η := by
      rwa [hGc', mul_zero, add_zero] at hL_diff_nn
    have hI_le : optI hcFun η ≤ optI h η := by
      have hνG : ν * optG h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hν_pos) hGh
      linarith only [hL_diff_nn', hνG]
    have hI_hc_pos : 0 < optI hcFun η := by
      rw [optI_flatBottomCutoff3 (le_of_lt hη0) (le_of_lt hc)]
      refine div_pos ?_ (by positivity)
      exact sub_pos.mpr (Real.rpow_lt_rpow (le_of_lt hc) (by linarith) (by norm_num))
    have hXi_le : optXi h η ≤ optXi hcFun η := by
      unfold optXi
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hI_le (by positivity)) (by norm_num)
    refine ⟨hI_le, hXi_le, ?_⟩
    constructor
    · intro hIeq
      have hIeq' : optI h η = optI hcFun η := hIeq
      have hνG : ν * optG h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hν_pos) hGh
      have hL_diff0 : (optI h η + ν * optG h) - (optI hcFun η + ν * optG hcFun) = 0 := by
        rw [hGc', mul_zero, add_zero]
        linarith only [hL_diff_nn', hIeq', hνG]
      rw [← hL_eval_h, ← hL_eval_hc, ← mul_sub, ← integral_sub hL_int_h hL_int_hc] at hL_diff0
      have hint0 : (∫ q : E3, (L q (h q) - L q (hcFun q))) = 0 :=
        (mul_eq_zero.mp hL_diff0).resolve_left (by positivity)
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun q => (hL_ge q).1)
        (hL_int_h.sub hL_int_hc)).mp hint0
      filter_upwards [hae0] with q hq
      exact (hL_ge q).2 hq
    · intro hae
      unfold optI
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hae] with q hq
      rw [hq]

/-! ### Part 3: Lemma 5.2 (`lem_opt_1d`) -/

private lemma optDelta_closed_form {s t : ℝ} (_ht0 : 0 < t) (_ht1 : t < 1)
    (hs0 : 0 < s) (hs : s < 1 - t ^ 2) :
    let a := Real.sqrt (1 - t ^ 2 - s)
    optDelta s t = Real.sqrt s - a * Real.arctan (Real.sqrt s / a) -
      s ^ ((3 : ℝ) / 2) / (3 * (1 - t ^ 2)) := by
  intro a
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha_sq : a ^ 2 = 1 - t ^ 2 - s := Real.sq_sqrt (by linarith)
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  unfold optDelta
  rw [← intervalIntegral.integral_of_le (Real.sqrt_nonneg s)]
  have hF : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.sqrt s),
      HasDerivAt (fun x : ℝ => x - a * Real.arctan (x / a) - x ^ 3 / (3 * (1 - t ^ 2)))
        (u ^ 2 * (s - u ^ 2) / ((1 - t ^ 2) * (1 - t ^ 2 - s + u ^ 2))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
    have h2 : HasDerivAt (fun x : ℝ => a * Real.arctan (x / a))
        (a * (1 / (1 + (u / a) ^ 2) * (1 / a))) u := by
      have hu : HasDerivAt (fun x : ℝ => x / a) (1 / a) u := by
        simpa using (hasDerivAt_id u).div_const a
      exact (hu.arctan).const_mul a
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / (3 * (1 - t ^ 2)))
        (3 * u ^ 2 / (3 * (1 - t ^ 2))) u := by
      simpa using (hasDerivAt_pow 3 u).div_const (3 * (1 - t ^ 2))
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    have hd1 : 1 + (u / a) ^ 2 ≠ 0 := by positivity
    have hd2 : 1 - t ^ 2 - s + u ^ 2 ≠ 0 := by positivity
    have hsub : 1 - t ^ 2 - s = a ^ 2 := ha_sq.symm
    have h1mt2_eq : 1 - t ^ 2 = a ^ 2 + s := by linarith
    rw [hsub]
    field_simp [ne_of_gt ha_pos, ne_of_gt h1mt2_pos, hd1, hd2]
    rw [h1mt2_eq]
    ring
  have hcont : Continuous (fun u : ℝ =>
      u ^ 2 * (s - u ^ 2) / ((1 - t ^ 2) * (1 - t ^ 2 - s + u ^ 2))) := by
    refine (by fun_prop : Continuous (fun u : ℝ => u ^ 2 * (s - u ^ 2))).div
      (by fun_prop) (fun u => ne_of_gt (mul_pos h1mt2_pos (by nlinarith [sq_nonneg u])))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (hcont.intervalIntegrable 0 (Real.sqrt s))]
  have hcube : Real.sqrt s ^ 3 = s ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hs0)]
    norm_num
  simp only [zero_div, Real.arctan_zero, mul_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0),
    hcube]

private lemma optDelta_strictMono_s {t s1 s2 : ℝ} (_ht0 : 0 < t) (_ht1 : t < 1)
    (hs1 : 0 < s1) (h12 : s1 < s2) (hs2 : s2 < 1 - t ^ 2) :
    optDelta s1 t < optDelta s2 t := by
  have hs2_pos : 0 < s2 := lt_trans hs1 h12
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hsq12 : Real.sqrt s1 < Real.sqrt s2 := Real.sqrt_lt_sqrt (le_of_lt hs1) h12
  unfold optDelta
  rw [← intervalIntegral.integral_of_le (Real.sqrt_nonneg s1),
    ← intervalIntegral.integral_of_le (Real.sqrt_nonneg s2)]
  let f1 : ℝ → ℝ := fun u => u ^ 2 * (s1 - u ^ 2) / ((1 - t ^ 2) * (1 - t ^ 2 - s1 + u ^ 2))
  let f2 : ℝ → ℝ := fun u => u ^ 2 * (s2 - u ^ 2) / ((1 - t ^ 2) * (1 - t ^ 2 - s2 + u ^ 2))
  have hc1 : Continuous f1 :=
    (by fun_prop : Continuous (fun u : ℝ => u ^ 2 * (s1 - u ^ 2))).div (by fun_prop)
      (fun u => ne_of_gt (mul_pos h1mt2_pos (by nlinarith [sq_nonneg u])))
  have hc2 : Continuous f2 :=
    (by fun_prop : Continuous (fun u : ℝ => u ^ 2 * (s2 - u ^ 2))).div (by fun_prop)
      (fun u => ne_of_gt (mul_pos h1mt2_pos (by nlinarith [sq_nonneg u])))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc2.intervalIntegrable 0 (Real.sqrt s1))
    (hc2.intervalIntegrable (Real.sqrt s1) (Real.sqrt s2))]
  have hpart1 : (∫ u in (0 : ℝ)..Real.sqrt s1, f1 u) ≤ ∫ u in (0 : ℝ)..Real.sqrt s1, f2 u := by
    refine intervalIntegral.integral_mono_on (Real.sqrt_nonneg s1)
      (hc1.intervalIntegrable 0 (Real.sqrt s1)) (hc2.intervalIntegrable 0 (Real.sqrt s1)) ?_
    intro u hu
    have hu2 : u ^ 2 ≤ s1 := by nlinarith [hu.1, hu.2, Real.sq_sqrt (le_of_lt hs1)]
    have hd2 : 0 < (1 - t ^ 2) * (1 - t ^ 2 - s2 + u ^ 2) :=
      mul_pos h1mt2_pos (by linarith [sq_nonneg u])
    dsimp only [f1, f2]
    exact div_le_div₀ (by nlinarith [sq_nonneg u]) (by nlinarith [sq_nonneg u]) hd2
      (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1mt2_pos))
  have hpart2 : 0 < ∫ u in Real.sqrt s1..Real.sqrt s2, f2 u := by
    refine intervalIntegral.integral_pos hsq12 hc2.continuousOn ?_ ?_
    · intro u hu
      have hu2 : u ^ 2 ≤ s2 := by nlinarith [hu.1, hu.2, Real.sqrt_nonneg s1, Real.sq_sqrt (le_of_lt hs2_pos)]
      exact div_nonneg (mul_nonneg (sq_nonneg u) (by linarith))
        (le_of_lt (mul_pos h1mt2_pos (by linarith [sq_nonneg u])))
    · let m := (Real.sqrt s1 + Real.sqrt s2) / 2
      have hm1 : Real.sqrt s1 < m := by dsimp [m]; linarith
      have hm2 : m < Real.sqrt s2 := by dsimp [m]; linarith
      have hm_pos : 0 < m := lt_trans (Real.sqrt_pos.mpr hs1) hm1
      have hm_sq : m ^ 2 < s2 := by nlinarith [Real.sq_sqrt (le_of_lt hs2_pos)]
      exact ⟨m, ⟨le_of_lt hm1, le_of_lt hm2⟩,
        div_pos (mul_pos (sq_pos_of_pos hm_pos) (by linarith))
          (mul_pos h1mt2_pos (by linarith [sq_nonneg m]))⟩
  linarith

private lemma optDelta_mono_t {s t1 t2 : ℝ} (ht1 : 0 < t1) (h12 : t1 ≤ t2) (ht2 : t2 < 1)
    (hs0 : 0 < s) (hs : s < 1 - t2 ^ 2) :
    optDelta s t1 ≤ optDelta s t2 := by
  have h1mt1 : 0 < 1 - t1 ^ 2 := by nlinarith
  have h1mt2 : 0 < 1 - t2 ^ 2 := by nlinarith
  have hsq_le : 1 - t2 ^ 2 ≤ 1 - t1 ^ 2 := by nlinarith
  unfold optDelta
  rw [← intervalIntegral.integral_of_le (Real.sqrt_nonneg s),
    ← intervalIntegral.integral_of_le (Real.sqrt_nonneg s)]
  refine intervalIntegral.integral_mono_on (Real.sqrt_nonneg s) ?_ ?_ ?_
  · exact ((by fun_prop : Continuous (fun u : ℝ => u ^ 2 * (s - u ^ 2))).div (by fun_prop)
      (fun u => ne_of_gt (mul_pos h1mt1 (by nlinarith [sq_nonneg u])))).intervalIntegrable 0 _
  · exact ((by fun_prop : Continuous (fun u : ℝ => u ^ 2 * (s - u ^ 2))).div (by fun_prop)
      (fun u => ne_of_gt (mul_pos h1mt2 (by nlinarith [sq_nonneg u])))).intervalIntegrable 0 _
  · intro u hu
    have hu2 : u ^ 2 ≤ s := by nlinarith [hu.1, hu.2, Real.sq_sqrt (le_of_lt hs0)]
    have hd2 : 0 < (1 - t2 ^ 2) * (1 - t2 ^ 2 - s + u ^ 2) :=
      mul_pos h1mt2 (by linarith [sq_nonneg u])
    refine div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg u) (by linarith)) hd2 ?_
    exact mul_le_mul hsq_le (by linarith) (by linarith [sq_nonneg u]) (le_of_lt h1mt1)

private lemma optDelta_jensen_gt {s t : ℝ} (_ht0 : 0 < t) (_ht1 : t < 1)
    (hs0 : 0 < s) (hs : s < 1 - t ^ 2) :
    2 * s ^ ((5 : ℝ) / 2) / (15 * (1 - t ^ 2) * (1 - t ^ 2 - 2 * s / 5)) < optDelta s t := by
  let a := 1 - t ^ 2
  have ha : 0 < a := by dsimp [a]; nlinarith
  have ha_ms : 0 < a - s := by dsimp [a]; linarith
  have ha_w0 : 0 < a - 2 * s / 5 := by linarith
  unfold optDelta
  rw [← intervalIntegral.integral_of_le (Real.sqrt_nonneg s)]
  let b := a - 2 * s / 5
  have hb : 0 < b := ha_w0
  let lin : ℝ → ℝ := fun u =>
    u ^ 2 / a * (2 * s / 5 / b + a / b ^ 2 * (s - u ^ 2 - 2 * s / 5))
  let rem : ℝ → ℝ := fun u =>
    u ^ 2 * (s - u ^ 2 - 2 * s / 5) ^ 2 / ((a - s + u ^ 2) * b ^ 2)
  have hdecomp : ∀ u : ℝ,
      u ^ 2 * (s - u ^ 2) / (a * (a - s + u ^ 2)) = lin u + rem u := by
    intro u
    have hd : a - s + u ^ 2 ≠ 0 := by nlinarith [sq_nonneg u]
    have h1 : b ≠ 0 := ne_of_gt hb
    have h2 : a ≠ 0 := ne_of_gt ha
    have hba : a - s + u ^ 2 = b - (s - u ^ 2 - 2 * s / 5) := by dsimp [b]; ring
    dsimp only [lin, rem]
    field_simp [h2, h1, hd]
    rw [hba]
    have hs_eq : s = (s - u ^ 2 - 2 * s / 5) + u ^ 2 + 2 * s / 5 := by ring
    have ha_eq : a = b + 2 * s / 5 := by dsimp [b]; ring
    rw [ha_eq]
    ring
  have hlin_int : (∫ u in (0 : ℝ)..Real.sqrt s, lin u) =
      2 * s ^ ((5 : ℝ) / 2) / (15 * a * b) := by
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.sqrt s),
        HasDerivAt (fun x : ℝ =>
            (x ^ 3 / 3) / a * (2 * s / 5 / b) +
            (1 / b ^ 2) * ((3 * s / 5) * x ^ 3 / 3 - x ^ 5 / 5))
          (lin u) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => (x ^ 3 / 3) / a * (2 * s / 5 / b))
          ((3 * u ^ 2 / 3) / a * (2 * s / 5 / b)) u := by
        simpa using (((hasDerivAt_pow 3 u).div_const 3).div_const a).mul_const (2 * s / 5 / b)
      have h2a : HasDerivAt (fun x : ℝ => (3 * s / 5) * x ^ 3 / 3)
          ((3 * s / 5) * (3 * u ^ 2) / 3) u := by
        simpa using ((hasDerivAt_pow 3 u).const_mul (3 * s / 5)).div_const 3
      have h2b : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (5 * u ^ 4 / 5) u := by
        simpa using (hasDerivAt_pow 5 u).div_const 5
      have h2 := (h2a.sub h2b).const_mul (1 / b ^ 2)
      refine (h1.add h2).congr_deriv ?_
      dsimp only [lin]
      field_simp [ne_of_gt ha, ne_of_gt hb]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous lin).intervalIntegrable 0 (Real.sqrt s))]
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs0)
    have h5 : Real.sqrt s ^ 5 = s ^ ((5 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hs0)]; norm_num
    have hs_r3 : s * Real.sqrt s ^ 3 = s ^ ((5 : ℝ) / 2) := by
      rw [← h5, show (5 : ℕ) = 2 + 3 from rfl, pow_add, hsq]
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0), zero_div,
      mul_zero, sub_zero, add_zero]
    have h0term : (3 * s / 5) * Real.sqrt s ^ 3 / 3 - Real.sqrt s ^ 5 / 5 = 0 := by
      rw [show (3 * s / 5) * Real.sqrt s ^ 3 / 3 = (s * Real.sqrt s ^ 3) / 5 by ring, hs_r3, h5]
      ring
    rw [h0term, mul_zero, add_zero]
    have hnum : Real.sqrt s ^ 3 / 3 / a * (2 * s / 5 / b) =
        2 * (s * Real.sqrt s ^ 3) / (15 * a * b) := by
      field_simp [ne_of_gt ha, ne_of_gt hb]; ring
    rw [hnum, hs_r3]
    ring
  have hrem_cont : Continuous rem :=
    (by fun_prop : Continuous (fun u : ℝ => u ^ 2 * (s - u ^ 2 - 2 * s / 5) ^ 2)).div
      (by fun_prop) (fun u => ne_of_gt (mul_pos (by nlinarith [sq_nonneg u]) (sq_pos_of_pos ha_w0)))
  have hrem_pos : 0 < ∫ u in (0 : ℝ)..Real.sqrt s, rem u := by
    refine intervalIntegral.integral_pos (Real.sqrt_pos.mpr hs0) hrem_cont.continuousOn ?_ ?_
    · intro u _
      exact div_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg _))
        (le_of_lt (mul_pos (by nlinarith [sq_nonneg u]) (sq_pos_of_pos ha_w0)))
    · refine ⟨Real.sqrt s, ⟨Real.sqrt_nonneg s, le_rfl⟩, ?_⟩
      dsimp only [rem]
      rw [Real.sq_sqrt (le_of_lt hs0)]
      have hnum : 0 < s * (s - s - 2 * s / 5) ^ 2 := by
        have : (s - s - 2 * s / 5) ^ 2 = 4 * s ^ 2 / 25 := by ring
        rw [this]; positivity
      exact div_pos hnum (mul_pos (by linarith) (sq_pos_of_pos ha_w0))
  have heq : (∫ u in (0 : ℝ)..Real.sqrt s,
      u ^ 2 * (s - u ^ 2) / ((1 - t ^ 2) * (1 - t ^ 2 - s + u ^ 2))) =
      (∫ u in (0 : ℝ)..Real.sqrt s, lin u) + (∫ u in (0 : ℝ)..Real.sqrt s, rem u) := by
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous lin).intervalIntegrable 0 _)
      (hrem_cont.intervalIntegrable 0 _)]
    exact intervalIntegral.integral_congr fun u _ => hdecomp u
  rw [heq, hlin_int]
  linarith

private lemma arctan_gt_div_one_add_sq {y : ℝ} (hy : 0 < y) :
    y / (1 + y ^ 2) < Real.arctan y := by
  let f : ℝ → ℝ := fun x => Real.arctan x - x / (1 + x ^ 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) y,
      HasDerivAt f (2 * x ^ 2 / (1 + x ^ 2) ^ 2) x := by
    intro x _
    have h1 := Real.hasDerivAt_arctan x
    have hden : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have h2 := (hasDerivAt_id x).div hden (by positivity)
    refine (h1.sub h2).congr_deriv ?_
    have hpos : 1 + x ^ 2 ≠ 0 := by positivity
    dsimp only [id]
    field_simp [hpos]
    ring
  have hsm : StrictMonoOn f (Set.Icc 0 y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 y)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      have hx0 : 0 < x := hx.1
      positivity
  have hlt := hsm ⟨le_rfl, le_of_lt hy⟩ ⟨le_of_lt hy, le_rfl⟩ hy
  dsimp only [f] at hlt hf0
  linarith

private lemma log_ratio_gt_poly {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5) < Real.log ((1 + x) / (1 - x)) := by
  let f : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (2 * u ^ 6 / (1 - u ^ 2)) u := by
    intro u hu
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have h1pu : 0 < 1 + u := by linarith [hu.1]
    have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have ha : HasDerivAt (fun z : ℝ => 1 + z) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    have hb : HasDerivAt (fun z : ℝ => 1 - z) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
    have hlog := (ha.div hb (ne_of_gt h1mu)).log (div_ne_zero (ne_of_gt h1pu) (ne_of_gt h1mu))
    have hp1 : HasDerivAt (fun z : ℝ => z) 1 u := hasDerivAt_id u
    have hp3 : HasDerivAt (fun z : ℝ => z ^ 3 / 3) (3 * u ^ 2 / 3) u := by
      simpa using (hasDerivAt_pow 3 u).div_const 3
    have hp5 : HasDerivAt (fun z : ℝ => z ^ 5 / 5) (5 * u ^ 4 / 5) u := by
      simpa using (hasDerivAt_pow 5 u).div_const 5
    have hpoly := ((hp1.add hp3).add hp5).const_mul 2
    refine (hlog.sub hpoly).congr_deriv ?_
    dsimp only [Pi.div_apply]
    field_simp [ne_of_gt h1mu, ne_of_gt h1pu, ne_of_gt h1mu2]
    ring
  have hsm : StrictMonoOn f (Set.Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 x)
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u ⟨le_of_lt hu.1, le_of_lt hu.2⟩).deriv]
      have hu0 : 0 < u := hu.1
      have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      positivity
  have hlt := hsm ⟨le_rfl, le_of_lt hx0⟩ ⟨le_of_lt hx0, le_rfl⟩ hx0
  dsimp only [f] at hlt hf0
  linarith

private lemma lem_opt_1d_step1 {t : ℝ} (ht0 : 0 < t) (h1 : t ≤ 56 / 100) :
    1 - t ^ 2 < (1 - (t / tStar) ^ 5) ^ ((2 : ℝ) / 5) := by
  have htStar_pos : 0 < tStar := tStar_mem_Ioo.1
  have ht1 : t < 1 := by linarith
  have hratio_lt1 : (t / tStar) ^ 5 < 1 := by
    have ht_lt : t < tStar := lt_of_le_of_lt h1 (lt_trans (by norm_num) tStar_gt_31_div_50)
    have : t / tStar < 1 := (div_lt_one htStar_pos).mpr ht_lt
    exact pow_lt_one₀ (by positivity) this (by norm_num)
  let sCrit : ℝ := (1 - (t / tStar) ^ 5) ^ ((2 : ℝ) / 5)
  have hsCrit_pos : 0 < sCrit := Real.rpow_pos_of_pos (by linarith) _
  have hsCrit_pow : sCrit ^ ((5 : ℝ) / 2) = 1 - (t / tStar) ^ 5 := by
    dsimp [sCrit]; rw [← Real.rpow_mul (by linarith)]; norm_num
  let g : ℝ → ℝ := fun u => (u / tStar) ^ 5 + (1 - u ^ 2) ^ ((5 : ℝ) / 2)
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (5 * u * (u ^ 3 / tStar ^ 5 - (1 - u ^ 2) ^ ((3 : ℝ) / 2))) u := by
    intro u hu
    have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have ha : HasDerivAt (fun z : ℝ => (z / tStar) ^ 5) (5 * (u / tStar) ^ 4 * (1 / tStar)) u := by
      have hcomp := HasDerivAt.comp u (hasDerivAt_pow 5 (u / tStar)) ((hasDerivAt_id u).div_const tStar)
      exact hcomp.congr_deriv (by ring)
    have hinner : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_sub 1
    have hb : HasDerivAt (fun z : ℝ => (1 - z ^ 2) ^ ((5 : ℝ) / 2))
        (((5 : ℝ) / 2) * (1 - u ^ 2) ^ (((5 : ℝ) / 2) - 1) * (-(2 * u))) u :=
      (hinner.rpow_const (Or.inl (ne_of_gt h1mu2))).congr_deriv (by ring)
    refine (ha.add hb).congr_deriv ?_
    have hexp : ((5 : ℝ) / 2) - 1 = (3 : ℝ) / 2 := by norm_num
    rw [hexp, div_pow]
    field_simp [ne_of_gt htStar_pos]
    ring
  let φ : ℝ → ℝ := fun u => u ^ 3 / tStar ^ 5 - (1 - u ^ 2) ^ ((3 : ℝ) / 2)
  have hφ_sm : StrictMonoOn φ (Set.Icc 0 (56 / 100)) := by
    intro u hu v hv huv
    dsimp only [φ]
    have h1' : u ^ 3 / tStar ^ 5 < v ^ 3 / tStar ^ 5 :=
      div_lt_div_of_pos_right (pow_lt_pow_left₀ huv hu.1 (by norm_num)) (by positivity)
    have h2' : (1 - v ^ 2) ^ ((3 : ℝ) / 2) < (1 - u ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_lt_rpow (by nlinarith [hv.1, hv.2]) (by nlinarith [hu.1, hv.2]) (by norm_num)
    linarith
  have hg0 : g 0 = 1 := by simp [g]
  have hg56 : g (56 / 100) < 1 := by
    dsimp only [g]
    have hterm1 : ((56 : ℝ) / 100 / tStar) ^ 5 < 6012 / 10000 := by
      have hlt : (56 : ℝ) / 100 / tStar < (56 / 100) / (31 / 50) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) tStar_gt_31_div_50
      have hpow := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 5 ≠ 0)
      have hnum : ((56 : ℝ) / 100 / (31 / 50)) ^ 5 < 6012 / 10000 := by norm_num
      linarith
    have hterm2 : (1 - ((56 : ℝ) / 100) ^ 2) ^ ((5 : ℝ) / 2) < 3906 / 10000 := by
      have hsq : ((1 - ((56 : ℝ) / 100) ^ 2) ^ ((5 : ℝ) / 2)) ^ (2 : ℝ) < (3906 / 10000 : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hle
      push Not at hle
      have := Real.rpow_le_rpow (by positivity) hle (show (0 : ℝ) ≤ 2 by norm_num)
      linarith
    linarith
  have hgt_lt1 : g t < 1 := by
    by_cases hφt : φ t ≤ 0
    · have hcont : ContinuousOn g (Set.Icc 0 t) := by
        refine ContinuousOn.add (by fun_prop) ?_
        exact ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl (by nlinarith [hu.1, hu.2])
      have hanti : StrictAntiOn g (Set.Icc 0 t) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 t) hcont
        intro u hu
        rw [interior_Icc] at hu
        rw [(hg_deriv u ⟨hu.1, lt_trans hu.2 ht1⟩).deriv]
        have hφu : φ u < 0 := lt_of_lt_of_le
          (hφ_sm ⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) h1⟩ ⟨le_of_lt ht0, h1⟩ hu.2) hφt
        exact mul_neg_of_pos_of_neg (by linarith [hu.1]) hφu
      have := hanti ⟨le_rfl, le_of_lt ht0⟩ ⟨le_of_lt ht0, le_rfl⟩ ht0
      linarith [hg0]
    · push Not at hφt
      rcases eq_or_lt_of_le h1 with rfl | ht_lt56
      · exact hg56
      · have hcont : ContinuousOn g (Set.Icc t (56 / 100)) := by
          refine ContinuousOn.add (by fun_prop) ?_
          exact ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl (by nlinarith [hu.1, hu.2])
        have hmono : StrictMonoOn g (Set.Icc t (56 / 100)) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc t (56 / 100)) hcont
          intro u hu
          rw [interior_Icc] at hu
          rw [(hg_deriv u ⟨lt_trans ht0 hu.1, lt_trans hu.2 (by norm_num)⟩).deriv]
          have hφu : 0 < φ u := lt_trans hφt
            (hφ_sm ⟨le_of_lt ht0, h1⟩ ⟨le_of_lt (lt_trans ht0 hu.1), le_of_lt hu.2⟩ hu.1)
          exact mul_pos (by linarith [lt_trans ht0 hu.1]) hφu
        have := hmono ⟨le_rfl, le_of_lt ht_lt56⟩ ⟨le_of_lt ht_lt56, le_rfl⟩ ht_lt56
        linarith [hg56]
  have hpow_lt : (1 - t ^ 2) ^ ((5 : ℝ) / 2) < sCrit ^ ((5 : ℝ) / 2) := by
    rw [hsCrit_pow]; dsimp only [g] at hgt_lt1; linarith
  by_contra hle
  push Not at hle
  have := Real.rpow_le_rpow (le_of_lt hsCrit_pos) hle (show (0 : ℝ) ≤ 5 / 2 by norm_num)
  linarith

private lemma lem_opt_1d_step2 {t : ℝ} (h2 : 58 / 100 ≤ t) (ht : t < tStar)
    (hge : (1 - (t / tStar) ^ 5) ^ ((2 : ℝ) / 5) < 1 - t ^ 2) :
    1 - Phi t < optDelta ((1 - (t / tStar) ^ 5) ^ ((2 : ℝ) / 5)) t := by
  have ht0 : 0 < t := by linarith
  have htStar_pos : 0 < tStar := tStar_mem_Ioo.1
  have htStar_lt1 : tStar < 1 := tStar_mem_Ioo.2
  have ht1 : t < 1 := lt_trans ht htStar_lt1
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hratio_lt1 : (t / tStar) ^ 5 < 1 := by
    have : t / tStar < 1 := (div_lt_one htStar_pos).mpr ht
    exact pow_lt_one₀ (by positivity) this (by norm_num)
  let sCrit : ℝ := (1 - (t / tStar) ^ 5) ^ ((2 : ℝ) / 5)
  have hsCrit_pos : 0 < sCrit := Real.rpow_pos_of_pos (by linarith) _
  have hsCrit_pow : sCrit ^ ((5 : ℝ) / 2) = 1 - (t / tStar) ^ 5 := by
    dsimp [sCrit]; rw [← Real.rpow_mul (by linarith)]; norm_num
  let R : ℝ → ℝ := fun u => 1 - (15 / 2) * (1 - u ^ 2) ^ 2 * (1 - Phi u)
  have hRtStar : R tStar = 1 := by simp [R, Phi_tStar]
  have hR_ode : ∀ u ∈ Set.Icc t tStar,
      HasDerivAt (fun x : ℝ => x ^ (-5 : ℤ) * R x)
        (4 * (1 - R u) / (u ^ 6 * (1 - u ^ 2))) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ht0 hu.1
    have hu_lt1 : u < 1 := lt_of_le_of_lt hu.2 htStar_lt1
    have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
    have hPhi_d := hasDerivAt_Phi (t := u) ⟨by linarith, hu_lt1⟩
    have hlog_eq : (1 / 2) * Real.log ((1 + u) / (1 - u)) =
        (Phi u - 1 / (3 * (1 - u ^ 2))) / u := by
      unfold Phi; field_simp [ne_of_gt hu_pos, ne_of_gt h1mu2]; ring
    have hR_d : HasDerivAt R
        (30 * u * (1 - u ^ 2) * (1 - Phi u) +
          (15 / 2) * (1 - u ^ 2) ^ 2 *
            (2 * u / (3 * (1 - u ^ 2) ^ 2) + (1 / 2) * Real.log ((1 + u) / (1 - u)) +
              u / (1 - u ^ 2))) u := by
      have h1' : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2)
          (2 * (1 - u ^ 2) * (-(2 * u))) u := by
        have hcomp := HasDerivAt.comp u (hasDerivAt_pow 2 (1 - u ^ 2)) ((hasDerivAt_pow 2 u).const_sub 1)
        exact hcomp.congr_deriv (by ring)
      have h2' : HasDerivAt (fun x : ℝ => 1 - Phi x)
          (-(2 * u / (3 * (1 - u ^ 2) ^ 2) + (1 / 2) * Real.log ((1 + u) / (1 - u)) +
            u / (1 - u ^ 2))) u := hPhi_d.const_sub 1
      have h3' := (h1'.const_mul (15 / 2)).mul h2'
      refine (h3'.const_sub 1).congr_deriv ?_
      ring
    have hpow_d : HasDerivAt (fun x : ℝ => x ^ (-5 : ℤ)) ((-5 : ℤ) * u ^ (-5 - 1 : ℤ)) u :=
      hasDerivAt_zpow (-5) u (Or.inl (ne_of_gt hu_pos))
    refine (hpow_d.mul hR_d).congr_deriv ?_
    have hzm5 : u ^ (-5 : ℤ) = 1 / u ^ 5 := by rw [zpow_neg, one_div]; norm_cast
    have hzm6 : u ^ (-5 - 1 : ℤ) = 1 / u ^ 6 := by
      rw [show (-5 - 1 : ℤ) = -(6 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
    rw [hzm5, hzm6, hlog_eq]
    dsimp only [R]
    push_cast
    field_simp [ne_of_gt hu_pos, ne_of_gt h1mu2]
    ring
  have hcont_rhs : ContinuousOn (fun u : ℝ => 4 * (1 - R u) / (u ^ 6 * (1 - u ^ 2)))
      (Set.Icc t tStar) := by
    have hPhi_c : ContinuousOn Phi (Set.Icc t tStar) :=
      continuousOn_Phi.mono fun u hu => ⟨le_of_lt (lt_of_lt_of_le ht0 hu.1), lt_of_le_of_lt hu.2 htStar_lt1⟩
    have hR_c : ContinuousOn R (Set.Icc t tStar) := by
      dsimp only [R]
      exact continuousOn_const.sub ((continuousOn_const.mul (by fun_prop)).mul
        (continuousOn_const.sub hPhi_c))
    refine (continuousOn_const.mul (continuousOn_const.sub hR_c)).div (by fun_prop) ?_
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ht0 hu.1
    have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, htStar_lt1]
    exact ne_of_gt (mul_pos (pow_pos hu_pos 6) h1mu2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hR_ode u (by rwa [Set.uIcc_of_le (le_of_lt ht)] at hu))
    (hcont_rhs.intervalIntegrable_of_Icc (le_of_lt ht))
  rw [hRtStar, mul_one] at hftc
  have hmono_integrand : ∀ u ∈ Set.Icc t tStar,
      4 * (1 - R u) / (u ^ 6 * (1 - u ^ 2)) ≤
        (4 * (1 - R t) / (1 - t ^ 2)) * (1 / u ^ 6) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ht0 hu.1
    have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, htStar_lt1]
    have h1_u : (1 - R u) / (1 - u ^ 2) = (15 / 2) * (1 - u ^ 2) * (1 - Phi u) := by
      dsimp only [R]; field_simp [ne_of_gt h1mu2]; ring
    have h1_t : (1 - R t) / (1 - t ^ 2) = (15 / 2) * (1 - t ^ 2) * (1 - Phi t) := by
      dsimp only [R]; field_simp [ne_of_gt h1mt2_pos]; ring
    have hPhi_le : Phi t ≤ Phi u := by
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (strictMonoOn_Phi ⟨le_of_lt ht0, ht1⟩
          ⟨le_of_lt hu_pos, lt_of_le_of_lt hu.2 htStar_lt1⟩ hlt)
    have hPhi_le1 : Phi u ≤ 1 := by
      rw [← Phi_tStar]
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (strictMonoOn_Phi ⟨le_of_lt hu_pos, lt_of_le_of_lt hu.2 htStar_lt1⟩
          ⟨le_of_lt htStar_pos, htStar_lt1⟩ hlt)
    have hle_ratio : (1 - R u) / (1 - u ^ 2) ≤ (1 - R t) / (1 - t ^ 2) := by
      rw [h1_u, h1_t]
      have hsq : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith [hu.1, ht0]
      nlinarith only [hPhi_le, hPhi_le1, h1mu2, hsq]
    calc 4 * (1 - R u) / (u ^ 6 * (1 - u ^ 2))
        = 4 * ((1 - R u) / (1 - u ^ 2)) * (1 / u ^ 6) := by
          field_simp [ne_of_gt hu_pos, ne_of_gt h1mu2]
      _ ≤ 4 * ((1 - R t) / (1 - t ^ 2)) * (1 / u ^ 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_ratio (by norm_num))
            (by positivity)
      _ = (4 * (1 - R t) / (1 - t ^ 2)) * (1 / u ^ 6) := by ring
  have hint_u6 : (∫ u in t..tStar, (1 : ℝ) / u ^ 6) = (t ^ (-5 : ℤ) - tStar ^ (-5 : ℤ)) / 5 := by
    have hF : ∀ u ∈ Set.uIcc t tStar,
        HasDerivAt (fun x : ℝ => -(x ^ (-5 : ℤ)) / 5) (1 / u ^ 6) u := by
      intro u hu
      rw [Set.uIcc_of_le (le_of_lt ht)] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ht0 hu.1
      have h1' := ((hasDerivAt_zpow (-5) u (Or.inl (ne_of_gt hu_pos))).neg).div_const 5
      refine h1'.congr_deriv ?_
      have hzm6 : u ^ (-5 - 1 : ℤ) = 1 / u ^ 6 := by
        rw [show (-5 - 1 : ℤ) = -(6 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
      rw [hzm6]; push_cast; ring
    have hcont6 : ContinuousOn (fun u : ℝ => (1 : ℝ) / u ^ 6) (Set.Icc t tStar) :=
      continuousOn_const.div (by fun_prop) fun u hu =>
        ne_of_gt (pow_pos (lt_of_lt_of_le ht0 hu.1) 6)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (hcont6.intervalIntegrable_of_Icc (le_of_lt ht))]
    ring
  have hcont_bnd : ContinuousOn (fun u : ℝ => (4 * (1 - R t) / (1 - t ^ 2)) * (1 / u ^ 6))
      (Set.Icc t tStar) :=
    continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun u hu =>
      ne_of_gt (pow_pos (lt_of_lt_of_le ht0 hu.1) 6))
  have hode_raw : tStar ^ (-5 : ℤ) - t ^ (-5 : ℤ) * R t ≤
      (4 * (1 - R t) / (1 - t ^ 2)) * ((t ^ (-5 : ℤ) - tStar ^ (-5 : ℤ)) / 5) := by
    rw [← hftc, ← hint_u6, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (le_of_lt ht)
      (hcont_rhs.intervalIntegrable_of_Icc (le_of_lt ht))
      (hcont_bnd.intervalIntegrable_of_Icc (le_of_lt ht)) hmono_integrand
  have hode : (t / tStar) ^ 5 - R t ≤
      (4 * sCrit ^ ((5 : ℝ) / 2) / (5 * (1 - t ^ 2))) * (1 - R t) := by
    have hmul := mul_le_mul_of_nonneg_left hode_raw (le_of_lt (pow_pos ht0 5))
    have hzm5_t : t ^ 5 * t ^ (-5 : ℤ) = 1 := by
      rw [zpow_neg, show (t ^ (5 : ℤ)) = t ^ (5 : ℕ) by norm_cast,
        mul_inv_cancel₀ (ne_of_gt (pow_pos ht0 5))]
    have hzm5_ts : t ^ 5 * tStar ^ (-5 : ℤ) = (t / tStar) ^ 5 := by
      rw [zpow_neg, show (tStar ^ (5 : ℤ)) = tStar ^ (5 : ℕ) by norm_cast,
        div_pow, div_eq_mul_inv]
    have hL : t ^ 5 * (tStar ^ (-5 : ℤ) - t ^ (-5 : ℤ) * R t) = (t / tStar) ^ 5 - R t := by
      rw [mul_sub, hzm5_ts, ← mul_assoc, hzm5_t, one_mul]
    have hR_eq : t ^ 5 * ((4 * (1 - R t) / (1 - t ^ 2)) * ((t ^ (-5 : ℤ) - tStar ^ (-5 : ℤ)) / 5)) =
        (4 * sCrit ^ ((5 : ℝ) / 2) / (5 * (1 - t ^ 2))) * (1 - R t) := by
      rw [hsCrit_pow]
      have h1' : t ^ 5 * (t ^ (-5 : ℤ) - tStar ^ (-5 : ℤ)) = 1 - (t / tStar) ^ 5 := by
        rw [mul_sub, hzm5_t, hzm5_ts]
      have hstep1 : t ^ 5 * ((4 * (1 - R t) / (1 - t ^ 2)) * ((t ^ (-5 : ℤ) - tStar ^ (-5 : ℤ)) / 5)) =
          (4 * (1 - R t) / (5 * (1 - t ^ 2))) * (t ^ 5 * (t ^ (-5 : ℤ) - tStar ^ (-5 : ℤ))) := by
        field_simp [ne_of_gt h1mt2_pos]
      rw [hstep1, h1']
      ring
    linarith only [hmul, hL, hR_eq]
  have hsCrit_small : 4 * sCrit ^ ((5 : ℝ) / 2) ≤ 2 * sCrit := by
    have hratio_ge : (58 / 100) / (5 / 8) < t / tStar := by
      have h1' : (58 / 100 : ℝ) / (5 / 8) < (58 / 100) / tStar :=
        div_lt_div_of_pos_left (by norm_num) htStar_pos tStar_lt_5_div_8
      have h2' : (58 / 100 : ℝ) / tStar ≤ t / tStar :=
        div_le_div_of_nonneg_right h2 (le_of_lt htStar_pos)
      linarith only [h1', h2']
    have h1m_le : 1 - (t / tStar) ^ 5 ≤ 1 - ((58 / 100 : ℝ) / (5 / 8)) ^ 5 := by
      have := pow_lt_pow_left₀ hratio_ge (by norm_num) (by norm_num : 5 ≠ 0)
      linarith only [this]
    have hsCrit_pow3 : sCrit ^ ((3 : ℝ) / 2) ≤ 1 / 2 := by
      have h6 : (sCrit ^ ((3 : ℝ) / 2)) ^ (5 : ℕ) ≤ (1 / 2 : ℝ) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (le_of_lt hsCrit_pos)]
        have h152 : ((3 : ℝ) / 2) * (5 : ℕ) = ((5 : ℝ) / 2) * (3 : ℕ) := by norm_num
        rw [h152, Real.rpow_mul (le_of_lt hsCrit_pos), hsCrit_pow, Real.rpow_natCast]
        have hnum : (1 - ((58 / 100 : ℝ) / (5 / 8)) ^ 5) ^ (3 : ℕ) ≤ (1 / 2 : ℝ) ^ (5 : ℕ) := by
          norm_num
        exact le_trans (pow_le_pow_left₀ (by linarith only [hratio_lt1]) h1m_le 3) hnum
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 5 ≠ 0)
      linarith only [h6, this]
    have hfac : sCrit ^ ((5 : ℝ) / 2) = sCrit * sCrit ^ ((3 : ℝ) / 2) := by
      conv_lhs => rw [show ((5 : ℝ) / 2) = 1 + (3 : ℝ) / 2 by norm_num]
      rw [Real.rpow_add hsCrit_pos, Real.rpow_one]
    rw [hfac]
    nlinarith only [hsCrit_pos, hsCrit_pow3]
  have hjen := optDelta_jensen_gt ht0 ht1 hsCrit_pos hge
  have h1mRt_pos : 0 < 1 - R t := by
    have hPhi_lt1 : Phi t < 1 := by
      rw [← Phi_tStar]
      exact strictMonoOn_Phi ⟨le_of_lt ht0, ht1⟩ ⟨le_of_lt htStar_pos, htStar_lt1⟩ ht
    have h1mPhi : 0 < 1 - Phi t := by linarith only [hPhi_lt1]
    have hR_sub : 1 - R t = (15 / 2) * (1 - t ^ 2) ^ 2 * (1 - Phi t) := by dsimp [R]; ring
    rw [hR_sub]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos h1mt2_pos)) h1mPhi
  have hstep : (t / tStar) ^ 5 - R t ≤ (2 * sCrit / (5 * (1 - t ^ 2))) * (1 - R t) := by
    refine le_trans hode ?_
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt h1mRt_pos)
    exact div_le_div_of_nonneg_right hsCrit_small (by positivity)
  have hmain : 1 - Phi t ≤
      2 * sCrit ^ ((5 : ℝ) / 2) / (15 * (1 - t ^ 2) * (1 - t ^ 2 - 2 * sCrit / 5)) := by
    have hd_pos : 0 < 1 - t ^ 2 - 2 * sCrit / 5 := by linarith only [hge, hsCrit_pos]
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) h1mt2_pos) hd_pos)]
    have hRt_def : 1 - R t = (15 / 2) * (1 - t ^ 2) ^ 2 * (1 - Phi t) := by dsimp [R]; ring
    have hcomb : (1 - R t) * (1 - 2 * sCrit / (5 * (1 - t ^ 2))) ≤ sCrit ^ ((5 : ℝ) / 2) := by
      rw [hsCrit_pow]; linarith only [hstep]
    have hrew : (1 - t ^ 2) * (1 - 2 * sCrit / (5 * (1 - t ^ 2))) = 1 - t ^ 2 - 2 * sCrit / 5 := by
      field_simp [ne_of_gt h1mt2_pos]
    have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 2 by norm_num)
    rw [hRt_def] at hmul
    have hlhs_eq : (1 - Phi t) * (15 * (1 - t ^ 2) * (1 - t ^ 2 - 2 * sCrit / 5)) =
        2 * ((15 / 2) * (1 - t ^ 2) ^ 2 * (1 - Phi t) * (1 - 2 * sCrit / (5 * (1 - t ^ 2)))) := by
      rw [← hrew]; ring
    rw [hlhs_eq]
    exact hmul
  linarith only [hmain, hjen]

private lemma lem_opt_1d_step3 {t : ℝ} (h1 : 56 / 100 < t) (h2 : t < 58 / 100)
    (hge : (1 - (t / tStar) ^ 5) ^ ((2 : ℝ) / 5) < 1 - t ^ 2) :
    1 - Phi t < optDelta ((1 - (t / tStar) ^ 5) ^ ((2 : ℝ) / 5)) t := by
  have ht0 : 0 < t := by linarith
  have htStar_pos : 0 < tStar := tStar_mem_Ioo.1
  have ht : t < tStar := lt_trans h2 (lt_trans (by norm_num) tStar_gt_31_div_50)
  have ht1 : t < 1 := by linarith
  have hratio_lt1 : (t / tStar) ^ 5 < 1 := by
    have : t / tStar < 1 := (div_lt_one htStar_pos).mpr ht
    exact pow_lt_one₀ (by positivity) this (by norm_num)
  let sCrit : ℝ := (1 - (t / tStar) ^ 5) ^ ((2 : ℝ) / 5)
  have hsCrit_pos : 0 < sCrit := Real.rpow_pos_of_pos (by linarith) _
  have hsCrit_pow : sCrit ^ ((5 : ℝ) / 2) = 1 - (t / tStar) ^ 5 := by
    dsimp [sCrit]; rw [← Real.rpow_mul (by linarith)]; norm_num
  let s0 : ℝ := 604 / 1000
  have hs0_pos : 0 < s0 := by norm_num
  have hs0_lt_sCrit : s0 < sCrit := by
    have hratio_lt : t / tStar < (58 / 100) / (31 / 50) := by
      have h1' : t / tStar < (58 / 100) / tStar := div_lt_div_of_pos_right h2 htStar_pos
      have h2' : (58 / 100 : ℝ) / tStar < (58 / 100) / (31 / 50) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) tStar_gt_31_div_50
      linarith
    have h1m_gt : 1 - ((58 / 100 : ℝ) / (31 / 50)) ^ 5 < 1 - (t / tStar) ^ 5 := by
      have := pow_lt_pow_left₀ hratio_lt (by positivity) (by norm_num : 5 ≠ 0)
      linarith
    have hpow52 : s0 ^ ((5 : ℝ) / 2) < sCrit ^ ((5 : ℝ) / 2) := by
      rw [hsCrit_pow]
      have hsq : (s0 ^ ((5 : ℝ) / 2)) ^ (2 : ℕ) < (1 - ((58 / 100 : ℝ) / (31 / 50)) ^ 5) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hs0_pos)]
        have : ((5 : ℝ) / 2) * (2 : ℕ) = (5 : ℕ) := by norm_num
        rw [this, Real.rpow_natCast]
        dsimp only [s0]
        norm_num
      have hlt_s0 : s0 ^ ((5 : ℝ) / 2) < 1 - ((58 / 100 : ℝ) / (31 / 50)) ^ 5 := by
        by_contra hle
        push Not at hle
        have := pow_le_pow_left₀ (by norm_num) hle 2
        linarith
      linarith
    by_contra hle
    push Not at hle
    have := Real.rpow_le_rpow (le_of_lt hsCrit_pos) hle (show (0 : ℝ) ≤ 5 / 2 by norm_num)
    linarith
  have hΔ_mono : optDelta s0 (56 / 100) < optDelta sCrit t := by
    have h1' : optDelta s0 (56 / 100) ≤ optDelta s0 t :=
      optDelta_mono_t (by norm_num) (le_of_lt h1) ht1 hs0_pos (by nlinarith)
    have h2' : optDelta s0 t < optDelta sCrit t :=
      optDelta_strictMono_s ht0 ht1 hs0_pos hs0_lt_sCrit hge
    exact lt_of_le_of_lt h1' h2'
  have hΔ_lo : (1913 : ℝ) / 10000 < optDelta s0 (56 / 100) := by
    have hcl := optDelta_closed_form (s := s0) (t := 56 / 100) (by norm_num) (by norm_num)
      hs0_pos (by dsimp [s0]; norm_num)
    dsimp only at hcl
    rw [hcl]
    let a0 := Real.sqrt (1 - ((56 : ℝ) / 100) ^ 2 - s0)
    have ha0_sq : a0 ^ 2 = 824 / 10000 := by
      dsimp only [a0, s0]; rw [Real.sq_sqrt (by norm_num)]; norm_num
    have ha0_pos : 0 < a0 := Real.sqrt_pos.mpr (by dsimp [s0]; norm_num)
    have ha0_lt : a0 < 2871 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; dsimp [s0]; norm_num
    have hss0_gt : (7771 : ℝ) / 10000 < Real.sqrt s0 := by
      rw [Real.lt_sqrt (by norm_num)]; dsimp [s0]; norm_num
    have hss0_lt : Real.sqrt s0 < 7772 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; dsimp [s0]; norm_num
    have harctan_sum : Real.arctan (Real.sqrt s0 / a0) =
        Real.pi / 2 - Real.arctan (a0 / Real.sqrt s0) := by
      have h := Real.arctan_inv_of_pos (div_pos (Real.sqrt_pos.mpr hs0_pos) ha0_pos)
      rw [inv_div] at h
      linarith
    have harctan_gt := arctan_gt_div_one_add_sq (div_pos ha0_pos (Real.sqrt_pos.mpr hs0_pos))
    have hratio_eq : (a0 / Real.sqrt s0) / (1 + (a0 / Real.sqrt s0) ^ 2) =
        a0 * Real.sqrt s0 / (s0 + a0 ^ 2) := by
      have h1' : s0 + a0 ^ 2 ≠ 0 := by positivity
      have h2' : 1 + (a0 / Real.sqrt s0) ^ 2 ≠ 0 := by positivity
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hs0_pos), h1', h2']
      rw [Real.sq_sqrt (le_of_lt hs0_pos)]
    rw [hratio_eq] at harctan_gt
    have hterm2 : a0 * Real.arctan (Real.sqrt s0 / a0) <
        (15708 / 10000) * (2871 / 10000) - (824 / 10000) * (7771 / 10000) / (6864 / 10000) := by
      rw [harctan_sum]
      have hpi2 : Real.pi / 2 < 15708 / 10000 := by linarith [Real.pi_lt_d4]
      have h1' : a0 * (Real.pi / 2) < (15708 / 10000) * (2871 / 10000) := by nlinarith
      have h2' : (824 / 10000 : ℝ) * (7771 / 10000) / (6864 / 10000) <
          a0 * (a0 * Real.sqrt s0 / (s0 + a0 ^ 2)) := by
        have hden_eq : s0 + a0 ^ 2 = 6864 / 10000 := by rw [ha0_sq]; dsimp [s0]; norm_num
        have hnum_eq : a0 * (a0 * Real.sqrt s0 / (s0 + a0 ^ 2)) =
            a0 ^ 2 * Real.sqrt s0 / (6864 / 10000) := by rw [hden_eq]; ring
        rw [hnum_eq, ha0_sq]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hss0_gt (by norm_num)) (by norm_num)
      have h3' : a0 * (a0 * Real.sqrt s0 / (s0 + a0 ^ 2)) <
          a0 * Real.arctan (a0 / Real.sqrt s0) :=
        mul_lt_mul_of_pos_left harctan_gt ha0_pos
      linarith
    have hterm3 : s0 ^ ((3 : ℝ) / 2) / (3 * (1 - ((56 : ℝ) / 100) ^ 2)) <
        (604 / 1000) * (7772 / 10000) / (3 * (6864 / 10000)) := by
      have h32 : s0 ^ ((3 : ℝ) / 2) = s0 * Real.sqrt s0 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hs0_pos) (by norm_num)]
        norm_num
      rw [h32]
      have hden : 3 * (1 - ((56 : ℝ) / 100) ^ 2) = 3 * (6864 / 10000) := by norm_num
      rw [hden]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hss0_lt (by norm_num)) (by norm_num)
    have hnum : (1913 : ℝ) / 10000 <
        (7771 / 10000) -
        ((15708 / 10000) * (2871 / 10000) - (824 / 10000) * (7771 / 10000) / (6864 / 10000)) -
        (604 / 1000) * (7772 / 10000) / (3 * (6864 / 10000)) := by norm_num
    change (1913 : ℝ) / 10000 <
      Real.sqrt s0 - a0 * Real.arctan (Real.sqrt s0 / a0) -
        s0 ^ ((3 : ℝ) / 2) / (3 * (1 - ((56 : ℝ) / 100) ^ 2))
    linarith [hss0_gt, hterm2, hterm3, hnum]
  have hPhi56_gt : (8381 : ℝ) / 10000 < Phi (56 / 100) := by
    unfold Phi
    have hlog := log_ratio_gt_poly (x := 56 / 100) (by norm_num) (by norm_num)
    nlinarith
  have hPhi_ge : Phi (56 / 100) < Phi t :=
    strictMonoOn_Phi ⟨by norm_num, by norm_num⟩ ⟨le_of_lt ht0, ht1⟩ h1
  linarith [hΔ_mono, hΔ_lo, hPhi56_gt, hPhi_ge]

/-- Lemma 5.2: strict suboptimality of `s > 0`: for every `t ∈ (0, t_*)` and `s ∈ (0, 1 - t²)`
satisfying `1 - Φ(t) = Δ(s, t)`, `t^{10/3} / (1 - s^{5/2})^{2/3} < t_*^{10/3}`. -/
theorem lem_opt_1d {t s : ℝ} (ht0 : 0 < t) (ht : t < tStar)
    (hs0 : 0 < s) (hs : s < 1 - t ^ 2) (heq : 1 - Phi t = optDelta s t) :
    t ^ ((10 : ℝ) / 3) / (1 - s ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 3) < tStar ^ ((10 : ℝ) / 3) := by
  have htStar_pos : 0 < tStar := tStar_mem_Ioo.1
  have htStar_lt1 : tStar < 1 := tStar_mem_Ioo.2
  have ht1 : t < 1 := lt_trans ht htStar_lt1
  have hs_lt1 : s < 1 := by nlinarith
  have hs52_lt1 : s ^ ((5 : ℝ) / 2) < 1 := by
    calc s ^ ((5 : ℝ) / 2) < 1 ^ ((5 : ℝ) / 2) :=
          Real.rpow_lt_rpow (le_of_lt hs0) hs_lt1 (by norm_num)
      _ = 1 := Real.one_rpow _
  have h1ms_pos : 0 < 1 - s ^ ((5 : ℝ) / 2) := by linarith
  have hratio_lt1 : (t / tStar) ^ 5 < 1 := by
    have : t / tStar < 1 := (div_lt_one htStar_pos).mpr ht
    exact pow_lt_one₀ (by positivity) this (by norm_num)
  let sCrit : ℝ := (1 - (t / tStar) ^ 5) ^ ((2 : ℝ) / 5)
  have hsCrit_pos : 0 < sCrit := Real.rpow_pos_of_pos (by linarith) _
  have hsCrit_pow : sCrit ^ ((5 : ℝ) / 2) = 1 - (t / tStar) ^ 5 := by
    dsimp [sCrit]; rw [← Real.rpow_mul (by linarith)]; norm_num
  suffices hs_lt_crit : s < sCrit by
    have hs52_lt : s ^ ((5 : ℝ) / 2) < 1 - (t / tStar) ^ 5 := by
      rw [← hsCrit_pow]
      exact Real.rpow_lt_rpow (le_of_lt hs0) hs_lt_crit (by norm_num)
    have hpow5 : (t / tStar) ^ 5 < 1 - s ^ ((5 : ℝ) / 2) := by linarith
    have hpow103 : ((t / tStar) ^ 5) ^ ((2 : ℝ) / 3) < (1 - s ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) hpow5 (by norm_num)
    have hlhs : ((t / tStar) ^ 5) ^ ((2 : ℝ) / 3) = t ^ ((10 : ℝ) / 3) / tStar ^ ((10 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (t / tStar) 5, ← Real.rpow_mul (by positivity),
        Real.div_rpow (le_of_lt ht0) (le_of_lt htStar_pos)]
      norm_num
    rw [hlhs] at hpow103
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < tStar ^ ((10 : ℝ) / 3))).mp hpow103
    linarith
  by_cases hge : 1 - t ^ 2 ≤ sCrit
  · exact lt_of_lt_of_le hs hge
  push Not at hge
  suffices hΔ_gt : 1 - Phi t < optDelta sCrit t by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · linarith [heq]
    · have := optDelta_strictMono_s ht0 ht1 hsCrit_pos hgt hs
      linarith [heq]
  by_cases h1 : t ≤ 56 / 100
  · exfalso; linarith [lem_opt_1d_step1 ht0 h1, hge]
  push Not at h1
  by_cases h2 : 58 / 100 ≤ t
  · exact lem_opt_1d_step2 h2 ht hge
  push Not at h2
  exact lem_opt_1d_step3 h1 h2 hge

/-! ### Part 4: Theorem 1.6 (`thm_optimality_attainment` and `thm_optimality`) -/

private lemma rescale_optI {h : E3 → ℝ} {η lam : ℝ} (hlam : 0 < lam) :
    let htilde : E3 → ℝ := fun q => h (Real.sqrt lam • q) / lam
    (1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (η - h p)) =
      lam ^ ((5 : ℝ) / 2) * optI htilde (η / lam) := by
  intro htilde
  unfold optI
  have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E3))
    (fun p : E3 => η - h p) (Real.sqrt lam) (hR := Real.sqrt_nonneg lam)
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [hdim] at hcomp
  have hrew : (∫ q : E3, (η / lam - htilde q)) =
      lam⁻¹ * ∫ q : E3, (η - h (Real.sqrt lam • q)) := by
    rw [← integral_const_mul]
    congr 1; ext q; dsimp [htilde]; ring
  rw [hrew, hcomp]
  simp only [smul_eq_mul]
  have hpow : lam ^ ((5 : ℝ) / 2) = lam * Real.sqrt lam ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlam),
      ← Real.rpow_one_add' (le_of_lt hlam) (by norm_num)]
    norm_num
  rw [hpow]
  have h1 : lam ≠ 0 := ne_of_gt hlam
  have h2 : Real.sqrt lam ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr hlam))
  field_simp [h1, h2]

private lemma rescale_J3Gen {h : E3 → ℝ} {lam : ℝ} (hlam : 0 < lam) :
    let htilde : E3 → ℝ := fun q => h (Real.sqrt lam • q) / lam
    J3Gen h lam = Real.sqrt lam * J3Gen htilde 1 := by
  intro htilde
  unfold J3Gen
  have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E3))
    (fun p : E3 => 1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - h p + lam))
    (Real.sqrt lam) (hR := Real.sqrt_nonneg lam)
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [hdim] at hcomp
  have hrew : (∫ q : E3, (1 / ‖q‖ ^ 2 - 1 / (‖q‖ ^ 2 - htilde q + 1))) =
      lam * ∫ q : E3, (1 / ‖Real.sqrt lam • q‖ ^ 2 -
        1 / (‖Real.sqrt lam • q‖ ^ 2 - h (Real.sqrt lam • q) + lam)) := by
    rw [← integral_const_mul]
    congr 1; ext q
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg lam), mul_pow,
      Real.sq_sqrt (le_of_lt hlam)]
    dsimp only [htilde]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have h1 : 1 / (lam * ‖q‖ ^ 2) = lam⁻¹ * (1 / ‖q‖ ^ 2) := by
      rw [one_div, one_div, mul_inv]
    have h2 : 1 / (lam * ‖q‖ ^ 2 - h (Real.sqrt lam • q) + lam) =
        lam⁻¹ * (1 / (‖q‖ ^ 2 - h (Real.sqrt lam • q) / lam + 1)) := by
      have : lam * ‖q‖ ^ 2 - h (Real.sqrt lam • q) + lam =
          lam * (‖q‖ ^ 2 - h (Real.sqrt lam • q) / lam + 1) := by
        field_simp [hlam_ne]
      rw [this, one_div, one_div, mul_inv]
    rw [h1, h2, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
  rw [hrew, hcomp]
  simp only [smul_eq_mul]
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
  have h3 : Real.sqrt lam ^ 3 = lam * Real.sqrt lam := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, hsq]
  rw [h3]
  field_simp [ne_of_gt hlam, ne_of_gt (Real.sqrt_pos.mpr hlam)]

private lemma scale_opt_max {A B lam : ℝ} (hA : 0 < A) (hB : 0 < B) (hlam : 0 < lam) :
    A * lam - B * lam ^ ((5 : ℝ) / 2) ≤ (3 / 5) * A ^ ((5 : ℝ) / 3) * (2 / (5 * B)) ^ ((2 : ℝ) / 3) ∧
    (A * lam - B * lam ^ ((5 : ℝ) / 2) =
      (3 / 5) * A ^ ((5 : ℝ) / 3) * (2 / (5 * B)) ^ ((2 : ℝ) / 3) ↔
      lam = (2 * A / (5 * B)) ^ ((2 : ℝ) / 3)) := by
  let lam0 : ℝ := (2 * A / (5 * B)) ^ ((2 : ℝ) / 3)
  have hlam0_pos : 0 < lam0 := by positivity
  have hlam0_32 : lam0 ^ ((3 : ℝ) / 2) = 2 * A / (5 * B) := by
    dsimp [lam0]; rw [← Real.rpow_mul (by positivity)]; norm_num
  have hval0 : A * lam0 - B * lam0 ^ ((5 : ℝ) / 2) =
      (3 / 5) * A ^ ((5 : ℝ) / 3) * (2 / (5 * B)) ^ ((2 : ℝ) / 3) := by
    have h52 : lam0 ^ ((5 : ℝ) / 2) = lam0 * lam0 ^ ((3 : ℝ) / 2) := by
      conv_lhs => rw [show ((5 : ℝ) / 2) = 1 + (3 : ℝ) / 2 by norm_num]
      rw [Real.rpow_add hlam0_pos, Real.rpow_one]
    rw [h52, hlam0_32]
    have h1 : A * lam0 - B * (lam0 * (2 * A / (5 * B))) = (3 / 5) * A * lam0 := by
      field_simp [ne_of_gt hB]; ring
    rw [h1]
    dsimp only [lam0]
    rw [show 2 * A / (5 * B) = A * (2 / (5 * B)) by ring,
      Real.mul_rpow (le_of_lt hA) (by positivity)]
    have hA53 : A * A ^ ((2 : ℝ) / 3) = A ^ ((5 : ℝ) / 3) := by
      conv_rhs => rw [show ((5 : ℝ) / 3) = 1 + (2 : ℝ) / 3 by norm_num]
      rw [Real.rpow_add hA, Real.rpow_one]
    calc (3 / 5) * A * (A ^ ((2 : ℝ) / 3) * (2 / (5 * B)) ^ ((2 : ℝ) / 3))
        = (3 / 5) * (A * A ^ ((2 : ℝ) / 3)) * (2 / (5 * B)) ^ ((2 : ℝ) / 3) := by ring
      _ = (3 / 5) * A ^ ((5 : ℝ) / 3) * (2 / (5 * B)) ^ ((2 : ℝ) / 3) := by rw [hA53]
  let f : ℝ → ℝ := fun x => A * x - B * x ^ ((5 : ℝ) / 2)
  have hf_d : ∀ x > 0, HasDerivAt f (A - (5 / 2) * B * x ^ ((3 : ℝ) / 2)) x := by
    intro x hx
    have h1 : HasDerivAt (fun z : ℝ => A * z) A x := by simpa using (hasDerivAt_id x).const_mul A
    have h2 : HasDerivAt (fun z : ℝ => B * z ^ ((5 : ℝ) / 2))
        (B * (((5 : ℝ) / 2) * x ^ (((5 : ℝ) / 2) - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul B
    refine (h1.sub h2).congr_deriv ?_
    have : ((5 : ℝ) / 2) - 1 = (3 : ℝ) / 2 := by norm_num
    rw [this]; ring
  have hlt_strict : ∀ x > 0, x < lam0 → f x < f lam0 := by
    intro x hx hxl
    have hsm : StrictMonoOn f (Set.Icc x lam0) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc x lam0)
      · exact fun z hz => (hf_d z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hf_d z (lt_trans hx hz.1)).deriv]
        have hpow : z ^ ((3 : ℝ) / 2) < lam0 ^ ((3 : ℝ) / 2) :=
          Real.rpow_lt_rpow (le_of_lt (lt_trans hx hz.1)) hz.2 (by norm_num)
        rw [hlam0_32] at hpow
        have : (5 / 2) * B * z ^ ((3 : ℝ) / 2) < (5 / 2) * B * (2 * A / (5 * B)) :=
          mul_lt_mul_of_pos_left hpow (by positivity)
        have hsimp : (5 / 2) * B * (2 * A / (5 * B)) = A := by field_simp [ne_of_gt hB]
        linarith
    exact hsm ⟨le_rfl, le_of_lt hxl⟩ ⟨le_of_lt hxl, le_rfl⟩ hxl
  have hgt_strict : ∀ x > lam0, f x < f lam0 := by
    intro x hxl
    have hsa : StrictAntiOn f (Set.Icc lam0 x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc lam0 x)
      · exact fun z hz => (hf_d z (lt_of_lt_of_le hlam0_pos hz.1)).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hf_d z (lt_trans hlam0_pos hz.1)).deriv]
        have hpow : lam0 ^ ((3 : ℝ) / 2) < z ^ ((3 : ℝ) / 2) :=
          Real.rpow_lt_rpow (le_of_lt hlam0_pos) hz.1 (by norm_num)
        rw [hlam0_32] at hpow
        have : (5 / 2) * B * (2 * A / (5 * B)) < (5 / 2) * B * z ^ ((3 : ℝ) / 2) :=
          mul_lt_mul_of_pos_left hpow (by positivity)
        have hsimp : (5 / 2) * B * (2 * A / (5 * B)) = A := by field_simp [ne_of_gt hB]
        linarith
    exact hsa ⟨le_rfl, le_of_lt hxl⟩ ⟨le_of_lt hxl, le_rfl⟩ hxl
  rw [← hval0]
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy lam lam0 with hlt | rfl | hgt
    · exact le_of_lt (hlt_strict lam hlam hlt)
    · exact le_rfl
    · exact le_of_lt (hgt_strict lam hgt)
  · constructor
    · intro heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hlt_strict lam hlam hlt]
      · linarith [hgt_strict lam hgt]
    · intro rfl; rfl

private lemma optimality_species_eq_of_concavity
    {hUp hDown : E3 → ℝ} {ηUp ηDown lamUp lamDown : ℝ}
    (hhUp : AdmissibleSplitting3 hUp ηUp) (hhDown : AdmissibleSplitting3 hDown ηDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hconc_eq : (1 / 2) * (J3Gen hUp lamUp + J3Gen hDown lamDown) =
      J3Gen (fun p => (hUp p + hDown p) / 2) ((lamUp + lamDown) / 2)) :
    lamUp = lamDown ∧ hUp =ᵐ[volume] hDown := by
  let hbar : E3 → ℝ := fun p => (hUp p + hDown p) / 2
  let ηbar : ℝ := (ηUp + ηDown) / 2
  let lambar : ℝ := (lamUp + lamDown) / 2
  have hlambar_pos : 0 < lambar := by dsimp [lambar]; linarith
  have hhbar_bd : BoundedSplitting3 hbar ηbar := by
    refine ⟨(hhUp.1.1.add hhDown.1.1).div_const 2,
      fun p => by dsimp [hbar]; rw [hhUp.1.2.1 p, hhDown.1.2.1 p],
      by dsimp [ηbar]; linarith [hhUp.1.2.2.1, hhDown.1.2.2.1], fun p => ?_⟩
    rcases hhUp.1.2.2.2 p with ⟨hu0, hup, huη⟩
    rcases hhDown.1.2.2.2 p with ⟨hd0, hdp, hdη⟩
    dsimp [hbar, ηbar]; exact ⟨by linarith, by linarith, by linarith⟩
  have hintUp := integrable_J3Gen_integrand hhUp.1 hlamUp
  have hintDown := integrable_J3Gen_integrand hhDown.1 hlamDown
  have hintBar := integrable_J3Gen_integrand hhbar_bd hlambar_pos
  have hmul_int : Integrable (fun p : E3 =>
      (1 / 2) * ((1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hUp p + lamUp)) +
        (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hDown p + lamDown)))) volume :=
    (hintUp.add hintDown).const_mul (1 / 2)
  have hconc_pt : ∀ p : E3,
      0 ≤ (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hbar p + lambar)) -
        (1 / 2) * ((1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hUp p + lamUp)) +
          (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hDown p + lamDown))) := by
    intro p
    let a := ‖p‖ ^ 2 - hUp p + lamUp
    let b := ‖p‖ ^ 2 - hDown p + lamDown
    have ha : 0 < a := by dsimp [a]; linarith [(hhUp.1.2.2.2 p).2.1]
    have hb : 0 < b := by dsimp [b]; linarith [(hhDown.1.2.2.2 p).2.1]
    have havg : ‖p‖ ^ 2 - hbar p + lambar = (a + b) / 2 := by
      dsimp [a, b, hbar, lambar]; ring
    rw [havg]
    have hdiff : (1 / ‖p‖ ^ 2 - 1 / ((a + b) / 2)) -
        (1 / 2) * ((1 / ‖p‖ ^ 2 - 1 / a) + (1 / ‖p‖ ^ 2 - 1 / b)) =
        (a - b) ^ 2 / (2 * a * b * (a + b)) := by
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt (by linarith : 0 < a + b)]
      ring
    have hnn : 0 ≤ (a - b) ^ 2 / (2 * a * b * (a + b)) := by positivity
    dsimp only [a, b] at hdiff hnn ⊢
    linarith [hdiff, hnn]
  have hint0 : (∫ p : E3,
      ((1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hbar p + lambar)) -
        (1 / 2) * ((1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hUp p + lamUp)) +
          (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hDown p + lamDown))))) = 0 := by
    rw [integral_sub hintBar hmul_int, integral_const_mul, integral_add hintUp hintDown]
    unfold J3Gen at hconc_eq
    have hpos : (0 : ℝ) < (1 / 2) * (1 / (2 * Real.pi) ^ 3) := by positivity
    nlinarith [hconc_eq]
  have hdiff_ae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall hconc_pt) (hintBar.sub hmul_int)).mp hint0
  have hshift_ae : ∀ᵐ p : E3 ∂volume, hUp p - hDown p = lamUp - lamDown := by
    filter_upwards [hdiff_ae0] with p hp
    dsimp only [Pi.zero_apply] at hp
    let a := ‖p‖ ^ 2 - hUp p + lamUp
    let b := ‖p‖ ^ 2 - hDown p + lamDown
    have ha : 0 < a := by dsimp [a]; linarith [(hhUp.1.2.2.2 p).2.1]
    have hb : 0 < b := by dsimp [b]; linarith [(hhDown.1.2.2.2 p).2.1]
    have havg : ‖p‖ ^ 2 - hbar p + lambar = (a + b) / 2 := by
      dsimp [a, b, hbar, lambar]; ring
    rw [havg] at hp
    have hdiff : (1 / ‖p‖ ^ 2 - 1 / ((a + b) / 2)) -
        (1 / 2) * ((1 / ‖p‖ ^ 2 - 1 / a) + (1 / ‖p‖ ^ 2 - 1 / b)) =
        (a - b) ^ 2 / (2 * a * b * (a + b)) := by
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt (by linarith : 0 < a + b)]
      ring
    have h0 : (a - b) ^ 2 / (2 * a * b * (a + b)) = 0 := by
      dsimp only [a, b] at hdiff; linarith only [hp, hdiff]
    have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp h0).resolve_right (by positivity)))
    dsimp only [a, b] at hab
    linarith only [hab]
  have hlam_eq : lamUp = lamDown := by
    by_contra hne_lam
    let δ := |lamUp - lamDown|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne_lam)
    let r := Real.sqrt (δ / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hball_pos : 0 < volume (Metric.ball (0 : E3) r) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr_pos⟩
    have hmem : ∃ p ∈ Metric.ball (0 : E3) r, hUp p - hDown p = lamUp - lamDown := by
      by_contra hnone
      push Not at hnone
      have hsub : Metric.ball (0 : E3) r ⊆ {p : E3 | hUp p - hDown p ≠ lamUp - lamDown} := hnone
      have hzero : volume {p : E3 | hUp p - hDown p ≠ lamUp - lamDown} = 0 := by
        simpa [ae_iff] using hshift_ae
      have : volume (Metric.ball (0 : E3) r) ≤ 0 := hzero ▸ measure_mono hsub
      exact absurd (le_antisymm this bot_le) (ne_of_gt hball_pos)
    rcases hmem with ⟨p, hp_ball, hp_eq⟩
    rw [Metric.mem_ball, dist_zero_right] at hp_ball
    have hsq : ‖p‖ ^ 2 < δ / 2 := by
      have := Real.sq_sqrt (show 0 ≤ δ / 2 by linarith)
      nlinarith [norm_nonneg p]
    rcases hhUp.1.2.2.2 p with ⟨hu0, hup, _⟩
    rcases hhDown.1.2.2.2 p with ⟨hd0, hdp, _⟩
    have habs : |hUp p - hDown p| ≤ ‖p‖ ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    rw [hp_eq] at habs
    dsimp only [δ] at hsq
    linarith
  refine ⟨hlam_eq, ?_⟩
  filter_upwards [hshift_ae] with p hp
  linarith only [hp, hlam_eq]

private lemma optXi_le_tStar_rpow {htilde : E3 → ℝ} {ηtilde : ℝ}
    (hhtilde_meas : MeasurableSplitting3 htilde ηtilde)
    (hηt_gt1 : 1 < ηtilde) (hG_htilde : optG htilde ≤ 0) :
    optXi htilde ηtilde ≤ tStar ^ ((10 : ℝ) / 3) ∧
      (optXi htilde ηtilde = tStar ^ ((10 : ℝ) / 3) ↔
        ηtilde = (1 - tStar ^ 2)⁻¹ ∧ htilde =ᵐ[volume] cutoff3 (Real.sqrt ηtilde)) := by
  have ht0 := tStar_mem_Ioo.1
  have ht1 := tStar_mem_Ioo.2
  by_cases hηle : ηtilde ≤ (1 - tStar ^ 2)⁻¹
  · have h51i := prop_opt_fixed_eta_le hhtilde_meas hηt_gt1 hηle hG_htilde
    exact ⟨le_trans h51i.1 h51i.2.1, h51i.2.2⟩
  · push Not at hηle
    have h51ii := prop_opt_fixed_eta_gt hηle
    rcases h51ii.1 with ⟨c, ⟨hc_pos, hGc⟩, _⟩
    have hle_hc := (h51ii.2 hc_pos hGc hhtilde_meas hG_htilde).2.1
    let s := c / (ηtilde + c)
    let t := Real.sqrt ((ηtilde - 1) / (ηtilde + c))
    have hηtc : 0 < ηtilde + c := by linarith
    have hs_pos : 0 < s := div_pos hc_pos hηtc
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (by linarith) hηtc)
    have ht_lt1 : t < 1 := by
      rw [show t = Real.sqrt ((ηtilde - 1) / (ηtilde + c)) from rfl,
        Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hηtc]
      linarith
    have ht_sq : t ^ 2 = (ηtilde - 1) / (ηtilde + c) := Real.sq_sqrt (by positivity)
    have h1mt2_eq : 1 - t ^ 2 = (c + 1) / (ηtilde + c) := by
      rw [ht_sq]; field_simp [ne_of_gt hηtc]; ring
    have hs_lt : s < 1 - t ^ 2 := by
      rw [h1mt2_eq]; exact div_lt_div_of_pos_right (by linarith) hηtc
    have hoptG_eq := optG_flatBottomCutoff3_eq hηt_gt1 (le_of_lt hc_pos)
    dsimp only at hoptG_eq
    rw [hGc] at hoptG_eq
    have h1mPhi_eq : 1 - Phi t = optDelta s t := by
      have h0 : Phi t - 1 + optDelta s t = 0 :=
        (mul_eq_zero.mp hoptG_eq.symm).resolve_left (by positivity)
      linarith
    have hΔ_pos : 0 < optDelta s t := by
      have hden : 0 < 1 - t ^ 2 - 2 * s / 5 := by linarith
      have h1mt2_p : 0 < 1 - t ^ 2 := by nlinarith
      exact lt_trans (by positivity) (optDelta_jensen_gt ht_pos ht_lt1 hs_pos hs_lt)
    have ht_lt_tStar : t < tStar := by
      by_contra hge
      push Not at hge
      have hPhi_ge : 1 ≤ Phi t := by
        rw [← Phi_tStar]
        rcases eq_or_lt_of_le hge with hteq | hlt
        · rw [← hteq]
        · exact le_of_lt (strictMonoOn_Phi ⟨le_of_lt ht0, ht1⟩ ⟨le_of_lt ht_pos, ht_lt1⟩ hlt)
      linarith [h1mPhi_eq, hΔ_pos]
    have h1d := lem_opt_1d ht_pos ht_lt_tStar hs_pos hs_lt h1mPhi_eq
    have hXi_hc_eq : optXi (flatBottomCutoff3 ηtilde c) ηtilde =
        t ^ ((10 : ℝ) / 3) / (1 - s ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
      unfold optXi
      rw [optI_flatBottomCutoff3 (by linarith) (le_of_lt hc_pos)]
      have h15I : 15 * Real.pi ^ 2 *
          (((ηtilde + c) ^ ((5 : ℝ) / 2) - c ^ ((5 : ℝ) / 2)) / (15 * Real.pi ^ 2)) =
          (ηtilde + c) ^ ((5 : ℝ) / 2) * (1 - s ^ ((5 : ℝ) / 2)) := by
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi]
        rw [show s = c / (ηtilde + c) from rfl,
          Real.div_rpow (le_of_lt hc_pos) (le_of_lt hηtc)]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hηtc ((5 : ℝ) / 2))]
      rw [h15I]
      have hs_lt1 : s < 1 := lt_trans hs_lt (by have := sq_pos_of_pos ht_pos; linarith only [this])
      have h1ms_nn : 0 ≤ 1 - s ^ ((5 : ℝ) / 2) := by
        have : s ^ ((5 : ℝ) / 2) ≤ 1 := Real.rpow_le_one (le_of_lt hs_pos) (le_of_lt hs_lt1) (by norm_num)
        linarith
      rw [Real.mul_rpow (by positivity) h1ms_nn, ← Real.rpow_mul (le_of_lt hηtc)]
      have h53 : ((5 : ℝ) / 2) * ((2 : ℝ) / 3) = (5 : ℝ) / 3 := by norm_num
      rw [h53]
      have ht103 : t ^ ((10 : ℝ) / 3) =
          (ηtilde - 1) ^ ((5 : ℝ) / 3) / (ηtilde + c) ^ ((5 : ℝ) / 3) := by
        dsimp only [t]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          Real.div_rpow (by linarith) (le_of_lt hηtc)]
        norm_num
      rw [ht103]
      ring
    have hstrict : optXi htilde ηtilde < tStar ^ ((10 : ℝ) / 3) :=
      lt_of_le_of_lt (hXi_hc_eq ▸ hle_hc) h1d
    exact ⟨le_of_lt hstrict, ⟨fun h => absurd h (ne_of_lt hstrict), fun h => absurd h.1 (ne_of_gt hηle)⟩⟩

end OptimalityHelpers

/-- The supplied height is the essential supremum of an admissible profile.
A strictly smaller a.e. upper bound would make the integrable deficit
dominate a positive constant on all of momentum space. -/
lemma AdmissibleSplitting3.ae_le_iff {h : E3 → ℝ} {η b : ℝ}
    (hh : AdmissibleSplitting3 h η) :
    (∀ᵐ p ∂volume, h p ≤ b) ↔ η ≤ b := by
  constructor
  · intro hb
    by_contra! hlt
    have hpos : 0 < η - b := sub_pos.mpr hlt
    have hint : Integrable (fun _ : E3 => η - b) volume := by
      refine hh.2.mono' aestronglyMeasurable_const ?_
      filter_upwards [hb] with p hp
      rw [Real.norm_of_nonneg hpos.le]
      exact sub_le_sub_left hp η
    have hfin := (integrable_const_iff.mp hint).resolve_left hpos.ne'
    exact hfin.measure_univ_lt_top.ne
      (MeasureTheory.measure_univ_of_isAddLeftInvariant (volume : Measure E3))
  · exact fun hη => Filter.Eventually.of_forall fun p => ((hh.1.2.2.2 p).2.2).trans hη

/-- Equality almost everywhere of admissible profiles fixes their heights exactly. -/
lemma AdmissibleSplitting3.height_eq_of_ae {h g : E3 → ℝ} {η ζ : ℝ}
    (hh : AdmissibleSplitting3 h η) (hg : AdmissibleSplitting3 g ζ)
    (heq : h =ᵐ[volume] g) : η = ζ := by
  apply le_antisymm
  · apply hh.ae_le_iff.mp
    filter_upwards [heq] with p hp
    exact hp.le.trans (hg.1.2.2.2 p).2.2
  · apply hg.ae_le_iff.mp
    filter_upwards [heq] with p hp
    exact hp.ge.trans (hh.1.2.2.2 p).2.2

/-- Theorem 1.6 (attainment): the symmetric piecewise-flat cutoff `h^*(p) = min(|p|², κ_*²)`
with `κ_* = t_*^{2/3} k_F` and `λ_* = (1 - t_*²) κ_*²` is admissible, feasible with equality in the
unitary Birman--Schwinger condition, and attains `t_*^{10/3} E_free^TF(N, N; Λ)`. -/
theorem thm_optimality_attainment {N : ℕ} (hN : 1 ≤ N)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty) :
    let κStar := tStar ^ ((2 : ℝ) / 3) * kF3 N (volume.real Λ)
    let lamStar := (1 - tStar ^ 2) * κStar ^ 2
    AdmissibleSplitting3 (cutoff3 κStar) (κStar ^ 2) ∧
      0 < lamStar ∧
      (1 / 2) * (J3Gen (cutoff3 κStar) lamStar + J3Gen (cutoff3 κStar) lamStar) = 0 ∧
      BLYFunctional3 N N (volume.real Λ)
          (cutoff3 κStar) (cutoff3 κStar) (κStar ^ 2) (κStar ^ 2) lamStar lamStar =
        tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N N (volume.real Λ) := by
  intro κStar lamStar
  have ht0 := tStar_mem_Ioo.1
  have ht1 := tStar_mem_Ioo.2
  have hvol_pos : 0 < volume.real Λ :=
    ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hbd.measure_lt_top.ne
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkF_pos : 0 < kF3 N (volume.real Λ) := by
    unfold kF3; positivity
  have hκ_pos : 0 < κStar := mul_pos (Real.rpow_pos_of_pos ht0 _) hkF_pos
  have h1mt2_pos : 0 < 1 - tStar ^ 2 := by nlinarith
  have hlam_pos : 0 < lamStar := mul_pos h1mt2_pos (sq_pos_of_pos hκ_pos)
  have hlam_lt : lamStar < κStar ^ 2 := by
    have : 0 < tStar ^ 2 := sq_pos_of_pos ht0
    dsimp [lamStar]; nlinarith [sq_pos_of_pos hκ_pos]
  refine ⟨admissible_cutoff3 (le_of_lt hκ_pos), hlam_pos, ?_, ?_⟩
  · have hJ0 : J3Gen (cutoff3 κStar) lamStar = 0 := by
      change J3 κStar lamStar = 0
      rw [J3_exact_sub hκ_pos hlam_pos hlam_lt]
      have hratio : 1 - lamStar / κStar ^ 2 = tStar ^ 2 := by
        dsimp [lamStar]; field_simp [ne_of_gt hκ_pos]; ring
      rw [hratio, Real.sqrt_sq (le_of_lt ht0), Phi_tStar, sub_self, mul_zero]
    rw [hJ0]; ring
  · unfold BLYFunctional3 EfreeTF3
    rw [integral_cutoff3_eq (le_of_lt hκ_pos)]
    have hkF3 : kF3 N (volume.real Λ) ^ 3 = 6 * Real.pi ^ 2 * (N : ℝ) / volume.real Λ := by
      unfold kF3
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hvol_kF : volume.real Λ * kF3 N (volume.real Λ) ^ 3 = 6 * Real.pi ^ 2 * (N : ℝ) := by
      rw [hkF3]; field_simp [ne_of_gt hvol_pos]
    have hκ2 : κStar ^ 2 = tStar ^ ((4 : ℝ) / 3) * kF3 N (volume.real Λ) ^ 2 := by
      dsimp only [κStar]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht0)]
      norm_num
    have hκ5 : κStar ^ 5 = tStar ^ ((10 : ℝ) / 3) * kF3 N (volume.real Λ) ^ 5 := by
      dsimp only [κStar]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht0)]
      norm_num
    have ht103 : tStar ^ 2 * tStar ^ ((4 : ℝ) / 3) = tStar ^ ((10 : ℝ) / 3) := by
      rw [← Real.rpow_natCast tStar 2, ← Real.rpow_add ht0]
      norm_num
    have hterm1 : (N : ℝ) * (κStar ^ 2 - lamStar) + (N : ℝ) * (κStar ^ 2 - lamStar) =
        2 * tStar ^ ((10 : ℝ) / 3) * ((N : ℝ) * kF3 N (volume.real Λ) ^ 2) := by
      dsimp only [lamStar]
      have : κStar ^ 2 - (1 - tStar ^ 2) * κStar ^ 2 = tStar ^ 2 * κStar ^ 2 := by ring
      rw [this, hκ2]
      calc (N : ℝ) * (tStar ^ 2 * (tStar ^ ((4 : ℝ) / 3) * kF3 N (volume.real Λ) ^ 2)) +
            (N : ℝ) * (tStar ^ 2 * (tStar ^ ((4 : ℝ) / 3) * kF3 N (volume.real Λ) ^ 2))
          = 2 * (tStar ^ 2 * tStar ^ ((4 : ℝ) / 3)) * ((N : ℝ) * kF3 N (volume.real Λ) ^ 2) := by ring
        _ = 2 * tStar ^ ((10 : ℝ) / 3) * ((N : ℝ) * kF3 N (volume.real Λ) ^ 2) := by rw [ht103]
    have hterm2 : volume.real Λ * (κStar ^ 5 / (15 * Real.pi ^ 2) + κStar ^ 5 / (15 * Real.pi ^ 2)) =
        (4 / 5) * tStar ^ ((10 : ℝ) / 3) * ((N : ℝ) * kF3 N (volume.real Λ) ^ 2) := by
      rw [hκ5]
      have h5 : kF3 N (volume.real Λ) ^ 5 = kF3 N (volume.real Λ) ^ 3 * kF3 N (volume.real Λ) ^ 2 := by ring
      rw [h5]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      calc volume.real Λ *
              (tStar ^ ((10 : ℝ) / 3) * (kF3 N (volume.real Λ) ^ 3 * kF3 N (volume.real Λ) ^ 2) /
                  (15 * Real.pi ^ 2) +
                tStar ^ ((10 : ℝ) / 3) * (kF3 N (volume.real Λ) ^ 3 * kF3 N (volume.real Λ) ^ 2) /
                  (15 * Real.pi ^ 2))
          = 2 * tStar ^ ((10 : ℝ) / 3) * (volume.real Λ * kF3 N (volume.real Λ) ^ 3) *
              kF3 N (volume.real Λ) ^ 2 / (15 * Real.pi ^ 2) := by ring
        _ = 2 * tStar ^ ((10 : ℝ) / 3) * (6 * Real.pi ^ 2 * (N : ℝ)) *
              kF3 N (volume.real Λ) ^ 2 / (15 * Real.pi ^ 2) := by rw [hvol_kF]
        _ = (4 / 5) * tStar ^ ((10 : ℝ) / 3) * ((N : ℝ) * kF3 N (volume.real Λ) ^ 2) := by
            field_simp [hpi]; ring
    rw [hterm1, hterm2]
    ring

/-- Theorem 1.6 (global optimality and uniqueness): for equal positive populations `N ≥ 1`,
any nonempty bounded open region `Λ ⊂ ℝ³`, all admissible species-dependent pairs
`(h_↑, η_↑)`, `(h_↓, η_↓)` (`AdmissibleSplitting3`), and all strictly positive shifts
`λ_↑, λ_↓ > 0` obeying the averaged unitary Birman--Schwinger constraint
`(1/2)(J₃[h_↑, λ_↑] + J₃[h_↓, λ_↓]) ≥ 0`, the Berezin--Li--Yau functional is bounded above by
`t_*^{10/3} E_free^TF(N, N; Λ)`, with equality iff both profiles equal `cutoff3 κStar` a.e.
and both heights (`η_↑ = η_↓ = κStar²`) and both shifts (`λ_↑ = λ_↓ = lamStar`) agree exactly. -/
theorem thm_optimality {N : ℕ} (hN : 1 ≤ N)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    {hUp hDown : E3 → ℝ} {ηUp ηDown lamUp lamDown : ℝ}
    (hhUp : AdmissibleSplitting3 hUp ηUp) (hhDown : AdmissibleSplitting3 hDown ηDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hBS : 0 ≤ (1 / 2) * (J3Gen hUp lamUp + J3Gen hDown lamDown)) :
    let κStar := tStar ^ ((2 : ℝ) / 3) * kF3 N (volume.real Λ)
    let lamStar := (1 - tStar ^ 2) * κStar ^ 2
    BLYFunctional3 N N (volume.real Λ) hUp hDown ηUp ηDown lamUp lamDown ≤
        tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N N (volume.real Λ) ∧
      (BLYFunctional3 N N (volume.real Λ) hUp hDown ηUp ηDown lamUp lamDown =
          tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N N (volume.real Λ) ↔
        hUp =ᵐ[volume] cutoff3 κStar ∧ hDown =ᵐ[volume] cutoff3 κStar ∧
        ηUp = κStar ^ 2 ∧ ηDown = κStar ^ 2 ∧
        lamUp = lamStar ∧ lamDown = lamStar) := by
  intro κStar lamStar
  have ht0 := tStar_mem_Ioo.1
  have ht1 := tStar_mem_Ioo.2
  have hvol_pos : 0 < volume.real Λ :=
    ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hbd.measure_lt_top.ne
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkF_pos : 0 < kF3 N (volume.real Λ) := by unfold kF3; positivity
  have hκ_pos : 0 < κStar := mul_pos (Real.rpow_pos_of_pos ht0 _) hkF_pos
  have h1mt2_pos : 0 < 1 - tStar ^ 2 := by nlinarith
  have hEfree_pos : 0 < EfreeTF3 N N (volume.real Λ) := by unfold EfreeTF3; positivity
  have hRHS_pos : 0 < tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N N (volume.real Λ) :=
    mul_pos (Real.rpow_pos_of_pos ht0 _) hEfree_pos
  let hbar : E3 → ℝ := fun p => (hUp p + hDown p) / 2
  let ηbar : ℝ := (ηUp + ηDown) / 2
  let lambar : ℝ := (lamUp + lamDown) / 2
  have hlambar_pos : 0 < lambar := by dsimp [lambar]; linarith
  have hhbar_adm : AdmissibleSplitting3 hbar ηbar := by
    refine ⟨⟨(hhUp.1.1.add hhDown.1.1).div_const 2,
      fun p => by dsimp only [hbar]; rw [hhUp.1.2.1 p, hhDown.1.2.1 p],
      by dsimp only [ηbar]; linarith [hhUp.1.2.2.1, hhDown.1.2.2.1], fun p => ?_⟩, ?_⟩
    · rcases hhUp.1.2.2.2 p with ⟨hu0, hup, huη⟩
      rcases hhDown.1.2.2.2 p with ⟨hd0, hdp, hdη⟩
      dsimp only [hbar, ηbar]; exact ⟨by linarith, by linarith, by linarith⟩
    · have hrew : (fun p : E3 => ηbar - hbar p) =
          fun p : E3 => ((ηUp - hUp p) + (ηDown - hDown p)) / 2 := by
        ext p; dsimp [hbar, ηbar]; ring
      rw [hrew]
      exact (hhUp.2.add hhDown.2).div_const 2
  have hBLY_eq :
      BLYFunctional3 N N (volume.real Λ) hUp hDown ηUp ηDown lamUp lamDown =
      BLYFunctional3 N N (volume.real Λ) hbar hbar ηbar ηbar lambar lambar := by
    unfold BLYFunctional3
    have hint_eq : (∫ p : E3, (ηbar - hbar p)) + (∫ p : E3, (ηbar - hbar p)) =
        (∫ p : E3, (ηUp - hUp p)) + (∫ p : E3, (ηDown - hDown p)) := by
      have hrew : (fun p : E3 => (ηbar - hbar p) + (ηbar - hbar p)) =
          fun p : E3 => (ηUp - hUp p) + (ηDown - hDown p) := by
        ext p; dsimp [hbar, ηbar]; ring
      rw [← integral_add hhbar_adm.2 hhbar_adm.2, hrew, integral_add hhUp.2 hhDown.2]
    have hlin : (N : ℝ) * (ηUp - lamUp) + (N : ℝ) * (ηDown - lamDown) =
        (N : ℝ) * (ηbar - lambar) + (N : ℝ) * (ηbar - lambar) := by
      dsimp [ηbar, lambar]; ring
    rw [hlin]
    have hfac : (1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (ηUp - hUp p)) +
        (1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (ηDown - hDown p)) =
        (1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (ηbar - hbar p)) +
        (1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (ηbar - hbar p)) := by
      rw [← mul_add, ← mul_add, hint_eq]
    rw [hfac]
  have hintUp := integrable_J3Gen_integrand hhUp.1 hlamUp
  have hintDown := integrable_J3Gen_integrand hhDown.1 hlamDown
  have hintBar := integrable_J3Gen_integrand hhbar_adm.1 hlambar_pos
  have hconc_pt : ∀ p : E3,
      (1 / 2) * ((1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hUp p + lamUp)) +
        (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hDown p + lamDown))) ≤
      (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hbar p + lambar)) := by
    intro p
    let a := ‖p‖ ^ 2 - hUp p + lamUp
    let b := ‖p‖ ^ 2 - hDown p + lamDown
    have ha : 0 < a := by dsimp [a]; linarith [(hhUp.1.2.2.2 p).2.1]
    have hb : 0 < b := by dsimp [b]; linarith [(hhDown.1.2.2.2 p).2.1]
    have havg : ‖p‖ ^ 2 - hbar p + lambar = (a + b) / 2 := by
      dsimp [a, b, hbar, lambar]; ring
    rw [havg]
    have hdiff : (1 / a + 1 / b) / 2 - 1 / ((a + b) / 2) =
        (a - b) ^ 2 / (2 * a * b * (a + b)) := by
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt (by linarith : 0 < a + b)]
      ring
    have hnn : 0 ≤ (a - b) ^ 2 / (2 * a * b * (a + b)) := by positivity
    dsimp only [a, b] at hdiff hnn ⊢
    linarith only [hdiff, hnn]
  have hJbar_ge : (1 / 2) * (J3Gen hUp lamUp + J3Gen hDown lamDown) ≤ J3Gen hbar lambar := by
    unfold J3Gen
    have h1 : (1 / 2) * ((1 / 2) * (1 / (2 * Real.pi) ^ 3) *
          (∫ p : E3, (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hUp p + lamUp))) +
        (1 / 2) * (1 / (2 * Real.pi) ^ 3) *
          (∫ p : E3, (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hDown p + lamDown)))) =
        (1 / 2) * (1 / (2 * Real.pi) ^ 3) *
          (∫ p : E3, (1 / 2) * ((1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hUp p + lamUp)) +
            (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - hDown p + lamDown)))) := by
      rw [integral_const_mul, integral_add hintUp hintDown]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (integral_mono ((hintUp.add hintDown).const_mul (1 / 2)) hintBar hconc_pt) (by positivity)
  have hJbar_nn : 0 ≤ J3Gen hbar lambar := le_trans hBS hJbar_ge
  by_cases hηle_lam : ηbar ≤ lambar
  · have hBLY_nonpos : BLYFunctional3 N N (volume.real Λ) hUp hDown ηUp ηDown lamUp lamDown ≤ 0 := by
      rw [hBLY_eq]
      unfold BLYFunctional3
      have hint_nn : 0 ≤ ∫ p : E3, (ηbar - hbar p) :=
        integral_nonneg fun p => sub_nonneg.mpr (hhbar_adm.1.2.2.2 p).2.2
      have hsub_nonpos : (N : ℝ) * (ηbar - lambar) + (N : ℝ) * (ηbar - lambar) ≤ 0 := by nlinarith
      have hterm2_nn : 0 ≤ volume.real Λ *
          ((1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (ηbar - hbar p)) +
            (1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (ηbar - hbar p))) := by positivity
      linarith
    refine ⟨le_of_lt (lt_of_le_of_lt hBLY_nonpos hRHS_pos), ?_⟩
    constructor
    · intro heq; linarith
    · rintro ⟨_, _, hηu, hηd, hlu, hld⟩
      have : lambar < ηbar := by
        dsimp [lambar, ηbar]; rw [hηu, hηd, hlu, hld]
        dsimp [lamStar]
        have : 0 < tStar ^ 2 := sq_pos_of_pos ht0
        nlinarith [sq_pos_of_pos hκ_pos]
      linarith
  push Not at hηle_lam
  let htilde : E3 → ℝ := fun q => hbar (Real.sqrt lambar • q) / lambar
  let ηtilde : ℝ := ηbar / lambar
  have hηt_gt1 : 1 < ηtilde := (one_lt_div hlambar_pos).mpr hηle_lam
  have hhtilde_meas : MeasurableSplitting3 htilde ηtilde := by
    refine ⟨?_, by linarith, ?_, ?_⟩
    · exact (hhbar_adm.1.1.comp (measurable_const_smul (Real.sqrt lambar))).div_const lambar
    · intro q
      rcases hhbar_adm.1.2.2.2 (Real.sqrt lambar • q) with ⟨h0, hle_p, hle_η⟩
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg lambar), mul_pow,
        Real.sq_sqrt (le_of_lt hlambar_pos)] at hle_p
      dsimp only [htilde, ηtilde]
      exact ⟨div_nonneg h0 (le_of_lt hlambar_pos),
        (div_le_iff₀ hlambar_pos).mpr (by linarith),
        div_le_div_of_nonneg_right hle_η (le_of_lt hlambar_pos)⟩
    · have hcomp : Integrable (fun q : E3 => ηbar - hbar (Real.sqrt lambar • q)) volume :=
        hhbar_adm.2.comp_smul (Real.sqrt_pos.mpr hlambar_pos).ne'
      have hrew : (fun q : E3 => ηtilde - htilde q) =
          fun q : E3 => (ηbar - hbar (Real.sqrt lambar • q)) / lambar := by
        ext q; dsimp [ηtilde, htilde]; ring
      rw [hrew]; exact hcomp.div_const lambar
  have hG_htilde : optG htilde ≤ 0 := by
    unfold optG
    have hsc := rescale_J3Gen (h := hbar) hlambar_pos
    dsimp only at hsc
    have hJt_nn : 0 ≤ J3Gen htilde 1 := by
      have : 0 ≤ Real.sqrt lambar * J3Gen htilde 1 := by linarith [hsc, hJbar_nn]
      exact nonneg_of_mul_nonneg_right this (Real.sqrt_pos.mpr hlambar_pos)
    linarith
  have hIt_pos : 0 < optI htilde ηtilde := by
    have h0_le : optI (cutoff3 (Real.sqrt ηtilde)) ηtilde ≤ optI htilde ηtilde := by
      unfold optI
      have hh0_int : Integrable (fun q : E3 => ηtilde - cutoff3 (Real.sqrt ηtilde) q) volume := by
        have := (admissible_cutoff3 (Real.sqrt_nonneg ηtilde)).2
        rwa [Real.sq_sqrt (by linarith)] at this
      refine mul_le_mul_of_nonneg_left (integral_mono hh0_int hhtilde_meas.2.2.2 fun q => ?_)
        (by positivity)
      rcases hhtilde_meas.2.2.1 q with ⟨_, hlp, hlη⟩
      have : htilde q ≤ cutoff3 (Real.sqrt ηtilde) q := by
        simp only [cutoff3, Real.sq_sqrt (by linarith : 0 ≤ ηtilde)]
        exact le_min hlp hlη
      linarith
    rw [optI_cutoff3_sqrt (by linarith)] at h0_le
    exact lt_of_lt_of_le (by positivity) h0_le
  have hBLY_rescaled :
      BLYFunctional3 N N (volume.real Λ) hbar hbar ηbar ηbar lambar lambar =
      (2 * (N : ℝ) * (ηtilde - 1)) * lambar -
        (2 * volume.real Λ * optI htilde ηtilde) * lambar ^ ((5 : ℝ) / 2) := by
    unfold BLYFunctional3
    have hsc := rescale_optI (h := hbar) (η := ηbar) hlambar_pos
    dsimp only at hsc
    rw [hsc]
    have h1 : ηbar - lambar = (ηtilde - 1) * lambar := by
      dsimp [ηtilde]; field_simp [ne_of_gt hlambar_pos]
    rw [h1]; ring
  have hA_pos : 0 < 2 * (N : ℝ) * (ηtilde - 1) := by nlinarith
  have hB_pos : 0 < 2 * volume.real Λ * optI htilde ηtilde := by positivity
  have hscale := scale_opt_max hA_pos hB_pos hlambar_pos
  have hscale_rhs :
      (3 / 5) * (2 * (N : ℝ) * (ηtilde - 1)) ^ ((5 : ℝ) / 3) *
        (2 / (5 * (2 * volume.real Λ * optI htilde ηtilde))) ^ ((2 : ℝ) / 3) =
      optXi htilde ηtilde * EfreeTF3 N N (volume.real Λ) := by
    unfold optXi EfreeTF3 kF3
    have h1 : (2 * (N : ℝ) * (ηtilde - 1)) ^ ((5 : ℝ) / 3) =
        (2 * (N : ℝ)) ^ ((5 : ℝ) / 3) * (ηtilde - 1) ^ ((5 : ℝ) / 3) :=
      Real.mul_rpow (by positivity) (by linarith)
    have h2 : (2 / (5 * (2 * volume.real Λ * optI htilde ηtilde))) ^ ((2 : ℝ) / 3) =
        (3 * Real.pi ^ 2 / volume.real Λ) ^ ((2 : ℝ) / 3) /
          (15 * Real.pi ^ 2 * optI htilde ηtilde) ^ ((2 : ℝ) / 3) := by
      rw [← Real.div_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hvol_pos, ne_of_gt hIt_pos]
      ring
    have h3 : (2 * (N : ℝ)) ^ ((5 : ℝ) / 3) * (3 * Real.pi ^ 2 / volume.real Λ) ^ ((2 : ℝ) / 3) =
        2 * (N : ℝ) * ((6 * Real.pi ^ 2 * (N : ℝ) / volume.real Λ) ^ ((1 : ℝ) / 3)) ^ 2 := by
      have hr : ((6 * Real.pi ^ 2 * (N : ℝ) / volume.real Λ) ^ ((1 : ℝ) / 3)) ^ 2 =
          (6 * Real.pi ^ 2 * (N : ℝ) / volume.real Λ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hr]
      have hN53 : (2 * (N : ℝ)) ^ ((5 : ℝ) / 3) = (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ ((2 : ℝ) / 3) := by
        conv_lhs => rw [show ((5 : ℝ) / 3) = 1 + (2 : ℝ) / 3 by norm_num]
        rw [Real.rpow_add (by positivity), Real.rpow_one]
      rw [hN53, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 2; ring
    rw [h1, h2]
    calc (3 / 5) * ((2 * (N : ℝ)) ^ ((5 : ℝ) / 3) * (ηtilde - 1) ^ ((5 : ℝ) / 3)) *
            ((3 * Real.pi ^ 2 / volume.real Λ) ^ ((2 : ℝ) / 3) /
              (15 * Real.pi ^ 2 * optI htilde ηtilde) ^ ((2 : ℝ) / 3))
        = ((ηtilde - 1) ^ ((5 : ℝ) / 3) / (15 * Real.pi ^ 2 * optI htilde ηtilde) ^ ((2 : ℝ) / 3)) *
            ((3 / 5) * ((2 * (N : ℝ)) ^ ((5 : ℝ) / 3) *
              (3 * Real.pi ^ 2 / volume.real Λ) ^ ((2 : ℝ) / 3))) := by ring
      _ = ((ηtilde - 1) ^ ((5 : ℝ) / 3) / (15 * Real.pi ^ 2 * optI htilde ηtilde) ^ ((2 : ℝ) / 3)) *
            ((3 / 5) * (2 * (N : ℝ) *
              ((6 * Real.pi ^ 2 * (N : ℝ) / volume.real Λ) ^ ((1 : ℝ) / 3)) ^ 2)) := by rw [h3]
      _ = ((ηtilde - 1) ^ ((5 : ℝ) / 3) / (15 * Real.pi ^ 2 * optI htilde ηtilde) ^ ((2 : ℝ) / 3)) *
            ((3 / 5) * ((N : ℝ) * ((6 * Real.pi ^ 2 * (N : ℝ) / volume.real Λ) ^ ((1 : ℝ) / 3)) ^ 2 +
              (N : ℝ) * ((6 * Real.pi ^ 2 * (N : ℝ) / volume.real Λ) ^ ((1 : ℝ) / 3)) ^ 2)) := by ring
  have hXi_bound := optXi_le_tStar_rpow hhtilde_meas hηt_gt1 hG_htilde
  have hBLY_le : BLYFunctional3 N N (volume.real Λ) hUp hDown ηUp ηDown lamUp lamDown ≤
      tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N N (volume.real Λ) := by
    rw [hBLY_eq, hBLY_rescaled]
    calc (2 * (N : ℝ) * (ηtilde - 1)) * lambar -
            (2 * volume.real Λ * optI htilde ηtilde) * lambar ^ ((5 : ℝ) / 2)
        ≤ optXi htilde ηtilde * EfreeTF3 N N (volume.real Λ) := by
          rw [← hscale_rhs]; exact hscale.1
      _ ≤ tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N N (volume.real Λ) :=
          mul_le_mul_of_nonneg_right hXi_bound.1 (le_of_lt hEfree_pos)
  refine ⟨hBLY_le, ?_⟩
  constructor
  · intro heq
    rw [hBLY_eq, hBLY_rescaled] at heq
    have h1 : (2 * (N : ℝ) * (ηtilde - 1)) * lambar -
        (2 * volume.real Λ * optI htilde ηtilde) * lambar ^ ((5 : ℝ) / 2) =
        optXi htilde ηtilde * EfreeTF3 N N (volume.real Λ) := by
      have hle1 : (2 * (N : ℝ) * (ηtilde - 1)) * lambar -
          (2 * volume.real Λ * optI htilde ηtilde) * lambar ^ ((5 : ℝ) / 2) ≤
          optXi htilde ηtilde * EfreeTF3 N N (volume.real Λ) := by
        rw [← hscale_rhs]; exact hscale.1
      have hle2 : optXi htilde ηtilde * EfreeTF3 N N (volume.real Λ) ≤
          tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N N (volume.real Λ) :=
        mul_le_mul_of_nonneg_right hXi_bound.1 (le_of_lt hEfree_pos)
      linarith only [heq, hle1, hle2]
    have h2 : optXi htilde ηtilde = tStar ^ ((10 : ℝ) / 3) := by
      have : optXi htilde ηtilde * EfreeTF3 N N (volume.real Λ) =
          tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N N (volume.real Λ) := by linarith only [heq, h1]
      exact mul_right_cancel₀ (ne_of_gt hEfree_pos) this
    rcases hXi_bound.2.mp h2 with ⟨hηt_eq, hht_ae⟩
    have hlam_eq : lambar = (2 * (2 * (N : ℝ) * (ηtilde - 1)) /
        (5 * (2 * volume.real Λ * optI htilde ηtilde))) ^ ((2 : ℝ) / 3) := by
      rw [← hscale_rhs] at h1
      exact hscale.2.mp h1
    have hIt_eq : optI htilde ηtilde = ηtilde ^ ((5 : ℝ) / 2) / (15 * Real.pi ^ 2) := by
      have hI1 : optI htilde ηtilde = optI (cutoff3 (Real.sqrt ηtilde)) ηtilde := by
        unfold optI; congr 1
        refine integral_congr_ae ?_
        filter_upwards [hht_ae] with q hq; rw [hq]
      rw [hI1, optI_cutoff3_sqrt (by linarith)]
    have hlambar_eq : lambar = lamStar := by
      rw [hlam_eq, hIt_eq]
      have hbase : 2 * (2 * (N : ℝ) * (ηtilde - 1)) /
          (5 * (2 * volume.real Λ * (ηtilde ^ ((5 : ℝ) / 2) / (15 * Real.pi ^ 2)))) =
          (1 - tStar ^ 2) ^ ((3 : ℝ) / 2) * tStar ^ 2 * kF3 N (volume.real Λ) ^ 3 := by
        have hkF3 : kF3 N (volume.real Λ) ^ 3 = 6 * Real.pi ^ 2 * (N : ℝ) / volume.real Λ := by
          unfold kF3
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [hkF3, hηt_eq]
        have hsub : (1 - tStar ^ 2)⁻¹ - 1 = tStar ^ 2 / (1 - tStar ^ 2) := by
          field_simp [ne_of_gt h1mt2_pos]; ring
        have hinv52 : ((1 - tStar ^ 2)⁻¹) ^ ((5 : ℝ) / 2) =
            ((1 - tStar ^ 2) ^ ((5 : ℝ) / 2))⁻¹ := Real.inv_rpow (le_of_lt h1mt2_pos) _
        rw [hsub, hinv52]
        have hpow52 : (1 - tStar ^ 2) ^ ((5 : ℝ) / 2) =
            (1 - tStar ^ 2) * (1 - tStar ^ 2) ^ ((3 : ℝ) / 2) := by
          conv_lhs => rw [show ((5 : ℝ) / 2) = 1 + (3 : ℝ) / 2 by norm_num]
          rw [Real.rpow_add h1mt2_pos, Real.rpow_one]
        rw [hpow52]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi, ne_of_gt hvol_pos, ne_of_gt h1mt2_pos,
          ne_of_gt (Real.rpow_pos_of_pos h1mt2_pos ((3 : ℝ) / 2))]
        ring
      rw [hbase]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (sq_nonneg tStar),
        ← Real.rpow_mul (le_of_lt h1mt2_pos),
        ← Real.rpow_natCast tStar 2, ← Real.rpow_mul (le_of_lt ht0),
        ← Real.rpow_natCast (kF3 N (volume.real Λ)) 3, ← Real.rpow_mul (le_of_lt hkF_pos)]
      dsimp only [lamStar, κStar]
      rw [mul_pow, ← Real.rpow_natCast (tStar ^ ((2 : ℝ) / 3)) 2,
        ← Real.rpow_mul (le_of_lt ht0)]
      norm_num
      ring
    have hηbar_eq : ηbar = κStar ^ 2 := by
      have : ηbar = ηtilde * lambar := by dsimp [ηtilde]; field_simp [ne_of_gt hlambar_pos]
      rw [this, hηt_eq, hlambar_eq]
      dsimp only [lamStar]
      field_simp [ne_of_gt h1mt2_pos]
    have hhbar_ae : hbar =ᵐ[volume] cutoff3 κStar := by
      have hsc_ne : Real.sqrt lambar ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlambar_pos)
      have hmeas_eq : Measure.map (fun p : E3 => (Real.sqrt lambar)⁻¹ • p) volume ≪ volume := by
        rw [Measure.map_addHaar_smul volume (inv_ne_zero hsc_ne)]
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      have hpull := hmeas_eq.ae_eq hht_ae
      have hm_htilde : Measurable htilde :=
        (hhbar_adm.1.1.comp (measurable_const_smul (Real.sqrt lambar))).div_const lambar
      have hset : MeasurableSet {q : E3 | htilde q = cutoff3 (Real.sqrt ηtilde) q} :=
        measurableSet_eq_fun hm_htilde (by unfold cutoff3; fun_prop)
      change ∀ᵐ q ∂Measure.map (fun p : E3 => (Real.sqrt lambar)⁻¹ • p) volume,
        htilde q = cutoff3 (Real.sqrt ηtilde) q at hpull
      rw [ae_map_iff (measurable_const_smul _).aemeasurable hset] at hpull
      filter_upwards [hpull] with p hp
      dsimp only [htilde] at hp
      rw [smul_smul, mul_inv_cancel₀ hsc_ne, one_smul] at hp
      have h1' : hbar p = lambar * cutoff3 (Real.sqrt ηtilde) ((Real.sqrt lambar)⁻¹ • p) := by
        rw [← hp]; field_simp [ne_of_gt hlambar_pos]
      rw [h1']
      unfold cutoff3
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg lambar)), mul_pow,
        inv_pow, Real.sq_sqrt (le_of_lt hlambar_pos), Real.sq_sqrt (by linarith : 0 ≤ ηtilde),
        mul_min_of_nonneg _ _ (le_of_lt hlambar_pos)]
      have hl1 : lambar * (lambar⁻¹ * ‖p‖ ^ 2) = ‖p‖ ^ 2 := by
        field_simp [ne_of_gt hlambar_pos]
      have hl2 : lambar * ηtilde = κStar ^ 2 := by
        rw [← hηbar_eq]; dsimp [ηtilde]; field_simp [ne_of_gt hlambar_pos]
      rw [hl1, hl2]
    have hJbar_zero : J3Gen hbar lambar = 0 := by
      have h1' : J3Gen hbar lambar = J3Gen (cutoff3 κStar) lamStar := by
        rw [hlambar_eq]
        unfold J3Gen
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hhbar_ae] with p hp; rw [hp]
      rw [h1']
      have hatt := (thm_optimality_attainment hN hopen hbd hne).2.2.1
      linarith only [hatt]
    have hconc_eq : (1 / 2) * (J3Gen hUp lamUp + J3Gen hDown lamDown) = J3Gen hbar lambar :=
      le_antisymm hJbar_ge (by linarith only [hBS, hJbar_zero])
    obtain ⟨hlam_eq_ud, hUD_ae⟩ :=
      optimality_species_eq_of_concavity hhUp hhDown hlamUp hlamDown hconc_eq
    have hlu : lamUp = lamStar := by dsimp only [lambar] at hlambar_eq; linarith only [hlambar_eq, hlam_eq_ud]
    have hld : lamDown = lamStar := by linarith only [hlu, hlam_eq_ud]
    have hhUp_ae : hUp =ᵐ[volume] cutoff3 κStar := by
      filter_upwards [hhbar_ae, hUD_ae] with p h1' h2'
      dsimp only [hbar] at h1'
      linarith only [h1', h2']
    have hhDown_ae : hDown =ᵐ[volume] cutoff3 κStar :=
      hUD_ae.symm.trans hhUp_ae
    have hcut := admissible_cutoff3 hκ_pos.le
    exact ⟨hhUp_ae, hhDown_ae, hhUp.height_eq_of_ae hcut hhUp_ae,
      hhDown.height_eq_of_ae hcut hhDown_ae, hlu, hld⟩
  · rintro ⟨hhUp_ae, hhDown_ae, rfl, rfl, rfl, rfl⟩
    have h1 : BLYFunctional3 N N (volume.real Λ) hUp hDown (κStar ^ 2) (κStar ^ 2) lamStar lamStar =
        BLYFunctional3 N N (volume.real Λ) (cutoff3 κStar) (cutoff3 κStar)
          (κStar ^ 2) (κStar ^ 2) lamStar lamStar := by
      unfold BLYFunctional3
      have hu : (∫ p : E3, (κStar ^ 2 - hUp p)) = ∫ p : E3, (κStar ^ 2 - cutoff3 κStar p) :=
        integral_congr_ae (hhUp_ae.mono fun p hp => by dsimp only; rw [hp])
      have hd : (∫ p : E3, (κStar ^ 2 - hDown p)) = ∫ p : E3, (κStar ^ 2 - cutoff3 κStar p) :=
        integral_congr_ae (hhDown_ae.mono fun p hp => by dsimp only; rw [hp])
      rw [hu, hd]
    rw [h1]
    exact (thm_optimality_attainment hN hopen hbd hne).2.2.2

end BertschFermiGas
