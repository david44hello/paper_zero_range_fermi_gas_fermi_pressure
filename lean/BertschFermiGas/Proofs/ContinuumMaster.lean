-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BertschFermiGas.Defs
public import BertschFermiGas.Proofs.RadialIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuum Limit, Master STM Lower Bound, and Berezin--Li--Yau Bound (Sections 3 & 4.1)

Formalizes:
1. Lemma 3.1: algebraic shifted-form identity Eq. (3.3).
2. Eq. (3.4): Brillouin-zone lower bound `E_a(p) ≥ (4/π²) ‖p‖²` and tail estimate.
3. Dominated convergence limit of the lattice diagonal resolvent difference:
   `(I_a(c_d) - Ĩ_{a,σ}(λ_σ)) / (2 a^d) → J_{d,σ}(λ_σ)` as `a ↘ 0` for `d = 3` and `d = 2`.
4. Supporting 3D estimates for Proposition 3.2 (one-variable resolvent-difference continuum limit
   and outer-shell `O(a⁴)` umklapp bound).
5. Weighted Schur-test radial kernel estimate (Theorem 3.3 proof).
6. Theorem 3.3 (`thm_master_3d`, `thm_master_2d`): master STM lower bound Eq. (3.8)
   proved from `stm_decomp` via `U = 2 / √(Ĩ_↑ Ĩ_↓)`, AM--GM, dominated convergence,
   smooth-charge density limit `k → ∞`, Lemma 3.1, and `μ ↘ N λ_↑ + M λ_↓`.
7. Lemma 4.1 (`lem_bly_3d`, `lem_bly_cutoff_3d`, `lem_bly_2d`)
   proved directly from the Pauli--Plancherel momentum-density primitives `0 ≤ ρ_σ ≤ |Λ|/(2π)^d`
   and `∫ ρ_σ = N_σ`, plus master parametric Dirichlet energy bound Eq. (4.3).
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace BertschFermiGas

/-- Lemma 3.1 (algebraic shifted-form identity, Eq. (3.3)). -/
theorem lem_domain_shift_identity
    {F_val regOrig regMod phiH1phi crossH1 GxiH1Gxi wH1Gxi Tmu resShift chargeSq
      h1_val μ normSq α : ℝ}
    (hF : F_val = regOrig - μ * normSq + Tmu - (α / (8 * Real.pi)) * chargeSq)
    (hMod : regMod = regOrig - phiH1phi - 2 * crossH1 + wH1Gxi)
    (hH1 : h1_val = phiH1phi + 2 * crossH1 + GxiH1Gxi)
    (hRes : resShift = wH1Gxi + GxiH1Gxi) :
    F_val - h1_val =
      regMod - μ * normSq + (Tmu - resShift) - (α / (8 * Real.pi)) * chargeSq := by
  linarith

private lemma two_one_sub_cos_bounds {x : ℝ} (hx : |x| ≤ Real.pi) :
    (4 / Real.pi ^ 2) * x ^ 2 ≤ 2 * (1 - Real.cos x) ∧ 2 * (1 - Real.cos x) ≤ x ^ 2 := by
  have htrig : 2 * (1 - Real.cos x) = 4 * Real.sin (x / 2) ^ 2 := by
    have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (x / 2)
      have h2 := Real.sin_sq_add_cos_sq (x / 2)
      have h3 : 2 * (x / 2) = x := by ring
      rw [h3] at h1
      linarith
    linarith
  rw [htrig]
  constructor
  · have hy0 : 0 ≤ |x| / 2 := by positivity
    have hy_pi : |x| / 2 ≤ Real.pi / 2 := by linarith
    have hjord : (2 / Real.pi) * (|x| / 2) ≤ Real.sin (|x| / 2) :=
      Real.mul_le_sin hy0 hy_pi
    have hsin_sq : Real.sin (|x| / 2) ^ 2 = Real.sin (x / 2) ^ 2 := by
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
      · rw [abs_of_nonpos hx0, neg_div, Real.sin_neg, neg_sq]
    have hsq : ((2 / Real.pi) * (|x| / 2)) ^ 2 ≤ Real.sin (|x| / 2) ^ 2 := by
      have hnn : 0 ≤ (2 / Real.pi) * (|x| / 2) := by positivity
      nlinarith
    rw [hsin_sq] at hsq
    have hrew : 4 * ((2 / Real.pi) * (|x| / 2)) ^ 2 = (4 / Real.pi ^ 2) * x ^ 2 := by
      rw [mul_pow, div_pow, div_pow, sq_abs]
      ring
    linarith
  · have hsin_le : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
      nlinarith [abs_nonneg (Real.sin (x / 2))]
    linarith

/-- Eq. (3.4) in 3D: on the Brillouin zone `B_a = (-π/a, π/a]³`,
`(4 / π²) ‖p‖² ≤ E_a(p) ≤ ‖p‖²`. -/
theorem latticeDispersion3_bounds {a : ℝ} (ha : 0 < a) {p : E3} (hp : p ∈ brillouinZone3 a) :
    (4 / Real.pi ^ 2) * ‖p‖ ^ 2 ≤ latticeDispersion3 a p ∧
      latticeDispersion3 a p ≤ ‖p‖ ^ 2 := by
  unfold latticeDispersion3
  have hnorm : ‖p‖ ^ 2 = ∑ ν : Fin 3, (p ν) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    congr 1; ext ν; rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hcoord : ∀ ν : Fin 3,
      (4 / Real.pi ^ 2) * (p ν) ^ 2 ≤ (2 / a ^ 2) * (1 - Real.cos (p ν * a)) ∧
        (2 / a ^ 2) * (1 - Real.cos (p ν * a)) ≤ (p ν) ^ 2 := by
    intro ν
    have hν := hp ν
    have habs : |p ν * a| ≤ Real.pi := by
      rw [abs_le]
      constructor
      · have h1 := (div_lt_iff₀ ha).mp hν.1; linarith
      · exact (le_div_iff₀ ha).mp hν.2
    have hb := two_one_sub_cos_bounds habs
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    constructor
    · have h1 := div_le_div_of_nonneg_right hb.1 (le_of_lt ha2)
      calc (4 / Real.pi ^ 2) * (p ν) ^ 2
          = (4 / Real.pi ^ 2) * (p ν * a) ^ 2 / a ^ 2 := by field_simp [ne_of_gt ha]
        _ ≤ 2 * (1 - Real.cos (p ν * a)) / a ^ 2 := h1
        _ = (2 / a ^ 2) * (1 - Real.cos (p ν * a)) := by ring
    · have h2 := div_le_div_of_nonneg_right hb.2 (le_of_lt ha2)
      calc (2 / a ^ 2) * (1 - Real.cos (p ν * a))
          = 2 * (1 - Real.cos (p ν * a)) / a ^ 2 := by ring
        _ ≤ (p ν * a) ^ 2 / a ^ 2 := h2
        _ = (p ν) ^ 2 := by field_simp [ne_of_gt ha]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun ν _ => (hcoord ν).1, Finset.sum_le_sum fun ν _ => (hcoord ν).2⟩

/-- Eq. (3.4) in 2D: on the Brillouin zone `B_a = (-π/a, π/a]²`,
`(4 / π²) ‖p‖² ≤ E_a(p) ≤ ‖p‖²`. -/
theorem latticeDispersion2_bounds {a : ℝ} (ha : 0 < a) {p : E2} (hp : p ∈ brillouinZone2 a) :
    (4 / Real.pi ^ 2) * ‖p‖ ^ 2 ≤ latticeDispersion2 a p ∧
      latticeDispersion2 a p ≤ ‖p‖ ^ 2 := by
  unfold latticeDispersion2
  have hnorm : ‖p‖ ^ 2 = ∑ ν : Fin 2, (p ν) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    congr 1; ext ν; rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hcoord : ∀ ν : Fin 2,
      (4 / Real.pi ^ 2) * (p ν) ^ 2 ≤ (2 / a ^ 2) * (1 - Real.cos (p ν * a)) ∧
        (2 / a ^ 2) * (1 - Real.cos (p ν * a)) ≤ (p ν) ^ 2 := by
    intro ν
    have hν := hp ν
    have habs : |p ν * a| ≤ Real.pi := by
      rw [abs_le]
      constructor
      · have h1 := (div_lt_iff₀ ha).mp hν.1; linarith
      · exact (le_div_iff₀ ha).mp hν.2
    have hb := two_one_sub_cos_bounds habs
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    constructor
    · have h1 := div_le_div_of_nonneg_right hb.1 (le_of_lt ha2)
      calc (4 / Real.pi ^ 2) * (p ν) ^ 2
          = (4 / Real.pi ^ 2) * (p ν * a) ^ 2 / a ^ 2 := by field_simp [ne_of_gt ha]
        _ ≤ 2 * (1 - Real.cos (p ν * a)) / a ^ 2 := h1
        _ = (2 / a ^ 2) * (1 - Real.cos (p ν * a)) := by ring
    · have h2 := div_le_div_of_nonneg_right hb.2 (le_of_lt ha2)
      calc (2 / a ^ 2) * (1 - Real.cos (p ν * a))
          = 2 * (1 - Real.cos (p ν * a)) / a ^ 2 := by ring
        _ ≤ (p ν * a) ^ 2 / a ^ 2 := h2
        _ = (p ν) ^ 2 := by field_simp [ne_of_gt ha]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun ν _ => (hcoord ν).1, Finset.sum_le_sum fun ν _ => (hcoord ν).2⟩

/-- Eq. (3.4) tail estimate in 3D: for `‖p‖ ≥ max 1 (π √η)`, `h(p) ≤ E_a(p)` and
`E_a(p) - h(p) ≥ (3 / 4) E_a(p) ≥ (3 / π²) ‖p‖²`. -/
theorem latticeDispersion3_tail {a η : ℝ} (ha : 0 < a) {h : E3 → ℝ}
    (hh : BoundedSplitting3 h η) {p : E3} (hp : p ∈ brillouinZone3 a)
    (hR : max 1 (Real.pi * Real.sqrt η) ≤ ‖p‖) :
    min (h p) (latticeDispersion3 a p) = h p ∧
      (3 / 4) * latticeDispersion3 a p ≤ latticeDispersion3 a p - h p ∧
      (3 / Real.pi ^ 2) * ‖p‖ ^ 2 ≤ latticeDispersion3 a p - h p := by
  have hb := (latticeDispersion3_bounds ha hp).1
  have hη : 0 ≤ η := hh.2.2.1
  have hle_η : h p ≤ η := (hh.2.2.2 p).2.2
  have hR_sq : Real.pi ^ 2 * η ≤ ‖p‖ ^ 2 := by
    have h1 : Real.pi * Real.sqrt η ≤ ‖p‖ := le_trans (le_max_right _ _) hR
    have h2 : (Real.pi * Real.sqrt η) ^ 2 ≤ ‖p‖ ^ 2 := by
      have : 0 ≤ Real.pi * Real.sqrt η := by positivity
      nlinarith
    rw [mul_pow, Real.sq_sqrt hη] at h2
    exact h2
  have hE_ge_4η : 4 * η ≤ latticeDispersion3 a p := by
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have h1 : 4 * η = (4 / Real.pi ^ 2) * (Real.pi ^ 2 * η) := by
      field_simp [ne_of_gt Real.pi_pos]
    have h2 : (4 / Real.pi ^ 2) * (Real.pi ^ 2 * η) ≤ (4 / Real.pi ^ 2) * ‖p‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hR_sq (by positivity)
    linarith
  have hh_le_q : h p ≤ (1 / 4) * latticeDispersion3 a p := by linarith
  have hh_le_E : h p ≤ latticeDispersion3 a p := by linarith
  refine ⟨min_eq_left hh_le_E, by linarith, ?_⟩
  have h34 : (3 / Real.pi ^ 2) * ‖p‖ ^ 2 = (3 / 4) * ((4 / Real.pi ^ 2) * ‖p‖ ^ 2) := by ring
  linarith

private lemma latticeDispersion2_tail {a η : ℝ} (ha : 0 < a) {h : E2 → ℝ}
    (hh : BoundedSplitting2 h η) {p : E2} (hp : p ∈ brillouinZone2 a)
    (hR : max 1 (Real.pi * Real.sqrt η) ≤ ‖p‖) :
    min (h p) (latticeDispersion2 a p) = h p ∧
      (3 / 4) * latticeDispersion2 a p ≤ latticeDispersion2 a p - h p ∧
      (3 / Real.pi ^ 2) * ‖p‖ ^ 2 ≤ latticeDispersion2 a p - h p := by
  have hb := (latticeDispersion2_bounds ha hp).1
  have hη : 0 ≤ η := hh.2.2.1
  have hle_η : h p ≤ η := (hh.2.2.2 p).2.2
  have hR_sq : Real.pi ^ 2 * η ≤ ‖p‖ ^ 2 := by
    have h1 : Real.pi * Real.sqrt η ≤ ‖p‖ := le_trans (le_max_right _ _) hR
    have h2 : (Real.pi * Real.sqrt η) ^ 2 ≤ ‖p‖ ^ 2 := by
      have : 0 ≤ Real.pi * Real.sqrt η := by positivity
      nlinarith
    rw [mul_pow, Real.sq_sqrt hη] at h2
    exact h2
  have hE_ge_4η : 4 * η ≤ latticeDispersion2 a p := by
    have h1 : 4 * η = (4 / Real.pi ^ 2) * (Real.pi ^ 2 * η) := by
      field_simp [ne_of_gt Real.pi_pos]
    have h2 : (4 / Real.pi ^ 2) * (Real.pi ^ 2 * η) ≤ (4 / Real.pi ^ 2) * ‖p‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hR_sq (by positivity)
    linarith
  have hh_le_E : h p ≤ latticeDispersion2 a p := by linarith
  refine ⟨min_eq_left hh_le_E, by linarith, ?_⟩
  have h34 : (3 / Real.pi ^ 2) * ‖p‖ ^ 2 = (3 / 4) * ((4 / Real.pi ^ 2) * ‖p‖ ^ 2) := by ring
  linarith

private lemma measurableSet_brillouinZone3 (a : ℝ) : MeasurableSet (brillouinZone3 a) := by
  unfold brillouinZone3
  have : {p : E3 | ∀ ν : Fin 3, -Real.pi / a < p ν ∧ p ν ≤ Real.pi / a} =
      ⋂ ν : Fin 3, {p : E3 | -Real.pi / a < p ν ∧ p ν ≤ Real.pi / a} := by ext p; simp
  rw [this]
  exact MeasurableSet.iInter fun ν =>
    (measurableSet_lt measurable_const (EuclideanSpace.proj ν).continuous.measurable).inter
      (measurableSet_le (EuclideanSpace.proj ν).continuous.measurable measurable_const)

private lemma measurableSet_brillouinZone2 (a : ℝ) : MeasurableSet (brillouinZone2 a) := by
  unfold brillouinZone2
  have : {p : E2 | ∀ ν : Fin 2, -Real.pi / a < p ν ∧ p ν ≤ Real.pi / a} =
      ⋂ ν : Fin 2, {p : E2 | -Real.pi / a < p ν ∧ p ν ≤ Real.pi / a} := by ext p; simp
  rw [this]
  exact MeasurableSet.iInter fun ν =>
    (measurableSet_lt measurable_const (EuclideanSpace.proj ν).continuous.measurable).inter
      (measurableSet_le (EuclideanSpace.proj ν).continuous.measurable measurable_const)

private lemma volume_brillouinZone3 {a : ℝ} (ha : 0 < a) :
    volume (brillouinZone3 a) = ENNReal.ofReal ((2 * Real.pi / a) ^ 3) := by
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) ⁻¹' brillouinZone3 a =
      Set.pi Set.univ (fun _ : Fin 3 => Set.Ioc (-Real.pi / a) (Real.pi / a)) := by
    ext x; simp [brillouinZone3, Set.mem_pi]
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_brillouinZone3 a).nullMeasurableSet, hpre, Real.volume_pi_Ioc]
  have hsub : Real.pi / a - -Real.pi / a = 2 * Real.pi / a := by ring
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

private lemma volume_brillouinZone2 {a : ℝ} (ha : 0 < a) :
    volume (brillouinZone2 a) = ENNReal.ofReal ((2 * Real.pi / a) ^ 2) := by
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) ⁻¹' brillouinZone2 a =
      Set.pi Set.univ (fun _ : Fin 2 => Set.Ioc (-Real.pi / a) (Real.pi / a)) := by
    ext x; simp [brillouinZone2, Set.mem_pi]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      (measurableSet_brillouinZone2 a).nullMeasurableSet, hpre, Real.volume_pi_Ioc]
  have hsub : Real.pi / a - -Real.pi / a = 2 * Real.pi / a := by ring
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

private lemma latticeDispersion3_nonneg {a : ℝ} (p : E3) : 0 ≤ latticeDispersion3 a p := by
  unfold latticeDispersion3
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ν _ => ?_)
  linarith [Real.cos_le_one (p ν * a)]

private lemma latticeDispersion2_nonneg {a : ℝ} (p : E2) : 0 ≤ latticeDispersion2 a p := by
  unfold latticeDispersion2
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ν _ => ?_)
  linarith [Real.cos_le_one (p ν * a)]

private lemma latticeDispersion3_le_const {a : ℝ} (p : E3) :
    latticeDispersion3 a p ≤ 12 / a ^ 2 := by
  unfold latticeDispersion3
  have hsum : ∑ ν : Fin 3, (1 - Real.cos (p ν * a)) ≤ ∑ _ν : Fin 3, (2 : ℝ) :=
    Finset.sum_le_sum fun ν _ => by linarith [Real.neg_one_le_cos (p ν * a)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  calc (2 / a ^ 2) * ∑ ν : Fin 3, (1 - Real.cos (p ν * a))
      ≤ (2 / a ^ 2) * (3 * 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 12 / a ^ 2 := by ring

private lemma latticeDispersion2_le_const {a : ℝ} (p : E2) :
    latticeDispersion2 a p ≤ 8 / a ^ 2 := by
  unfold latticeDispersion2
  have hsum : ∑ ν : Fin 2, (1 - Real.cos (p ν * a)) ≤ ∑ _ν : Fin 2, (2 : ℝ) :=
    Finset.sum_le_sum fun ν _ => by linarith [Real.neg_one_le_cos (p ν * a)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  calc (2 / a ^ 2) * ∑ ν : Fin 2, (1 - Real.cos (p ν * a))
      ≤ (2 / a ^ 2) * (2 * 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 8 / a ^ 2 := by ring

/-- Positivity of `latticeResDiag3 a h lam` for `a > 0` and `lam > 0`. -/
theorem latticeResDiag3_pos {a η lam : ℝ} (ha : 0 < a) {h : E3 → ℝ}
    (hh : BoundedSplitting3 h η) (hlam : 0 < lam) :
    0 < latticeResDiag3 a h lam := by
  unfold latticeResDiag3
  refine mul_pos (by positivity) ?_
  set c : ℝ := 1 / (12 / a ^ 2 + lam)
  have hc : 0 < c := by positivity
  have hfin : volume (brillouinZone3 a) ≠ ⊤ := by
    rw [volume_brillouinZone3 ha]; exact ENNReal.ofReal_ne_top
  have hvol_pos : 0 < volume.real (brillouinZone3 a) := by
    rw [Measure.real, volume_brillouinZone3 ha, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hint_c : IntegrableOn (fun _ : E3 => c) (brillouinZone3 a) volume :=
    integrableOn_const (hs := hfin)
  have hint_f : IntegrableOn
      (fun p : E3 => 1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam))
      (brillouinZone3 a) volume := by
    refine (integrableOn_const (C := 1 / lam) (hs := hfin)).mono' ?_ ?_
    · have hE_m : Measurable (latticeDispersion3 a) := by
        unfold latticeDispersion3; fun_prop
      exact (measurable_const.div (((hE_m.sub (hh.1.min hE_m)).add measurable_const))).aestronglyMeasurable
    · filter_upwards with p
      have hmin : min (h p) (latticeDispersion3 a p) ≤ latticeDispersion3 a p := min_le_right _ _
      have hden : 0 < latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hden)]
      exact one_div_le_one_div_of_le hlam (by linarith)
  have hle : (∫ _p in brillouinZone3 a, c) ≤
      ∫ p in brillouinZone3 a,
        1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam) := by
    refine setIntegral_mono_on hint_c hint_f (measurableSet_brillouinZone3 a) fun p _ => ?_
    have hmin0 : 0 ≤ min (h p) (latticeDispersion3 a p) :=
      le_min (hh.2.2.2 p).1 (latticeDispersion3_nonneg p)
    have hminE : min (h p) (latticeDispersion3 a p) ≤ latticeDispersion3 a p := min_le_right _ _
    have hden : 0 < latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam := by linarith
    have hupper : latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam ≤ 12 / a ^ 2 + lam := by
      linarith [latticeDispersion3_le_const (a := a) p]
    exact one_div_le_one_div_of_le hden hupper
  have hconst_int : (∫ _p in brillouinZone3 a, c) = volume.real (brillouinZone3 a) * c := by
    rw [setIntegral_const, smul_eq_mul]
  have hpos : 0 < volume.real (brillouinZone3 a) * c := mul_pos hvol_pos hc
  linarith

/-- Positivity of `latticeResDiag2 a h lam` for `a > 0` and `lam > 0`. -/
theorem latticeResDiag2_pos {a η lam : ℝ} (ha : 0 < a) {h : E2 → ℝ}
    (hh : BoundedSplitting2 h η) (hlam : 0 < lam) :
    0 < latticeResDiag2 a h lam := by
  unfold latticeResDiag2
  refine mul_pos (by positivity) ?_
  set c : ℝ := 1 / (8 / a ^ 2 + lam)
  have hc : 0 < c := by positivity
  have hfin : volume (brillouinZone2 a) ≠ ⊤ := by
    rw [volume_brillouinZone2 ha]; exact ENNReal.ofReal_ne_top
  have hvol_pos : 0 < volume.real (brillouinZone2 a) := by
    rw [Measure.real, volume_brillouinZone2 ha, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hint_c : IntegrableOn (fun _ : E2 => c) (brillouinZone2 a) volume :=
    integrableOn_const (hs := hfin)
  have hint_f : IntegrableOn
      (fun p : E2 => 1 / (latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam))
      (brillouinZone2 a) volume := by
    refine (integrableOn_const (C := 1 / lam) (hs := hfin)).mono' ?_ ?_
    · have hE_m : Measurable (latticeDispersion2 a) := by
        unfold latticeDispersion2; fun_prop
      exact (measurable_const.div (((hE_m.sub (hh.1.min hE_m)).add measurable_const))).aestronglyMeasurable
    · filter_upwards with p
      have hmin : min (h p) (latticeDispersion2 a p) ≤ latticeDispersion2 a p := min_le_right _ _
      have hden : 0 < latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hden)]
      exact one_div_le_one_div_of_le hlam (by linarith)
  have hle : (∫ _p in brillouinZone2 a, c) ≤
      ∫ p in brillouinZone2 a,
        1 / (latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam) := by
    refine setIntegral_mono_on hint_c hint_f (measurableSet_brillouinZone2 a) fun p _ => ?_
    have hmin0 : 0 ≤ min (h p) (latticeDispersion2 a p) :=
      le_min (hh.2.2.2 p).1 (latticeDispersion2_nonneg p)
    have hminE : min (h p) (latticeDispersion2 a p) ≤ latticeDispersion2 a p := min_le_right _ _
    have hden : 0 < latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam := by linarith
    have hupper : latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam ≤ 8 / a ^ 2 + lam := by
      linarith [latticeDispersion2_le_const (a := a) p]
    exact one_div_le_one_div_of_le hden hupper
  have hconst_int : (∫ _p in brillouinZone2 a, c) = volume.real (brillouinZone2 a) * c := by
    rw [setIntegral_const, smul_eq_mul]
  have hpos : 0 < volume.real (brillouinZone2 a) * c := mul_pos hvol_pos hc
  linarith

private lemma tendsto_two_one_sub_cos_div_sq (x : ℝ) :
    Tendsto (fun a : ℝ => (2 / a ^ 2) * (1 - Real.cos (x * a))) (𝓝[>] (0 : ℝ)) (𝓝 (x ^ 2)) := by
  have hrew : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      (2 / a ^ 2) * (1 - Real.cos (x * a)) = 4 * (Real.sin (x * a / 2) / a) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hcos : Real.cos (x * a) = 1 - 2 * Real.sin (x * a / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (x * a / 2)
      have h2 := Real.sin_sq_add_cos_sq (x * a / 2)
      have h3 : 2 * (x * a / 2) = x * a := by ring
      rw [h3] at h1
      linarith
    rw [hcos]
    field_simp [ha0]
    ring
  rw [Filter.tendsto_congr' hrew]
  have hd : HasDerivAt (fun a : ℝ => Real.sin (x * a / 2)) (x / 2) 0 := by
    have h1 : HasDerivAt (fun a : ℝ => x * a / 2) (x / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul x).div_const 2
    simpa using h1.sin
  have hslope : Tendsto (fun a : ℝ => Real.sin (x * a / 2) / a) (𝓝[>] (0 : ℝ)) (𝓝 (x / 2)) := by
    have h0 := hd.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h0
  have hsq := (hslope.pow 2).const_mul (4 : ℝ)
  have hval : 4 * (x / 2) ^ 2 = x ^ 2 := by ring
  rwa [hval] at hsq

private lemma tendsto_latticeDispersion3 (p : E3) :
    Tendsto (fun a : ℝ => latticeDispersion3 a p) (𝓝[>] (0 : ℝ)) (𝓝 (‖p‖ ^ 2)) := by
  have hnorm : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hrew : (fun a : ℝ => latticeDispersion3 a p) =
      fun a : ℝ => (2 / a ^ 2) * (1 - Real.cos (p 0 * a)) +
        (2 / a ^ 2) * (1 - Real.cos (p 1 * a)) +
        (2 / a ^ 2) * (1 - Real.cos (p 2 * a)) := by
    ext a; unfold latticeDispersion3; rw [Fin.sum_univ_three]; ring
  rw [hrew]
  exact ((tendsto_two_one_sub_cos_div_sq (p 0)).add (tendsto_two_one_sub_cos_div_sq (p 1))).add
    (tendsto_two_one_sub_cos_div_sq (p 2))

private lemma tendsto_latticeDispersion2 (p : E2) :
    Tendsto (fun a : ℝ => latticeDispersion2 a p) (𝓝[>] (0 : ℝ)) (𝓝 (‖p‖ ^ 2)) := by
  have hnorm : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hrew : (fun a : ℝ => latticeDispersion2 a p) =
      fun a : ℝ => (2 / a ^ 2) * (1 - Real.cos (p 0 * a)) +
        (2 / a ^ 2) * (1 - Real.cos (p 1 * a)) := by
    ext a; unfold latticeDispersion2; rw [Fin.sum_univ_two]; ring
  rw [hrew]
  exact (tendsto_two_one_sub_cos_div_sq (p 0)).add (tendsto_two_one_sub_cos_div_sq (p 1))

private lemma eventually_mem_brillouinZone3 (p : E3) :
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), p ∈ brillouinZone3 a := by
  set M : ℝ := ‖p‖ + 1
  have hM : 0 < M := by positivity
  have hmem : Set.Ioo (0 : ℝ) (Real.pi / M) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hmem] with a ha
  intro ν
  have hcoord : |p ν| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p ν)
  have hlt : |p ν| * a < Real.pi := by
    have h1 : |p ν| < M := by linarith
    have h2 : M * a < Real.pi := (lt_div_iff₀ hM).mp ha.2 |> fun h => by linarith
    nlinarith [ha.1, abs_nonneg (p ν)]
  have habs := abs_lt.mp (by rwa [← abs_of_pos ha.1, ← abs_mul] at hlt)
  constructor
  · rw [div_lt_iff₀ ha.1]; linarith [habs.1]
  · rw [le_div_iff₀ ha.1]; linarith [habs.2]

private lemma eventually_mem_brillouinZone2 (p : E2) :
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), p ∈ brillouinZone2 a := by
  set M : ℝ := ‖p‖ + 1
  have hM : 0 < M := by positivity
  have hmem : Set.Ioo (0 : ℝ) (Real.pi / M) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hmem] with a ha
  intro ν
  have hcoord : |p ν| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p ν)
  have hlt : |p ν| * a < Real.pi := by
    have h1 : |p ν| < M := by linarith
    have h2 : M * a < Real.pi := (lt_div_iff₀ hM).mp ha.2 |> fun h => by linarith
    nlinarith [ha.1, abs_nonneg (p ν)]
  have habs := abs_lt.mp (by rwa [← abs_of_pos ha.1, ← abs_mul] at hlt)
  constructor
  · rw [div_lt_iff₀ ha.1]; linarith [habs.1]
  · rw [le_div_iff₀ ha.1]; linarith [habs.2]

private lemma integrable_radial_dom_E3 {R C1 C2 C3 : ℝ} (hR : 0 < R) :
    Integrable (fun p : E3 =>
      (fun r : ℝ => if r ≤ R then C1 / r ^ 2 + C2 else C3 / r ^ 4) ‖p‖) volume := by
  rw [integrable_radial_E3_iff (fun r : ℝ => if r ≤ R then C1 / r ^ 2 + C2 else C3 / r ^ 4)]
  have hunion : Set.Ioc (0 : ℝ) R ∪ Set.Ioi R = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hR)
  rw [← hunion]
  refine IntegrableOn.union ?_ ?_
  · have hcongr : Set.EqOn
        (fun r : ℝ => r ^ 2 * (if r ≤ R then C1 / r ^ 2 + C2 else C3 / r ^ 4))
        (fun r : ℝ => C1 + C2 * r ^ 2) (Set.Ioc 0 R) := by
      intro r hr
      dsimp only
      simp only [hr.2, ↓reduceIte]
      field_simp [ne_of_gt hr.1]
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioc
    exact ((by fun_prop : ContinuousOn (fun r : ℝ => C1 + C2 * r ^ 2) (Set.Icc 0 R)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  · have hcongr : Set.EqOn
        (fun r : ℝ => r ^ 2 * (if r ≤ R then C1 / r ^ 2 + C2 else C3 / r ^ 4))
        (fun r : ℝ => C3 * r ^ (-2 : ℝ)) (Set.Ioi R) := by
      intro r hr
      dsimp only
      have hr' : R < r := hr
      have hrpos : 0 < r := lt_trans hR hr'
      simp only [not_le.mpr hr', ↓reduceIte]
      rw [Real.rpow_neg (le_of_lt hrpos)]
      norm_cast
      field_simp [ne_of_gt hrpos]
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioi
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hR).const_mul C3

private lemma integrable_radial_dom_E2 {R C1 C2 : ℝ} (hR : 0 < R) :
    Integrable (fun p : E2 =>
      (fun r : ℝ => if r ≤ R then C1 else C2 / r ^ 4) ‖p‖) volume := by
  rw [integrable_radial_E2_iff (fun r : ℝ => if r ≤ R then C1 else C2 / r ^ 4)]
  have hunion : Set.Ioc (0 : ℝ) R ∪ Set.Ioi R = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hR)
  rw [← hunion]
  refine IntegrableOn.union ?_ ?_
  · have hcongr : Set.EqOn
        (fun r : ℝ => r * (if r ≤ R then C1 else C2 / r ^ 4))
        (fun r : ℝ => r * C1) (Set.Ioc 0 R) := by
      intro r hr; dsimp only; simp only [hr.2, ↓reduceIte]
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioc
    exact ((by fun_prop : ContinuousOn (fun r : ℝ => r * C1) (Set.Icc 0 R)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  · have hcongr : Set.EqOn
        (fun r : ℝ => r * (if r ≤ R then C1 else C2 / r ^ 4))
        (fun r : ℝ => C2 * r ^ (-3 : ℝ)) (Set.Ioi R) := by
      intro r hr
      dsimp only
      have hr' : R < r := hr
      have hrpos : 0 < r := lt_trans hR hr'
      simp only [not_le.mpr hr', ↓reduceIte]
      rw [Real.rpow_neg (le_of_lt hrpos)]
      norm_cast
      field_simp [ne_of_gt hrpos]
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioi
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hR).const_mul C2

/-- Dominated convergence limit in 3D (Theorem 3.3 proof):
`(I_a(0) - Ĩ_{a,σ}(λ_σ)) / (2 a³) → J₃[h_σ, λ_σ]` as `a ↘ 0`. -/
theorem tendsto_latticeResDiag3_diff {h : E3 → ℝ} {η lam : ℝ}
    (hh : BoundedSplitting3 h η) (hlam : 0 < lam) :
    Tendsto
      (fun a : ℝ => (latticeResDiag3 a (fun _ => 0) 0 - latticeResDiag3 a h lam) / (2 * a ^ 3))
      (𝓝[>] (0 : ℝ)) (𝓝 (J3Gen h lam)) := by
  set F : ℝ → E3 → ℝ := fun a p =>
    (brillouinZone3 a).indicator
      (fun p => 1 / latticeDispersion3 a p -
        1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam)) p
  have hrew : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      (latticeResDiag3 a (fun _ => 0) 0 - latticeResDiag3 a h lam) / (2 * a ^ 3) =
        (1 / 2) * (1 / (2 * Real.pi) ^ 3) * ∫ p : E3, F a p := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 0 < a := ha
    have ha0 : a ≠ 0 := ne_of_gt ha'
    have hint1 : IntegrableOn (fun p : E3 => 1 / latticeDispersion3 a p) (brillouinZone3 a) volume := by
      set Ra : ℝ := 3 * Real.pi / a
      have hRa : 0 < Ra := by positivity
      have hdom : Integrable (fun p : E3 =>
          (fun r : ℝ => if r ≤ Ra then (Real.pi ^ 2 / 4) / r ^ 2 + 0 else 0 / r ^ 4) ‖p‖) volume :=
        integrable_radial_dom_E3 hRa
      refine (hdom.integrableOn).mono' ?_ ?_
      · have hE_m : Measurable (latticeDispersion3 a) := by unfold latticeDispersion3; fun_prop
        exact (measurable_const.div hE_m).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_brillouinZone3 a)] with p hp
        have hnorm_le : ‖p‖ ≤ Ra := by
          have hsq : ‖p‖ ^ 2 ≤ Ra ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hle : ∑ ν : Fin 3, ‖p ν‖ ^ 2 ≤ ∑ _ν : Fin 3, (Real.pi / a) ^ 2 := by
              refine Finset.sum_le_sum fun ν _ => ?_
              have hν := hp ν
              rw [Real.norm_eq_abs]
              have hneg : -(Real.pi / a) < p ν := by rw [← neg_div]; exact hν.1
              have habs : |p ν| ≤ Real.pi / a := abs_le.mpr ⟨by linarith, hν.2⟩
              nlinarith [abs_nonneg (p ν)]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat] at hle
            have hR2 : Ra ^ 2 = 9 * (Real.pi / a) ^ 2 := by ring
            nlinarith [sq_nonneg (Real.pi / a)]
          nlinarith [norm_nonneg p]
        simp only [hnorm_le, ↓reduceIte, add_zero]
        by_cases hp0 : p = 0
        · subst hp0
          have hE0 : latticeDispersion3 a 0 = 0 := by unfold latticeDispersion3; simp
          simp [hE0]
        · have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
          have hb := (latticeDispersion3_bounds ha hp).1
          have hEpos : 0 < latticeDispersion3 a p := lt_of_lt_of_le (by positivity) hb
          rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hEpos)]
          calc 1 / latticeDispersion3 a p
              ≤ 1 / ((4 / Real.pi ^ 2) * ‖p‖ ^ 2) := one_div_le_one_div_of_le (by positivity) hb
            _ = Real.pi ^ 2 / 4 / ‖p‖ ^ 2 := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hnp]
    have hint2 : IntegrableOn
        (fun p : E3 => 1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam))
        (brillouinZone3 a) volume := by
      have hfin : volume (brillouinZone3 a) ≠ ⊤ := by
        rw [volume_brillouinZone3 ha]; exact ENNReal.ofReal_ne_top
      refine (integrableOn_const (C := 1 / lam) (hs := hfin)).mono' ?_ ?_
      · have hE_m : Measurable (latticeDispersion3 a) := by unfold latticeDispersion3; fun_prop
        exact (measurable_const.div ((hE_m.sub (hh.1.min hE_m)).add measurable_const)).aestronglyMeasurable
      · filter_upwards with p
        have hmin : min (h p) (latticeDispersion3 a p) ≤ latticeDispersion3 a p := min_le_right _ _
        have hden : 0 < latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam := by linarith
        rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hden)]
        exact one_div_le_one_div_of_le hlam (by linarith)
    unfold latticeResDiag3
    have hzero : (fun p : E3 => 1 / (latticeDispersion3 a p - min (0 : ℝ) (latticeDispersion3 a p) + 0)) =
        fun p : E3 => 1 / latticeDispersion3 a p := by
      ext p; simp [min_eq_left (latticeDispersion3_nonneg (a := a) p)]
    rw [hzero, show (∫ p : E3, F a p) =
        ∫ p in brillouinZone3 a,
          (1 / latticeDispersion3 a p -
            1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam)) from
      integral_indicator (measurableSet_brillouinZone3 a)]
    rw [integral_sub hint1 hint2]
    field_simp [ha0]
  rw [Filter.tendsto_congr' hrew]
  unfold J3Gen
  refine Tendsto.const_mul _ ?_
  set R : ℝ := max 1 (Real.pi * Real.sqrt η)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set bound : E3 → ℝ := fun p =>
    (fun r : ℝ => if r ≤ R then (Real.pi ^ 2 / 4) / r ^ 2 + 1 / lam
      else (Real.pi ^ 4 / 12 * (lam + η)) / r ^ 4) ‖p‖
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
    (integrable_radial_dom_E3 hR) ?_
  · filter_upwards [self_mem_nhdsWithin] with a _
    have hE_m : Measurable (latticeDispersion3 a) := by unfold latticeDispersion3; fun_prop
    exact (((measurable_const.div hE_m).sub
      (measurable_const.div ((hE_m.sub (hh.1.min hE_m)).add measurable_const))).indicator
      (measurableSet_brillouinZone3 a)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have hae : ∀ᵐ p : E3 ∂volume, p ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hae] with p hp0
    by_cases hpB : p ∈ brillouinZone3 a
    · simp only [F, Set.indicator_of_mem hpB]
      have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      have hb := (latticeDispersion3_bounds ha hpB).1
      have hEpos : 0 < latticeDispersion3 a p := lt_of_lt_of_le (by positivity) hb
      have hminE : min (h p) (latticeDispersion3 a p) ≤ latticeDispersion3 a p := min_le_right _ _
      have hden : 0 < latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam := by linarith
      rw [Real.norm_eq_abs]
      by_cases hpR : ‖p‖ ≤ R
      · simp only [bound, hpR, ↓reduceIte]
        have h1 : 0 ≤ 1 / latticeDispersion3 a p := by positivity
        have h1b : 1 / latticeDispersion3 a p ≤ Real.pi ^ 2 / 4 / ‖p‖ ^ 2 := by
          calc 1 / latticeDispersion3 a p
              ≤ 1 / ((4 / Real.pi ^ 2) * ‖p‖ ^ 2) := one_div_le_one_div_of_le (by positivity) hb
            _ = Real.pi ^ 2 / 4 / ‖p‖ ^ 2 := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hnp]
        have h2 : 0 ≤ 1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam) := by
          positivity
        have h2b : 1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam) ≤ 1 / lam :=
          one_div_le_one_div_of_le hlam (by linarith)
        rw [abs_le]; constructor <;> linarith
      · push Not at hpR
        simp only [bound, not_le.mpr hpR, ↓reduceIte]
        obtain ⟨hmin_eq, _, htail⟩ := latticeDispersion3_tail ha hh hpB (le_of_lt hpR)
        rw [hmin_eq]
        have hden' : 0 < latticeDispersion3 a p - h p + lam := by linarith [hmin_eq]
        have hdiff : 1 / latticeDispersion3 a p - 1 / (latticeDispersion3 a p - h p + lam) =
            (lam - h p) / (latticeDispersion3 a p * (latticeDispersion3 a p - h p + lam)) := by
          field_simp [ne_of_gt hEpos, ne_of_gt hden']; ring
        rw [hdiff, abs_div, abs_of_pos (mul_pos hEpos hden')]
        have hnum : |lam - h p| ≤ lam + η := by
          rw [abs_le]; constructor <;> linarith [(hh.2.2.2 p).1, (hh.2.2.2 p).2.2]
        have hprod : (12 / Real.pi ^ 4) * ‖p‖ ^ 4 ≤
            latticeDispersion3 a p * (latticeDispersion3 a p - h p + lam) := by
          have h1 : (4 / Real.pi ^ 2) * ‖p‖ ^ 2 ≤ latticeDispersion3 a p := hb
          have h2 : (3 / Real.pi ^ 2) * ‖p‖ ^ 2 ≤ latticeDispersion3 a p - h p + lam := by linarith
          calc (12 / Real.pi ^ 4) * ‖p‖ ^ 4
              = ((4 / Real.pi ^ 2) * ‖p‖ ^ 2) * ((3 / Real.pi ^ 2) * ‖p‖ ^ 2) := by ring
            _ ≤ latticeDispersion3 a p * (latticeDispersion3 a p - h p + lam) :=
              mul_le_mul h1 h2 (by positivity) (le_of_lt hEpos)
        calc |lam - h p| / (latticeDispersion3 a p * (latticeDispersion3 a p - h p + lam))
            ≤ (lam + η) / (latticeDispersion3 a p * (latticeDispersion3 a p - h p + lam)) :=
              div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hEpos hden'))
          _ ≤ (lam + η) / ((12 / Real.pi ^ 4) * ‖p‖ ^ 4) :=
              div_le_div_of_nonneg_left (by linarith [hh.2.2.1]) (by positivity) hprod
          _ = Real.pi ^ 4 / 12 * (lam + η) / ‖p‖ ^ 4 := by
              field_simp [ne_of_gt Real.pi_pos, ne_of_gt hnp]
    · simp only [F, Set.indicator_of_notMem hpB, norm_zero]
      dsimp only [bound]
      split_ifs
      · positivity
      · have : 0 ≤ η := hh.2.2.1; positivity
  · have hae : ∀ᵐ p : E3 ∂volume, p ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae] with p hp0
    have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hrew_p : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
        F a p = 1 / latticeDispersion3 a p -
          1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam) := by
      filter_upwards [eventually_mem_brillouinZone3 p] with a ha
      simp only [F, Set.indicator_of_mem ha]
    rw [Filter.tendsto_congr' hrew_p]
    have hE := tendsto_latticeDispersion3 p
    have h1 : Tendsto (fun a : ℝ => 1 / latticeDispersion3 a p) (𝓝[>] (0 : ℝ)) (𝓝 (1 / ‖p‖ ^ 2)) :=
      tendsto_const_nhds.div hE (ne_of_gt (sq_pos_of_pos hnp))
    have hmin_lim : Tendsto (fun a : ℝ => min (h p) (latticeDispersion3 a p)) (𝓝[>] (0 : ℝ))
        (𝓝 (h p)) := by
      have hmin_eq : min (h p) (‖p‖ ^ 2) = h p := min_eq_left (hh.2.2.2 p).2.1
      simpa [hmin_eq] using (tendsto_const_nhds (x := h p)).min hE
    have hden_pos : 0 < ‖p‖ ^ 2 - h p + lam := by linarith [(hh.2.2.2 p).2.1]
    have h2 : Tendsto
        (fun a : ℝ => 1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / (‖p‖ ^ 2 - h p + lam))) :=
      tendsto_const_nhds.div ((hE.sub hmin_lim).add tendsto_const_nhds) (ne_of_gt hden_pos)
    exact h1.sub h2

/-- Dominated convergence limit in 2D (Theorem 3.3 proof):
`(I_a(B/2) - Ĩ_{a,σ}(λ_σ)) / (2 a²) → J₂[h_σ, λ_σ]` as `a ↘ 0`. -/
theorem tendsto_latticeResDiag2_diff {B : ℝ} (hB : 0 < B) {h : E2 → ℝ} {η lam : ℝ}
    (hh : BoundedSplitting2 h η) (hlam : 0 < lam) :
    Tendsto
      (fun a : ℝ =>
        (latticeResDiag2 a (fun _ => 0) (B / 2) - latticeResDiag2 a h lam) / (2 * a ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (J2Gen B h lam)) := by
  set F : ℝ → E2 → ℝ := fun a p =>
    (brillouinZone2 a).indicator
      (fun p => 1 / (latticeDispersion2 a p + B / 2) -
        1 / (latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam)) p
  have hrew : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      (latticeResDiag2 a (fun _ => 0) (B / 2) - latticeResDiag2 a h lam) / (2 * a ^ 2) =
        (1 / 2) * (1 / (2 * Real.pi) ^ 2) * ∫ p : E2, F a p := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hfin : volume (brillouinZone2 a) ≠ ⊤ := by
      rw [volume_brillouinZone2 ha]; exact ENNReal.ofReal_ne_top
    have hE_m : Measurable (latticeDispersion2 a) := by unfold latticeDispersion2; fun_prop
    have hint1 : IntegrableOn (fun p : E2 => 1 / (latticeDispersion2 a p + B / 2))
        (brillouinZone2 a) volume := by
      refine (integrableOn_const (C := 2 / B) (hs := hfin)).mono'
        ((measurable_const.div (hE_m.add measurable_const)).aestronglyMeasurable) ?_
      filter_upwards with p
      have hE0 := latticeDispersion2_nonneg (a := a) p
      have hden : 0 < latticeDispersion2 a p + B / 2 := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hden)]
      calc 1 / (latticeDispersion2 a p + B / 2)
          ≤ 1 / (B / 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = 2 / B := by ring
    have hint2 : IntegrableOn
        (fun p : E2 => 1 / (latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam))
        (brillouinZone2 a) volume := by
      refine (integrableOn_const (C := 1 / lam) (hs := hfin)).mono'
        ((measurable_const.div ((hE_m.sub (hh.1.min hE_m)).add measurable_const)).aestronglyMeasurable) ?_
      filter_upwards with p
      have hmin : min (h p) (latticeDispersion2 a p) ≤ latticeDispersion2 a p := min_le_right _ _
      have hden : 0 < latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hden)]
      exact one_div_le_one_div_of_le hlam (by linarith)
    unfold latticeResDiag2
    have hzero : (fun p : E2 => 1 / (latticeDispersion2 a p - min (0 : ℝ) (latticeDispersion2 a p) + B / 2)) =
        fun p : E2 => 1 / (latticeDispersion2 a p + B / 2) := by
      ext p; simp [min_eq_left (latticeDispersion2_nonneg (a := a) p)]
    rw [hzero, show (∫ p : E2, F a p) =
        ∫ p in brillouinZone2 a,
          (1 / (latticeDispersion2 a p + B / 2) -
            1 / (latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam)) from
      integral_indicator (measurableSet_brillouinZone2 a)]
    rw [integral_sub hint1 hint2]
    field_simp [ha0]
  rw [Filter.tendsto_congr' hrew]
  unfold J2Gen
  refine Tendsto.const_mul _ ?_
  set R : ℝ := max 1 (Real.pi * Real.sqrt η)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set bound : E2 → ℝ := fun p =>
    (fun r : ℝ => if r ≤ R then 2 / B + 1 / lam
      else (Real.pi ^ 4 / 12 * (lam + η + B / 2)) / r ^ 4) ‖p‖
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
    (integrable_radial_dom_E2 hR) ?_
  · filter_upwards [self_mem_nhdsWithin] with a _
    have hE_m : Measurable (latticeDispersion2 a) := by unfold latticeDispersion2; fun_prop
    exact (((measurable_const.div (hE_m.add measurable_const)).sub
      (measurable_const.div ((hE_m.sub (hh.1.min hE_m)).add measurable_const))).indicator
      (measurableSet_brillouinZone2 a)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards with p
    by_cases hpB : p ∈ brillouinZone2 a
    · simp only [F, Set.indicator_of_mem hpB]
      have hE0 := latticeDispersion2_nonneg (a := a) p
      have hminE : min (h p) (latticeDispersion2 a p) ≤ latticeDispersion2 a p := min_le_right _ _
      have hden1 : 0 < latticeDispersion2 a p + B / 2 := by linarith
      have hden2 : 0 < latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam := by linarith
      rw [Real.norm_eq_abs]
      by_cases hpR : ‖p‖ ≤ R
      · simp only [bound, hpR, ↓reduceIte]
        have h1 : 0 ≤ 1 / (latticeDispersion2 a p + B / 2) := by positivity
        have h1b : 1 / (latticeDispersion2 a p + B / 2) ≤ 2 / B := by
          calc 1 / (latticeDispersion2 a p + B / 2)
              ≤ 1 / (B / 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
            _ = 2 / B := by ring
        have h2 : 0 ≤ 1 / (latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam) := by
          positivity
        have h2b : 1 / (latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam) ≤ 1 / lam :=
          one_div_le_one_div_of_le hlam (by linarith)
        rw [abs_le]; constructor <;> linarith
      · push Not at hpR
        simp only [bound, not_le.mpr hpR, ↓reduceIte]
        have hnp : 0 < ‖p‖ := lt_trans hR hpR
        have hb := (latticeDispersion2_bounds ha hpB).1
        obtain ⟨hmin_eq, _, htail⟩ := latticeDispersion2_tail ha hh hpB (le_of_lt hpR)
        rw [hmin_eq]
        have hden2' : 0 < latticeDispersion2 a p - h p + lam := by linarith [hmin_eq]
        have hdiff : 1 / (latticeDispersion2 a p + B / 2) - 1 / (latticeDispersion2 a p - h p + lam) =
            (lam - h p - B / 2) / ((latticeDispersion2 a p + B / 2) * (latticeDispersion2 a p - h p + lam)) := by
          field_simp [ne_of_gt hden1, ne_of_gt hden2']; ring
        rw [hdiff, abs_div, abs_of_pos (mul_pos hden1 hden2')]
        have hnum : |lam - h p - B / 2| ≤ lam + η + B / 2 := by
          rw [abs_le]; constructor <;> linarith [(hh.2.2.2 p).1, (hh.2.2.2 p).2.2]
        have hprod : (12 / Real.pi ^ 4) * ‖p‖ ^ 4 ≤
            (latticeDispersion2 a p + B / 2) * (latticeDispersion2 a p - h p + lam) := by
          have h1 : (4 / Real.pi ^ 2) * ‖p‖ ^ 2 ≤ latticeDispersion2 a p + B / 2 := by linarith
          have h2 : (3 / Real.pi ^ 2) * ‖p‖ ^ 2 ≤ latticeDispersion2 a p - h p + lam := by linarith
          calc (12 / Real.pi ^ 4) * ‖p‖ ^ 4
              = ((4 / Real.pi ^ 2) * ‖p‖ ^ 2) * ((3 / Real.pi ^ 2) * ‖p‖ ^ 2) := by ring
            _ ≤ (latticeDispersion2 a p + B / 2) * (latticeDispersion2 a p - h p + lam) :=
              mul_le_mul h1 h2 (by positivity) (le_of_lt hden1)
        calc |lam - h p - B / 2| / ((latticeDispersion2 a p + B / 2) * (latticeDispersion2 a p - h p + lam))
            ≤ (lam + η + B / 2) / ((latticeDispersion2 a p + B / 2) * (latticeDispersion2 a p - h p + lam)) :=
              div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hden1 hden2'))
          _ ≤ (lam + η + B / 2) / ((12 / Real.pi ^ 4) * ‖p‖ ^ 4) :=
              div_le_div_of_nonneg_left (by linarith [hh.2.2.1]) (by positivity) hprod
          _ = Real.pi ^ 4 / 12 * (lam + η + B / 2) / ‖p‖ ^ 4 := by
              field_simp [ne_of_gt Real.pi_pos, ne_of_gt hnp]
    · simp only [F, Set.indicator_of_notMem hpB, norm_zero]
      dsimp only [bound]
      split_ifs
      · positivity
      · have : 0 ≤ η := hh.2.2.1; positivity
  · filter_upwards with p
    have hrew_p : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
        F a p = 1 / (latticeDispersion2 a p + B / 2) -
          1 / (latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam) := by
      filter_upwards [eventually_mem_brillouinZone2 p] with a ha
      simp only [F, Set.indicator_of_mem ha]
    rw [Filter.tendsto_congr' hrew_p]
    have hE := tendsto_latticeDispersion2 p
    have h1 : Tendsto (fun a : ℝ => 1 / (latticeDispersion2 a p + B / 2)) (𝓝[>] (0 : ℝ))
        (𝓝 (1 / (‖p‖ ^ 2 + B / 2))) :=
      tendsto_const_nhds.div (hE.add tendsto_const_nhds) (ne_of_gt (by positivity))
    have hmin_lim : Tendsto (fun a : ℝ => min (h p) (latticeDispersion2 a p)) (𝓝[>] (0 : ℝ))
        (𝓝 (h p)) := by
      have hmin_eq : min (h p) (‖p‖ ^ 2) = h p := min_eq_left (hh.2.2.2 p).2.1
      simpa [hmin_eq] using (tendsto_const_nhds (x := h p)).min hE
    have hden_pos : 0 < ‖p‖ ^ 2 - h p + lam := by linarith [(hh.2.2.2 p).2.1]
    have h2 : Tendsto
        (fun a : ℝ => 1 / (latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / (‖p‖ ^ 2 - h p + lam))) :=
      tendsto_const_nhds.div ((hE.sub hmin_lim).add tendsto_const_nhds) (ne_of_gt hden_pos)
    exact h1.sub h2

/-- Supporting 3D estimate for Proposition 3.2 (one-variable resolvent-difference continuum
limit with fixed bounded measurable weight `w : E3 → ℝ`): for any bounded splitting `(h, η)`,
`μ > 0`, and bounded `0 ≤ w ≤ M_w`, the modified-vs-unmodified lattice resolvent difference
weighted by `w` converges to its continuum integral as `a ↘ 0`.
(The full many-particle smooth-charge limit `D_a → resShift_k` is supplied in `STMSystem3D.stm_decomp`.) -/
theorem prop_cont_limit_resolvent_diff_3d {h : E3 → ℝ} {η μ M_w : ℝ}
    (hh : BoundedSplitting3 h η) (hμ : 0 < μ) (hMw : 0 ≤ M_w)
    {w : E3 → ℝ} (hw_m : Measurable w) (hw_b : ∀ p : E3, 0 ≤ w p ∧ w p ≤ M_w) :
    Tendsto
      (fun a : ℝ =>
        ∫ p in brillouinZone3 a,
          (1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) -
           1 / (latticeDispersion3 a p + μ)) * w p)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : E3, (1 / (‖p‖ ^ 2 - h p + μ) - 1 / (‖p‖ ^ 2 + μ)) * w p)) := by
  set F : ℝ → E3 → ℝ := fun a p =>
    (brillouinZone3 a).indicator
      (fun p => (1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) -
        1 / (latticeDispersion3 a p + μ)) * w p) p
  have hrew : (fun a : ℝ =>
      ∫ p in brillouinZone3 a,
        (1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) -
         1 / (latticeDispersion3 a p + μ)) * w p) = fun a : ℝ => ∫ p : E3, F a p := by
    ext a; exact (integral_indicator (measurableSet_brillouinZone3 a)).symm
  rw [hrew]
  set R : ℝ := max 1 (Real.pi * Real.sqrt η)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set bound : E3 → ℝ := fun p =>
    (fun r : ℝ => if r ≤ R then 0 / r ^ 2 + M_w / μ
      else (Real.pi ^ 4 / 12 * (η * M_w)) / r ^ 4) ‖p‖
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
    (integrable_radial_dom_E3 hR) ?_
  · filter_upwards [self_mem_nhdsWithin] with a _
    have hE_m : Measurable (latticeDispersion3 a) := by unfold latticeDispersion3; fun_prop
    exact ((((measurable_const.div ((hE_m.sub (hh.1.min hE_m)).add measurable_const)).sub
      (measurable_const.div (hE_m.add measurable_const))).mul hw_m).indicator
      (measurableSet_brillouinZone3 a)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards with p
    by_cases hpB : p ∈ brillouinZone3 a
    · simp only [F, Set.indicator_of_mem hpB]
      have hE0 := latticeDispersion3_nonneg (a := a) p
      have hmin0 : 0 ≤ min (h p) (latticeDispersion3 a p) := le_min (hh.2.2.2 p).1 hE0
      have hminE : min (h p) (latticeDispersion3 a p) ≤ latticeDispersion3 a p := min_le_right _ _
      have hden1 : 0 < latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ := by linarith
      have hden2 : 0 < latticeDispersion3 a p + μ := by linarith
      have hdiff_nn : 0 ≤ 1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) -
          1 / (latticeDispersion3 a p + μ) := by
        have := one_div_le_one_div_of_le hden1 (show latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ ≤
          latticeDispersion3 a p + μ by linarith)
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdiff_nn (hw_b p).1)]
      by_cases hpR : ‖p‖ ≤ R
      · simp only [bound, hpR, ↓reduceIte, zero_div, zero_add]
        have h1 : 1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) -
            1 / (latticeDispersion3 a p + μ) ≤ 1 / μ := by
          have ha1 := one_div_le_one_div_of_le hμ (by linarith : μ ≤ latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ)
          have ha2 : 0 ≤ 1 / (latticeDispersion3 a p + μ) := by positivity
          linarith
        calc (1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) -
              1 / (latticeDispersion3 a p + μ)) * w p
            ≤ (1 / μ) * M_w := mul_le_mul h1 (hw_b p).2 (hw_b p).1 (by positivity)
          _ = M_w / μ := by ring
      · push Not at hpR
        simp only [bound, not_le.mpr hpR, ↓reduceIte]
        have hnp : 0 < ‖p‖ := lt_trans hR hpR
        have hb := (latticeDispersion3_bounds ha hpB).1
        obtain ⟨hmin_eq, _, htail⟩ := latticeDispersion3_tail ha hh hpB (le_of_lt hpR)
        rw [hmin_eq]
        have hden1' : 0 < latticeDispersion3 a p - h p + μ := by linarith [hmin_eq]
        have hdiff : 1 / (latticeDispersion3 a p - h p + μ) - 1 / (latticeDispersion3 a p + μ) =
            h p / ((latticeDispersion3 a p - h p + μ) * (latticeDispersion3 a p + μ)) := by
          field_simp [ne_of_gt hden1', ne_of_gt hden2]; ring
        rw [hdiff]
        have hprod : (12 / Real.pi ^ 4) * ‖p‖ ^ 4 ≤
            (latticeDispersion3 a p - h p + μ) * (latticeDispersion3 a p + μ) := by
          have h1 : (3 / Real.pi ^ 2) * ‖p‖ ^ 2 ≤ latticeDispersion3 a p - h p + μ := by linarith
          have h2 : (4 / Real.pi ^ 2) * ‖p‖ ^ 2 ≤ latticeDispersion3 a p + μ := by linarith
          calc (12 / Real.pi ^ 4) * ‖p‖ ^ 4
              = ((3 / Real.pi ^ 2) * ‖p‖ ^ 2) * ((4 / Real.pi ^ 2) * ‖p‖ ^ 2) := by ring
            _ ≤ (latticeDispersion3 a p - h p + μ) * (latticeDispersion3 a p + μ) :=
              mul_le_mul h1 h2 (by positivity) (le_of_lt hden1')
        have hnum : h p * w p ≤ η * M_w :=
          mul_le_mul (hh.2.2.2 p).2.2 (hw_b p).2 (hw_b p).1 hh.2.2.1
        calc h p / ((latticeDispersion3 a p - h p + μ) * (latticeDispersion3 a p + μ)) * w p
            = (h p * w p) / ((latticeDispersion3 a p - h p + μ) * (latticeDispersion3 a p + μ)) := by ring
          _ ≤ (η * M_w) / ((latticeDispersion3 a p - h p + μ) * (latticeDispersion3 a p + μ)) :=
              div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hden1' hden2))
          _ ≤ (η * M_w) / ((12 / Real.pi ^ 4) * ‖p‖ ^ 4) :=
              div_le_div_of_nonneg_left (mul_nonneg hh.2.2.1 hMw) (by positivity) hprod
          _ = Real.pi ^ 4 / 12 * (η * M_w) / ‖p‖ ^ 4 := by
              field_simp [ne_of_gt Real.pi_pos, ne_of_gt hnp]
    · simp only [F, Set.indicator_of_notMem hpB, norm_zero]
      dsimp only [bound]
      split_ifs
      · positivity
      · have : 0 ≤ η := hh.2.2.1; positivity
  · filter_upwards with p
    have hrew_p : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
        F a p = (1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) -
          1 / (latticeDispersion3 a p + μ)) * w p := by
      filter_upwards [eventually_mem_brillouinZone3 p] with a ha
      simp only [F, Set.indicator_of_mem ha]
    rw [Filter.tendsto_congr' hrew_p]
    have hE := tendsto_latticeDispersion3 p
    have hmin_lim : Tendsto (fun a : ℝ => min (h p) (latticeDispersion3 a p)) (𝓝[>] (0 : ℝ))
        (𝓝 (h p)) := by
      have hmin_eq : min (h p) (‖p‖ ^ 2) = h p := min_eq_left (hh.2.2.2 p).2.1
      simpa [hmin_eq] using (tendsto_const_nhds (x := h p)).min hE
    have hden1 : 0 < ‖p‖ ^ 2 - h p + μ := by linarith [(hh.2.2.2 p).2.1]
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div
      ((hE.sub hmin_lim).add (tendsto_const_nhds (x := μ))) (ne_of_gt hden1)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div
      (hE.add (tendsto_const_nhds (x := μ))) (ne_of_gt (by positivity : 0 < ‖p‖ ^ 2 + μ))
    exact (h1.sub h2).mul_const (w p)

/-- Supporting 3D pointwise estimate for Proposition 3.2 (umklapp outer-shell `O(a⁴)` bound):
for `0 < a ≤ 1`, `μ > 0`, `η ≥ 0`, whenever `‖p‖ ≥ 3π / (4 a)` on `B_a`, the one-variable
modified-vs-unmodified resolvent difference satisfies `≤ C a⁴`. -/
theorem prop_cont_limit_umklapp_bound_3d {h : E3 → ℝ} {η μ : ℝ}
    (hh : BoundedSplitting3 h η) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      ∀ {p : E3}, p ∈ brillouinZone3 a → 3 * Real.pi / (4 * a) ≤ ‖p‖ →
        1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) -
          1 / (latticeDispersion3 a p + μ) ≤ C * a ^ 4 := by
  have hη : 0 ≤ η := hh.2.2.1
  set C : ℝ := max 1 (max ((32 / 81) * η) ((1 + 2 * η) ^ 2 / μ))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro a ha ha1 p hpB hpR
  have hE0 := latticeDispersion3_nonneg (a := a) p
  have hminE : min (h p) (latticeDispersion3 a p) ≤ latticeDispersion3 a p := min_le_right _ _
  have hden1 : 0 < latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ := by linarith
  have hden2 : 0 < latticeDispersion3 a p + μ := by linarith
  by_cases ha_small : 2 * η * a ^ 2 ≤ 9 / 4
  · have hb := (latticeDispersion3_bounds ha hpB).1
    have hE_ge : 9 / (4 * a ^ 2) ≤ latticeDispersion3 a p := by
      have hsq : (3 * Real.pi / (4 * a)) ^ 2 ≤ ‖p‖ ^ 2 := by
        have : 0 ≤ 3 * Real.pi / (4 * a) := by positivity
        nlinarith
      calc 9 / (4 * a ^ 2)
          = (4 / Real.pi ^ 2) * (3 * Real.pi / (4 * a)) ^ 2 := by
            field_simp [ne_of_gt Real.pi_pos, ne_of_gt ha]; ring
        _ ≤ (4 / Real.pi ^ 2) * ‖p‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ latticeDispersion3 a p := hb
    have hη_le : η ≤ 9 / (8 * a ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hmin_le : min (h p) (latticeDispersion3 a p) ≤ η := le_trans (min_le_left _ _) (hh.2.2.2 p).2.2
    have hden1_ge : 9 / (8 * a ^ 2) ≤ latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ := by
      have hhalf : 9 / (8 * a ^ 2) + 9 / (8 * a ^ 2) = 9 / (4 * a ^ 2) := by ring
      linarith
    have hden2_ge : 9 / (4 * a ^ 2) ≤ latticeDispersion3 a p + μ := by linarith
    have hdiff : 1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) -
        1 / (latticeDispersion3 a p + μ) =
        min (h p) (latticeDispersion3 a p) /
          ((latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) *
            (latticeDispersion3 a p + μ)) := by
      field_simp [ne_of_gt hden1, ne_of_gt hden2]; ring
    rw [hdiff]
    have hprod : 81 / (32 * a ^ 4) ≤
        (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) *
          (latticeDispersion3 a p + μ) := by
      calc 81 / (32 * a ^ 4) = (9 / (8 * a ^ 2)) * (9 / (4 * a ^ 2)) := by ring
        _ ≤ _ := mul_le_mul hden1_ge hden2_ge (by positivity) (le_of_lt hden1)
    have hC1 : (32 / 81) * η ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    calc min (h p) (latticeDispersion3 a p) /
          ((latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) *
            (latticeDispersion3 a p + μ))
        ≤ η / ((latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) *
            (latticeDispersion3 a p + μ)) :=
          div_le_div_of_nonneg_right hmin_le (le_of_lt (mul_pos hden1 hden2))
      _ ≤ η / (81 / (32 * a ^ 4)) :=
          div_le_div_of_nonneg_left hη (by positivity) hprod
      _ = ((32 / 81) * η) * a ^ 4 := by field_simp [ne_of_gt ha]
      _ ≤ C * a ^ 4 := mul_le_mul_of_nonneg_right hC1 (by positivity)
  · push Not at ha_small
    have ha2_ge : 1 / (1 + 2 * η) ≤ a ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have ha4_ge : 1 / (1 + 2 * η) ^ 2 ≤ a ^ 4 := by
      have hsq : (1 / (1 + 2 * η)) ^ 2 ≤ (a ^ 2) ^ 2 := by
        have : 0 ≤ 1 / (1 + 2 * η) := by positivity
        nlinarith
      calc 1 / (1 + 2 * η) ^ 2 = (1 / (1 + 2 * η)) ^ 2 := by rw [one_div_pow]
        _ ≤ (a ^ 2) ^ 2 := hsq
        _ = a ^ 4 := by ring
    have h1 : 1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) -
        1 / (latticeDispersion3 a p + μ) ≤ 1 / μ := by
      have h1a := one_div_le_one_div_of_le hμ (by linarith : μ ≤ latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ)
      have h1b : 0 ≤ 1 / (latticeDispersion3 a p + μ) := by positivity
      linarith
    have hC2 : (1 + 2 * η) ^ 2 / μ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : 1 / μ ≤ ((1 + 2 * η) ^ 2 / μ) * a ^ 4 := by
      calc 1 / μ = ((1 + 2 * η) ^ 2 / μ) * (1 / (1 + 2 * η) ^ 2) := by
            field_simp [ne_of_gt hμ, show (1 + 2 * η) ≠ 0 by linarith]
        _ ≤ ((1 + 2 * η) ^ 2 / μ) * a ^ 4 := mul_le_mul_of_nonneg_left ha4_ge (by positivity)
    calc 1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + μ) -
          1 / (latticeDispersion3 a p + μ)
        ≤ 1 / μ := h1
      _ ≤ ((1 + 2 * η) ^ 2 / μ) * a ^ 4 := h2
      _ ≤ C * a ^ 4 := mul_le_mul_of_nonneg_right hC2 (by positivity)

/-- Weighted Schur-test radial kernel estimate in 3D (Theorem 3.3 proof). -/
theorem schur_kernel_bound_3d {ρ : ℝ} (hρ : 0 < ρ) (x : E3) :
    ∫ y : E3, ((ρ ^ 2 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹ * (ρ ^ 2 + ‖y‖ ^ 2)⁻¹) ≤
      (2 * Real.pi ^ 2) * (ρ ^ 2 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
  set A : ℝ := Real.sqrt (ρ ^ 2 + ‖x‖ ^ 2)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hA_sq : A ^ 2 = ρ ^ 2 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hrad : (∫ y : E3, ((ρ ^ 2 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹ * (ρ ^ 2 + ‖y‖ ^ 2)⁻¹)) =
      4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
        r ^ 2 * ((ρ ^ 2 + ‖x‖ ^ 2 + r ^ 2)⁻¹ * (ρ ^ 2 + r ^ 2)⁻¹) :=
    integral_radial_E3 (fun r : ℝ => (ρ ^ 2 + ‖x‖ ^ 2 + r ^ 2)⁻¹ * (ρ ^ 2 + r ^ 2)⁻¹)
  rw [hrad]
  have hint_rhs : IntegrableOn (fun r : ℝ => 1 / (A ^ 2 + r ^ 2)) (Set.Ioi (0 : ℝ)) := by
    have hcont : Continuous (fun r : ℝ => 1 / (A ^ 2 + r ^ 2)) :=
      continuous_const.div (by fun_prop) (fun r => ne_of_gt (by positivity))
    have h1 : IntegrableOn (fun r : ℝ => 1 / (A ^ 2 + r ^ 2)) (Set.Ioc 0 1) :=
      (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun r : ℝ => 1 / (A ^ 2 + r ^ 2)) (Set.Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
        (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr' : 1 < r := hr
      have hrpos : 0 < r := lt_trans zero_lt_one hr'
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_neg (le_of_lt hrpos)]
      norm_cast
      rw [one_div]
      exact inv_anti₀ (sq_pos_of_pos hrpos) (by linarith [sq_pos_of_pos hA_pos])
    have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hunion]
    exact h1.union h2
  have hint_lhs : IntegrableOn
      (fun r : ℝ => r ^ 2 * ((ρ ^ 2 + ‖x‖ ^ 2 + r ^ 2)⁻¹ * (ρ ^ 2 + r ^ 2)⁻¹))
      (Set.Ioi (0 : ℝ)) := by
    refine hint_rhs.mono' ?_ ?_
    · have hcont : Continuous (fun r : ℝ => r ^ 2 * ((ρ ^ 2 + ‖x‖ ^ 2 + r ^ 2)⁻¹ * (ρ ^ 2 + r ^ 2)⁻¹)) := by
        refine (by fun_prop : Continuous (fun r : ℝ => r ^ 2)).mul ?_
        exact ((by fun_prop : Continuous (fun r : ℝ => ρ ^ 2 + ‖x‖ ^ 2 + r ^ 2)).inv₀
          (fun r => ne_of_gt (by positivity))).mul
          ((by fun_prop : Continuous (fun r : ℝ => ρ ^ 2 + r ^ 2)).inv₀
            (fun r => ne_of_gt (by positivity)))
      exact hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hA_sq]
      have h1 : r ^ 2 * (ρ ^ 2 + r ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith [sq_pos_of_pos hρ]
      calc r ^ 2 * ((A ^ 2 + r ^ 2)⁻¹ * (ρ ^ 2 + r ^ 2)⁻¹)
          = (A ^ 2 + r ^ 2)⁻¹ * (r ^ 2 * (ρ ^ 2 + r ^ 2)⁻¹) := by ring
        _ ≤ (A ^ 2 + r ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / (A ^ 2 + r ^ 2) := by ring
  have hmono : (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ((ρ ^ 2 + ‖x‖ ^ 2 + r ^ 2)⁻¹ * (ρ ^ 2 + r ^ 2)⁻¹)) ≤
      ∫ r in Set.Ioi (0 : ℝ), 1 / (A ^ 2 + r ^ 2) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun r _ => ?_
    rw [← hA_sq]
    have h1 : r ^ 2 * (ρ ^ 2 + r ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith [sq_pos_of_pos hρ]
    calc r ^ 2 * ((A ^ 2 + r ^ 2)⁻¹ * (ρ ^ 2 + r ^ 2)⁻¹)
        = (A ^ 2 + r ^ 2)⁻¹ * (r ^ 2 * (ρ ^ 2 + r ^ 2)⁻¹) := by ring
      _ ≤ (A ^ 2 + r ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / (A ^ 2 + r ^ 2) := by ring
  have heval : (∫ r in Set.Ioi (0 : ℝ), 1 / (A ^ 2 + r ^ 2)) = Real.pi / (2 * A) := by
    have hF : ∀ r ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun y : ℝ => (1 / A) * Real.arctan (y / A)) (1 / (A ^ 2 + r ^ 2)) r := by
      intro r _
      have hd := (((hasDerivAt_id r).div_const A).arctan).const_mul (1 / A)
      refine hd.congr_deriv ?_
      have h1 : 1 + (r / A) ^ 2 ≠ 0 := by positivity
      have h2 : A ^ 2 + r ^ 2 ≠ 0 := by positivity
      simp only [id_eq]
      field_simp [ne_of_gt hA_pos, h1, h2]
    have htend : Tendsto (fun y : ℝ => (1 / A) * Real.arctan (y / A)) atTop
        (𝓝 ((1 / A) * (Real.pi / 2))) := by
      have hdiv : Tendsto (fun y : ℝ => y / A) atTop atTop :=
        Filter.Tendsto.atTop_div_const hA_pos tendsto_id
      exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv).const_mul (1 / A)
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF hint_rhs htend
    simp only [zero_div, Real.arctan_zero, mul_zero, sub_zero] at hval
    rw [hval]
    ring
  have hrpow : (ρ ^ 2 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) = 1 / A := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow, one_div]
  rw [hrpow]
  calc 4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ((ρ ^ 2 + ‖x‖ ^ 2 + r ^ 2)⁻¹ * (ρ ^ 2 + r ^ 2)⁻¹)
      ≤ 4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), 1 / (A ^ 2 + r ^ 2) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 4 * Real.pi * (Real.pi / (2 * A)) := by rw [heval]
    _ = 2 * Real.pi ^ 2 * (1 / A) := by ring

/-- Theorem 3.3 in 3D: Master lower bound for `F_α[ψ]` with species-dependent modified dispersions. -/
theorem thm_master_3d (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {hUp hDown : E3 → ℝ} {ηUp ηDown lamUp lamDown : ℝ}
    (hhUp : BoundedSplitting3 hUp ηUp) (hhDown : BoundedSplitting3 hDown ηDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hBS : α / (8 * Real.pi) ≤ (1 / 2) * (J3Gen hUp lamUp + J3Gen hDown lamDown))
    (ψ : S.State N M) :
    h1Exp3 S hUp hDown ψ - ((N : ℝ) * lamUp + (M : ℝ) * lamDown) * S.normSq ψ ≤
      S.stmForm α ψ := by
  have hfor_μ : ∀ μ : ℝ, (N : ℝ) * lamUp + (M : ℝ) * lamDown < μ →
      h1Exp3 S hUp hDown ψ - μ * S.normSq ψ ≤ S.stmForm α ψ := by
    intro μ hμ
    have hμ_pos : 0 < μ := by
      have : 0 ≤ (N : ℝ) * lamUp + (M : ℝ) * lamDown := by positivity
      linarith
    obtain ⟨regMod, phiH1phi, crossH1, GxiH1Gxi, wH1Gxi, resShift,
      Tmu_k, resShift_k, chargeSq_k, T_a, D_a, chargeSq_a,
      hregMod_nn, hregMod_eq, hh1_eq, hres_eq,
      hTdiff_lim, hcharge_lim, hTa_lim, hDa_lim, hca_lim, hca_nn, hlat⟩ :=
      S.stm_decomp hN hM ψ hUp hDown ηUp ηDown hhUp hhDown lamUp lamDown μ hlamUp hlamDown hμ
    have hstep_k : ∀ k : ℕ,
        (1 / 2) * (J3Gen hUp lamUp + J3Gen hDown lamDown) * chargeSq_k k ≤
          Tmu_k k - resShift_k k := by
      intro k
      have hlim_lhs : Tendsto
          (fun a : ℝ =>
            (1 / 2) * ((latticeResDiag3 a (fun _ => 0) 0 - latticeResDiag3 a hUp lamUp) / (2 * a ^ 3) +
              (latticeResDiag3 a (fun _ => 0) 0 - latticeResDiag3 a hDown lamDown) / (2 * a ^ 3)) *
              chargeSq_a k a)
          (𝓝[>] (0 : ℝ))
          (𝓝 ((1 / 2) * (J3Gen hUp lamUp + J3Gen hDown lamDown) * chargeSq_k k)) :=
        (((tendsto_latticeResDiag3_diff hhUp hlamUp).add
          (tendsto_latticeResDiag3_diff hhDown hlamDown)).const_mul (1 / 2)).mul (hca_lim k)
      have hlim_rhs : Tendsto (fun a : ℝ => T_a k a - D_a k a) (𝓝[>] (0 : ℝ))
          (𝓝 (Tmu_k k - resShift_k k)) := (hTa_lim k).sub (hDa_lim k)
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : 0 < a := ha
      have hIUp := latticeResDiag3_pos ha' hhUp hlamUp
      have hIDown := latticeResDiag3_pos ha' hhDown hlamDown
      set U : ℝ := 2 / Real.sqrt (latticeResDiag3 a hUp lamUp * latticeResDiag3 a hDown lamDown)
      have hsqrt_pos : 0 < Real.sqrt (latticeResDiag3 a hUp lamUp * latticeResDiag3 a hDown lamDown) :=
        Real.sqrt_pos.mpr (mul_pos hIUp hIDown)
      have hU_pos : 0 < U := div_pos (by norm_num) hsqrt_pos
      have hU_cond : U * Real.sqrt (latticeResDiag3 a hUp lamUp * latticeResDiag3 a hDown lamDown) ≤ 2 := by
        dsimp only [U]; rw [div_mul_cancel₀ _ (ne_of_gt hsqrt_pos)]
      have hlat_a := hlat k a U ha hU_pos hU_cond
      have hamgm : Real.sqrt (latticeResDiag3 a hUp lamUp * latticeResDiag3 a hDown lamDown) ≤
          (latticeResDiag3 a hUp lamUp + latticeResDiag3 a hDown lamDown) / 2 := by
        have hsq : Real.sqrt (latticeResDiag3 a hUp lamUp * latticeResDiag3 a hDown lamDown) =
            Real.sqrt (latticeResDiag3 a hUp lamUp) * Real.sqrt (latticeResDiag3 a hDown lamDown) :=
          Real.sqrt_mul (le_of_lt hIUp) _
        rw [hsq]
        have hdiff : 0 ≤ (Real.sqrt (latticeResDiag3 a hUp lamUp) -
            Real.sqrt (latticeResDiag3 a hDown lamDown)) ^ 2 := sq_nonneg _
        have hs1 := Real.sq_sqrt (le_of_lt hIUp)
        have hs2 := Real.sq_sqrt (le_of_lt hIDown)
        nlinarith
      have h2U : 2 / U = Real.sqrt (latticeResDiag3 a hUp lamUp * latticeResDiag3 a hDown lamDown) := by
        dsimp only [U]; field_simp [ne_of_gt hsqrt_pos]
      have hcoeff : (1 / 2) * ((latticeResDiag3 a (fun _ => 0) 0 - latticeResDiag3 a hUp lamUp) / (2 * a ^ 3) +
            (latticeResDiag3 a (fun _ => 0) 0 - latticeResDiag3 a hDown lamDown) / (2 * a ^ 3)) ≤
          (latticeResDiag3 a (fun _ => 0) 0 - 2 / U) / (2 * a ^ 3) := by
        rw [h2U]
        have hrew : (1 / 2) * ((latticeResDiag3 a (fun _ => 0) 0 - latticeResDiag3 a hUp lamUp) / (2 * a ^ 3) +
            (latticeResDiag3 a (fun _ => 0) 0 - latticeResDiag3 a hDown lamDown) / (2 * a ^ 3)) =
            (latticeResDiag3 a (fun _ => 0) 0 -
              (latticeResDiag3 a hUp lamUp + latticeResDiag3 a hDown lamDown) / 2) / (2 * a ^ 3) := by
          ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_right hcoeff (hca_nn k a ha)) hlat_a
    have hlim_k : (1 / 2) * (J3Gen hUp lamUp + J3Gen hDown lamDown) * S.chargeSq ψ ≤
        S.chargeForm ψ μ - resShift :=
      le_of_tendsto_of_tendsto (hcharge_lim.const_mul _) hTdiff_lim (Eventually.of_forall hstep_k)
    have hα_le : (α / (8 * Real.pi)) * S.chargeSq ψ ≤ S.chargeForm ψ μ - resShift :=
      le_trans (mul_le_mul_of_nonneg_right hBS (S.chargeSq_nonneg ψ)) hlim_k
    have hshift := lem_domain_shift_identity
      (S.stmForm_eq α ψ hμ_pos) hregMod_eq hh1_eq hres_eq
    change S.stmForm α ψ - h1Exp3 S hUp hDown ψ = _ at hshift
    linarith
  by_contra hlt
  push Not at hlt
  set gap : ℝ := h1Exp3 S hUp hDown ψ - ((N : ℝ) * lamUp + (M : ℝ) * lamDown) * S.normSq ψ -
    S.stmForm α ψ
  have hgap : 0 < gap := by linarith
  set ε : ℝ := gap / (2 * (S.normSq ψ + 1))
  have hε : 0 < ε := div_pos hgap (by linarith [S.normSq_nonneg ψ])
  have hbound := hfor_μ ((N : ℝ) * lamUp + (M : ℝ) * lamDown + ε) (by linarith)
  have hεn : ε * S.normSq ψ < gap := by
    have hns : 0 ≤ S.normSq ψ := S.normSq_nonneg ψ
    have h1 : ε * S.normSq ψ ≤ gap / 2 := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  linarith

/-- Theorem 3.3 in 2D: Master lower bound for `F_α[ψ]` with species-dependent modified dispersions. -/
theorem thm_master_2d {B : ℝ} (S : STMSystem2D B) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {hUp hDown : E2 → ℝ} {ηUp ηDown lamUp lamDown : ℝ}
    (hhUp : BoundedSplitting2 hUp ηUp) (hhDown : BoundedSplitting2 hDown ηDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hBS : α / (8 * Real.pi) ≤ (1 / 2) * (J2Gen B hUp lamUp + J2Gen B hDown lamDown))
    (ψ : S.State N M) :
    h1Exp2 S hUp hDown ψ - ((N : ℝ) * lamUp + (M : ℝ) * lamDown) * S.normSq ψ ≤
      S.stmForm α ψ := by
  have hfor_μ : ∀ μ : ℝ, (N : ℝ) * lamUp + (M : ℝ) * lamDown < μ →
      h1Exp2 S hUp hDown ψ - μ * S.normSq ψ ≤ S.stmForm α ψ := by
    intro μ hμ
    have hμ_pos : 0 < μ := by
      have : 0 ≤ (N : ℝ) * lamUp + (M : ℝ) * lamDown := by positivity
      linarith
    obtain ⟨regMod, phiH1phi, crossH1, GxiH1Gxi, wH1Gxi, resShift,
      Tmu_k, resShift_k, chargeSq_k, T_a, D_a, chargeSq_a,
      hregMod_nn, hregMod_eq, hh1_eq, hres_eq,
      hTdiff_lim, hcharge_lim, hTa_lim, hDa_lim, hca_lim, hca_nn, hlat⟩ :=
      S.stm_decomp hN hM ψ hUp hDown ηUp ηDown hhUp hhDown lamUp lamDown μ hlamUp hlamDown hμ
    have hstep_k : ∀ k : ℕ,
        (1 / 2) * (J2Gen B hUp lamUp + J2Gen B hDown lamDown) * chargeSq_k k ≤
          Tmu_k k - resShift_k k := by
      intro k
      have hlim_lhs : Tendsto
          (fun a : ℝ =>
            (1 / 2) * ((latticeResDiag2 a (fun _ => 0) (B / 2) - latticeResDiag2 a hUp lamUp) / (2 * a ^ 2) +
              (latticeResDiag2 a (fun _ => 0) (B / 2) - latticeResDiag2 a hDown lamDown) / (2 * a ^ 2)) *
              chargeSq_a k a)
          (𝓝[>] (0 : ℝ))
          (𝓝 ((1 / 2) * (J2Gen B hUp lamUp + J2Gen B hDown lamDown) * chargeSq_k k)) :=
        (((tendsto_latticeResDiag2_diff S.B_pos hhUp hlamUp).add
          (tendsto_latticeResDiag2_diff S.B_pos hhDown hlamDown)).const_mul (1 / 2)).mul (hca_lim k)
      have hlim_rhs : Tendsto (fun a : ℝ => T_a k a - D_a k a) (𝓝[>] (0 : ℝ))
          (𝓝 (Tmu_k k - resShift_k k)) := (hTa_lim k).sub (hDa_lim k)
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : 0 < a := ha
      have hIUp := latticeResDiag2_pos ha' hhUp hlamUp
      have hIDown := latticeResDiag2_pos ha' hhDown hlamDown
      set U : ℝ := 2 / Real.sqrt (latticeResDiag2 a hUp lamUp * latticeResDiag2 a hDown lamDown)
      have hsqrt_pos : 0 < Real.sqrt (latticeResDiag2 a hUp lamUp * latticeResDiag2 a hDown lamDown) :=
        Real.sqrt_pos.mpr (mul_pos hIUp hIDown)
      have hU_pos : 0 < U := div_pos (by norm_num) hsqrt_pos
      have hU_cond : U * Real.sqrt (latticeResDiag2 a hUp lamUp * latticeResDiag2 a hDown lamDown) ≤ 2 := by
        dsimp only [U]; rw [div_mul_cancel₀ _ (ne_of_gt hsqrt_pos)]
      have hlat_a := hlat k a U ha hU_pos hU_cond
      have hamgm : Real.sqrt (latticeResDiag2 a hUp lamUp * latticeResDiag2 a hDown lamDown) ≤
          (latticeResDiag2 a hUp lamUp + latticeResDiag2 a hDown lamDown) / 2 := by
        have hsq : Real.sqrt (latticeResDiag2 a hUp lamUp * latticeResDiag2 a hDown lamDown) =
            Real.sqrt (latticeResDiag2 a hUp lamUp) * Real.sqrt (latticeResDiag2 a hDown lamDown) :=
          Real.sqrt_mul (le_of_lt hIUp) _
        rw [hsq]
        have hdiff : 0 ≤ (Real.sqrt (latticeResDiag2 a hUp lamUp) -
            Real.sqrt (latticeResDiag2 a hDown lamDown)) ^ 2 := sq_nonneg _
        have hs1 := Real.sq_sqrt (le_of_lt hIUp)
        have hs2 := Real.sq_sqrt (le_of_lt hIDown)
        nlinarith
      have h2U : 2 / U = Real.sqrt (latticeResDiag2 a hUp lamUp * latticeResDiag2 a hDown lamDown) := by
        dsimp only [U]; field_simp [ne_of_gt hsqrt_pos]
      have hcoeff : (1 / 2) * ((latticeResDiag2 a (fun _ => 0) (B / 2) - latticeResDiag2 a hUp lamUp) / (2 * a ^ 2) +
            (latticeResDiag2 a (fun _ => 0) (B / 2) - latticeResDiag2 a hDown lamDown) / (2 * a ^ 2)) ≤
          (latticeResDiag2 a (fun _ => 0) (B / 2) - 2 / U) / (2 * a ^ 2) := by
        rw [h2U]
        have hrew : (1 / 2) * ((latticeResDiag2 a (fun _ => 0) (B / 2) - latticeResDiag2 a hUp lamUp) / (2 * a ^ 2) +
            (latticeResDiag2 a (fun _ => 0) (B / 2) - latticeResDiag2 a hDown lamDown) / (2 * a ^ 2)) =
            (latticeResDiag2 a (fun _ => 0) (B / 2) -
              (latticeResDiag2 a hUp lamUp + latticeResDiag2 a hDown lamDown) / 2) / (2 * a ^ 2) := by
          ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_right hcoeff (hca_nn k a ha)) hlat_a
    have hlim_k : (1 / 2) * (J2Gen B hUp lamUp + J2Gen B hDown lamDown) * S.chargeSq ψ ≤
        S.chargeForm ψ μ - resShift :=
      le_of_tendsto_of_tendsto (hcharge_lim.const_mul _) hTdiff_lim (Eventually.of_forall hstep_k)
    have hα_le : (α / (8 * Real.pi)) * S.chargeSq ψ ≤ S.chargeForm ψ μ - resShift :=
      le_trans (mul_le_mul_of_nonneg_right hBS (S.chargeSq_nonneg ψ)) hlim_k
    have hshift := lem_domain_shift_identity
      (S.stmForm_eq α ψ hμ_pos) hregMod_eq hh1_eq hres_eq
    change S.stmForm α ψ - h1Exp2 S hUp hDown ψ = _ at hshift
    linarith
  by_contra hlt
  push Not at hlt
  set gap : ℝ := h1Exp2 S hUp hDown ψ - ((N : ℝ) * lamUp + (M : ℝ) * lamDown) * S.normSq ψ -
    S.stmForm α ψ
  have hgap : 0 < gap := by linarith
  set ε : ℝ := gap / (2 * (S.normSq ψ + 1))
  have hε : 0 < ε := div_pos hgap (by linarith [S.normSq_nonneg ψ])
  have hbound := hfor_μ ((N : ℝ) * lamUp + (M : ℝ) * lamDown + ε) (by linarith)
  have hεn : ε * S.normSq ψ < gap := by
    have hns : 0 ≤ S.normSq ψ := S.normSq_nonneg ψ
    have h1 : ε * S.normSq ψ ≤ gap / 2 := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  linarith

private lemma bly_single_3d {N : ℕ} {vol : ℝ} (_hvol : 0 ≤ vol)
    {ρ : E3 → ℝ} (hρ_m : Measurable ρ)
    (hρ_b : ∀ p : E3, 0 ≤ ρ p ∧ ρ p ≤ vol / (2 * Real.pi) ^ 3)
    (hρ_int : Integrable ρ volume) (hρ_N : (∫ p : E3, ρ p) = (N : ℝ))
    {h : E3 → ℝ} {η : ℝ} (hh : AdmissibleSplitting3 h η) :
    (N : ℝ) * η - vol * ((1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (η - h p))) ≤
      ∫ p : E3, h p * ρ p := by
  have hint_diff : Integrable (fun p : E3 => (η - h p) * ρ p) volume := by
    refine (hh.2.mul_const (vol / (2 * Real.pi) ^ 3)).mono'
      (((measurable_const.sub hh.1.1).mul hρ_m).aestronglyMeasurable) ?_
    filter_upwards with p
    have h1 : 0 ≤ η - h p := by linarith [(hh.1.2.2.2 p).2.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (hρ_b p).1)]
    exact mul_le_mul_of_nonneg_left (hρ_b p).2 h1
  have hint_ηρ : Integrable (fun p : E3 => η * ρ p) volume := hρ_int.const_mul η
  have hsub : (fun p : E3 => h p * ρ p) = fun p : E3 => η * ρ p - (η - h p) * ρ p := by
    ext p; ring
  rw [hsub, integral_sub hint_ηρ hint_diff, integral_const_mul, hρ_N]
  have hmono : (∫ p : E3, (η - h p) * ρ p) ≤
      ∫ p : E3, (η - h p) * (vol / (2 * Real.pi) ^ 3) := by
    refine integral_mono hint_diff (hh.2.mul_const _) fun p => ?_
    exact mul_le_mul_of_nonneg_left (hρ_b p).2 (by linarith [(hh.1.2.2.2 p).2.2])
  rw [integral_mul_const] at hmono
  have hrew : (∫ p : E3, (η - h p)) * (vol / (2 * Real.pi) ^ 3) =
      vol * ((1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (η - h p))) := by ring
  linarith

private lemma bly_single_2d {N : ℕ} {vol : ℝ} (_hvol : 0 ≤ vol)
    {ρ : E2 → ℝ} (hρ_m : Measurable ρ)
    (hρ_b : ∀ p : E2, 0 ≤ ρ p ∧ ρ p ≤ vol / (2 * Real.pi) ^ 2)
    (hρ_int : Integrable ρ volume) (hρ_N : (∫ p : E2, ρ p) = (N : ℝ))
    {h : E2 → ℝ} {η : ℝ} (hh : AdmissibleSplitting2 h η) :
    (N : ℝ) * η - vol * ((1 / (2 * Real.pi) ^ 2) * (∫ p : E2, (η - h p))) ≤
      ∫ p : E2, h p * ρ p := by
  have hint_diff : Integrable (fun p : E2 => (η - h p) * ρ p) volume := by
    refine (hh.2.mul_const (vol / (2 * Real.pi) ^ 2)).mono'
      (((measurable_const.sub hh.1.1).mul hρ_m).aestronglyMeasurable) ?_
    filter_upwards with p
    have h1 : 0 ≤ η - h p := by linarith [(hh.1.2.2.2 p).2.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (hρ_b p).1)]
    exact mul_le_mul_of_nonneg_left (hρ_b p).2 h1
  have hint_ηρ : Integrable (fun p : E2 => η * ρ p) volume := hρ_int.const_mul η
  have hsub : (fun p : E2 => h p * ρ p) = fun p : E2 => η * ρ p - (η - h p) * ρ p := by
    ext p; ring
  rw [hsub, integral_sub hint_ηρ hint_diff, integral_const_mul, hρ_N]
  have hmono : (∫ p : E2, (η - h p) * ρ p) ≤
      ∫ p : E2, (η - h p) * (vol / (2 * Real.pi) ^ 2) := by
    refine integral_mono hint_diff (hh.2.mul_const _) fun p => ?_
    exact mul_le_mul_of_nonneg_left (hρ_b p).2 (by linarith [(hh.1.2.2.2 p).2.2])
  rw [integral_mul_const] at hmono
  have hrew : (∫ p : E2, (η - h p)) * (vol / (2 * Real.pi) ^ 2) =
      vol * ((1 / (2 * Real.pi) ^ 2) * (∫ p : E2, (η - h p))) := by ring
  linarith

/-- Lemma 4.1 (general Berezin--Li--Yau bound in 3D, Eq. (4.1), for ANY normalized antisymmetric
`L²` state via its Pauli--Plancherel momentum densities `ρUp, ρDown`, broader than `D(F_α)`). -/
theorem lem_bly_general_3d {N M : ℕ} {vol : ℝ} (hvol : 0 ≤ vol)
    {ρUp ρDown : E3 → ℝ}
    (hρUp_m : Measurable ρUp) (hρDown_m : Measurable ρDown)
    (hρUp_b : ∀ p : E3, 0 ≤ ρUp p ∧ ρUp p ≤ vol / (2 * Real.pi) ^ 3)
    (hρDown_b : ∀ p : E3, 0 ≤ ρDown p ∧ ρDown p ≤ vol / (2 * Real.pi) ^ 3)
    (hρUp_int : Integrable ρUp volume) (hρDown_int : Integrable ρDown volume)
    (hρUp_N : (∫ p : E3, ρUp p) = (N : ℝ)) (hρDown_M : (∫ p : E3, ρDown p) = (M : ℝ))
    {hUp hDown : E3 → ℝ} {ηUp ηDown : ℝ}
    (hhUp : AdmissibleSplitting3 hUp ηUp) (hhDown : AdmissibleSplitting3 hDown ηDown) :
    (N : ℝ) * ηUp + (M : ℝ) * ηDown -
        vol *
          ((1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (ηUp - hUp p)) +
           (1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (ηDown - hDown p))) ≤
      (∫ p : E3, hUp p * ρUp p) + (∫ p : E3, hDown p * ρDown p) := by
  have h1 := bly_single_3d hvol hρUp_m hρUp_b hρUp_int hρUp_N hhUp
  have h2 := bly_single_3d hvol hρDown_m hρDown_b hρDown_int hρDown_M hhDown
  linarith

/-- Lemma 4.1 (general Berezin--Li--Yau bound in 3D, Eq. (4.1), specialized to `ψ ∈ D(F_Λ^D)`). -/
theorem lem_bly_3d (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    (ψ : S.State N M) (hsupp : S.supportedIn Λ ψ) (hnorm : S.normSq ψ = 1)
    {hUp hDown : E3 → ℝ} {ηUp ηDown : ℝ}
    (hhUp : AdmissibleSplitting3 hUp ηUp) (hhDown : AdmissibleSplitting3 hDown ηDown) :
    (N : ℝ) * ηUp + (M : ℝ) * ηDown -
        volume.real Λ *
          ((1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (ηUp - hUp p)) +
           (1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (ηDown - hDown p))) ≤
      h1Exp3 S hUp hDown ψ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    S.momDensity_pauli hN hM hopen hbd hne ψ hsupp hnorm
  exact lem_bly_general_3d ENNReal.toReal_nonneg h1 h2 h3 h4 h5 h6 h7 h8 hhUp hhDown

/-- Lemma 4.1 (cutoff Berezin--Li--Yau bound in 3D, Eq. (4.2)). -/
theorem lem_bly_cutoff_3d (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    (ψ : S.State N M) (hsupp : S.supportedIn Λ ψ) (hnorm : S.normSq ψ = 1)
    {κUp κDown : ℝ} (hκUp : 0 ≤ κUp) (hκDown : 0 ≤ κDown) :
    (N : ℝ) * κUp ^ 2 + (M : ℝ) * κDown ^ 2 -
        volume.real Λ * (κUp ^ 5 / (15 * Real.pi ^ 2) + κDown ^ 5 / (15 * Real.pi ^ 2)) ≤
      h1Exp3 S (cutoff3 κUp) (cutoff3 κDown) ψ := by
  have h := lem_bly_3d S hN hM hopen hbd hne ψ hsupp hnorm
    (admissible_cutoff3 hκUp) (admissible_cutoff3 hκDown)
  rw [integral_cutoff3_eq hκUp, integral_cutoff3_eq hκDown] at h
  exact h

/-- Eq. (4.3) in 3D: Master parametric Dirichlet ground-state energy bound. -/
theorem eq_master_bly_3d (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    {κUp κDown lamUp lamDown : ℝ} (hκUp : 0 ≤ κUp) (hκDown : 0 ≤ κDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hBS : α / (8 * Real.pi) ≤ (1 / 2) * (J3 κUp lamUp + J3 κDown lamDown)) :
    (N : ℝ) * (κUp ^ 2 - lamUp) + (M : ℝ) * (κDown ^ 2 - lamDown) -
        (volume.real Λ / (15 * Real.pi ^ 2)) * (κUp ^ 5 + κDown ^ 5) ≤
      dirichletEnergy3 S Λ N M α := by
  unfold dirichletEnergy3
  obtain ⟨ψ0, hsupp0, hnorm0⟩ := S.exists_normalized hN hM hopen hbd hne
  refine le_csInf ⟨S.stmForm α ψ0, ψ0, hsupp0, hnorm0, rfl⟩ ?_
  rintro E ⟨ψ, hsupp, hnorm, rfl⟩
  have hmaster := thm_master_3d S hN hM α (admissible_cutoff3 hκUp).1 (admissible_cutoff3 hκDown).1
    hlamUp hlamDown hBS ψ
  have hbly := lem_bly_cutoff_3d S hN hM hopen hbd hne ψ hsupp hnorm hκUp hκDown
  rw [hnorm, mul_one] at hmaster
  have hrew : (volume.real Λ / (15 * Real.pi ^ 2)) * (κUp ^ 5 + κDown ^ 5) =
      volume.real Λ * (κUp ^ 5 / (15 * Real.pi ^ 2) + κDown ^ 5 / (15 * Real.pi ^ 2)) := by ring
  linarith

/-- Lemma 4.1 (general Berezin--Li--Yau bound in 2D, Eq. (4.1), for ANY normalized antisymmetric
`L²` state via its Pauli--Plancherel momentum densities). -/
theorem lem_bly_general_2d {N M : ℕ} {vol : ℝ} (hvol : 0 ≤ vol)
    {ρUp ρDown : E2 → ℝ}
    (hρUp_m : Measurable ρUp) (hρDown_m : Measurable ρDown)
    (hρUp_b : ∀ p : E2, 0 ≤ ρUp p ∧ ρUp p ≤ vol / (2 * Real.pi) ^ 2)
    (hρDown_b : ∀ p : E2, 0 ≤ ρDown p ∧ ρDown p ≤ vol / (2 * Real.pi) ^ 2)
    (hρUp_int : Integrable ρUp volume) (hρDown_int : Integrable ρDown volume)
    (hρUp_N : (∫ p : E2, ρUp p) = (N : ℝ)) (hρDown_M : (∫ p : E2, ρDown p) = (M : ℝ))
    {hUp hDown : E2 → ℝ} {ηUp ηDown : ℝ}
    (hhUp : AdmissibleSplitting2 hUp ηUp) (hhDown : AdmissibleSplitting2 hDown ηDown) :
    (N : ℝ) * ηUp + (M : ℝ) * ηDown -
        vol *
          ((1 / (2 * Real.pi) ^ 2) * (∫ p : E2, (ηUp - hUp p)) +
           (1 / (2 * Real.pi) ^ 2) * (∫ p : E2, (ηDown - hDown p))) ≤
      (∫ p : E2, hUp p * ρUp p) + (∫ p : E2, hDown p * ρDown p) := by
  have h1 := bly_single_2d hvol hρUp_m hρUp_b hρUp_int hρUp_N hhUp
  have h2 := bly_single_2d hvol hρDown_m hρDown_b hρDown_int hρDown_M hhDown
  linarith

/-- Lemma 4.1 (general Berezin--Li--Yau bound in 2D, Eq. (4.1), specialized to `ψ ∈ D(F_Λ^D)`). -/
theorem lem_bly_2d {B : ℝ} (S : STMSystem2D B) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {Λ : Set E2} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    (ψ : S.State N M) (hsupp : S.supportedIn Λ ψ) (hnorm : S.normSq ψ = 1)
    {hUp hDown : E2 → ℝ} {ηUp ηDown : ℝ}
    (hhUp : AdmissibleSplitting2 hUp ηUp) (hhDown : AdmissibleSplitting2 hDown ηDown) :
    (N : ℝ) * ηUp + (M : ℝ) * ηDown -
        volume.real Λ *
          ((1 / (2 * Real.pi) ^ 2) * (∫ p : E2, (ηUp - hUp p)) +
           (1 / (2 * Real.pi) ^ 2) * (∫ p : E2, (ηDown - hDown p))) ≤
      h1Exp2 S hUp hDown ψ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    S.momDensity_pauli hN hM hopen hbd hne ψ hsupp hnorm
  exact lem_bly_general_2d ENNReal.toReal_nonneg h1 h2 h3 h4 h5 h6 h7 h8 hhUp hhDown

/-- Eq. (4.3) in 2D: Master parametric Dirichlet ground-state energy bound. -/
theorem eq_master_bly_2d {B : ℝ} (S : STMSystem2D B) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {Λ : Set E2} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    {κUp κDown lamUp lamDown : ℝ} (hκUp : 0 ≤ κUp) (hκDown : 0 ≤ κDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hBS : α / (8 * Real.pi) ≤ (1 / 2) * (J2 B κUp lamUp + J2 B κDown lamDown)) :
    (N : ℝ) * (κUp ^ 2 - lamUp) + (M : ℝ) * (κDown ^ 2 - lamDown) -
        (volume.real Λ / (8 * Real.pi)) * (κUp ^ 4 + κDown ^ 4) ≤
      dirichletEnergy2 S Λ N M α := by
  unfold dirichletEnergy2
  obtain ⟨ψ0, hsupp0, hnorm0⟩ := S.exists_normalized hN hM hopen hbd hne
  refine le_csInf ⟨S.stmForm α ψ0, ψ0, hsupp0, hnorm0, rfl⟩ ?_
  rintro E ⟨ψ, hsupp, hnorm, rfl⟩
  have hmaster := thm_master_2d S hN hM α (admissible_cutoff2 hκUp).1 (admissible_cutoff2 hκDown).1
    hlamUp hlamDown hBS ψ
  have hbly := lem_bly_2d S hN hM hopen hbd hne ψ hsupp hnorm
    (admissible_cutoff2 hκUp) (admissible_cutoff2 hκDown)
  rw [integral_cutoff2_eq hκUp, integral_cutoff2_eq hκDown] at hbly
  rw [hnorm, mul_one] at hmaster
  have hrew : (volume.real Λ / (8 * Real.pi)) * (κUp ^ 4 + κDown ^ 4) =
      volume.real Λ * (κUp ^ 4 / (8 * Real.pi) + κDown ^ 4 / (8 * Real.pi)) := by ring
  linarith

end BertschFermiGas
