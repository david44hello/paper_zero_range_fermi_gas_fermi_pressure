-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BertschFermiGas.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Special Functions and Elementary Rational Bounds (Lemma 4.2(iii), Lambert W, α_*, 2D Threshold)

Unconditional Mathlib proofs of:
1. Monotonicity, continuity, limits, and unique root `tStar ∈ (0, 1)` of `Phi t = 1`.
2. Rational bracket `31 / 50 < tStar < 5 / 8` and `tStar ^ (10 / 3) > 1 / 5` (Lemma 4.2(iii)).
3. Principal Lambert `W` branch on `(0, ∞)`: `lambertW z > 0`, `lambertW z * exp (lambertW z) = z`,
   strict monotonicity, and `lambertW z ≥ log z - log (log z)` for `z ≥ exp 1`.
4. Explicit BEC positivity threshold `alphaStar > 211 / 1000 > 1 / 5` (Eq. (4.10)) and
   approximation of the supremum from below (`exists_t_lt_alphaStar`: for each positive `r`
   below `alphaStar`, there exists `t ∈ (0, tStar)` for which the expression defining the
   supremum, including its prefactor, exceeds `r`).
5. 2D positivity threshold `(√2 + 1) * exp (√2) / 2 < 5` (Remark 4.4).
-/

@[expose] public section

open Set Filter Topology

namespace BertschFermiGas

private lemma exp_le_of_half_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤
      (∑ k ∈ Finset.range 6, x ^ k / (Nat.factorial k : ℝ)) +
        x ^ 6 * ((6 + 1 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) := by
  have h := Real.exp_bound (x := x) (n := 6) (by rw [abs_of_nonneg hx0]; exact hx1) (by positivity)
  have hsub := (abs_le.mp h).2
  rw [abs_of_nonneg hx0] at hsub
  linarith

theorem Phi_zero : Phi 0 = 1 / 3 := by
  unfold Phi
  norm_num

theorem hasDerivAt_Phi {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Phi
      (2 * t / (3 * (1 - t ^ 2) ^ 2) + (1 / 2) * Real.log ((1 + t) / (1 - t)) +
        t / (1 - t ^ 2)) t := by
  have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
  have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  have hq : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1pt h1mt
  have hd1 : HasDerivAt (fun x : ℝ => 1 / (3 * (1 - x ^ 2)))
      ((0 * (3 * (1 - t ^ 2)) - 1 * (3 * -(2 * t ^ (2 - 1)))) / (3 * (1 - t ^ 2)) ^ 2) t := by
    have hden : HasDerivAt (fun x : ℝ => 3 * (1 - x ^ 2)) (3 * -(2 * t ^ (2 - 1))) t := by
      simpa using ((hasDerivAt_pow 2 t).const_sub 1).const_mul 3
    exact (hasDerivAt_const t (1 : ℝ)).div hden (mul_ne_zero (by norm_num) h1mt2)
  have hd_quo : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := by
    have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    exact ha.div hb h1mt
  have hd_log : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
      (((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t))) t :=
    hd_quo.log hq
  have hd2 : HasDerivAt (fun x : ℝ => (x / 2) * Real.log ((1 + x) / (1 - x)))
      ((1 / 2) * Real.log ((1 + t) / (1 - t)) +
        (t / 2) * (((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t)))) t := by
    have ht2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    exact ht2.mul hd_log
  have hsum := hd1.add hd2
  refine hsum.congr_deriv ?_
  field_simp [h1mt, h1pt, h1mt2]
  ring

theorem continuousOn_Phi : ContinuousOn Phi (Set.Ico (0 : ℝ) 1) := by
  intro t ht
  have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  exact (hasDerivAt_Phi ht').continuousAt.continuousWithinAt

theorem strictMonoOn_Phi : StrictMonoOn Phi (Set.Ico (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 1) continuousOn_Phi
  intro t ht
  rw [interior_Ico] at ht
  have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  rw [(hasDerivAt_Phi ht').deriv]
  have ht0 : 0 < t := ht.1
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hq : 1 < (1 + t) / (1 - t) := by
    rw [one_lt_div h1mt]
    linarith [ht.1]
  have hlog : 0 < Real.log ((1 + t) / (1 - t)) := Real.log_pos hq
  have hterm1 : 0 < 2 * t / (3 * (1 - t ^ 2) ^ 2) := by positivity
  have hterm2 : 0 < (1 / 2) * Real.log ((1 + t) / (1 - t)) := by positivity
  have hterm3 : 0 < t / (1 - t ^ 2) := by positivity
  linarith

theorem tendsto_Phi_at_one : Tendsto Phi (𝓝[<] (1 : ℝ)) atTop := by
  have h1 : Tendsto (fun t : ℝ => 3 * (1 - t ^ 2)) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ => 3 * (1 - t ^ 2)) := by fun_prop
      have hlim := hc.tendsto 1
      have h0 : (3 : ℝ) * (1 - 1 ^ 2) = 0 := by norm_num
      rw [h0] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      show 0 < 3 * (1 - t ^ 2)
      nlinarith
  have hinv : Tendsto (fun t : ℝ => (3 * (1 - t ^ 2))⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero h1
  refine tendsto_atTop_mono' _ ?_ hinv
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  unfold Phi
  rw [one_div]
  have ht0 : 0 < t := ht.1
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have hq : 1 ≤ (1 + t) / (1 - t) := by
    rw [one_le_div h1mt]
    linarith [ht.1]
  have hlog : 0 ≤ Real.log ((1 + t) / (1 - t)) := Real.log_nonneg hq
  have hmul : 0 ≤ (t / 2) * Real.log ((1 + t) / (1 - t)) := by positivity
  linarith

theorem Phi_lt_one_at_31_div_50 : Phi (31 / 50) < 1 := by
  unfold Phi
  have hexp : (81 : ℝ) / 19 < Real.exp (147 / 100) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 147 / 100 by norm_num) 6
    have hnum : (81 : ℝ) / 19 <
        ∑ i ∈ Finset.range 6, ((147 : ℝ) / 100) ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hlog : Real.log ((1 + (31 : ℝ) / 50) / (1 - 31 / 50)) < 147 / 100 := by
    have hq : (1 + (31 : ℝ) / 50) / (1 - 31 / 50) = 81 / 19 := by norm_num
    rw [hq, Real.log_lt_iff_lt_exp (by norm_num)]
    exact hexp
  nlinarith

theorem Phi_gt_one_at_5_div_8 : 1 < Phi (5 / 8) := by
  unfold Phi
  have hhalf : Real.exp (73 / 100) < 208 / 100 := by
    have hb := exp_le_of_half_bound (x := 73 / 100) (by norm_num) (by norm_num)
    have hnum : (∑ k ∈ Finset.range 6, ((73 : ℝ) / 100) ^ k / (Nat.factorial k : ℝ)) +
        ((73 : ℝ) / 100) ^ 6 * ((6 + 1 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) < 208 / 100 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hexp : Real.exp (73 / 50) < 13 / 3 := by
    have hsq : Real.exp (73 / 50) = Real.exp (73 / 100) * Real.exp (73 / 100) := by
      rw [← Real.exp_add]
      norm_num
    rw [hsq]
    have hpos : 0 < Real.exp (73 / 100) := Real.exp_pos _
    nlinarith
  have hlog : (73 : ℝ) / 50 < Real.log ((1 + (5 : ℝ) / 8) / (1 - 5 / 8)) := by
    have hq : (1 + (5 : ℝ) / 8) / (1 - 5 / 8) = 13 / 3 := by norm_num
    rw [hq, Real.lt_log_iff_exp_lt (by norm_num)]
    exact hexp
  nlinarith

private lemma exists_Phi_eq_one_in_bracket :
    ∃ t ∈ Set.Ioo ((31 : ℝ) / 50) (5 / 8), Phi t = 1 := by
  have hcont : ContinuousOn Phi (Set.Icc ((31 : ℝ) / 50) (5 / 8)) :=
    continuousOn_Phi.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hmem : (1 : ℝ) ∈ Set.Icc (Phi (31 / 50)) (Phi (5 / 8)) :=
    ⟨le_of_lt Phi_lt_one_at_31_div_50, le_of_lt Phi_gt_one_at_5_div_8⟩
  obtain ⟨t, ht, hPhi⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  refine ⟨t, ⟨?_, ?_⟩, hPhi⟩
  · refine lt_of_le_of_ne ht.1 ?_
    intro heq
    rw [← heq] at hPhi
    linarith [Phi_lt_one_at_31_div_50]
  · refine lt_of_le_of_ne ht.2 ?_
    intro heq
    rw [heq] at hPhi
    linarith [Phi_gt_one_at_5_div_8]

private lemma tStar_eq_root {t0 : ℝ} (ht0 : t0 ∈ Set.Ioo (0 : ℝ) 1) (hPhi : Phi t0 = 1) :
    tStar = t0 := by
  unfold tStar
  have hset : {t : ℝ | 0 ≤ t ∧ t < 1 ∧ Phi t ≤ 1} = Set.Icc 0 t0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨ht_lo, ht_hi, ht_le⟩
      refine ⟨ht_lo, ?_⟩
      by_contra hgt
      push Not at hgt
      have hlt := strictMonoOn_Phi ⟨le_of_lt ht0.1, ht0.2⟩ ⟨ht_lo, ht_hi⟩ hgt
      linarith
    · rintro ⟨ht_lo, ht_le⟩
      refine ⟨ht_lo, lt_of_le_of_lt ht_le ht0.2, ?_⟩
      rcases eq_or_lt_of_le ht_le with rfl | hlt
      · exact le_of_eq hPhi
      · exact le_of_lt (hPhi ▸ strictMonoOn_Phi ⟨ht_lo, lt_of_lt_of_le hlt (le_of_lt ht0.2)⟩
          ⟨le_of_lt ht0.1, ht0.2⟩ hlt)
  rw [hset, csSup_Icc (le_of_lt ht0.1)]

theorem tStar_gt_31_div_50 : (31 : ℝ) / 50 < tStar := by
  obtain ⟨t0, ht0, hPhi⟩ := exists_Phi_eq_one_in_bracket
  rw [tStar_eq_root ⟨by linarith [ht0.1], by linarith [ht0.2]⟩ hPhi]
  exact ht0.1

theorem tStar_lt_5_div_8 : tStar < (5 : ℝ) / 8 := by
  obtain ⟨t0, ht0, hPhi⟩ := exists_Phi_eq_one_in_bracket
  rw [tStar_eq_root ⟨by linarith [ht0.1], by linarith [ht0.2]⟩ hPhi]
  exact ht0.2

theorem tStar_mem_Ioo : tStar ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [tStar_gt_31_div_50], by linarith [tStar_lt_5_div_8]⟩

theorem Phi_tStar : Phi tStar = 1 := by
  obtain ⟨t0, ht0, hPhi⟩ := exists_Phi_eq_one_in_bracket
  rw [tStar_eq_root ⟨by linarith [ht0.1], by linarith [ht0.2]⟩ hPhi]
  exact hPhi

theorem existsUnique_Phi_eq_one : ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ Phi t = 1 := by
  refine ⟨tStar, ⟨tStar_mem_Ioo, Phi_tStar⟩, ?_⟩
  rintro t ⟨ht, hPhi⟩
  exact (tStar_eq_root ht hPhi).symm

theorem tStar_rpow_gt_one_fifth : (1 : ℝ) / 5 < tStar ^ ((10 : ℝ) / 3) := by
  have h1 : ((31 : ℝ) / 50) ^ ((10 : ℝ) / 3) < tStar ^ ((10 : ℝ) / 3) :=
    Real.rpow_lt_rpow (by norm_num) tStar_gt_31_div_50 (by norm_num)
  have h2 : (1 : ℝ) / 5 < ((31 : ℝ) / 50) ^ ((10 : ℝ) / 3) := by
    have hpow : ((1 : ℝ) / 5) ^ (3 : ℝ) < (((31 : ℝ) / 50) ^ ((10 : ℝ) / 3)) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hle
    push Not at hle
    have := Real.rpow_le_rpow (by positivity) hle (show (0 : ℝ) ≤ 3 by norm_num)
    linarith
  linarith

private lemma strictMonoOn_mul_exp :
    StrictMonoOn (fun w : ℝ => w * Real.exp w) (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hexp : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have hpos : 0 < Real.exp a := Real.exp_pos a
  dsimp only
  nlinarith

private lemma exists_lambertW_root {z : ℝ} (hz : 0 < z) :
    ∃ w : ℝ, 0 < w ∧ w * Real.exp w = z := by
  have hcont : ContinuousOn (fun w : ℝ => w * Real.exp w) (Set.Icc 0 z) := by
    fun_prop
  have h0 : (0 : ℝ) * Real.exp 0 = 0 := by norm_num
  have hzle : z ≤ z * Real.exp z := by
    have h1 : (1 : ℝ) ≤ Real.exp z := Real.one_le_exp (le_of_lt hz)
    nlinarith
  obtain ⟨w, hw, hw_eq⟩ := intermediate_value_Icc (le_of_lt hz) hcont ⟨by linarith, hzle⟩
  refine ⟨w, ?_, hw_eq⟩
  refine lt_of_le_of_ne hw.1 ?_
  intro h0w
  rw [← h0w] at hw_eq
  norm_num at hw_eq
  linarith

theorem lambertW_self_mul_exp {w : ℝ} (hw : 0 ≤ w) :
    lambertW (w * Real.exp w) = w := by
  unfold lambertW
  have hset : {u : ℝ | 0 ≤ u ∧ u * Real.exp u ≤ w * Real.exp w} = Set.Icc 0 w := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hu0, hle⟩
      refine ⟨hu0, ?_⟩
      by_contra hgt
      push Not at hgt
      have := strictMonoOn_mul_exp hw hu0 hgt
      linarith
    · rintro ⟨hu0, hle⟩
      refine ⟨hu0, ?_⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (strictMonoOn_mul_exp hu0 hw hlt)
  rw [hset, csSup_Icc hw]

theorem lambertW_pos {z : ℝ} (hz : 0 < z) : 0 < lambertW z := by
  obtain ⟨w, hw, hw_eq⟩ := exists_lambertW_root hz
  rw [← hw_eq, lambertW_self_mul_exp (le_of_lt hw)]
  exact hw

theorem lambertW_mul_exp {z : ℝ} (hz : 0 < z) :
    lambertW z * Real.exp (lambertW z) = z := by
  obtain ⟨w, hw, hw_eq⟩ := exists_lambertW_root hz
  rw [← hw_eq, lambertW_self_mul_exp (le_of_lt hw)]

theorem strictMonoOn_lambertW : StrictMonoOn lambertW (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  have haW : 0 < lambertW a := lambertW_pos ha
  have hbW : 0 < lambertW b := lambertW_pos hb
  by_contra hle
  push Not at hle
  have hfeq : lambertW b * Real.exp (lambertW b) ≤ lambertW a * Real.exp (lambertW a) := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact le_of_lt (strictMonoOn_mul_exp (le_of_lt hbW) (le_of_lt haW) hlt)
  rw [lambertW_mul_exp ha, lambertW_mul_exp hb] at hfeq
  linarith

theorem lambertW_ge_log_sub_log_log {z : ℝ} (hz : Real.exp 1 ≤ z) :
    Real.log z - Real.log (Real.log z) ≤ lambertW z := by
  have hzpos : 0 < z := lt_of_lt_of_le (Real.exp_pos 1) hz
  have hlog_ge : 1 ≤ Real.log z := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hz
  have hlog_pos : 0 < Real.log z := by linarith
  have hloglog_nonneg : 0 ≤ Real.log (Real.log z) := Real.log_nonneg hlog_ge
  have hu_nonneg : 0 ≤ Real.log z - Real.log (Real.log z) := by
    have hle := Real.log_le_sub_one_of_pos hlog_pos
    linarith
  have hmul : (Real.log z - Real.log (Real.log z)) *
      Real.exp (Real.log z - Real.log (Real.log z)) ≤ z := by
    rw [Real.exp_sub, Real.exp_log hzpos, Real.exp_log hlog_pos]
    have hrew : (Real.log z - Real.log (Real.log z)) * (z / Real.log z) =
        z - Real.log (Real.log z) * (z / Real.log z) := by
      field_simp [ne_of_gt hlog_pos]
    rw [hrew]
    have hnn : 0 ≤ Real.log (Real.log z) * (z / Real.log z) := by positivity
    linarith
  have hW : lambertW z * Real.exp (lambertW z) = z := lambertW_mul_exp hzpos
  by_contra hlt
  push Not at hlt
  have hgt := strictMonoOn_mul_exp (le_of_lt (lambertW_pos hzpos)) hu_nonneg hlt
  linarith

theorem lambertW_gt_two_iff {z : ℝ} (hz : 0 < z) :
    2 < lambertW z ↔ 2 * Real.exp 2 < z := by
  have hWpos : 0 < lambertW z := lambertW_pos hz
  have hWeq : lambertW z * Real.exp (lambertW z) = z := lambertW_mul_exp hz
  constructor
  · intro h
    have := strictMonoOn_mul_exp (show (0 : ℝ) ≤ 2 by norm_num) (le_of_lt hWpos) h
    linarith
  · intro h
    by_contra hle
    push Not at hle
    have hmul : lambertW z * Real.exp (lambertW z) ≤ 2 * Real.exp 2 := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact le_of_lt (strictMonoOn_mul_exp (le_of_lt hWpos) (by norm_num) hlt)
    linarith

private lemma alphaStar_set_bddAbove :
    BddAbove {v : ℝ | ∃ t ∈ Set.Ioo (0 : ℝ) tStar, v = t ^ ((2 : ℝ) / 3) * (1 - Phi t)} := by
  refine ⟨1, ?_⟩
  rintro v ⟨t, ht, rfl⟩
  have ht1 : t < 1 := lt_trans ht.2 tStar_mem_Ioo.2
  have hpow : t ^ ((2 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one (le_of_lt ht.1) (le_of_lt ht1) (by norm_num)
  have hPhi_ge : (1 : ℝ) / 3 ≤ Phi t := by
    rw [← Phi_zero]
    exact le_of_lt (strictMonoOn_Phi ⟨le_rfl, by norm_num⟩ ⟨le_of_lt ht.1, ht1⟩ ht.1)
  have hpow_nn : 0 ≤ t ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt ht.1) _
  nlinarith

theorem alphaStar_gt_211_div_1000 : (211 : ℝ) / 1000 < alphaStar := by
  unfold alphaStar
  have hthird_mem : ((1 : ℝ) / 3) ∈ Set.Ioo (0 : ℝ) tStar :=
    ⟨by norm_num, lt_trans (by norm_num) tStar_gt_31_div_50⟩
  have hle_sup : ((1 : ℝ) / 3) ^ ((2 : ℝ) / 3) * (1 - Phi (1 / 3)) ≤
      sSup {v : ℝ | ∃ t ∈ Set.Ioo (0 : ℝ) tStar, v = t ^ ((2 : ℝ) / 3) * (1 - Phi t)} :=
    le_csSup alphaStar_set_bddAbove ⟨1 / 3, hthird_mem, rfl⟩
  have hPhi_third : Phi (1 / 3) = 3 / 8 + (1 / 6) * Real.log 2 := by
    unfold Phi
    have hq : (1 + (1 : ℝ) / 3) / (1 - 1 / 3) = 2 := by norm_num
    rw [hq]
    ring
  have hlog2 : Real.log 2 < 69315 / 100000 := by
    linarith [Real.log_two_lt_d9]
  have h1mPhi : (50947 : ℝ) / 100000 < 1 - Phi (1 / 3) := by
    rw [hPhi_third]
    linarith
  have hpi : Real.pi < 31416 / 10000 := by
    linarith [Real.pi_lt_d4]
  have hC_pos : 0 < (2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) := by positivity
  have hval : (211 : ℝ) / 1000 <
      (2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) *
        (((1 : ℝ) / 3) ^ ((2 : ℝ) / 3) * (1 - Phi (1 / 3))) := by
    have hcube : ((211 : ℝ) / 1000) ^ (3 : ℝ) <
        ((2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) *
          (((1 : ℝ) / 3) ^ ((2 : ℝ) / 3) * (1 - Phi (1 / 3)))) ^ (3 : ℝ) := by
      have hrhs_eq : ((2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) *
            (((1 : ℝ) / 3) ^ ((2 : ℝ) / 3) * (1 - Phi (1 / 3)))) ^ (3 : ℝ) =
          (2 / Real.pi) ^ (3 : ℝ) * (5 / 2) * ((1 / 3) ^ (2 : ℝ)) * (1 - Phi (1 / 3)) ^ (3 : ℝ) := by
        have hpos1 : 0 ≤ (2 / Real.pi : ℝ) := by positivity
        have hpos2 : 0 ≤ ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) := by positivity
        have hpos3 : 0 ≤ ((1 : ℝ) / 3) ^ ((2 : ℝ) / 3) := by positivity
        have hpos4 : 0 ≤ 1 - Phi (1 / 3) := by linarith
        rw [Real.mul_rpow (mul_nonneg hpos1 hpos2) (mul_nonneg hpos3 hpos4),
            Real.mul_rpow hpos1 hpos2, Real.mul_rpow hpos3 hpos4,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        norm_num
        ring
      rw [hrhs_eq]
      have h2pi_gt : (20000 : ℝ) / 31416 < 2 / Real.pi := by
        rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]
        linarith
      have h1 : ((20000 : ℝ) / 31416) ^ (3 : ℝ) < (2 / Real.pi) ^ (3 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) h2pi_gt (by norm_num)
      have h2 : ((50947 : ℝ) / 100000) ^ (3 : ℝ) < (1 - Phi (1 / 3)) ^ (3 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) h1mPhi (by norm_num)
      have hnum : ((211 : ℝ) / 1000) ^ (3 : ℝ) <
          ((20000 : ℝ) / 31416) ^ (3 : ℝ) * (5 / 2) * ((1 / 3) ^ (2 : ℝ)) *
            ((50947 : ℝ) / 100000) ^ (3 : ℝ) := by
        norm_num
      have hposA : 0 < (2 / Real.pi) ^ (3 : ℝ) := by positivity
      have hposB : 0 < ((50947 : ℝ) / 100000) ^ (3 : ℝ) := by positivity
      nlinarith
    by_contra hle
    push Not at hle
    have hpos_r : 0 ≤ (2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) *
        (((1 : ℝ) / 3) ^ ((2 : ℝ) / 3) * (1 - Phi (1 / 3))) := by
      have : 0 ≤ 1 - Phi (1 / 3) := by linarith
      positivity
    have := Real.rpow_le_rpow hpos_r hle (show (0 : ℝ) ≤ 3 by norm_num)
    linarith
  have hmul : (2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) *
        (((1 : ℝ) / 3) ^ ((2 : ℝ) / 3) * (1 - Phi (1 / 3))) ≤
      (2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) *
        sSup {v : ℝ | ∃ t ∈ Set.Ioo (0 : ℝ) tStar, v = t ^ ((2 : ℝ) / 3) * (1 - Phi t)} :=
    mul_le_mul_of_nonneg_left hle_sup (le_of_lt hC_pos)
  linarith

theorem alphaStar_gt_one_fifth : (1 : ℝ) / 5 < alphaStar := by
  linarith [alphaStar_gt_211_div_1000]

theorem exists_t_lt_alphaStar {r : ℝ} (_hr0 : 0 < r) (hr : r < alphaStar) :
    ∃ t ∈ Set.Ioo (0 : ℝ) tStar,
      r < (2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) * (t ^ ((2 : ℝ) / 3) * (1 - Phi t)) := by
  unfold alphaStar at hr
  set C := (2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3)
  have hC : 0 < C := by positivity
  have hne : ({v : ℝ | ∃ t ∈ Set.Ioo (0 : ℝ) tStar, v = t ^ ((2 : ℝ) / 3) * (1 - Phi t)}).Nonempty :=
    ⟨_, 1 / 3, ⟨by norm_num, lt_trans (by norm_num) tStar_gt_31_div_50⟩, rfl⟩
  have hrC : r / C < sSup {v : ℝ | ∃ t ∈ Set.Ioo (0 : ℝ) tStar, v = t ^ ((2 : ℝ) / 3) * (1 - Phi t)} := by
    rw [div_lt_iff₀ hC]
    linarith
  obtain ⟨v, ⟨t, ht, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne hrC
  refine ⟨t, ht, ?_⟩
  rw [div_lt_iff₀ hC] at hv
  linarith

theorem twoD_positivity_threshold_lt_five :
    (Real.sqrt 2 + 1) * Real.exp (Real.sqrt 2) / 2 < 5 := by
  have hsq2 : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hhalf : Real.exp (1415 / 2000) < 203 / 100 := by
    have hb := exp_le_of_half_bound (x := 1415 / 2000) (by norm_num) (by norm_num)
    have hnum : (∑ k ∈ Finset.range 6, ((1415 : ℝ) / 2000) ^ k / (Nat.factorial k : ℝ)) +
        ((1415 : ℝ) / 2000) ^ 6 * ((6 + 1 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) < 203 / 100 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hexp : Real.exp (Real.sqrt 2) < (203 / 100) ^ 2 := by
    have h1 : Real.exp (Real.sqrt 2) < Real.exp (1415 / 1000) := Real.exp_lt_exp.mpr hsq2
    have h2 : Real.exp (1415 / 1000) = Real.exp (1415 / 2000) * Real.exp (1415 / 2000) := by
      rw [← Real.exp_add]
      norm_num
    have hpos : 0 < Real.exp (1415 / 2000) := Real.exp_pos _
    nlinarith
  have hpos : 0 < Real.exp (Real.sqrt 2) := Real.exp_pos _
  have hsq2_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

end BertschFermiGas
