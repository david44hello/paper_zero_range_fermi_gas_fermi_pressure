-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BertschFermiGas.Defs
public import BertschFermiGas.Inputs.Witness
public import BertschFermiGas.Proofs.PhiAndTStar
public import BertschFermiGas.Proofs.RadialIntegrals
public import BertschFermiGas.Proofs.LatticeStability
public import BertschFermiGas.Proofs.ContinuumMaster
public import BertschFermiGas.Proofs.MainBounds
public import BertschFermiGas.Proofs.Optimality

/-!
# Paper Statements — Zero-Range Attractive Fermi Gas (Version 1)

Maps every numbered main theorem, corollary, proposition, lemma, and remark of
*Strongly Polarized Unitary Fermi Gases Keep Their Full Fermi Pressure, and the
Bertsch Parameter Exceeds 1/5* (version 1) to its machine-checked proof.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Matrix

namespace BertschFermiGas.Paper

/-- Theorem 1.1: 3D unitary Fermi gas finite-volume lower bound and strict `> 1/5` inequality,
together with uniqueness of `t_* ∈ (0, 1)` solving `Φ(t_*) = 1`. -/
theorem theorem_1_1 (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty) :
    (∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ Phi t = 1) ∧
      tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) ≤ dirichletEnergy3 S Λ N M 0 ∧
      (1 / 5 : ℝ) * EfreeTF3 N M (volume.real Λ) <
        tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) :=
  ⟨existsUnique_Phi_eq_one, (thm_bertsch S hN hM hopen hbd hne).1,
    (thm_bertsch S hN hM hopen hbd hne).2⟩

/-- Corollary 1.2: 3D unitary thermodynamic energy-density lower bound and Bertsch parameter
bound `ξ_B ≥ t_*^{10/3} > 1/5`. -/
theorem corollary_1_2 (S : STMSystem3D) (T : ThermodynamicLimit3D S) :
    (∀ {ρUp ρDown : ℝ}, 0 < ρUp → 0 < ρDown →
      tStar ^ ((10 : ℝ) / 3) * eFree3Spin ρUp ρDown ≤ T.E0 ρUp ρDown) ∧
    (∀ {ρ : ℝ}, 0 < ρ →
      tStar ^ ((10 : ℝ) / 3) ≤ T.E0 (ρ / 2) (ρ / 2) / eFree3 ρ ∧
      (1 / 5 : ℝ) < tStar ^ ((10 : ℝ) / 3)) := by
  refine ⟨?_, ?_⟩
  · intro ρUp ρDown hUp hDown
    exact cor_bertsch_td S T hUp hDown
  · intro ρ hρ
    exact cor_bertsch_parameter S T hρ

/-- Theorem 1.3(a): Explicit uniform strongly polarized 3D unitary bound (Eq. (1.8), `C₁ = 1`)
and uniform `liminf ≥ 1` across all nonempty bounded open `Λ ⊂ ℝ³`. -/
theorem theorem_1_3_uniform (S : STMSystem3D) :
    (∀ {Λ : Set E3}, IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
      ∀ {N M : ℕ}, 1 ≤ M → M ≤ N →
        (1 - (5 / (9 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * ((M : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 3) -
            ((M : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3) * Real.log (2 + (N : ℝ) / (M : ℝ))) *
          EfreeTF3 N M (volume.real Λ) ≤ dirichletEnergy3 S Λ N M 0) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {Λ : Set E3}, IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
        ∀ {N M : ℕ}, 1 ≤ M → M ≤ N → (M : ℝ) / (N : ℝ) < δ →
          1 - ε ≤ dirichletEnergy3 S Λ N M 0 / EfreeTF3 N M (volume.real Λ)) := by
  refine ⟨?_, ?_⟩
  · intro Λ hopen hbd hne N M hM hMN
    exact thm_polarized_bound S hM hMN hopen hbd hne
  · intro ε hε
    exact thm_polarized_uniform_liminf S hε

/-- Theorem 1.3(b): Fixed-domain limit `= 1` as `M / N → 0` for each fixed nonempty bounded
open `Λ ⊂ ℝ³` obeying Weyl's asymptotic law. -/
theorem theorem_1_3_fixed_domain (S : STMSystem3D)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    (W : WeylUpperLimit3D S Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {N M : ℕ}, 1 ≤ M → M ≤ N → (M : ℝ) / (N : ℝ) < δ →
        |dirichletEnergy3 S Λ N M 0 / EfreeTF3 N M (volume.real Λ) - 1| < ε :=
  thm_polarized_fixed_domain_limit S hopen hbd hne W hε

/-- Theorem 1.3(c): Thermodynamic limit `= 1` as `ρ_↓ / ρ_↑ → 0`. -/
theorem theorem_1_3_td (S : STMSystem3D) (T : ThermodynamicLimit3D S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {ρUp ρDown : ℝ}, 0 < ρUp → 0 < ρDown → ρDown / ρUp < δ →
        |T.E0 ρUp ρDown / eFree3Spin ρUp ρDown - 1| < ε :=
  thm_polarized_td_limit S T hε

/-- Theorem 1.4(i): Master parametric 3D BCS--BEC crossover lower bound for arbitrary `α ∈ ℝ`. -/
theorem theorem_1_4_i (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    {κUp κDown lamUp lamDown : ℝ} (hκUp : 0 ≤ κUp) (hκDown : 0 ≤ κDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hBS : α / (8 * Real.pi) ≤ (1 / 2) * (J3 κUp lamUp + J3 κDown lamDown)) :
    (N : ℝ) * (κUp ^ 2 - lamUp) + (M : ℝ) * (κDown ^ 2 - lamDown) -
        (volume.real Λ / (15 * Real.pi ^ 2)) * (κUp ^ 5 + κDown ^ 5) ≤
      dirichletEnergy3 S Λ N M α :=
  thm_crossover_parametric S hN hM α hopen hbd hne hκUp hκDown hlamUp hlamDown hBS

/-- Theorem 1.4(ii): Weak-coupling BCS lower bound with explicit Huang--Yang linear term
`-10/(9π) k_F |a_s|` and logarithmic remainder (both spin-resolved Eq. (4.9) and balanced). -/
theorem theorem_1_4_ii (S : STMSystem3D) :
    (∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ {α : ℝ}, α < 0 →
      ∀ {Λ : Set E3}, IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
      kF3 N (volume.real Λ) / (-α) ≤ 1 / 4 → kF3 M (volume.real Λ) / (-α) ≤ 1 / 4 →
      let aAbs := 1 / (-α)
      let gUp := kF3 N (volume.real Λ) * aAbs
      let gDown := kF3 M (volume.real Λ) * aAbs
      (1 - (10 / (9 * Real.pi)) * gUp -
          (20 / (9 * Real.pi ^ 2)) * gUp ^ 2 * Real.log (6 * Real.pi / gUp)) *
          EfreeTF3 N 0 (volume.real Λ) +
        (1 - (10 / (9 * Real.pi)) * gDown -
          (20 / (9 * Real.pi ^ 2)) * gDown ^ 2 * Real.log (6 * Real.pi / gDown)) *
          EfreeTF3 0 M (volume.real Λ) ≤ dirichletEnergy3 S Λ N M α) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ {α : ℝ}, α < 0 →
      ∀ {Λ : Set E3}, IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
      kF3 N (volume.real Λ) / (-α) ≤ 1 / 4 →
      let γ := kF3 N (volume.real Λ) / (-α)
      1 - (10 / (9 * Real.pi)) * γ -
          (20 / (9 * Real.pi ^ 2)) * γ ^ 2 * Real.log (6 * Real.pi / γ) ≤
        dirichletEnergy3 S Λ N N α / EfreeTF3 N N (volume.real Λ)) := by
  refine ⟨?_, ?_⟩
  · intro N M hN hM α hα Λ hopen hbd hne hU hD
    exact thm_crossover_bcs_explicit S hN hM hα hopen hbd hne hU hD
  · intro N hN α hα Λ hopen hbd hne hS
    exact thm_crossover_bcs_balanced S hN hα hopen hbd hne hS

/-- Theorem 1.4(iii): Explicit BEC positivity window (`α_* > 211/1000 > 1/5`), global Pauli
superstability (Eq. (4.11)), and balanced high-density `t_*^{10/3} - o(1)` limit. -/
theorem theorem_1_4_iii (S : STMSystem3D) :
    ((211 : ℝ) / 1000 < alphaStar) ∧
    (∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M →
      ∀ {Λ : Set E3}, IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
      ∀ {α : ℝ}, 0 ≤ α →
      α < alphaStar * min (kF3 N (volume.real Λ)) (kF3 M (volume.real Λ)) →
      0 < dirichletEnergy3 S Λ N M α) ∧
    (∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M →
      ∀ {Λ : Set E3}, IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
      ∀ {α : ℝ}, 0 ≤ α →
      tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) -
          2 * α * tStar ^ ((2 : ℝ) / 3) * Real.sqrt (1 - tStar ^ 2) *
            ((N : ℝ) * kF3 N (volume.real Λ) + (M : ℝ) * kF3 M (volume.real Λ)) -
          ((N : ℝ) + (M : ℝ)) * α ^ 2 ≤ dirichletEnergy3 S Λ N M α) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {Λ : Set E3}, IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
        ∀ {N : ℕ}, 1 ≤ N → ∀ {α : ℝ}, 0 ≤ α → α / kF3 N (volume.real Λ) < δ →
          tStar ^ ((10 : ℝ) / 3) - ε ≤
            dirichletEnergy3 S Λ N N α / EfreeTF3 N N (volume.real Λ)) := by
  refine ⟨alphaStar_gt_211_div_1000, ?_, ?_, ?_⟩
  · intro N M hN hM Λ hopen hbd hne α hα0 hα
    exact thm_crossover_bec_window S hN hM hopen hbd hne hα0 hα
  · intro N M hN hM Λ hopen hbd hne α hα
    exact thm_crossover_superstability S hN hM hopen hbd hne hα
  · intro ε hε
    exact thm_crossover_bec_high_density S hε

/-- Theorem 1.5(i): Exact 2D finite-volume parametric bound with averaged logarithmic constraint. -/
theorem theorem_1_5_i {B : ℝ} (S : STMSystem2D B) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {Λ : Set E2} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    {κUp κDown lamUp lamDown : ℝ} (hκUp : 0 ≤ κUp) (hκDown : 0 ≤ κDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hCond : 0 ≤ (1 / 2) *
      (Real.log (2 * lamUp / (B * Real.exp α)) - κUp ^ 2 / lamUp +
       Real.log (2 * lamDown / (B * Real.exp α)) - κDown ^ 2 / lamDown)) :
    (N : ℝ) * (κUp ^ 2 - lamUp) + (M : ℝ) * (κDown ^ 2 - lamDown) -
        (volume.real Λ / (8 * Real.pi)) * (κUp ^ 4 + κDown ^ 4) ≤
      dirichletEnergy2 S Λ N M α :=
  thm_2d_parametric S hN hM α hopen hbd hne hκUp hκDown hlamUp hlamDown hCond

/-- Theorem 1.5(ii): Complete 2D Lambert `W` lower bound (Eq. (1.10)), high-density
`1 - 2 / (ln D - ln ln D)` bound for `D ≥ e` with asymptotic constant `2 + o(1)`,
Lambert `e²` positivity threshold, and sharpened Remark 4.4 threshold `(√2 + 1) e^{√2} / 2 < 5`. -/
theorem theorem_1_5_ii {B : ℝ} (S : STMSystem2D B) :
    (∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ (α : ℝ) {Λ : Set E2},
      IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
      let Eb := B * Real.exp α
      (1 - 2 / lambertW (2 * kF2 N (volume.real Λ) ^ 2 / Eb)) *
          ((1 / 2 : ℝ) * (N : ℝ) * kF2 N (volume.real Λ) ^ 2) +
        (1 - 2 / lambertW (2 * kF2 M (volume.real Λ) ^ 2 / Eb)) *
          ((1 / 2 : ℝ) * (M : ℝ) * kF2 M (volume.real Λ) ^ 2) ≤
        dirichletEnergy2 S Λ N M α) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ (α : ℝ) {Λ : Set E2},
      IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
      Real.exp 1 ≤ 2 * kF2 N (volume.real Λ) ^ 2 / (B * Real.exp α) →
      let D := 2 * kF2 N (volume.real Λ) ^ 2 / (B * Real.exp α)
      1 - 2 / (Real.log D - Real.log (Real.log D)) ≤
        dirichletEnergy2 S Λ N N α / EfreeTF2 N N (volume.real Λ)) ∧
    Tendsto (fun D : ℝ => (2 / (Real.log D - Real.log (Real.log D))) * Real.log D)
      atTop (𝓝 (2 : ℝ)) ∧
    (∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ (α : ℝ) {Λ : Set E2},
      IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
      Real.exp 2 < kF2 N (volume.real Λ) ^ 2 / (B * Real.exp α) →
      Real.exp 2 < kF2 M (volume.real Λ) ^ 2 / (B * Real.exp α) →
      0 < dirichletEnergy2 S Λ N M α) ∧
    ((Real.sqrt 2 + 1) * Real.exp (Real.sqrt 2) / 2 < 5 ∧
      ∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ (α : ℝ) {Λ : Set E2},
        IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
        (Real.sqrt 2 + 1) * Real.exp (Real.sqrt 2) / 2 <
          kF2 N (volume.real Λ) ^ 2 / (B * Real.exp α) →
        (Real.sqrt 2 + 1) * Real.exp (Real.sqrt 2) / 2 <
          kF2 M (volume.real Λ) ^ 2 / (B * Real.exp α) →
        0 < dirichletEnergy2 S Λ N M α) := by
  refine ⟨?_, ?_, thm_2d_high_density_asymp, ?_, ⟨twoD_positivity_threshold_lt_five, ?_⟩⟩
  · intro N M hN hM α Λ hopen hbd hne
    exact thm_2d_lambert S hN hM α hopen hbd hne
  · intro N hN α Λ hopen hbd hne hD
    exact thm_2d_high_density S hN α hopen hbd hne hD
  · intro N M hN hM α Λ hopen hbd hne hU hD
    exact thm_2d_lambert_positivity S hN hM α hopen hbd hne hU hD
  · intro N M hN hM α Λ hopen hbd hne hU hD
    exact rem_2d_positivity_threshold S hN hM α hopen hbd hne hU hD

/-- Theorem 1.6: Global variational optimality, attainment, and a.e. uniqueness over all admissible
species-dependent pairs `(h_↑, η_↑, λ_↑; h_↓, η_↓, λ_↓)` obeying the averaged unitary
Birman--Schwinger constraint `(1/2)(J₃[h_↑, λ_↑] + J₃[h_↓, λ_↓]) ≥ 0`. -/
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

/-- Theorem 3.3 (3D): Master STM lower bound for modified dispersions on `D(F_α)`. -/
theorem theorem_3_3_3d (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {hUp hDown : E3 → ℝ} {ηUp ηDown lamUp lamDown : ℝ}
    (hhUp : BoundedSplitting3 hUp ηUp) (hhDown : BoundedSplitting3 hDown ηDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hBS : α / (8 * Real.pi) ≤ (1 / 2) * (J3Gen hUp lamUp + J3Gen hDown lamDown))
    (ψ : S.State N M) :
    h1Exp3 S hUp hDown ψ - ((N : ℝ) * lamUp + (M : ℝ) * lamDown) * S.normSq ψ ≤
      S.stmForm α ψ :=
  thm_master_3d S hN hM α hhUp hhDown hlamUp hlamDown hBS ψ

/-- Theorem 3.3 (2D): Master STM lower bound for modified dispersions on `D(F_α)`. -/
theorem theorem_3_3_2d {B : ℝ} (S : STMSystem2D B) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {hUp hDown : E2 → ℝ} {ηUp ηDown lamUp lamDown : ℝ}
    (hhUp : BoundedSplitting2 hUp ηUp) (hhDown : BoundedSplitting2 hDown ηDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hBS : α / (8 * Real.pi) ≤ (1 / 2) * (J2Gen B hUp lamUp + J2Gen B hDown lamDown))
    (ψ : S.State N M) :
    h1Exp2 S hUp hDown ψ - ((N : ℝ) * lamUp + (M : ℝ) * lamDown) * S.normSq ψ ≤
      S.stmForm α ψ :=
  thm_master_2d S hN hM α hhUp hhDown hlamUp hlamDown hBS ψ

/-- Proposition 2.1: Finite-lattice `(N+1)+(N+1)` modified spin-reflection positivity. -/
theorem proposition_2_1 {S : Type*} [Fintype S] [LinearOrder S] (N : ℕ)
    (T G : Matrix S S ℝ) (μ U : ℝ)
    (hTsym : T.IsSymm) (hTpsd : T.PosSemidef) (hμ : 0 < μ)
    (hG : (T + μ • (1 : Matrix S S ℝ)) * G = 1)
    (hU0 : 0 ≤ U) (hUG : ∀ x : S, U * G x x ≤ 2)
    (W : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ) :
    -(2 * ((N + 1 : ℕ) : ℝ) * μ) * (Wᴴ * W).trace.re ≤ latticeEnergy T T U W :=
  prop_lattice_NN N T G μ U hTsym hTpsd hμ hG hU0 hUG W

/-- Proposition 2.2: Finite-lattice `(N+1)+(M+1)` species-dependent SVD decoupling stability. -/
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
