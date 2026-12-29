-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Comparison Statements — Finite-Lattice Stability and Variational Optimality (Version 1)

Unconditional Mathlib-only comparison statements (zero external structures) covering
Theorem 1.6 and the finite-lattice energy stability steps of Propositions 2.1 and 2.2
from version 1 of *Strongly Polarized Unitary Fermi Gases Keep Their Full Fermi Pressure,
and the Bertsch Parameter Exceeds 1/5*:

* `theorem_1_6` — Theorem 1.6: for `N ≥ 1` and nonempty bounded open `Λ ⊂ ℝ³`, global
  variational optimality, attainment, and a.e. uniqueness of `h^*(p) = min(|p|², κ_*²)`
  for `BLYFunctional3` over all Borel-measurable admissible pairs `(h_↑, η_↑)`, `(h_↓, η_↓)`
  and positive shifts `λ_↑, λ_↓ > 0` obeying `(1/2)(J₃[h_↑, λ_↑] + J₃[h_↓, λ_↓]) ≥ 0`.
* `proposition_2_1` — Finite-lattice step of Proposition 2.1 (Eq. (2.6)): finite-lattice
  `(N+1)+(N+1)` energy stability for real symmetric positive semidefinite hopping `T`,
  shift `μ > 0`, resolvent `(T + μ I) G = I`, and `U ≥ 0` obeying `U G(x, x) ≤ 2` at every site.
* `proposition_2_2` — Finite-lattice step of Proposition 2.2: finite-lattice `(N+1)+(M+1)`
  species-dependent SVD decoupling energy stability for real symmetric positive semidefinite
  `T_↑, T_↓`, shifts `μ_↑, μ_↓ > 0`, resolvents `(T_σ + μ_σ I) G_σ = I` with diagonal bounds
  `g_↑, g_↓ > 0`, and sufficient geometric-mean coupling condition `0 ≤ U ≤ 2 / √(g_↑ g_↓)`.

The infinite-lattice `a ℤ^d` large-torus and general-`h` passages of Propositions 2.1–2.2,
the continuum STM theorems, and Remark 4.3 are outside this minimal comparison copy
(Lemma 4.2, Proposition 5.1, and Lemma 5.2 are proved in the library and are not compared
as standalone targets; the proof of Theorem 1.6 uses Proposition 5.1, Lemma 5.2, and parts
(i) and (iii) of Lemma 4.2, but not part (ii)).
The three open proof placeholders in this file are intentional comparator targets; their
proofs are verified independently via `RegistrySolution`. All definitions below match
`BertschFermiGas/Defs.lean` verbatim in identical order.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped Matrix

namespace BertschFermiGas

/-! ### 1. Euclidean momentum spaces and universal constants -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two-dimensional Euclidean space `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The strictly increasing function `Φ(t) = 1/(3(1 - t²)) + (t/2) ln((1 + t)/(1 - t))`
on `[0, 1)` (Eq. (1.6)). -/
def Phi (t : ℝ) : ℝ :=
  1 / (3 * (1 - t ^ 2)) + (t / 2) * Real.log ((1 + t) / (1 - t))

/-- The unique root `t_* ∈ (0, 1)` of `Φ(t_*) = 1`, defined explicitly as a supremum. -/
def tStar : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ t < 1 ∧ Phi t ≤ 1}

/-- The principal branch `W : (0, ∞) → (0, ∞)` of the Lambert `W` function (`W(z) e^{W(z)} = z`),
defined explicitly as a supremum for `z > 0`. -/
def lambertW (z : ℝ) : ℝ :=
  sSup {w : ℝ | 0 ≤ w ∧ w * Real.exp w ≤ z}

/-- The universal 3D BEC positivity threshold `α_* = (2/π)(5/2)^{1/3} max_{t ∈ (0, t_*)} t^{2/3}(1 - Φ(t))`
(Eq. (4.10)). -/
def alphaStar : ℝ :=
  (2 / Real.pi) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 3) *
    sSup {v : ℝ | ∃ t ∈ Set.Ioo (0 : ℝ) tStar, v = t ^ ((2 : ℝ) / 3) * (1 - Phi t)}

/-! ### 2. Spin-resolved Fermi momenta and Thomas--Fermi energies (Eqs. (1.1), (1.4), (1.5)) -/

/-- 3D Fermi momentum `k_F = (6π² N / |Λ|)^{1/3}` (Eq. (1.4)). -/
def kF3 (N : ℕ) (vol : ℝ) : ℝ :=
  (6 * Real.pi ^ 2 * (N : ℝ) / vol) ^ ((1 : ℝ) / 3)

/-- 3D free Thomas--Fermi kinetic energy `E_free^TF(N, M; Λ) = (3/5)(N k_{F,↑}² + M k_{F,↓}²)`
(Eq. (1.4)). -/
def EfreeTF3 (N M : ℕ) (vol : ℝ) : ℝ :=
  (3 / 5) * ((N : ℝ) * kF3 N vol ^ 2 + (M : ℝ) * kF3 M vol ^ 2)

/-- 3D spin-balanced free Fermi gas energy density `e_free(ρ) = (3/5)(3π²)^{2/3} ρ^{5/3}`
(Eq. (1.1)). -/
def eFree3 (ρ : ℝ) : ℝ :=
  (3 / 5) * (3 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * ρ ^ ((5 : ℝ) / 3)

/-- 3D spin-resolved free thermodynamic energy density
`e_free(ρ_↑, ρ_↓) = (3/5)(6π²)^{2/3} (ρ_↑^{5/3} + ρ_↓^{5/3})` (Corollary 1.2). -/
def eFree3Spin (ρUp ρDown : ℝ) : ℝ :=
  (3 / 5) * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) *
    (ρUp ^ ((5 : ℝ) / 3) + ρDown ^ ((5 : ℝ) / 3))

/-- 2D Fermi momentum `k_F = (4π N / |Λ|)^{1/2}` (Eq. (1.5)). -/
def kF2 (N : ℕ) (vol : ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi * (N : ℝ) / vol)

/-- 2D free Thomas--Fermi kinetic energy `E_free^TF(N, M; Λ) = (1/2)(N k_{F,↑}² + M k_{F,↓}²)`
(Eq. (1.5)). -/
def EfreeTF2 (N M : ℕ) (vol : ℝ) : ℝ :=
  (1 / 2) * ((N : ℝ) * kF2 N vol ^ 2 + (M : ℝ) * kF2 M vol ^ 2)

/-! ### 3. Momentum-space splittings and Birman--Schwinger integrals (Eqs. (3.1), (3.8), (5.2)) -/

/-- Bounded Borel-measurable even momentum-space splitting in 3D satisfying the pointwise
bounds and symmetry of Eq. (3.1), with a supplied upper bound `η`:
`h(-p) = h(p)` and `0 ≤ h(p) ≤ min(|p|², η)` everywhere. -/
def BoundedSplitting3 (h : E3 → ℝ) (η : ℝ) : Prop :=
  Measurable h ∧ (∀ p : E3, h (-p) = h p) ∧ 0 ≤ η ∧
    (∀ p : E3, 0 ≤ h p ∧ h p ≤ ‖p‖ ^ 2 ∧ h p ≤ η)

/-- Borel-measurable 3D splitting without evenness (used in Proposition 5.1):
`0 ≤ h(q) ≤ min(|q|², η)` pointwise and `η - h ∈ L¹(ℝ³)` (which forces `η = ‖h‖_∞`). -/
def MeasurableSplitting3 (h : E3 → ℝ) (η : ℝ) : Prop :=
  Measurable h ∧ 0 ≤ η ∧
    (∀ p : E3, 0 ≤ h p ∧ h p ≤ ‖p‖ ^ 2 ∧ h p ≤ η) ∧
    Integrable (fun p : E3 => η - h p) volume

/-- Admissible 3D splitting for the Berezin--Li--Yau functional (Eq. (4.1), §5):
a bounded Borel-measurable even splitting with `η - h ∈ L¹(ℝ³)` (forcing `η = ‖h‖_∞`). -/
def AdmissibleSplitting3 (h : E3 → ℝ) (η : ℝ) : Prop :=
  BoundedSplitting3 h η ∧ Integrable (fun p : E3 => η - h p) volume

/-- Bounded Borel-measurable even momentum-space splitting in 2D satisfying the pointwise
bounds and symmetry of Eq. (3.1), with a supplied upper bound `η`. -/
def BoundedSplitting2 (h : E2 → ℝ) (η : ℝ) : Prop :=
  Measurable h ∧ (∀ p : E2, h (-p) = h p) ∧ 0 ≤ η ∧
    (∀ p : E2, 0 ≤ h p ∧ h p ≤ ‖p‖ ^ 2 ∧ h p ≤ η)

/-- Admissible 2D splitting with `η - h ∈ L¹(ℝ²)`. -/
def AdmissibleSplitting2 (h : E2 → ℝ) (η : ℝ) : Prop :=
  BoundedSplitting2 h η ∧ Integrable (fun p : E2 => η - h p) volume

/-- Piecewise-flat threshold cutoff `h_κ(p) = min(|p|², κ²)` in 3D. -/
def cutoff3 (κ : ℝ) (p : E3) : ℝ :=
  min (‖p‖ ^ 2) (κ ^ 2)

/-- Piecewise-flat threshold cutoff `h_κ(p) = min(|p|², κ²)` in 2D. -/
def cutoff2 (κ : ℝ) (p : E2) : ℝ :=
  min (‖p‖ ^ 2) (κ ^ 2)

/-- Flat-bottomed cutoff `h_c(q) = min(η, max(|q|² - c, 0))` in 3D (Proposition 5.1, Eq. (5.5)). -/
def flatBottomCutoff3 (η c : ℝ) (q : E3) : ℝ :=
  min η (max (‖q‖ ^ 2 - c) 0)

/-- General 3D Birman--Schwinger integral `J₃[h, λ]` (Eq. (3.8)). -/
def J3Gen (h : E3 → ℝ) (lam : ℝ) : ℝ :=
  (1 / 2) * (1 / (2 * Real.pi) ^ 3) *
    (∫ p : E3, (1 / ‖p‖ ^ 2 - 1 / (‖p‖ ^ 2 - h p + lam)))

/-- 3D Birman--Schwinger integral `J₃(κ, λ)` for the threshold cutoff `min(|p|², κ²)` (Lemma 4.2). -/
def J3 (κ lam : ℝ) : ℝ :=
  J3Gen (cutoff3 κ) lam

/-- General 2D Birman--Schwinger integral `J₂[h, λ]` with reference scale `B > 0` (Eq. (3.8)). -/
def J2Gen (B : ℝ) (h : E2 → ℝ) (lam : ℝ) : ℝ :=
  (1 / 2) * (1 / (2 * Real.pi) ^ 2) *
    (∫ p : E2, (1 / (‖p‖ ^ 2 + B / 2) - 1 / (‖p‖ ^ 2 - h p + lam)))

/-- 2D Birman--Schwinger integral `J₂(κ, λ)` for the threshold cutoff `min(|p|², κ²)`. -/
def J2 (B κ lam : ℝ) : ℝ :=
  J2Gen B (cutoff2 κ) lam

/-- The 3D Berezin--Li--Yau energy lower bound functional for a species-dependent pair
`(h_↑, η_↑, λ_↑; h_↓, η_↓, λ_↓)` (Eqs. (4.1), (5.2)). -/
def BLYFunctional3 (N M : ℕ) (vol : ℝ)
    (hUp hDown : E3 → ℝ) (ηUp ηDown lamUp lamDown : ℝ) : ℝ :=
  (N : ℝ) * (ηUp - lamUp) + (M : ℝ) * (ηDown - lamDown) -
    vol * ((1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (ηUp - hUp p)) +
           (1 / (2 * Real.pi) ^ 3) * (∫ p : E3, (ηDown - hDown p)))

/-- Rescaled 3D integral `I(h, η) = ∫_{ℝ³} (η - h(q)) dq / (2π)³` (Eq. (5.3)). -/
def optI (h : E3 → ℝ) (η : ℝ) : ℝ :=
  (1 / (2 * Real.pi) ^ 3) * (∫ q : E3, (η - h q))

/-- Rescaled 3D Birman--Schwinger constraint `G(h) = -2 J₃[h, 1]` (Eq. (5.3)). -/
def optG (h : E3 → ℝ) : ℝ :=
  -2 * J3Gen h 1

/-- Scale-invariant Berezin--Li--Yau ratio `Ξ(h, η) = (η - 1)^{5/3} / (15π² I(h, η))^{2/3}`
(Eq. (5.4)). -/
def optXi (h : E3 → ℝ) (η : ℝ) : ℝ :=
  (η - 1) ^ ((5 : ℝ) / 3) / (15 * Real.pi ^ 2 * optI h η) ^ ((2 : ℝ) / 3)

/-- Dimensionless 1D correction `Δ(s, t)` in Eq. (5.7). For `η > 1`, `c ≥ 0`,
`κ = √(η + c)`, `s = c / (η + c)`, and `t = √((η - 1) / (η + c))`, it satisfies
`G(h_c) = (κ / (2π²))(Φ(t) - 1 + Δ(s, t))` (proved in `optG_flatBottomCutoff3_eq`). -/
def optDelta (s t : ℝ) : ℝ :=
  ∫ u in Set.Ioc (0 : ℝ) (Real.sqrt s),
    u ^ 2 * (s - u ^ 2) / ((1 - t ^ 2) * (1 - t ^ 2 - s + u ^ 2))

/-! ### 4. Finite-lattice Fock-space operators (§2) -/

/-- `N`-fermion occupation basis on a finite lattice `S`: subsets `A ⊆ S` of cardinality `N`. -/
abbrev FockBasis (S : Type*) (N : ℕ) := {A : Finset S // A.card = N}

/-- Jordan--Wigner sign `(-1)^{|{y ∈ A : y < x}|}` for ordering fermionic operators on `S`. -/
def jwSign {S : Type*} [LinearOrder S] (A : Finset S) (x : S) : ℂ :=
  (-1 : ℂ) ^ (A.filter (fun y => y < x)).card

/-- Fermionic annihilation matrix `c_x : ⋀^{N+1} ℂ^S → ⋀^N ℂ^S`. -/
def fermionAnn {S : Type*} [Fintype S] [LinearOrder S] {N : ℕ} (x : S) :
    Matrix (FockBasis S N) (FockBasis S (N + 1)) ℂ :=
  fun B A => if x ∈ A.1 ∧ A.1.erase x = B.1 then jwSign A.1 x else 0

/-- Fermionic creation matrix `c_x† = (c_x)ᴴ : ⋀^N ℂ^S → ⋀^{N+1} ℂ^S`. -/
def fermionCre {S : Type*} [Fintype S] [LinearOrder S] {N : ℕ} (x : S) :
    Matrix (FockBasis S (N + 1)) (FockBasis S N) ℂ :=
  (fermionAnn x)ᴴ

/-- Fermionic site occupation operator `L_x = n_x = c_x† c_x` on `⋀^N ℂ^S` (diagonal 0-1 matrix). -/
def numOp {S : Type*} [DecidableEq S] (N : ℕ) (x : S) :
    Matrix (FockBasis S N) (FockBasis S N) ℂ :=
  Matrix.diagonal (fun A => if x ∈ A.1 then (1 : ℂ) else 0)

/-- Second quantization `K_{N+1}(T) = ∑_{x,y} T_{xy} c_x† c_y` of a one-body hopping matrix `T`
on `⋀^{N+1} ℂ^S`. -/
def secondQuantHop {S : Type*} [Fintype S] [LinearOrder S] (N : ℕ) (T : Matrix S S ℝ) :
    Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ :=
  ∑ x : S, ∑ y : S, (T x y : ℂ) • (fermionCre x * fermionAnn y)

/-- Finite-lattice `(N+1) + (M+1)` attractive Hubbard energy functional
`E_{N+1, M+1, U}(W) = Re Tr(K_{N+1}^↑ W W†) + Re Tr(K_{M+1}^↓ W† W) - U ∑_x Re Tr(W† L_x W L_x)`
for the coefficient matrix `W` of a vector in `⋀^{N+1} ℂ^S ⊗ ⋀^{M+1} ℂ^S`
(agreeing with the unprojected real-valued trace expression when `TUp` and `TDown` are
symmetric; finite-lattice step of Propositions 2.1 and 2.2, Eq. (2.6)). -/
def latticeEnergy {S : Type*} [Fintype S] [LinearOrder S] {N M : ℕ}
    (TUp TDown : Matrix S S ℝ) (U : ℝ)
    (W : Matrix (FockBasis S (N + 1)) (FockBasis S (M + 1)) ℂ) : ℝ :=
  (secondQuantHop N TUp * W * Wᴴ).trace.re +
    (secondQuantHop M TDown * Wᴴ * W).trace.re -
    U * ∑ x : S, (Wᴴ * numOp (N + 1) x * W * numOp (M + 1) x).trace.re

end BertschFermiGas

namespace BertschFermiGas.Paper

/-- **Theorem 1.6 (Global Variational Optimality and A.E. Uniqueness of the Cutoff Splitting,
    Version 1).**
    Unconditional (zero external structures, zero assumed steps of the paper).
    Hypotheses: `N ≥ 1`, nonempty bounded open `Λ ⊂ ℝ³`; universally quantified over
    Borel-measurable admissible pairs `(h_↑, η_↑)`, `(h_↓, η_↓)` and positive species
    shifts `λ_↑, λ_↓ > 0` satisfying `(1/2)(J₃[h_↑, λ_↑] + J₃[h_↓, λ_↓]) ≥ 0`.
    Conclusions:
    * Attainment: `h^*(p) = min(|p|², κ_*²)` with `κ_* = t_*^{2/3} k_F(N, |Λ|)` and
      `λ_* = (1 - t_*²) κ_*² > 0` is admissible, saturates the unitary constraint, and
      attains `BLYFunctional3 N N |Λ| h^* h^* κ_*² κ_*² λ_* λ_* = t_*^{10/3} E_free^TF(N, N; Λ)`.
    * Global optimality and uniqueness: `BLYFunctional3` is bounded above by
      `t_*^{10/3} E_free^TF(N, N; Λ)`, with equality if and only if `h_↑ =ᵐ h^*`,
      `h_↓ =ᵐ h^*`, `η_↑ = η_↓ = κ_*²`, and `λ_↑ = λ_↓ = λ_*`.
    Scope note: proves the exact variational ceiling of `BLYFunctional3`; that this
    functional bounds the continuum STM ground-state energy (Theorem 3.3, Lemma 4.1)
    is outside this minimal copy. -/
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
  sorry

/-- **Finite-Lattice Step of Proposition 2.1 (Eq. (2.6), Version 1).**
    Unconditional (zero external structures). Formalizes the finite-lattice energy stability
    step Eq. (2.6) used in Step 1 of the proof of Proposition 2.1; the infinite-lattice `a ℤ^d`
    large-torus and general-`h` passages are outside this statement.
    Hypotheses: finite linearly ordered site set `S`, `N : ℕ`, real symmetric positive
    semidefinite hopping matrix `T`, shift `μ > 0`, resolvent `G` solving `(T + μ I) G = I`,
    coupling `U ≥ 0` obeying `U * G x x ≤ 2` for every site `x ∈ S`, and the coefficient
    matrix `W` of a vector in `⋀^{N+1} ℂ^S ⊗ ⋀^{N+1} ℂ^S`.
    Conclusion: `-2(N+1) μ Tr(W† W) ≤ E_{N+1, N+1, U}(W)`. -/
theorem proposition_2_1 {S : Type*} [Fintype S] [LinearOrder S] (N : ℕ)
    (T G : Matrix S S ℝ) (μ U : ℝ)
    (hTsym : T.IsSymm) (hTpsd : T.PosSemidef) (hμ : 0 < μ)
    (hG : (T + μ • (1 : Matrix S S ℝ)) * G = 1)
    (hU0 : 0 ≤ U) (hUG : ∀ x : S, U * G x x ≤ 2)
    (W : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ) :
    -(2 * ((N + 1 : ℕ) : ℝ) * μ) * (Wᴴ * W).trace.re ≤ latticeEnergy T T U W := by
  sorry

/-- **Finite-Lattice Step of Proposition 2.2 (Version 1).**
    Unconditional (zero external structures). Formalizes the finite-lattice species-dependent
    SVD decoupling energy stability step in the proof of Proposition 2.2; the infinite-lattice
    `a ℤ^d` large-torus and general-`h` passages are outside this statement.
    Hypotheses: finite linearly ordered site set `S`, `N, M : ℕ`, real symmetric positive
    semidefinite hopping matrices `T_↑, T_↓`, shifts `μ_↑, μ_↓ > 0`, resolvents `G_↑, G_↓`,
    positive diagonal resolvent bounds `G_σ(x, x) ≤ g_σ`, sufficient geometric-mean coupling
    condition `0 ≤ U ≤ 2 / √(g_↑ g_↓)`, and the coefficient matrix `W` of a vector in
    `⋀^{N+1} ℂ^S ⊗ ⋀^{M+1} ℂ^S`.
    Conclusion: `-((N+1) μ_↑ + (M+1) μ_↓) Tr(W† W) ≤ E_{N+1, M+1, U}(W)`. -/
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
      latticeEnergy TUp TDown U W := by
  sorry

end BertschFermiGas.Paper
