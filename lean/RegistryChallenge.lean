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
# Comparison Statements — Zero-Range Attractive Fermi Gas (Version 1)

All definitions below match `BertschFermiGas/Defs.lean` verbatim in identical order.
The seventeen open proof placeholders in `namespace BertschFermiGas.Paper` are intentional
comparator targets; their machine-checked proofs are verified via `RegistrySolution`.

Scope summary:
* **Unconditional (zero external structures):** `theorem_1_6` (Theorem 1.6), `lemma_4_2`
  (Lemma 4.2), `proposition_5_1_and_lemma_5_2` (Proposition 5.1 & Lemma 5.2), and the
  finite-lattice stability steps `proposition_2_1` (Eq. (2.6) of Proposition 2.1) and
  `proposition_2_2` (finite-torus step of Proposition 2.2). The infinite-lattice `a ℤ^d`
  large-torus and general-`h` passages of Propositions 2.1–2.2 are not formalized.
* **Conditional on typed interfaces (`STMSystem3D`, `STMSystem2D`, `ThermodynamicLimit3D`,
  `WeylUpperLimit3D`):** `theorem_1_1`, `corollary_1_2`, `theorem_1_3_uniform`,
  `theorem_1_3_fixed_domain`, `theorem_1_3_td`, `theorem_1_4_i`, `theorem_1_4_ii`,
  `theorem_1_4_iii`, `theorem_1_5_i`, `theorem_1_5_ii`, `theorem_3_3_3d`, and
  `theorem_3_3_2d`. These interfaces package cited inputs (Goto, arXiv:2612.22150v2,
  Eq. (1.3), Prop. 3.1, §4, Thm. 1.4; Weyl's asymptotic law) together with paper-proof
  inputs: (1) `stm_decomp` (Hilbert-space realization of Lemma 3.1's form-shift equations,
  compatible smooth-charge approximation from Theorem 3.3, multi-particle resolvent-difference
  convergence from Proposition 3.2, and finite-spacing Birman--Schwinger comparison with
  sampled charge norms from Theorem 3.3), (2) `momDensity_pauli` (application of Pauli
  exclusion and Plancherel to the normalized momentum densities, Lemma 4.1 proof), and
  (3) `WeylUpperLimit3D.exists_free_trial` (zero-charge free Dirichlet product trial state
  and its STM energy, Theorem 1.3(b) proof). Finite-volume lower bounds are formalized for
  nonempty bounded open `Λ ⊂ ℝ^d` (the §1.2 measurable-set remark is outside the formalization). -/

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

/-! ### 3. Momentum-space splittings and Birman--Schwinger integrals (Eqs. (3.1), (3.6), (5.2)) -/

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

/-- Dimensionless 1D correction `Δ(s, t)` in Eq. (5.7), satisfying
`G(h_c) = (κ / (2π²))(Φ(t) - 1 + Δ(s, t))`. -/
def optDelta (s t : ℝ) : ℝ :=
  ∫ u in Set.Ioc (0 : ℝ) (Real.sqrt s),
    u ^ 2 * (s - u ^ 2) / ((1 - t ^ 2) * (1 - t ^ 2 - s + u ^ 2))

/-! ### 4. Lattice dispersions, Brillouin zones, and finite-torus Fock-space operators (§§2–3) -/

/-- Discrete Laplacian symbol `E_a(p) = (2/a²) ∑_{ν=1}^3 (1 - cos(p_ν a))` in 3D (Eq. (2.1)). -/
def latticeDispersion3 (a : ℝ) (p : E3) : ℝ :=
  (2 / a ^ 2) * ∑ ν : Fin 3, (1 - Real.cos (p ν * a))

/-- Discrete Laplacian symbol `E_a(p) = (2/a²) ∑_{ν=1}^2 (1 - cos(p_ν a))` in 2D (Eq. (2.1)). -/
def latticeDispersion2 (a : ℝ) (p : E2) : ℝ :=
  (2 / a ^ 2) * ∑ ν : Fin 2, (1 - Real.cos (p ν * a))

/-- 3D Brillouin zone `B_a = (-π/a, π/a]³`. -/
def brillouinZone3 (a : ℝ) : Set E3 :=
  {p : E3 | ∀ ν : Fin 3, -Real.pi / a < p ν ∧ p ν ≤ Real.pi / a}

/-- 2D Brillouin zone `B_a = (-π/a, π/a]²`. -/
def brillouinZone2 (a : ℝ) : Set E2 :=
  {p : E2 | ∀ ν : Fin 2, -Real.pi / a < p ν ∧ p ν ≤ Real.pi / a}

/-- 3D modified lattice diagonal resolvent `Ĩ_{a,σ}(λ)` (Eq. (2.3), §3.2). -/
def latticeResDiag3 (a : ℝ) (h : E3 → ℝ) (lam : ℝ) : ℝ :=
  a ^ 3 * (1 / (2 * Real.pi) ^ 3) *
    ∫ p in brillouinZone3 a,
      1 / (latticeDispersion3 a p - min (h p) (latticeDispersion3 a p) + lam)

/-- 2D modified lattice diagonal resolvent `Ĩ_{a,σ}(λ)` (Eq. (2.3), §3.2). -/
def latticeResDiag2 (a : ℝ) (h : E2 → ℝ) (lam : ℝ) : ℝ :=
  a ^ 2 * (1 / (2 * Real.pi) ^ 2) *
    ∫ p in brillouinZone2 a,
      1 / (latticeDispersion2 a p - min (h p) (latticeDispersion2 a p) + lam)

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
`E_{N+1, M+1, U}(W) = Tr(K_{N+1}^↑ W W†) + Tr(K_{M+1}^↓ W† W) - U ∑_x Tr(W† L_x W L_x)`
for the coefficient matrix `W` of a vector in `⋀^{N+1} ℂ^S ⊗ ⋀^{M+1} ℂ^S`
(finite-lattice step of Propositions 2.1 and 2.2, Eq. (2.6)). -/
def latticeEnergy {S : Type*} [Fintype S] [LinearOrder S] {N M : ℕ}
    (TUp TDown : Matrix S S ℝ) (U : ℝ)
    (W : Matrix (FockBasis S (N + 1)) (FockBasis S (M + 1)) ℂ) : ℝ :=
  (secondQuantHop N TUp * W * Wᴴ).trace.re +
    (secondQuantHop M TDown * Wᴴ * W).trace.re -
    U * ∑ x : S, (Wᴴ * numOp (N + 1) x * W * numOp (M + 1) x).trace.re

/-! ### 5. Interfaces: Goto (2026) STM form, Pauli--Plancherel 1-RDM densities, Weyl's law -/

/-- Typed interface for the 3D Skornyakov--Ter-Martirosyan (STM) quadratic form
(Goto, arXiv:2612.22150v2, Eq. (1.3) and Prop. 3.1) and the Pauli--Plancherel one-particle
momentum densities (`momDensityUp`, `momDensityDown`; Lieb--Seiringer §3.1; Berezin 1972;
Li--Yau 1983). -/
structure STMSystem3D where
  State : ℕ → ℕ → Type
  normSq : ∀ {N M : ℕ}, State N M → ℝ
  normSq_nonneg : ∀ {N M : ℕ} (ψ : State N M), 0 ≤ normSq ψ
  supportedIn : ∀ {N M : ℕ}, Set E3 → State N M → Prop
  exists_normalized : ∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ {Λ : Set E3},
    IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
    ∃ ψ : State N M, supportedIn Λ ψ ∧ normSq ψ = 1
  stmForm : ∀ {N M : ℕ}, ℝ → State N M → ℝ
  regOrig : ∀ {N M : ℕ}, State N M → ℝ → ℝ
  chargeForm : ∀ {N M : ℕ}, State N M → ℝ → ℝ
  chargeSq : ∀ {N M : ℕ}, State N M → ℝ
  chargeSq_nonneg : ∀ {N M : ℕ} (ψ : State N M), 0 ≤ chargeSq ψ
  stmForm_eq : ∀ {N M : ℕ} (α : ℝ) (ψ : State N M) {μ : ℝ}, 0 < μ →
    stmForm α ψ =
      regOrig ψ μ - μ * normSq ψ + chargeForm ψ μ - (α / (8 * Real.pi)) * chargeSq ψ
  momDensityUp : ∀ {N M : ℕ}, State N M → E3 → ℝ
  momDensityDown : ∀ {N M : ℕ}, State N M → E3 → ℝ
  momDensity_basic : ∀ {N M : ℕ} (ψ : State N M),
    Measurable (momDensityUp ψ) ∧ Measurable (momDensityDown ψ) ∧
    (∀ p : E3, 0 ≤ momDensityUp ψ p) ∧ (∀ p : E3, 0 ≤ momDensityDown ψ p) ∧
    Integrable (momDensityUp ψ) volume ∧ Integrable (momDensityDown ψ) volume
  momDensity_pauli : ∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ {Λ : Set E3},
    IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
    ∀ (ψ : State N M), supportedIn Λ ψ → normSq ψ = 1 →
      Measurable (momDensityUp ψ) ∧ Measurable (momDensityDown ψ) ∧
      (∀ p : E3, 0 ≤ momDensityUp ψ p ∧ momDensityUp ψ p ≤ volume.real Λ / (2 * Real.pi) ^ 3) ∧
      (∀ p : E3, 0 ≤ momDensityDown ψ p ∧ momDensityDown ψ p ≤ volume.real Λ / (2 * Real.pi) ^ 3) ∧
      Integrable (momDensityUp ψ) volume ∧ Integrable (momDensityDown ψ) volume ∧
      (∫ p : E3, momDensityUp ψ p) = (N : ℝ) ∧
      (∫ p : E3, momDensityDown ψ p) = (M : ℝ)
  stm_decomp : ∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ (ψ : State N M)
    (hUp hDown : E3 → ℝ) (ηUp ηDown : ℝ),
    BoundedSplitting3 hUp ηUp → BoundedSplitting3 hDown ηDown →
    ∀ (lamUp lamDown μ : ℝ), 0 < lamUp → 0 < lamDown →
    (N : ℝ) * lamUp + (M : ℝ) * lamDown < μ →
    ∃ (regMod phiH1phi crossH1 GxiH1Gxi wH1Gxi resShift : ℝ)
      (Tmu_k resShift_k chargeSq_k : ℕ → ℝ)
      (T_a D_a chargeSq_a : ℕ → ℝ → ℝ),
      0 ≤ regMod ∧
      regMod = regOrig ψ μ - phiH1phi - 2 * crossH1 + wH1Gxi ∧
      (∫ p : E3, hUp p * momDensityUp ψ p) + (∫ p : E3, hDown p * momDensityDown ψ p) =
        phiH1phi + 2 * crossH1 + GxiH1Gxi ∧
      resShift = wH1Gxi + GxiH1Gxi ∧
      Tendsto (fun k => Tmu_k k - resShift_k k) atTop (𝓝 (chargeForm ψ μ - resShift)) ∧
      Tendsto chargeSq_k atTop (𝓝 (chargeSq ψ)) ∧
      (∀ k : ℕ, Tendsto (T_a k) (𝓝[>] (0 : ℝ)) (𝓝 (Tmu_k k))) ∧
      (∀ k : ℕ, Tendsto (D_a k) (𝓝[>] (0 : ℝ)) (𝓝 (resShift_k k))) ∧
      (∀ k : ℕ, Tendsto (chargeSq_a k) (𝓝[>] (0 : ℝ)) (𝓝 (chargeSq_k k))) ∧
      (∀ k : ℕ, ∀ a : ℝ, 0 < a → 0 ≤ chargeSq_a k a) ∧
      (∀ k : ℕ, ∀ a U : ℝ, 0 < a → 0 < U →
        U * Real.sqrt (latticeResDiag3 a hUp lamUp * latticeResDiag3 a hDown lamDown) ≤ 2 →
        ((latticeResDiag3 a (fun _ => 0) 0 - 2 / U) / (2 * a ^ 3)) * chargeSq_a k a ≤
          T_a k a - D_a k a)

/-- Bounded kinetic expectation `⟨ψ, H₁ ψ⟩ = ∫ h_↑ ρ_↑ + ∫ h_↓ ρ_↓` in 3D. -/
def h1Exp3 (S : STMSystem3D) {N M : ℕ} (hUp hDown : E3 → ℝ) (ψ : S.State N M) : ℝ :=
  (∫ p : E3, hUp p * S.momDensityUp ψ p) + (∫ p : E3, hDown p * S.momDensityDown ψ p)

/-- 3D Dirichlet ground-state energy `E_Λ^D(N, M; α) = inf { F_α[ψ] : ψ ∈ D(F_Λ^D), ‖ψ‖₂ = 1 }`
(Eq. (1.3)). -/
def dirichletEnergy3 (S : STMSystem3D) (Λ : Set E3) (N M : ℕ) (α : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ ψ : S.State N M, S.supportedIn Λ ψ ∧ S.normSq ψ = 1 ∧ S.stmForm α ψ = E}

/-- Open cube `(0, L)³ ⊂ ℝ³`. -/
def openCube3 (L : ℝ) : Set E3 :=
  {x : E3 | ∀ ν : Fin 3, 0 < x ν ∧ x ν < L}

/-- Cited external input for the existence and free upper bound of the 3D unitary
thermodynamic limit (Goto, arXiv:2612.22150v2, Theorem 1.4). -/
structure ThermodynamicLimit3D (S : STMSystem3D) where
  E0 : ℝ → ℝ → ℝ
  td_limit : ∀ {ρUp ρDown : ℝ}, 0 < ρUp → 0 < ρDown →
    ∃ (L : ℕ → ℝ) (N M : ℕ → ℕ),
      (∀ k, 0 < L k) ∧ Tendsto L atTop atTop ∧
      (∀ k, 1 ≤ N k) ∧ (∀ k, 1 ≤ M k) ∧
      Tendsto (fun k => (N k : ℝ) / L k ^ 3) atTop (𝓝 ρUp) ∧
      Tendsto (fun k => (M k : ℝ) / L k ^ 3) atTop (𝓝 ρDown) ∧
      Tendsto (fun k => dirichletEnergy3 S (openCube3 (L k)) (N k) (M k) 0 / L k ^ 3)
        atTop (𝓝 (E0 ρUp ρDown))
  free_upper : ∀ {ρUp ρDown : ℝ}, 0 < ρUp → 0 < ρDown →
    E0 ρUp ρDown ≤ eFree3Spin ρUp ρDown

/-- Interface for zero-charge free Dirichlet product trial states (Theorem 1.3(b) proof)
and Weyl's asymptotic law for the Dirichlet Laplacian on a fixed nonempty bounded open set
`Λ ⊂ ℝ³` (used only for the upper limit `≤ 1` in Theorem 1.3(b)). -/
structure WeylUpperLimit3D (S : STMSystem3D) (Λ : Set E3) where
  EfreeD : ℕ → ℝ
  exists_free_trial : ∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M →
    ∃ ψ : S.State N M, S.supportedIn Λ ψ ∧ S.normSq ψ = 1 ∧ S.chargeSq ψ = 0 ∧
      S.stmForm 0 ψ = EfreeD N + EfreeD M
  weyl_asymp :
    Tendsto (fun N : ℕ => EfreeD N / EfreeTF3 N 0 (volume.real Λ)) atTop (𝓝 1)

/-- Typed interface for the 2D Skornyakov--Ter-Martirosyan (STM) quadratic form with reference
scale `B > 0` (Goto, arXiv:2612.22150v2, §1 and §4) and the 2D Pauli--Plancherel one-particle
momentum densities (Lieb--Seiringer §3.1; Berezin 1972; Li--Yau 1983). -/
structure STMSystem2D (B : ℝ) where
  B_pos : 0 < B
  State : ℕ → ℕ → Type
  normSq : ∀ {N M : ℕ}, State N M → ℝ
  normSq_nonneg : ∀ {N M : ℕ} (ψ : State N M), 0 ≤ normSq ψ
  supportedIn : ∀ {N M : ℕ}, Set E2 → State N M → Prop
  exists_normalized : ∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ {Λ : Set E2},
    IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
    ∃ ψ : State N M, supportedIn Λ ψ ∧ normSq ψ = 1
  stmForm : ∀ {N M : ℕ}, ℝ → State N M → ℝ
  regOrig : ∀ {N M : ℕ}, State N M → ℝ → ℝ
  chargeForm : ∀ {N M : ℕ}, State N M → ℝ → ℝ
  chargeSq : ∀ {N M : ℕ}, State N M → ℝ
  chargeSq_nonneg : ∀ {N M : ℕ} (ψ : State N M), 0 ≤ chargeSq ψ
  stmForm_eq : ∀ {N M : ℕ} (α : ℝ) (ψ : State N M) {μ : ℝ}, 0 < μ →
    stmForm α ψ =
      regOrig ψ μ - μ * normSq ψ + chargeForm ψ μ - (α / (8 * Real.pi)) * chargeSq ψ
  momDensityUp : ∀ {N M : ℕ}, State N M → E2 → ℝ
  momDensityDown : ∀ {N M : ℕ}, State N M → E2 → ℝ
  momDensity_basic : ∀ {N M : ℕ} (ψ : State N M),
    Measurable (momDensityUp ψ) ∧ Measurable (momDensityDown ψ) ∧
    (∀ p : E2, 0 ≤ momDensityUp ψ p) ∧ (∀ p : E2, 0 ≤ momDensityDown ψ p) ∧
    Integrable (momDensityUp ψ) volume ∧ Integrable (momDensityDown ψ) volume
  momDensity_pauli : ∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ {Λ : Set E2},
    IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
    ∀ (ψ : State N M), supportedIn Λ ψ → normSq ψ = 1 →
      Measurable (momDensityUp ψ) ∧ Measurable (momDensityDown ψ) ∧
      (∀ p : E2, 0 ≤ momDensityUp ψ p ∧ momDensityUp ψ p ≤ volume.real Λ / (2 * Real.pi) ^ 2) ∧
      (∀ p : E2, 0 ≤ momDensityDown ψ p ∧ momDensityDown ψ p ≤ volume.real Λ / (2 * Real.pi) ^ 2) ∧
      Integrable (momDensityUp ψ) volume ∧ Integrable (momDensityDown ψ) volume ∧
      (∫ p : E2, momDensityUp ψ p) = (N : ℝ) ∧
      (∫ p : E2, momDensityDown ψ p) = (M : ℝ)
  stm_decomp : ∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ (ψ : State N M)
    (hUp hDown : E2 → ℝ) (ηUp ηDown : ℝ),
    BoundedSplitting2 hUp ηUp → BoundedSplitting2 hDown ηDown →
    ∀ (lamUp lamDown μ : ℝ), 0 < lamUp → 0 < lamDown →
    (N : ℝ) * lamUp + (M : ℝ) * lamDown < μ →
    ∃ (regMod phiH1phi crossH1 GxiH1Gxi wH1Gxi resShift : ℝ)
      (Tmu_k resShift_k chargeSq_k : ℕ → ℝ)
      (T_a D_a chargeSq_a : ℕ → ℝ → ℝ),
      0 ≤ regMod ∧
      regMod = regOrig ψ μ - phiH1phi - 2 * crossH1 + wH1Gxi ∧
      (∫ p : E2, hUp p * momDensityUp ψ p) + (∫ p : E2, hDown p * momDensityDown ψ p) =
        phiH1phi + 2 * crossH1 + GxiH1Gxi ∧
      resShift = wH1Gxi + GxiH1Gxi ∧
      Tendsto (fun k => Tmu_k k - resShift_k k) atTop (𝓝 (chargeForm ψ μ - resShift)) ∧
      Tendsto chargeSq_k atTop (𝓝 (chargeSq ψ)) ∧
      (∀ k : ℕ, Tendsto (T_a k) (𝓝[>] (0 : ℝ)) (𝓝 (Tmu_k k))) ∧
      (∀ k : ℕ, Tendsto (D_a k) (𝓝[>] (0 : ℝ)) (𝓝 (resShift_k k))) ∧
      (∀ k : ℕ, Tendsto (chargeSq_a k) (𝓝[>] (0 : ℝ)) (𝓝 (chargeSq_k k))) ∧
      (∀ k : ℕ, ∀ a : ℝ, 0 < a → 0 ≤ chargeSq_a k a) ∧
      (∀ k : ℕ, ∀ a U : ℝ, 0 < a → 0 < U →
        U * Real.sqrt (latticeResDiag2 a hUp lamUp * latticeResDiag2 a hDown lamDown) ≤ 2 →
        ((latticeResDiag2 a (fun _ => 0) (B / 2) - 2 / U) / (2 * a ^ 2)) * chargeSq_a k a ≤
          T_a k a - D_a k a)

/-- Bounded kinetic expectation `⟨ψ, H₁ ψ⟩ = ∫ h_↑ ρ_↑ + ∫ h_↓ ρ_↓` in 2D. -/
def h1Exp2 {B : ℝ} (S : STMSystem2D B) {N M : ℕ} (hUp hDown : E2 → ℝ) (ψ : S.State N M) : ℝ :=
  (∫ p : E2, hUp p * S.momDensityUp ψ p) + (∫ p : E2, hDown p * S.momDensityDown ψ p)

/-- 2D Dirichlet ground-state energy `E_Λ^D(N, M; α)` (Eq. (1.3)). -/
def dirichletEnergy2 {B : ℝ} (S : STMSystem2D B) (Λ : Set E2) (N M : ℕ) (α : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ ψ : S.State N M, S.supportedIn Λ ψ ∧ S.normSq ψ = 1 ∧ S.stmForm α ψ = E}

end BertschFermiGas

namespace BertschFermiGas.Paper

/-- **Theorem 1.1 (3D Unitary Fermi Gas Finite-Volume Lower Bound, Version 1).**
    Hypotheses: typed 3D STM interface `S : STMSystem3D`, particle counts `N, M ≥ 1`,
    nonempty bounded open domain `Λ ⊂ ℝ³`.
    Conclusions: unique root `t_* ∈ (0, 1)` of `Φ(t) = 1`, finite-volume lower bound
    `t_*^{10/3} E_free^TF(N, M; Λ) ≤ E_Λ^D(N, M; 0)`, and strict inequality
    `(1/5) E_free^TF(N, M; Λ) < t_*^{10/3} E_free^TF(N, M; Λ)`.
    Scope note: conditional on `STMSystem3D` (which packages Goto 2026 Eq. (1.3)/Prop. 3.1,
    Pauli--Plancherel 1-RDM bounds, and the two Section 3 Hilbert-space / multi-particle
    continuum-limit bridges in `stm_decomp`). The root uniqueness and `t_*^{10/3} > 1/5`
    parts are unconditional in `lemma_4_2`. -/
theorem theorem_1_1 (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty) :
    (∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ Phi t = 1) ∧
      tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) ≤ dirichletEnergy3 S Λ N M 0 ∧
      (1 / 5 : ℝ) * EfreeTF3 N M (volume.real Λ) <
        tStar ^ ((10 : ℝ) / 3) * EfreeTF3 N M (volume.real Λ) := by
  sorry

/-- **Corollary 1.2 (3D Unitary Thermodynamic Energy-Density and Bertsch Parameter Bound,
    Version 1).**
    Hypotheses: `S : STMSystem3D` and `T : ThermodynamicLimit3D S` (Goto 2026, Thm. 1.4).
    Conclusions: `t_*^{10/3} e_free(ρ_↑, ρ_↓) ≤ E₀(ρ_↑, ρ_↓)` for all `ρ_↑, ρ_↓ > 0`, and
    `1/5 < t_*^{10/3} ≤ E₀(ρ/2, ρ/2) / e_free(ρ)` for all `ρ > 0`.
    Scope note: conditional on `STMSystem3D` and `ThermodynamicLimit3D`. -/
theorem corollary_1_2 (S : STMSystem3D) (T : ThermodynamicLimit3D S) :
    (∀ {ρUp ρDown : ℝ}, 0 < ρUp → 0 < ρDown →
      tStar ^ ((10 : ℝ) / 3) * eFree3Spin ρUp ρDown ≤ T.E0 ρUp ρDown) ∧
    (∀ {ρ : ℝ}, 0 < ρ →
      tStar ^ ((10 : ℝ) / 3) ≤ T.E0 (ρ / 2) (ρ / 2) / eFree3 ρ ∧
      (1 / 5 : ℝ) < tStar ^ ((10 : ℝ) / 3)) := by
  sorry

/-- **Theorem 1.3(a) (Uniform Strongly Polarized 3D Unitary Lower Bound, Eq. (1.8), Version 1).**
    Hypotheses: `S : STMSystem3D`; universally quantified over nonempty bounded open `Λ ⊂ ℝ³`
    and `1 ≤ M ≤ N`.
    Conclusions: explicit lower bound with remainder
    `5 (9π²)^{-1/3} (M/N)^{1/3} + (M/N)^{2/3} ln(2 + N/M)` (coefficient `1`) and uniform
    `liminf ≥ 1` as `M / N → 0` across all domains `Λ`.
    Scope note: conditional on `STMSystem3D`. -/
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
  sorry

/-- **Theorem 1.3(b) (Fixed-Domain Polarized Limit `= 1`, Version 1).**
    Hypotheses: `S : STMSystem3D`, fixed nonempty bounded open `Λ ⊂ ℝ³`, `W : WeylUpperLimit3D S Λ`,
    and `ε > 0`.
    Conclusion: `∃ δ > 0` such that `|E_Λ^D(N, M; 0) / E_free^TF(N, M; Λ) - 1| < ε` for all
    `1 ≤ M ≤ N` with `M / N < δ`.
    Scope note: conditional on `STMSystem3D` and `WeylUpperLimit3D`. -/
theorem theorem_1_3_fixed_domain (S : STMSystem3D)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    (W : WeylUpperLimit3D S Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {N M : ℕ}, 1 ≤ M → M ≤ N → (M : ℝ) / (N : ℝ) < δ →
        |dirichletEnergy3 S Λ N M 0 / EfreeTF3 N M (volume.real Λ) - 1| < ε := by
  sorry

/-- **Theorem 1.3(c) (Thermodynamic Polarized Limit `= 1`, Version 1).**
    Hypotheses: `S : STMSystem3D`, `T : ThermodynamicLimit3D S`, and `ε > 0`.
    Conclusion: `∃ δ > 0` such that `|E₀(ρ_↑, ρ_↓) / e_free(ρ_↑, ρ_↓) - 1| < ε` for all
    `ρ_↑, ρ_↓ > 0` with `ρ_↓ / ρ_↑ < δ`.
    Scope note: conditional on `STMSystem3D` and `ThermodynamicLimit3D`. -/
theorem theorem_1_3_td (S : STMSystem3D) (T : ThermodynamicLimit3D S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {ρUp ρDown : ℝ}, 0 < ρUp → 0 < ρDown → ρDown / ρUp < δ →
        |T.E0 ρUp ρDown / eFree3Spin ρUp ρDown - 1| < ε := by
  sorry

/-- **Theorem 1.4(i) (Master Parametric 3D BCS--BEC Crossover Bound, Version 1).**
    Hypotheses: `S : STMSystem3D`, `N, M ≥ 1`, `α ∈ ℝ`, nonempty bounded open `Λ ⊂ ℝ³`,
    `κ_↑, κ_↓ ≥ 0`, `λ_↑, λ_↓ > 0`, and `(1/2)(J₃(κ_↑, λ_↑) + J₃(κ_↓, λ_↓)) ≥ α/(8π)`.
    Conclusion: `N(κ_↑² - λ_↑) + M(κ_↓² - λ_↓) - (|Λ|/(15π²))(κ_↑⁵ + κ_↓⁵) ≤ E_Λ^D(N, M; α)`.
    Scope note: conditional on `STMSystem3D`. -/
theorem theorem_1_4_i (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {Λ : Set E3} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    {κUp κDown lamUp lamDown : ℝ} (hκUp : 0 ≤ κUp) (hκDown : 0 ≤ κDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hBS : α / (8 * Real.pi) ≤ (1 / 2) * (J3 κUp lamUp + J3 κDown lamDown)) :
    (N : ℝ) * (κUp ^ 2 - lamUp) + (M : ℝ) * (κDown ^ 2 - lamDown) -
        (volume.real Λ / (15 * Real.pi ^ 2)) * (κUp ^ 5 + κDown ^ 5) ≤
      dirichletEnergy3 S Λ N M α := by
  sorry

/-- **Theorem 1.4(ii) (Weak-Coupling 3D BCS Lower Bound, Eq. (4.9) and Balanced Form, Version 1).**
    Hypotheses: `S : STMSystem3D`; universally quantified over `N, M ≥ 1`, `α < 0`,
    nonempty bounded open `Λ ⊂ ℝ³`, and `k_{F,σ} |a_s| ≤ 1/4` (`|a_s| = 1/(-α)`).
    Conclusions: spin-resolved Eq. (4.9) and spin-balanced weak-coupling lower bounds with
    Huang--Yang linear coefficient `-10/(9π)` and explicit logarithmic remainder.
    Scope note: conditional on `STMSystem3D`. -/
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
  sorry

/-- **Theorem 1.4(iii) (3D BEC Positivity Window, Global Pauli Superstability Eq. (4.11),
    and High-Density Limit, Version 1).**
    Hypotheses: `S : STMSystem3D`; universally quantified over `N, M ≥ 1`, nonempty bounded
    open `Λ ⊂ ℝ³`, and `α ≥ 0`.
    Conclusions: `α_* > 211/1000`, strict positivity `E_Λ^D(N, M; α) > 0` for
    `0 ≤ α < α_* min(k_{F,↑}, k_{F,↓})`, global Pauli superstability Eq. (4.11), and
    balanced high-density lower limit `t_*^{10/3} - o(1)` as `α / k_F → 0`.
    Scope note: conditional on `STMSystem3D` (the constant bound `α_* > 211/1000` is
    unconditional in `Proofs/PhiAndTStar.lean`). -/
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
  sorry

/-- **Theorem 1.5(i) (2D Finite-Volume Parametric Bound, Version 1).**
    Hypotheses: `S : STMSystem2D B` (`B > 0`), `N, M ≥ 1`, `α ∈ ℝ`, nonempty bounded open
    `Λ ⊂ ℝ²`, `κ_↑, κ_↓ ≥ 0`, `λ_↑, λ_↓ > 0`, and averaged logarithmic feasibility
    `(1/2)(ln(2 λ_↑ / |E_b|) - κ_↑²/λ_↑ + ln(2 λ_↓ / |E_b|) - κ_↓²/λ_↓) ≥ 0` with
    `|E_b| = B e^α`.
    Conclusion: `N(κ_↑² - λ_↑) + M(κ_↓² - λ_↓) - (|Λ|/(8π))(κ_↑⁴ + κ_↓⁴) ≤ E_Λ^D(N, M; α)`.
    Scope note: conditional on `STMSystem2D`. -/
theorem theorem_1_5_i {B : ℝ} (S : STMSystem2D B) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {Λ : Set E2} (hopen : IsOpen Λ) (hbd : Bornology.IsBounded Λ) (hne : Λ.Nonempty)
    {κUp κDown lamUp lamDown : ℝ} (hκUp : 0 ≤ κUp) (hκDown : 0 ≤ κDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hCond : 0 ≤ (1 / 2) *
      (Real.log (2 * lamUp / (B * Real.exp α)) - κUp ^ 2 / lamUp +
       Real.log (2 * lamDown / (B * Real.exp α)) - κDown ^ 2 / lamDown)) :
    (N : ℝ) * (κUp ^ 2 - lamUp) + (M : ℝ) * (κDown ^ 2 - lamDown) -
        (volume.real Λ / (8 * Real.pi)) * (κUp ^ 4 + κDown ^ 4) ≤
      dirichletEnergy2 S Λ N M α := by
  sorry

/-- **Theorem 1.5(ii) & Remark 4.4 (2D Lambert `W` Lower Bound Eq. (1.10), High-Density
    Asymptotics, and Positivity Thresholds, Version 1).**
    Hypotheses: `S : STMSystem2D B` (`B > 0`); universally quantified over `N, M ≥ 1`, `α ∈ ℝ`,
    and nonempty bounded open `Λ ⊂ ℝ²`.
    Conclusions: spin-resolved Lambert `W` bound, balanced log-minus-log-log bound for `D ≥ e`,
    asymptotic constant `2`, direct Lambert `e²` positivity threshold, and sharpened Remark 4.4
    threshold `(√2 + 1) e^{√2} / 2 < 5`.
    Scope note: conditional on `STMSystem2D` (the numerical inequality `(√2 + 1) e^{√2}/2 < 5`
    and the asymptotic limit `2` are unconditional). -/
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
  sorry

/-- **Theorem 1.6 (Global Variational Optimality and A.E. Uniqueness of the Cutoff Splitting,
    Version 1).**
    Unconditional (zero external structures, zero assumed steps of the paper).
    Hypotheses: `N ≥ 1` and nonempty bounded open `Λ ⊂ ℝ³`.
    Conclusions:
    * Attainment: the symmetric threshold cutoff `h^*(p) = min(|p|², κ_*²)` with
      `κ_* = t_*^{2/3} k_F(N, |Λ|)` and `λ_* = (1 - t_*²) κ_*² > 0` is admissible, saturates
      the unitary Birman--Schwinger constraint, and attains
      `BLYFunctional3 N N |Λ| h^* h^* κ_*² κ_*² λ_* λ_* = t_*^{10/3} E_free^TF(N, N; Λ)`.
    * Global optimality and uniqueness: for every pair of admissible 3D splittings
      `(h_↑, η_↑)` and `(h_↓, η_↓)` and every `λ_↑, λ_↓ > 0` satisfying the averaged unitary
      constraint `(1/2)(J₃[h_↑, λ_↑] + J₃[h_↓, λ_↓]) ≥ 0`, the Berezin--Li--Yau functional is
      bounded above by `t_*^{10/3} E_free^TF(N, N; Λ)`, with equality if and only if
      `h_↑ =ᵐ h^*`, `h_↓ =ᵐ h^*`, `η_↑ = η_↓ = κ_*²`, and `λ_↑ = λ_↓ = λ_*`. -/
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

/-- **Theorem 3.3 (3D Master STM Lower Bound for Modified Dispersions, Version 1).**
    Hypotheses: `S : STMSystem3D`, `N, M ≥ 1`, `α ∈ ℝ`, bounded measurable even 3D splittings
    `(h_↑, η_↑)`, `(h_↓, η_↓)`, shifts `λ_↑, λ_↓ > 0` satisfying
    `(1/2)(J₃[h_↑, λ_↑] + J₃[h_↓, λ_↓]) ≥ α/(8π)`, and any `ψ : S.State N M`.
    Conclusion: `⟨ψ, H₁ ψ⟩ - (N λ_↑ + M λ_↓) ‖ψ‖₂² ≤ F_α[ψ]`.
    Scope note: conditional on `STMSystem3D` (including the two Section 3 bridges in `stm_decomp`). -/
theorem theorem_3_3_3d (S : STMSystem3D) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {hUp hDown : E3 → ℝ} {ηUp ηDown lamUp lamDown : ℝ}
    (hhUp : BoundedSplitting3 hUp ηUp) (hhDown : BoundedSplitting3 hDown ηDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hBS : α / (8 * Real.pi) ≤ (1 / 2) * (J3Gen hUp lamUp + J3Gen hDown lamDown))
    (ψ : S.State N M) :
    h1Exp3 S hUp hDown ψ - ((N : ℝ) * lamUp + (M : ℝ) * lamDown) * S.normSq ψ ≤
      S.stmForm α ψ := by
  sorry

/-- **Theorem 3.3 (2D Master STM Lower Bound for Modified Dispersions, Version 1).**
    Hypotheses: `S : STMSystem2D B`, `N, M ≥ 1`, `α ∈ ℝ`, bounded measurable even 2D splittings
    `(h_↑, η_↑)`, `(h_↓, η_↓)`, shifts `λ_↑, λ_↓ > 0` satisfying
    `(1/2)(J₂[h_↑, λ_↑] + J₂[h_↓, λ_↓]) ≥ α/(8π)`, and any `ψ : S.State N M`.
    Conclusion: `⟨ψ, H₁ ψ⟩ - (N λ_↑ + M λ_↓) ‖ψ‖₂² ≤ F_α[ψ]`.
    Scope note: conditional on `STMSystem2D` (including the two Section 3 bridges in `stm_decomp`). -/
theorem theorem_3_3_2d {B : ℝ} (S : STMSystem2D B) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (α : ℝ)
    {hUp hDown : E2 → ℝ} {ηUp ηDown lamUp lamDown : ℝ}
    (hhUp : BoundedSplitting2 hUp ηUp) (hhDown : BoundedSplitting2 hDown ηDown)
    (hlamUp : 0 < lamUp) (hlamDown : 0 < lamDown)
    (hBS : α / (8 * Real.pi) ≤ (1 / 2) * (J2Gen B hUp lamUp + J2Gen B hDown lamDown))
    (ψ : S.State N M) :
    h1Exp2 S hUp hDown ψ - ((N : ℝ) * lamUp + (M : ℝ) * lamDown) * S.normSq ψ ≤
      S.stmForm α ψ := by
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

/-- **Lemma 4.2 (Exact 3D Birman--Schwinger Integral, Shift Monotonicity, Unique Root `t_*`,
    and Rational Bracket, Version 1).**
    Unconditional (zero external structures, zero assumed steps of the paper).
    Hypotheses: universally quantified inside each conjunct (`κ > 0, 0 < λ < κ²`; `κ ≥ 0, κ² < λ`;
    `κ > 0` at `λ = κ²`; `λ > 0` at `κ = 0`; and `κ ≥ 0, λ₀ > 0, μ ≥ 0` for shift monotonicity).
    Conclusions: closed-form evaluation of `J₃(κ, λ)` across all four regimes, shift monotonicity
    `J₃(κ, λ₀ + μ) ≥ J₃(κ, λ₀) + (√(λ₀ + μ) - √λ₀)/(8π)`, existence and uniqueness of the root
    `t_* ∈ (0, 1)` of `Φ(t_*) = 1` with `Φ(t_*) = 1`, and rational bounds `31/50 < t_* < 5/8`
    and `1/5 < t_*^{10/3}`. -/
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
  sorry

/-- **Proposition 5.1 & Lemma 5.2 (Flat-Bottomed Convex Duality Reduction and Strict 1D
    Suboptimality of `s > 0`, Version 1).**
    Unconditional (zero external structures, zero assumed steps of the paper).
    Hypotheses: universally quantified inside each conjunct (Borel-measurable splittings
    `MeasurableSplitting3 h η` with `optG h ≤ 0`, `1 < η ≤ (1 - t_*²)⁻¹` or `η > (1 - t_*²)⁻¹`;
    and `0 < t < t_*`, `0 < s < 1 - t²` with `1 - Φ(t) = Δ(s, t)`).
    Conclusions:
    * Proposition 5.1(i): for `1 < η ≤ (1 - t_*²)⁻¹`, every Borel-measurable splitting `h` with
      `G(h) ≤ 0` satisfies `Ξ(h, η) ≤ (1 - η⁻¹)^{5/3} ≤ t_*^{10/3}`, with equality iff
      `η = (1 - t_*²)⁻¹` and `h =ᵐ cutoff3 √η`.
    * Proposition 5.1(ii): for `η > (1 - t_*²)⁻¹`, there is a unique cutoff parameter `c > 0`
      solving `G(h_c) = 0` (corresponding to the paper's multiplier `ν = (1 + c)²`), and
      `h_c = flatBottomCutoff3 η c` uniquely minimizes `I(h, η)` and maximizes `Ξ(h, η)` up to
      equality almost everywhere over all Borel-measurable splittings obeying `G(h) ≤ 0`.
    * Lemma 5.2: for every `0 < t < t_*` and `0 < s < 1 - t²` solving `1 - Φ(t) = Δ(s, t)`,
      strict suboptimality `t^{10/3} / (1 - s^{5/2})^{2/3} < t_*^{10/3}` holds. -/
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
  sorry

end BertschFermiGas.Paper
