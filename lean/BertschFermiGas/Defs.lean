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
# Core Definitions for the Zero-Range Attractive Fermi Gas Formalization

All mathematical definitions referenced by the compared theorems of the paper
*Strongly Polarized Unitary Fermi Gases Keep Their Full Fermi Pressure, and the
Bertsch Parameter Exceeds 1/5* (version 1) live in this single module:

1. Elementary special functions and universal constants (`Phi`, `tStar`, `lambertW`, `alphaStar`).
2. Spin-resolved Fermi momenta and Thomas--Fermi energies in 3D and 2D
   (`kF3`, `EfreeTF3`, `eFree3`, `eFree3Spin`, `kF2`, `EfreeTF2`).
3. Momentum-space splittings, cutoff profiles, and convergent Birman--Schwinger integrals
   (`BoundedSplitting3`, `AdmissibleSplitting3`, `cutoff3`, `J3Gen`, `J3`, `BLYFunctional3`,
   and their 2D counterparts).
4. Lattice dispersions, Brillouin zones, diagonal resolvents, and finite-dimensional
   fermionic Fock-space Hamiltonians (`latticeDispersion3`, `latticeResDiag3`, `FockBasis`,
   `fermionAnn`, `fermionCre`, `numOp`, `secondQuantHop`, `latticeEnergy`).
5. Typed interfaces for the Skornyakov--Ter-Martirosyan (STM) quadratic form
   (Goto, arXiv:2612.22150v2), one-particle momentum densities obeying Pauli exclusion and
   Plancherel normalization (Lieb--Seiringer §3.1; Berezin 1972; Li--Yau 1983),
   thermodynamic limits (Goto 2026, Thm. 1.4), and Weyl's asymptotic law
   (`STMSystem3D`, `STMSystem2D`, `ThermodynamicLimit3D`, `WeylUpperLimit3D`).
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
Li--Yau 1983).

Notes on scope:
- `momDensityUp` and `momDensityDown` depend only on the state `ψ` (not on any splitting `h`),
  and obey only the Pauli exclusion bound `0 ≤ ρ_σ(p) ≤ |Λ|/(2π)³` and normalization
  `∫ ρ_σ = N_σ`. Lemma 4.1 (both Eq. (4.1) and Eq. (4.2)) is proved from these primitives.
- `stm_decomp` interfaces the infinite-dimensional STM form decomposition (Goto 2026, Eq. (1.3)),
  density of smooth test charges `S` in `D_3^sym`, unmodified lattice convergence (Goto 2026,
  Prop. 3.1), resolvent-difference convergence `D_a → resShift_k` on smooth charges, and
  finite-spacing lattice Birman--Schwinger comparison with sampled charge norms `chargeSq_a`.
  The concrete finite-lattice stability proofs (Propositions 2.1–2.2), algebraic form shift
  (Lemma 3.1), diagonal resolvent DCT, and 3D one-variable resolvent-difference / umklapp
  estimates supporting Proposition 3.2 are proved separately in `Proofs/`. -/
structure STMSystem3D where
  /-- Fermionic STM form-domain state type for `N` spin-up and `M` spin-down particles. -/
  State : ℕ → ℕ → Type
  /-- Squared `L²` norm `‖ψ‖₂²`. -/
  normSq : ∀ {N M : ℕ}, State N M → ℝ
  normSq_nonneg : ∀ {N M : ℕ} (ψ : State N M), 0 ≤ normSq ψ
  /-- Dirichlet support condition `ψ ∈ D(F_Λ^D)` (`ψ = 0` a.e. outside `Λ^{N+M}`). -/
  supportedIn : ∀ {N M : ℕ}, Set E3 → State N M → Prop
  /-- Existence of a normalized state in `D(F_Λ^D)` for nonempty bounded open `Λ` and `N, M ≥ 1`. -/
  exists_normalized : ∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ {Λ : Set E3},
    IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
    ∃ ψ : State N M, supportedIn Λ ψ ∧ normSq ψ = 1
  /-- STM quadratic form `F_α[ψ]` on `D(F_α)` (Goto 2026, Eq. (1.3)). -/
  stmForm : ∀ {N M : ℕ}, ℝ → State N M → ℝ
  /-- Unmodified regular kinetic energy `‖(H₀ + μ)^{1/2} φ_μ‖₂²` (independent of `α, h, λ`). -/
  regOrig : ∀ {N M : ℕ}, State N M → ℝ → ℝ
  /-- Unmodified STM charge form `T_μ[ξ]` (independent of `α, h, λ`; Goto 2026, Eqs. (1.4)–(1.7)). -/
  chargeForm : ∀ {N M : ℕ}, State N M → ℝ → ℝ
  /-- Squared surface-charge norm `‖ξ‖₂² ≥ 0` (independent of `α, μ, h, λ`). -/
  chargeSq : ∀ {N M : ℕ}, State N M → ℝ
  chargeSq_nonneg : ∀ {N M : ℕ} (ψ : State N M), 0 ≤ chargeSq ψ
  /-- Goto (2026) Eq. (1.3): `F_α[ψ]` is affine in `α` with slope `-‖ξ‖₂² / (8π)` and independent
  of `μ > 0`. -/
  stmForm_eq : ∀ {N M : ℕ} (α : ℝ) (ψ : State N M) {μ : ℝ}, 0 < μ →
    stmForm α ψ =
      regOrig ψ μ - μ * normSq ψ + chargeForm ψ μ - (α / (8 * Real.pi)) * chargeSq ψ
  /-- Spin-up one-particle momentum density `ρ_↑(p) = ⟨e_p, γ_↑ e_p⟩` of `ψ`. -/
  momDensityUp : ∀ {N M : ℕ}, State N M → E3 → ℝ
  /-- Spin-down one-particle momentum density `ρ_↓(p) = ⟨e_p, γ_↓ e_p⟩` of `ψ`. -/
  momDensityDown : ∀ {N M : ℕ}, State N M → E3 → ℝ
  /-- Nonnegativity and integrability of the one-particle momentum densities on all states `ψ`
  (ensuring `h1Exp3` is well-defined on the full form domain `D(F_α)`). -/
  momDensity_basic : ∀ {N M : ℕ} (ψ : State N M),
    Measurable (momDensityUp ψ) ∧ Measurable (momDensityDown ψ) ∧
    (∀ p : E3, 0 ≤ momDensityUp ψ p) ∧ (∀ p : E3, 0 ≤ momDensityDown ψ p) ∧
    Integrable (momDensityUp ψ) volume ∧ Integrable (momDensityDown ψ) volume
  /-- Pauli exclusion (`0 ≤ γ_σ ≤ P_Λ`, Lieb--Seiringer §3.1) and Plancherel trace normalization
  (`Tr γ_σ = N_σ`, `‖P_Λ e_p‖₂² = |Λ|/(2π)³`, Berezin 1972; Li--Yau 1983) for normalized
  `ψ ∈ D(F_Λ^D)`. -/
  momDensity_pauli : ∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ {Λ : Set E3},
    IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
    ∀ (ψ : State N M), supportedIn Λ ψ → normSq ψ = 1 →
      Measurable (momDensityUp ψ) ∧ Measurable (momDensityDown ψ) ∧
      (∀ p : E3, 0 ≤ momDensityUp ψ p ∧ momDensityUp ψ p ≤ volume.real Λ / (2 * Real.pi) ^ 3) ∧
      (∀ p : E3, 0 ≤ momDensityDown ψ p ∧ momDensityDown ψ p ≤ volume.real Λ / (2 * Real.pi) ^ 3) ∧
      Integrable (momDensityUp ψ) volume ∧ Integrable (momDensityDown ψ) volume ∧
      (∫ p : E3, momDensityUp ψ p) = (N : ℝ) ∧
      (∫ p : E3, momDensityDown ψ p) = (M : ℝ)
  /-- Modified resolvent-shift and lattice-to-continuum interface for fixed `(ψ, μ)` and
  bounded splittings `(h_↑, h_↓)`: Hilbert-space form expansion for `regMod` and `h1Exp`,
  density of smooth charges `S` in `D_3^sym`, unmodified lattice convergence (Goto 2026, Prop. 3.1),
  resolvent-difference convergence, and lattice Birman--Schwinger comparison with sampled norms. -/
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
  /-- Thermodynamic ground-state energy density `E₀(ρ_↑, ρ_↓)` at unitarity (`α = 0`). -/
  E0 : ℝ → ℝ → ℝ
  /-- Existence of the thermodynamic limit along expanding cubes `(0, L_k)³` with `L_k → ∞`,
  `N_k / L_k³ → ρ_↑`, `M_k / L_k³ → ρ_↓` (Goto 2026, Theorem 1.4). -/
  td_limit : ∀ {ρUp ρDown : ℝ}, 0 < ρUp → 0 < ρDown →
    ∃ (L : ℕ → ℝ) (N M : ℕ → ℕ),
      (∀ k, 0 < L k) ∧ Tendsto L atTop atTop ∧
      (∀ k, 1 ≤ N k) ∧ (∀ k, 1 ≤ M k) ∧
      Tendsto (fun k => (N k : ℝ) / L k ^ 3) atTop (𝓝 ρUp) ∧
      Tendsto (fun k => (M k : ℝ) / L k ^ 3) atTop (𝓝 ρDown) ∧
      Tendsto (fun k => dirichletEnergy3 S (openCube3 (L k)) (N k) (M k) 0 / L k ^ 3)
        atTop (𝓝 (E0 ρUp ρDown))
  /-- Free-fermion variational upper bound `E₀(ρ_↑, ρ_↓) ≤ e_free(ρ_↑, ρ_↓)`
  (Goto 2026, Theorem 1.4). -/
  free_upper : ∀ {ρUp ρDown : ℝ}, 0 < ρUp → 0 < ρDown →
    E0 ρUp ρDown ≤ eFree3Spin ρUp ρDown

/-- Interface for zero-charge free Dirichlet product trial states (Theorem 1.3(b) proof)
and Weyl's asymptotic law for the Dirichlet Laplacian on a fixed nonempty bounded open set
`Λ ⊂ ℝ³` (used only for the upper limit `≤ 1` in Theorem 1.3(b)). -/
structure WeylUpperLimit3D (S : STMSystem3D) (Λ : Set E3) where
  /-- Free Dirichlet ground-state energy `E_Λ^{free,D}(N)` of `N` spinless fermions on `Λ`. -/
  EfreeD : ℕ → ℝ
  /-- Existence of the zero-charge free Dirichlet product trial state `Ψ_N^{free} ⊗ Ψ_M^{free} ∈ D(F_Λ^D)`
  with `ξ = 0` (`chargeSq ψ = 0`) and `F₀[ψ] = E_Λ^{free,D}(N) + E_Λ^{free,D}(M)`. -/
  exists_free_trial : ∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M →
    ∃ ψ : S.State N M, S.supportedIn Λ ψ ∧ S.normSq ψ = 1 ∧ S.chargeSq ψ = 0 ∧
      S.stmForm 0 ψ = EfreeD N + EfreeD M
  /-- Weyl's asymptotic law for the Dirichlet Laplacian on `Λ`:
  `E_Λ^{free,D}(N) / E_free^TF(N, 0; Λ) → 1` as `N → ∞`. -/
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
