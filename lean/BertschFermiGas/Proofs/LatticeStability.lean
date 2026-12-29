-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BertschFermiGas.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Lattice Spin-Reflection Positivity and SVD Decoupling (Section 2: Propositions 2.1 & 2.2)

Unconditional finite-dimensional linear algebra formalization of Section 2:
1. Mixed creation–annihilation anticommutation relation (`fermion_CAR`) and its vacuum case
   for `fermionAnn` and `fermionCre`, and `numOp (N + 1) x = fermionCre x * fermionAnn x`.
2. Exterior-power resolvent `extPow n G`, Laplace expansion `c_x * G_{n+1} = G_n * C(G_x)`,
   Cauchy--Binet multiplicativity, and strict positive definiteness `G_n.PosDef`.
3. Lieb spin-reflection positivity trace bound: for any Hermitian `H` and Hermitian `L`,
   `Re Tr(H L H L) ≤ Re Tr(|H| L |H| L)`.
4. Finite-torus modified lattice stability for `(N+1)+(N+1)` identical-dispersion systems
   (Proposition 2.1, Eq. (2.6)).
5. Singular-value decoupling for `(N+1)+(M+1)` species-dependent systems (Proposition 2.2).
6. Pointwise scalar clamping and reciprocal estimates (`prop_lattice_approx_bounds`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace BertschFermiGas

section LatticeHelpers

variable {S : Type*} [Fintype S] [LinearOrder S]

/-! ### Part 0: Real-to-complex matrix cast helpers -/

omit [LinearOrder S] in
private lemma map_ofReal_mul (A B : Matrix S S ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

omit [Fintype S] in
private lemma map_ofReal_one :
    (1 : Matrix S S ℝ).map Complex.ofReal = (1 : Matrix S S ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

omit [Fintype S] [LinearOrder S] in
private lemma map_ofReal_sub (A B : Matrix S S ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by
  ext i j; simp

omit [Fintype S] [LinearOrder S] in
private lemma map_ofReal_smul (c : ℝ) (A : Matrix S S ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
  ext i j; simp

private lemma complex_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

/-! ### Part 1: Jordan--Wigner signs and fermionic CAR -/

omit [Fintype S] in
private lemma jwSign_mul_self (A : Finset S) (x : S) :
    jwSign A x * jwSign A x = 1 := by
  unfold jwSign
  rw [← mul_pow]
  norm_num

omit [Fintype S] in
private lemma star_jwSign (A : Finset S) (x : S) :
    star (jwSign A x) = jwSign A x := by
  unfold jwSign
  simp

private lemma fermionCre_apply {N : ℕ} (x : S)
    (A : FockBasis S (N + 1)) (B : FockBasis S N) :
    fermionCre (N := N) x A B =
      if x ∈ A.1 ∧ A.1.erase x = B.1 then jwSign A.1 x else 0 := by
  simp only [fermionCre, Matrix.conjTranspose_apply, fermionAnn]
  split_ifs
  · exact star_jwSign A.1 x
  · simp

private lemma fermionCre_mul_fermionAnn {N : ℕ} (x : S) :
    fermionCre (N := N) x * fermionAnn (N := N) x = numOp (N + 1) x := by
  ext A B
  simp only [Matrix.mul_apply, fermionCre_apply, fermionAnn, numOp, Matrix.diagonal_apply]
  by_cases hA : x ∈ A.1
  · have hcard : (A.1.erase x).card = N := by
      have := Finset.card_erase_of_mem hA
      have := A.2
      omega
    let C0 : FockBasis S N := ⟨A.1.erase x, hcard⟩
    rw [Finset.sum_eq_single C0]
    · by_cases hAB : A = B
      · subst hAB
        simp [C0, hA, jwSign_mul_self]
      · have hne : ¬ (x ∈ B.1 ∧ B.1.erase x = C0.1) := by
          rintro ⟨hB, heq⟩
          apply hAB
          apply Subtype.ext
          have h1 : insert x (A.1.erase x) = A.1 := Finset.insert_erase hA
          have h2 : insert x (B.1.erase x) = B.1 := Finset.insert_erase hB
          have heq' : B.1.erase x = A.1.erase x := heq
          rw [← h1, ← h2, heq']
        simp [hA, hAB, hne]
    · intro C _ hCne
      have hne : A.1.erase x ≠ C.1 := fun h => hCne (Subtype.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ C0) h
  · rw [Finset.sum_eq_zero]
    · simp [hA]
    · intro C _
      simp [hA]

private lemma sum_numOp (N : ℕ) :
    ∑ x : S, numOp (N + 1) x =
      ((N + 1 : ℕ) : ℂ) • (1 : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ) := by
  ext A B
  simp only [Matrix.sum_apply, numOp, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hAB : A = B
  · subst hAB
    simp only [↓reduceIte, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : Finset.univ.filter (fun x : S => x ∈ A.1) = A.1 := by
      ext x; simp
    rw [hfilt, A.2]
  · simp [hAB]

private lemma fermionAnn_mul_fermionCre_zero (x y : S) :
    fermionAnn (N := 0) y * fermionCre (N := 0) x =
      if x = y then 1 else 0 := by
  ext A B
  have hA0 : A.1 = ∅ := Finset.card_eq_zero.mp A.2
  have hB0 : B.1 = ∅ := Finset.card_eq_zero.mp B.2
  have hAB : A = B := Subtype.ext (hA0.trans hB0.symm)
  subst hAB
  simp only [Matrix.mul_apply, fermionAnn, fermionCre_apply]
  let C0 : FockBasis S 1 := ⟨{y}, Finset.card_singleton y⟩
  rw [Finset.sum_eq_single C0]
  · by_cases hxy : x = y
    · subst hxy
      simp [C0, hA0, jwSign_mul_self]
    · have hx : x ∉ ({y} : Finset S) := by simp [hxy]
      simp [C0, hxy, hx]
  · intro C _ hCne
    have : ¬ (y ∈ C.1 ∧ C.1.erase y = A.1) := by
      rintro ⟨hy, her⟩
      apply hCne
      apply Subtype.ext
      have := Finset.insert_erase hy
      rw [her, hA0] at this
      exact this.symm
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ C0) h

omit [Fintype S] in
private lemma jwSign_insert_of_not_mem {D : Finset S} {x y : S}
    (hx : x ∉ D) (hy : y ∉ D) (hxy : x ≠ y) :
    jwSign (insert y (insert x D)) y * jwSign (insert x (insert y D)) x =
      -(jwSign (insert x D) x * jwSign (insert y D) y) := by
  unfold jwSign
  have h1 : (insert x D).filter (· < x) = D.filter (· < x) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, hlt⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨hz, hlt⟩
    · rintro ⟨hz, hlt⟩; exact ⟨Or.inr hz, hlt⟩
  have h2 : (insert y D).filter (· < y) = D.filter (· < y) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, hlt⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨hz, hlt⟩
    · rintro ⟨hz, hlt⟩; exact ⟨Or.inr hz, hlt⟩
  have h3 : (insert y (insert x D)).filter (· < y) =
      if x < y then insert x (D.filter (· < y)) else D.filter (· < y) := by
    split_ifs with hlt
    · ext z; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | rfl | hz, hzlt⟩
        · exact absurd hzlt (lt_irrefl _)
        · exact Or.inl rfl
        · exact Or.inr ⟨hz, hzlt⟩
      · rintro (rfl | ⟨hz, hzlt⟩)
        · exact ⟨Or.inr (Or.inl rfl), hlt⟩
        · exact ⟨Or.inr (Or.inr hz), hzlt⟩
    · ext z; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | rfl | hz, hzlt⟩
        · exact absurd hzlt (lt_irrefl _)
        · exact absurd hzlt hlt
        · exact ⟨hz, hzlt⟩
      · rintro ⟨hz, hzlt⟩; exact ⟨Or.inr (Or.inr hz), hzlt⟩
  have h4 : (insert x (insert y D)).filter (· < x) =
      if y < x then insert y (D.filter (· < x)) else D.filter (· < x) := by
    split_ifs with hlt
    · ext z; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | rfl | hz, hzlt⟩
        · exact absurd hzlt (lt_irrefl _)
        · exact Or.inl rfl
        · exact Or.inr ⟨hz, hzlt⟩
      · rintro (rfl | ⟨hz, hzlt⟩)
        · exact ⟨Or.inr (Or.inl rfl), hlt⟩
        · exact ⟨Or.inr (Or.inr hz), hzlt⟩
    · ext z; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | rfl | hz, hzlt⟩
        · exact absurd hzlt (lt_irrefl _)
        · exact absurd hzlt hlt
        · exact ⟨hz, hzlt⟩
      · rintro ⟨hz, hzlt⟩; exact ⟨Or.inr (Or.inr hz), hzlt⟩
  have hx' : x ∉ D.filter (· < y) := fun h => hx (Finset.mem_filter.mp h).1
  have hy' : y ∉ D.filter (· < x) := fun h => hy (Finset.mem_filter.mp h).1
  rw [h1, h2, h3, h4]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hnot : ¬ y < x := not_lt.mpr (le_of_lt hlt)
    simp only [hlt, ↓reduceIte, hnot, Finset.card_insert_of_notMem hx', pow_succ]
    ring
  · have hnot : ¬ x < y := not_lt.mpr (le_of_lt hgt)
    simp only [hgt, ↓reduceIte, hnot, Finset.card_insert_of_notMem hy', pow_succ]
    ring

private lemma fermion_CAR {N : ℕ} (x y : S) :
    fermionAnn (N := N + 1) y * fermionCre (N := N + 1) x +
      fermionCre (N := N) x * fermionAnn (N := N) y =
      if x = y then 1 else 0 := by
  ext A B
  simp only [Matrix.add_apply, Matrix.mul_apply, fermionAnn, fermionCre_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Matrix.one_apply]
    by_cases hA : x ∈ A.1
    · have hsum1 :
          ∑ C : FockBasis S (N + 2),
            (if x ∈ C.1 ∧ C.1.erase x = A.1 then jwSign C.1 x else 0) *
            (if x ∈ C.1 ∧ C.1.erase x = B.1 then jwSign C.1 x else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro C _
        have : ¬ (x ∈ C.1 ∧ C.1.erase x = A.1) := by
          rintro ⟨_, her⟩
          have : x ∉ C.1.erase x := Finset.notMem_erase x C.1
          rw [her] at this
          exact this hA
        simp [this]
      rw [hsum1, zero_add]
      have hnum := congr_fun (congr_fun (fermionCre_mul_fermionAnn (N := N) x) A) B
      simp only [Matrix.mul_apply, fermionCre_apply, fermionAnn, numOp,
        Matrix.diagonal_apply] at hnum
      rw [hnum]
      by_cases hAB : A = B
      · subst hAB; simp [hA]
      · simp [hAB]
    · have hsum2 :
          ∑ C : FockBasis S N,
            (if x ∈ A.1 ∧ A.1.erase x = C.1 then jwSign A.1 x else 0) *
            (if x ∈ B.1 ∧ B.1.erase x = C.1 then jwSign B.1 x else 0) = 0 := by
        apply Finset.sum_eq_zero; intro C _; simp [hA]
      rw [hsum2, add_zero]
      have hcard : (insert x A.1).card = N + 2 := by
        rw [Finset.card_insert_of_notMem hA, A.2]
      let C0 : FockBasis S (N + 2) := ⟨insert x A.1, hcard⟩
      rw [Finset.sum_eq_single C0]
      · by_cases hAB : A = B
        · subst hAB
          simp [C0, hA, Finset.erase_insert hA, jwSign_mul_self]
        · have hne : ¬ (x ∈ C0.1 ∧ C0.1.erase x = B.1) := by
            rintro ⟨_, her⟩
            apply hAB
            apply Subtype.ext
            simpa [C0, Finset.erase_insert hA] using her
          simp [hAB, hne]
      · intro C _ hCne
        have : ¬ (x ∈ C.1 ∧ C.1.erase x = A.1) := by
          rintro ⟨hxC, her⟩
          apply hCne; apply Subtype.ext
          have := Finset.insert_erase hxC
          rw [her] at this
          exact this.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ C0) h
  · simp only [hxy, ↓reduceIte, Matrix.zero_apply]
    by_cases hcond : x ∈ A.1 ∧ y ∈ B.1 ∧ A.1.erase x = B.1.erase y
    · rcases hcond with ⟨hxA, hyB, her⟩
      set D := A.1.erase x
      have hxD : x ∉ D := Finset.notMem_erase x A.1
      have hyD : y ∉ D := by rw [her]; exact Finset.notMem_erase y B.1
      have hAeq : A.1 = insert x D := (Finset.insert_erase hxA).symm
      have hBeq : B.1 = insert y D := by rw [her]; exact (Finset.insert_erase hyB).symm
      have hyA : y ∉ A.1 := by rw [hAeq]; simp [Ne.symm hxy, hyD]
      have hxB : x ∉ B.1 := by rw [hBeq]; simp [hxy, hxD]
      have hDcard : D.card = N := by
        have h1 := Finset.card_erase_of_mem hxA
        have h2 := A.2
        change (A.1.erase x).card = N
        omega
      have hCcard : (insert y A.1).card = N + 2 := by
        rw [Finset.card_insert_of_notMem hyA, A.2]
      let D0 : FockBasis S N := ⟨D, hDcard⟩
      let C0 : FockBasis S (N + 2) := ⟨insert y A.1, hCcard⟩
      have hC0eq : C0.1 = insert x B.1 := by
        show insert y A.1 = insert x B.1
        rw [hAeq, hBeq, Finset.insert_comm]
      rw [Finset.sum_eq_single C0, Finset.sum_eq_single D0]
      · have hC0y : y ∈ C0.1 ∧ C0.1.erase y = A.1 :=
          ⟨Finset.mem_insert_self y A.1, Finset.erase_insert hyA⟩
        have hC0x : x ∈ C0.1 ∧ C0.1.erase x = B.1 := by
          rw [hC0eq]; exact ⟨Finset.mem_insert_self x B.1, Finset.erase_insert hxB⟩
        have hD0a : x ∈ A.1 ∧ D = D0.1 := ⟨hxA, rfl⟩
        have hD0b : y ∈ B.1 ∧ B.1.erase y = D0.1 := ⟨hyB, her.symm⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd hC0y h),
          ite_eq_left_iff.mpr (fun h => absurd hC0x h),
          ite_eq_left_iff.mpr (fun h => absurd hD0a h),
          ite_eq_left_iff.mpr (fun h => absurd hD0b h)]
        show jwSign (insert y A.1) y * jwSign C0.1 x + jwSign A.1 x * jwSign B.1 y = 0
        rw [hC0eq, hAeq, hBeq, jwSign_insert_of_not_mem hxD hyD hxy]
        ring
      · intro E _ hEne
        have : ¬ (x ∈ A.1 ∧ D = E.1) := by
          rintro ⟨_, h⟩; exact hEne (Subtype.ext h.symm)
        rw [ite_eq_right_iff.mpr (fun h => absurd h this), zero_mul]
      · intro h; exact absurd (Finset.mem_univ D0) h
      · intro C _ hCne
        have : ¬ (y ∈ C.1 ∧ C.1.erase y = A.1) := by
          rintro ⟨hyC, h⟩
          apply hCne; apply Subtype.ext
          have := Finset.insert_erase hyC
          rw [h] at this; exact this.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ C0) h
    · have hsum1 :
          ∑ C : FockBasis S (N + 2),
            (if y ∈ C.1 ∧ C.1.erase y = A.1 then jwSign C.1 y else 0) *
            (if x ∈ C.1 ∧ C.1.erase x = B.1 then jwSign C.1 x else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro C _
        by_cases h1 : (y ∈ C.1 ∧ C.1.erase y = A.1) ∧ (x ∈ C.1 ∧ C.1.erase x = B.1)
        · rcases h1 with ⟨⟨hyC, hCA⟩, ⟨hxC, hCB⟩⟩
          exfalso; apply hcond
          refine ⟨?_, ?_, ?_⟩
          · rw [← hCA]; exact Finset.mem_erase.mpr ⟨hxy, hxC⟩
          · rw [← hCB]; exact Finset.mem_erase.mpr ⟨Ne.symm hxy, hyC⟩
          · rw [← hCA, ← hCB, Finset.erase_right_comm]
        · by_cases h1a : y ∈ C.1 ∧ C.1.erase y = A.1
          · have h1b : ¬ (x ∈ C.1 ∧ C.1.erase x = B.1) := fun hb => h1 ⟨h1a, hb⟩
            simp [h1a, h1b]
          · simp [h1a]
      have hsum2 :
          ∑ D : FockBasis S N,
            (if x ∈ A.1 ∧ A.1.erase x = D.1 then jwSign A.1 x else 0) *
            (if y ∈ B.1 ∧ B.1.erase y = D.1 then jwSign B.1 y else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro D _
        by_cases h2 : (x ∈ A.1 ∧ A.1.erase x = D.1) ∧ (y ∈ B.1 ∧ B.1.erase y = D.1)
        · rcases h2 with ⟨⟨hxA, hAD⟩, ⟨hyB, hBD⟩⟩
          exact absurd ⟨hxA, hyB, hAD.trans hBD.symm⟩ hcond
        · by_cases h2a : x ∈ A.1 ∧ A.1.erase x = D.1
          · have h2b : ¬ (y ∈ B.1 ∧ B.1.erase y = D.1) := fun hb => h2 ⟨h2a, hb⟩
            simp [h2a, h2b]
          · simp [h2a]
      rw [hsum1, hsum2, add_zero]

/-! ### Part 2: Exterior power `extPow n M`, Laplace expansion, Cauchy--Binet, and PosDef -/

private def extPow (n : ℕ) (M : Matrix S S ℂ) :
    Matrix (FockBasis S n) (FockBasis S n) ℂ :=
  fun A B => (M.submatrix (A.1.orderEmbOfFin A.2) (B.1.orderEmbOfFin B.2)).det

omit [Fintype S] in
private lemma extPow_zero (M : Matrix S S ℂ) :
    extPow 0 M = (1 : Matrix (FockBasis S 0) (FockBasis S 0) ℂ) := by
  ext A B
  have hAB : A = B := Subtype.ext ((Finset.card_eq_zero.mp A.2).trans (Finset.card_eq_zero.mp B.2).symm)
  subst hAB
  simp [extPow]

omit [Fintype S] in
private lemma extPow_one (n : ℕ) :
    extPow n (1 : Matrix S S ℂ) = (1 : Matrix (FockBasis S n) (FockBasis S n) ℂ) := by
  ext A B
  simp only [extPow, Matrix.one_apply]
  by_cases hAB : A = B
  · subst hAB
    have hsub : (1 : Matrix S S ℂ).submatrix (A.1.orderEmbOfFin A.2) (A.1.orderEmbOfFin A.2) = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : A.1.orderEmbOfFin A.2 i ≠ A.1.orderEmbOfFin A.2 j :=
          (A.1.orderEmbOfFin A.2).injective.ne hij
        simp [hij, hne]
    rw [hsub, Matrix.det_one]
    simp
  · simp only [hAB, ↓reduceIte]
    have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    have hnot : ¬ A.1 ⊆ B.1 := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [A.2, B.2]))
    rcases Finset.not_subset.mp hnot with ⟨x, hxA, hxB⟩
    have hxrange : x ∈ Set.range (A.1.orderEmbOfFin A.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hxA
    rcases hxrange with ⟨i, hi⟩
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp only [Matrix.submatrix_apply, Matrix.one_apply, hi]
    have hjB : B.1.orderEmbOfFin B.2 j ∈ B.1 := Finset.orderEmbOfFin_mem B.1 B.2 j
    have : x ≠ B.1.orderEmbOfFin B.2 j := fun h => hxB (h ▸ hjB)
    simp [this]

omit [Fintype S] in
private lemma extPow_conjTranspose (n : ℕ) (M : Matrix S S ℂ) :
    (extPow n M)ᴴ = extPow n Mᴴ := by
  ext A B
  simp only [Matrix.conjTranspose_apply, extPow]
  rw [← Matrix.det_conjTranspose]
  congr 1

omit [Fintype S] in
private lemma orderEmbOfFin_filter_lt_card {n : ℕ} (A : FockBasis S n) (j : Fin n) :
    (A.1.filter (fun z => z < A.1.orderEmbOfFin A.2 j)).card = j.val := by
  let e := A.1.orderEmbOfFin A.2
  have himg : A.1.filter (fun z => z < e j) = (Finset.univ.filter (fun k : Fin n => k < j)).image e := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hz, hzlt⟩
      have : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hz
      rcases this with ⟨k, rfl⟩
      exact ⟨k, e.lt_iff_lt.mp hzlt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem A.1 A.2 k, e.lt_iff_lt.mpr hk⟩
  rw [himg, Finset.card_image_of_injective _ e.injective]
  have : Finset.univ.filter (fun k : Fin n => k < j) = Finset.Iio j := by
    ext k; simp
  rw [this, Fin.card_Iio]

omit [Fintype S] in
private lemma orderEmbOfFin_erase_eq_succAbove {n : ℕ} (A : FockBasis S (n + 1))
    (j : Fin (n + 1)) (hcard : (A.1.erase (A.1.orderEmbOfFin A.2 j)).card = n) :
    (A.1.erase (A.1.orderEmbOfFin A.2 j)).orderEmbOfFin hcard =
      (Fin.succAboveOrderEmb j).trans (A.1.orderEmbOfFin A.2) := by
  let e := A.1.orderEmbOfFin A.2
  let f : Fin n ↪o S := (Fin.succAboveOrderEmb j).trans e
  have hrange : Set.range f = ↑(A.1.erase (e j)) := by
    ext z
    simp only [Set.mem_range, f, RelEmbedding.coe_trans, Function.comp_apply,
      Fin.succAboveOrderEmb_apply, Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨e.injective.ne (Fin.succAbove_ne j k), Finset.orderEmbOfFin_mem A.1 A.2 _⟩
    · rintro ⟨hne, hz⟩
      have : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hz
      rcases this with ⟨i, rfl⟩
      have hij : i ≠ j := fun h => hne (congrArg e h)
      rcases Fin.exists_succAbove_eq hij with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
  exact (Finset.orderEmbOfFin_unique' hcard fun k => by
    rw [← Finset.mem_coe, ← hrange]; exact ⟨k, rfl⟩).symm

private lemma fermionAnn_mul_extPow (n : ℕ) (M : Matrix S S ℂ) (x : S) :
    fermionAnn (N := n) x * extPow (n + 1) M =
      extPow n M * (∑ y : S, M x y • fermionAnn (N := n) y) := by
  ext B A
  let b := B.1.orderEmbOfFin B.2
  let a := A.1.orderEmbOfFin A.2
  have hRHS :
      (extPow n M * (∑ y : S, M x y • fermionAnn (N := n) y)) B A =
        ∑ j : Fin (n + 1), (-1 : ℂ) ^ (j : ℕ) * M x (a j) *
          (M.submatrix b (fun k : Fin n => a (j.succAbove k))).det := by
    rw [Matrix.mul_sum]
    simp only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ A.1)]
    · have himg : Finset.univ.image a = A.1 := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact Set.ext_iff.mp (Finset.range_orderEmbOfFin A.1 A.2) z
      rw [← himg, Finset.sum_image (fun i _ j _ h => a.injective h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjA : a j ∈ A.1 := Finset.orderEmbOfFin_mem A.1 A.2 j
      have hcard : (A.1.erase (a j)).card = n := by
        have h1 := Finset.card_erase_of_mem hjA
        have h2 := A.2
        omega
      let Aj : FockBasis S n := ⟨A.1.erase (a j), hcard⟩
      have hmul : (extPow n M * fermionAnn (N := n) (a j)) B A =
          jwSign A.1 (a j) * (M.submatrix b (fun k : Fin n => a (j.succAbove k))).det := by
        rw [Matrix.mul_apply, Finset.sum_eq_single Aj]
        · simp only [fermionAnn, Aj, hjA, and_self, ↓reduceIte, extPow]
          rw [orderEmbOfFin_erase_eq_succAbove A j hcard]
          have hfun : ⇑((Fin.succAboveOrderEmb j).trans (A.1.orderEmbOfFin A.2)) =
              fun k : Fin n => a (j.succAbove k) := rfl
          rw [hfun]
          ring
        · intro C _ hCne
          have : ¬ (a j ∈ A.1 ∧ A.1.erase (a j) = C.1) := by
            rintro ⟨_, h⟩; exact hCne (Subtype.ext h.symm)
          simp [fermionAnn, this]
        · intro h; exact absurd (Finset.mem_univ Aj) h
      rw [hmul]
      have hsign : jwSign A.1 (a j) = (-1 : ℂ) ^ (j : ℕ) := by
        unfold jwSign
        rw [orderEmbOfFin_filter_lt_card A j]
      rw [hsign]
      ring
    · intro y _ hyA
      have : (extPow n M * fermionAnn (N := n) y) B A = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro C _; simp [fermionAnn, hyA]
      rw [this, mul_zero]
  rw [hRHS]
  by_cases hxB : x ∈ B.1
  · have hLHS : (fermionAnn (N := n) x * extPow (n + 1) M) B A = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro C _
      have : ¬ (x ∈ C.1 ∧ C.1.erase x = B.1) := by
        rintro ⟨_, h⟩
        have := Finset.notMem_erase x C.1
        rw [h] at this; exact this hxB
      simp [fermionAnn, this]
    rw [hLHS]
    let Nmat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      fun i j => Fin.cases (M x (a j)) (fun i' => M (b i') (a j)) i
    have hdet_eq : Nmat.det =
        ∑ j : Fin (n + 1), (-1 : ℂ) ^ (j : ℕ) * M x (a j) *
          (M.submatrix b (fun k : Fin n => a (j.succAbove k))).det := by
      rw [Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
    rw [← hdet_eq]
    have hxrange : x ∈ Set.range b := by rw [Finset.range_orderEmbOfFin]; exact hxB
    rcases hxrange with ⟨i0, hi0⟩
    symm
    apply Matrix.det_zero_of_row_eq (i := 0) (j := i0.succ) (Fin.succ_ne_zero i0).symm
    ext j
    simp [Nmat, hi0]
  · have hCcard : (insert x B.1).card = n + 1 := by
      rw [Finset.card_insert_of_notMem hxB, B.2]
    let C0 : FockBasis S (n + 1) := ⟨insert x B.1, hCcard⟩
    let c := C0.1.orderEmbOfFin C0.2
    have hLHS : (fermionAnn (N := n) x * extPow (n + 1) M) B A =
        jwSign C0.1 x * (M.submatrix c a).det := by
      rw [Matrix.mul_apply, Finset.sum_eq_single C0]
      · simp [fermionAnn, extPow, C0, Finset.erase_insert hxB, c, a]
      · intro C _ hCne
        have : ¬ (x ∈ C.1 ∧ C.1.erase x = B.1) := by
          rintro ⟨hxC, h⟩
          apply hCne; apply Subtype.ext
          have := Finset.insert_erase hxC
          rw [h] at this; exact this.symm
        simp [fermionAnn, this]
      · intro h; exact absurd (Finset.mem_univ C0) h
    rw [hLHS]
    have hxC0 : x ∈ Set.range c := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self x B.1
    rcases hxC0 with ⟨k, hk⟩
    have hsign : jwSign C0.1 x = (-1 : ℂ) ^ (k : ℕ) := by
      unfold jwSign
      rw [← hk, orderEmbOfFin_filter_lt_card C0 k]
    have her : C0.1.erase (c k) = B.1 := by
      rw [hk]; exact Finset.erase_insert hxB
    have hcomp : (Fin.succAboveOrderEmb k).trans c = b := by
      have hcard' : (C0.1.erase (c k)).card = n := by rw [her]; exact B.2
      have h1 := orderEmbOfFin_erase_eq_succAbove C0 k hcard'
      rw [← h1]
      exact (Finset.orderEmbOfFin_unique' hcard'
        (fun i => by rw [her]; exact Finset.orderEmbOfFin_mem B.1 B.2 i)).symm
    rw [Matrix.det_succ_row _ k, hsign, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : (M.submatrix c a).submatrix k.succAbove j.succAbove =
        M.submatrix b (fun r : Fin n => a (j.succAbove r)) := by
      ext r s
      simp only [Matrix.submatrix_apply]
      have hcr : c (k.succAbove r) = b r := by
        have := congrArg (fun f : Fin n ↪o S => f r) hcomp
        simpa using this
      rw [hcr]
    rw [hsub, Matrix.submatrix_apply, hk, pow_add]
    have hsq : (-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (k : ℕ) = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (-1 : ℂ) ^ (k : ℕ) *
          ((-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (j : ℕ) * M x (a j) *
            (M.submatrix b (fun r => a (j.succAbove r))).det)
        = ((-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (k : ℕ)) *
            ((-1 : ℂ) ^ (j : ℕ) * M x (a j) *
              (M.submatrix b (fun r => a (j.succAbove r))).det) := by ring
      _ = (-1 : ℂ) ^ (j : ℕ) * M x (a j) *
            (M.submatrix b (fun r => a (j.succAbove r))).det := by rw [hsq, one_mul]

private lemma extPow_mul_fermionCre (n : ℕ) (M : Matrix S S ℂ) (x : S) :
    extPow (n + 1) M * fermionCre (N := n) x =
      (∑ y : S, M y x • fermionCre (N := n) y) * extPow n M := by
  have h := congrArg Matrix.conjTranspose (fermionAnn_mul_extPow n Mᴴ x)
  simp only [Matrix.conjTranspose_mul, extPow_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_apply,
    star_star] at h
  simpa [fermionCre] using h

private lemma extPow_mul (n : ℕ) (A B : Matrix S S ℂ) :
    extPow n (A * B) = extPow n A * extPow n B := by
  induction n with
  | zero =>
    rw [extPow_zero, extPow_zero, extPow_zero, mul_one]
  | succ n ih =>
    have hstep : ∀ x : S,
        fermionAnn (N := n) x * extPow (n + 1) (A * B) =
          fermionAnn (N := n) x * (extPow (n + 1) A * extPow (n + 1) B) := by
      intro x
      rw [fermionAnn_mul_extPow, ih, ← Matrix.mul_assoc, fermionAnn_mul_extPow]
      conv_rhs => rw [Matrix.mul_assoc (extPow n A), Matrix.sum_mul]
      simp only [Matrix.smul_mul, fermionAnn_mul_extPow, Matrix.mul_sum, Matrix.mul_smul]
      conv_rhs =>
        arg 2; ext y
        rw [Finset.smul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_smul, Matrix.mul_assoc]
    have hsum :
        (∑ x : S, fermionCre (N := n) x * fermionAnn (N := n) x) * extPow (n + 1) (A * B) =
          (∑ x : S, fermionCre (N := n) x * fermionAnn (N := n) x) *
            (extPow (n + 1) A * extPow (n + 1) B) := by
      simp only [Matrix.sum_mul, Matrix.mul_assoc]
      exact Finset.sum_congr rfl fun x _ => by rw [hstep x]
    simp only [fermionCre_mul_fermionAnn, sum_numOp, Matrix.smul_mul, one_mul] at hsum
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact smul_right_injective (Matrix (FockBasis S (n + 1)) (FockBasis S (n + 1)) ℂ) hne hsum

private lemma extPow_posDef (n : ℕ) {G : Matrix S S ℝ} (hG : G.PosDef) :
    (extPow n (G.map Complex.ofReal)).PosDef := by
  classical
  have hH : G.IsHermitian := hG.1
  let U : Matrix S S ℝ := (hH.eigenvectorUnitary : Matrix S S ℝ)
  let d : S → ℝ := hH.eigenvalues
  have hd_pos : ∀ i : S, 0 < d i := hG.eigenvalues_pos
  let Dsqrt : Matrix S S ℝ := Matrix.diagonal (fun i => Real.sqrt (d i))
  let Dinv : Matrix S S ℝ := Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹)
  let Rr : Matrix S S ℝ := Dsqrt * Uᵀ
  let Rinvr : Matrix S S ℝ := U * Dinv
  have hU_mul' : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hG_eq : G = Rrᵀ * Rr := by
    have hspec := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
    have hDsq : Dsqrt * Dsqrt = Matrix.diagonal d := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      exact Real.mul_self_sqrt (le_of_lt (hd_pos i))
    have hdiag_eq : Matrix.diagonal (id ∘ d) = Matrix.diagonal d := rfl
    calc G = U * Matrix.diagonal d * Uᵀ := by simpa [U, d, hdiag_eq] using hspec
      _ = U * (Dsqrt * Dsqrt) * Uᵀ := by rw [hDsq]
      _ = (U * Dsqrt) * (Dsqrt * Uᵀ) := by simp [Matrix.mul_assoc]
      _ = Rrᵀ * Rr := by
        simp [Rr, Dsqrt, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hRinv_mul : Rinvr * Rr = 1 := by
    calc Rinvr * Rr = U * (Dinv * Dsqrt) * Uᵀ := by simp [Rinvr, Rr, Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
        congr 2
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext i
        exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hd_pos i))
      _ = 1 := by rw [Matrix.mul_one, hU_mul']
  let R : Matrix S S ℂ := Rr.map Complex.ofReal
  let Rinv : Matrix S S ℂ := Rinvr.map Complex.ofReal
  have hGc : G.map Complex.ofReal = Rᴴ * R := by
    rw [hG_eq, map_ofReal_mul]
    congr 1
    ext i j
    simp [R, Matrix.conjTranspose_apply]
  have hRinvR : Rinv * R = 1 := by
    calc Rinv * R = (Rinvr * Rr).map Complex.ofReal := (map_ofReal_mul Rinvr Rr).symm
      _ = (1 : Matrix S S ℝ).map Complex.ofReal := by rw [hRinv_mul]
      _ = 1 := map_ofReal_one
  have hE_eq : extPow n (G.map Complex.ofReal) = (extPow n R)ᴴ * extPow n R := by
    rw [hGc, extPow_mul, extPow_conjTranspose]
  have hE_left_inv : extPow n Rinv * extPow n R = 1 := by
    rw [← extPow_mul, hRinvR, extPow_one]
  rw [hE_eq, Matrix.posDef_iff_dotProduct_mulVec_of_complex]
  intro v hv
  have hw_ne : extPow n R *ᵥ v ≠ 0 := by
    intro hw
    apply hv
    calc v = (1 : Matrix _ _ ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (extPow n Rinv * extPow n R) *ᵥ v := by rw [hE_left_inv]
      _ = extPow n Rinv *ᵥ (extPow n R *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw, Matrix.mulVec_zero]
  have hdot : star v ⬝ᵥ (((extPow n R)ᴴ * extPow n R) *ᵥ v) =
      star (extPow n R *ᵥ v) ⬝ᵥ (extPow n R *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [hdot]
  have h1 := Matrix.posDef_iff_dotProduct_mulVec_of_complex.mp
    (Matrix.PosDef.one (n := FockBasis S n) (R := ℂ)) (extPow n R *ᵥ v) hw_ne
  simpa [Matrix.one_mulVec] using h1

/-! ### Part 3: Trace / PosSemidef / Lieb spin-reflection lemmas -/

private lemma trace_unitary_diag_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U B : Matrix ι ι ℂ) (d : ι → ℂ) :
    ((U * Matrix.diagonal d * Uᴴ) * B).trace =
      ∑ i : ι, d i * ((Uᴴ * B * U) i i) := by
  have hcyc : ((U * Matrix.diagonal d * Uᴴ) * B).trace =
      (Matrix.diagonal d * (Uᴴ * B * U)).trace := by
    have h1 : (U * Matrix.diagonal d * Uᴴ) * B = U * (Matrix.diagonal d * (Uᴴ * B)) := by
      simp [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma posSemidef_trace_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : Matrix ι ι ℂ := (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)
  let d : ι → ℝ := hA.1.eigenvalues
  have hd : ∀ i, 0 ≤ d i := hA.eigenvalues_nonneg
  have hAeq : A = U * Matrix.diagonal (Complex.ofReal ∘ d) * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.1.spectral_theorem
  rw [hAeq, trace_unitary_diag_mul, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hB' : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  have hdiag : 0 ≤ (Uᴴ * B * U) i i := hB'.diag_nonneg
  have hdiag_re : 0 ≤ ((Uᴴ * B * U) i i).re := (Complex.le_def.mp hdiag).1
  simp only [Function.comp_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact mul_nonneg (hd i) hdiag_re

private lemma posSemidef_posDef_trace_mul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hAne : A ≠ 0) (hB : B.PosDef) :
    0 < (A * B).trace.re := by
  let U : Matrix ι ι ℂ := (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)
  let d : ι → ℝ := hA.1.eigenvalues
  have hd : ∀ i, 0 ≤ d i := hA.eigenvalues_nonneg
  have hAeq : A = U * Matrix.diagonal (Complex.ofReal ∘ d) * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.1.spectral_theorem
  have hU_unit : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hBdiag_pos : ∀ i : ι, 0 < ((Uᴴ * B * U) i i).re := by
    intro i
    let u : ι → ℂ := U *ᵥ Pi.single i 1
    have hu_ne : u ≠ 0 := by
      intro hu
      have h1 : (Uᴴ * U) *ᵥ Pi.single i (1 : ℂ) = 0 := by
        rw [← Matrix.mulVec_mulVec]
        change Uᴴ *ᵥ u = 0
        rw [hu, Matrix.mulVec_zero]
      rw [hU_unit, Matrix.one_mulVec] at h1
      have := congr_fun h1 i
      simp at this
    have heq : (Uᴴ * B * U) i i = star u ⬝ᵥ (B *ᵥ u) := by
      have h1 : (Uᴴ * B * U) i i =
          dotProduct (star (Pi.single i (1 : ℂ))) ((Uᴴ * B * U) *ᵥ Pi.single i 1) := by
        simp
      rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star]
    rw [heq]
    exact hB.re_dotProduct_pos hu_ne
  have hex : ∃ i₀ : ι, 0 < d i₀ := by
    by_contra hall
    push Not at hall
    have hd0 : Complex.ofReal ∘ d = 0 := by
      ext i
      have : d i = 0 := le_antisymm (hall i) (hd i)
      simp [this]
    apply hAne
    rw [hAeq, hd0]
    simp
  rcases hex with ⟨i₀, hi₀⟩
  rw [hAeq, trace_unitary_diag_mul, Complex.re_sum]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simp only [Function.comp_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_nonneg (hd i) (le_of_lt (hBdiag_pos i))
  · simp only [Function.comp_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_pos hi₀ (hBdiag_pos i₀)

private lemma exists_absMat_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ A : Matrix ι ι ℂ,
      A.PosSemidef ∧
      A * A = H * H ∧
      ∀ L : Matrix ι ι ℂ, L.IsHermitian →
        (H * L * H * L).trace.re ≤ (A * L * A * L).trace.re := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let d : ι → ℝ := hH.eigenvalues
  let dabs : ι → ℝ := fun i => |d i|
  let D : Matrix ι ι ℂ := Matrix.diagonal (Complex.ofReal ∘ d)
  let Dabs : Matrix ι ι ℂ := Matrix.diagonal (Complex.ofReal ∘ dabs)
  let A : Matrix ι ι ℂ := U * Dabs * Uᴴ
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hHeq : H = U * D * Uᴴ := by
    simpa [U, D, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  refine ⟨A, ?_, ?_, ?_⟩
  · have hDabs : Dabs.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact complex_ofReal_nonneg (abs_nonneg (d i))
    exact hDabs.mul_mul_conjTranspose_same U
  · have hDsq : Dabs * Dabs = D * D := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      simp only [Function.comp_apply, dabs]
      norm_cast
      rw [← sq, ← sq, sq_abs]
    calc A * A = U * Dabs * (Uᴴ * U) * Dabs * Uᴴ := by simp [A, Matrix.mul_assoc]
      _ = U * (Dabs * Dabs) * Uᴴ := by rw [hU_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hDsq]
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by rw [hU_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = H * H := by simp [hHeq, Matrix.mul_assoc]
  · intro L hL
    let M : Matrix ι ι ℂ := Uᴴ * L * U
    have hM : M.IsHermitian := by
      change (Uᴴ * L * U)ᴴ = Uᴴ * L * U
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hL.eq, Matrix.mul_assoc]
    have htr_diag : ∀ f : ι → ℝ,
        ((U * Matrix.diagonal (Complex.ofReal ∘ f) * Uᴴ) * L *
          (U * Matrix.diagonal (Complex.ofReal ∘ f) * Uᴴ) * L).trace.re =
        ∑ i : ι, ∑ j : ι, f i * f j * Complex.normSq (M i j) := by
      intro f
      let Df := Matrix.diagonal (Complex.ofReal ∘ f)
      have hcyc : ((U * Df * Uᴴ) * L * (U * Df * Uᴴ) * L).trace =
          (Df * M * Df * M).trace := by
        have h1 : (U * Df * Uᴴ) * L * (U * Df * Uᴴ) * L =
            U * (Df * M * Df * (Uᴴ * L)) := by simp [M, Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_comm]
        simp [M, Matrix.mul_assoc]
      rw [hcyc]
      have hexp : (Df * M * Df * M).trace =
          ∑ i : ι, ∑ j : ι, (f i : ℂ) * (f j : ℂ) * (M i j * M j i) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Df, Matrix.diagonal_apply,
          Function.comp_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          mul_ite, mul_zero, Finset.sum_ite_eq']
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hMji : M j i = star (M i j) := by
        have := congr_fun (congr_fun hM.eq j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hMji, Complex.star_def, Complex.mul_conj]
      norm_cast
    rw [hHeq, htr_diag d]
    change _ ≤ ((U * Matrix.diagonal (Complex.ofReal ∘ dabs) * Uᴴ) * L *
      (U * Matrix.diagonal (Complex.ofReal ∘ dabs) * Uᴴ) * L).trace.re
    rw [htr_diag dabs]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    calc d i * d j ≤ |d i * d j| := le_abs_self _
      _ = dabs i * dabs j := abs_mul _ _

/-! ### Part 4: Algebraic identity for `Q(G_{N+1}) + 2(N+1)μ G_{N+1}` -/

private lemma secondQuantHop_isHermitian (N : ℕ) {T : Matrix S S ℝ} (hTsym : T.IsSymm) :
    (secondQuantHop N T).IsHermitian := by
  change (secondQuantHop N T)ᴴ = secondQuantHop N T
  unfold secondQuantHop
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    fermionCre, Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hxy : T y x = T x y := congr_fun (congr_fun hTsym.eq x) y
  rw [hxy]

omit [Fintype S] in
private lemma numOp_isHermitian (N : ℕ) (x : S) :
    (numOp (S := S) N x).IsHermitian := by
  change (numOp N x)ᴴ = numOp N x
  ext A B
  simp only [Matrix.conjTranspose_apply, numOp, Matrix.diagonal_apply]
  by_cases hAB : B = A
  · subst hAB; split_ifs <;> simp
  · have hBA : A ≠ B := Ne.symm hAB
    simp [hAB, hBA]

private lemma secondQuantHop_mul_extPow (N : ℕ) {T G : Matrix S S ℝ} {μ : ℝ}
    (hG : (T + μ • (1 : Matrix S S ℝ)) * G = 1) :
    secondQuantHop N T * extPow (N + 1) (G.map Complex.ofReal) =
      (∑ x : S, fermionCre (N := N) x * extPow N (G.map Complex.ofReal) * fermionAnn (N := N) x) -
      ((((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) • extPow (N + 1) (G.map Complex.ofReal) := by
  let Gc : Matrix S S ℂ := G.map Complex.ofReal
  let Tc : Matrix S S ℂ := T.map Complex.ofReal
  have hTG : Tc * Gc = 1 - (μ : ℂ) • Gc := by
    have h1 : T * G = 1 - μ • G := by
      have := hG
      rw [Matrix.add_mul, Matrix.smul_mul, one_mul] at this
      exact eq_sub_of_add_eq this
    calc Tc * Gc = (T * G).map Complex.ofReal := (map_ofReal_mul T G).symm
      _ = (1 - μ • G).map Complex.ofReal := by rw [h1]
      _ = 1 - (μ : ℂ) • Gc := by rw [map_ofReal_sub, map_ofReal_one, map_ofReal_smul]
  unfold secondQuantHop
  rw [Matrix.sum_mul]
  have hstep1 :
      ∑ x : S, (∑ y : S, (T x y : ℂ) • (fermionCre (N := N) x * fermionAnn (N := N) y)) *
        extPow (N + 1) Gc =
      ∑ x : S, ∑ z : S, (Tc * Gc) x z •
        (fermionCre (N := N) x * extPow N Gc * fermionAnn (N := N) z) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.sum_mul]
    have hinner : ∀ y : S,
        (T x y : ℂ) • (fermionCre (N := N) x * fermionAnn (N := N) y) * extPow (N + 1) Gc =
          ∑ z : S, (T x y : ℂ) • (Gc y z •
            (fermionCre (N := N) x * extPow N Gc * fermionAnn (N := N) z)) := by
      intro y
      rw [Matrix.smul_mul, Matrix.mul_assoc, fermionAnn_mul_extPow, Matrix.mul_sum,
        Matrix.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul]
    rfl
  rw [hstep1]
  have hstep2 :
      ∑ x : S, ∑ z : S, (Tc * Gc) x z •
        (fermionCre (N := N) x * extPow N Gc * fermionAnn (N := N) z) =
      (∑ x : S, fermionCre (N := N) x * extPow N Gc * fermionAnn (N := N) x) -
      (μ : ℂ) • (∑ x : S, fermionCre (N := N) x *
        (extPow N Gc * ∑ z : S, Gc x z • fermionAnn (N := N) z)) := by
    simp only [hTG, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      sub_smul, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [Ne.symm hzx]
      · intro h; exact absurd (Finset.mem_univ x) h
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_sum, Matrix.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [hstep2]
  have hstep3 :
      ∑ x : S, fermionCre (N := N) x * (extPow N Gc * ∑ z : S, Gc x z • fermionAnn (N := N) z) =
        ((N + 1 : ℕ) : ℂ) • extPow (N + 1) Gc := by
    have hrew : ∀ x : S,
        fermionCre (N := N) x * (extPow N Gc * ∑ z : S, Gc x z • fermionAnn (N := N) z) =
          numOp (N + 1) x * extPow (N + 1) Gc := by
      intro x
      rw [← fermionAnn_mul_extPow, ← Matrix.mul_assoc, fermionCre_mul_fermionAnn]
    simp_rw [hrew, ← Matrix.sum_mul, sum_numOp, Matrix.smul_mul, one_mul]
  rw [hstep3, smul_smul]
  have hc : (μ : ℂ) * ((N + 1 : ℕ) : ℂ) = ((((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc]

private lemma Q_extPow_posSemidef (N : ℕ) {T G : Matrix S S ℝ} {μ U : ℝ}
    (hTsym : T.IsSymm) (hG : (T + μ • (1 : Matrix S S ℝ)) * G = 1)
    (hGpd : G.PosDef) (hU0 : 0 ≤ U) (hUG : ∀ x : S, U * G x x ≤ 2) :
    let K := secondQuantHop N T
    let Gc := G.map Complex.ofReal
    let GN1 := extPow (N + 1) Gc
    (K * GN1 + GN1 * K - (U : ℂ) • (∑ x : S, numOp (N + 1) x * GN1 * numOp (N + 1) x) +
      ((2 * ((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) • GN1).PosSemidef := by
  intro K Gc GN1
  set GN := extPow N Gc
  have hGsym : Gc.IsHermitian := by
    change Gcᴴ = Gc
    ext i j
    have hij := congr_fun (congr_fun hGpd.1.eq i) j
    simp only [Gc, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg Complex.ofReal hij
  have hGN1_herm : GN1.IsHermitian := by
    change GN1ᴴ = GN1
    rw [show GN1 = extPow (N + 1) Gc from rfl, extPow_conjTranspose, hGsym.eq]
  have hGN_herm : GN.IsHermitian := by
    change GNᴴ = GN
    rw [show GN = extPow N Gc from rfl, extPow_conjTranspose, hGsym.eq]
  have hK_herm : K.IsHermitian := secondQuantHop_isHermitian N hTsym
  have hKG : K * GN1 =
      (∑ x : S, fermionCre (N := N) x * GN * fermionAnn (N := N) x) -
      ((((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) • GN1 :=
    secondQuantHop_mul_extPow N hG
  have hGK : GN1 * K =
      (∑ x : S, fermionCre (N := N) x * GN * fermionAnn (N := N) x) -
      ((((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) • GN1 := by
    have h := congrArg Matrix.conjTranspose hKG
    rw [Matrix.conjTranspose_mul, hGN1_herm.eq, hK_herm.eq, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hGN1_herm.eq] at h
    have hstar : star ((((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) = ((((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) := by
      simp
    rw [hstar] at h
    have hsum : ∑ x : S, (fermionCre (N := N) x * GN * fermionAnn (N := N) x)ᴴ =
        ∑ x : S, fermionCre (N := N) x * GN * fermionAnn (N := N) x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hGN_herm.eq]
      simp [fermionCre, Matrix.mul_assoc]
    rw [hsum] at h
    exact h
  have hanticomm : K * GN1 + GN1 * K + ((2 * ((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) • GN1 =
      (2 : ℂ) • (∑ x : S, fermionCre (N := N) x * GN * fermionAnn (N := N) x) := by
    rw [hKG, hGK]
    set c : ℂ := ((((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ)
    set Ssum := ∑ x : S, fermionCre (N := N) x * GN * fermionAnn (N := N) x
    have h2 : ((2 * ((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) = c + c := by
      simp only [c]; push_cast; ring
    rw [h2, add_smul, two_smul]
    abel
  have hGN_psd : GN.PosSemidef := (extPow_posDef N hGpd).posSemidef
  cases N with
  | zero =>
    have hL : ∀ x : S, numOp 1 x * GN1 * numOp 1 x =
        (G x x : ℂ) • (fermionCre (N := 0) x * GN * fermionAnn (N := 0) x) := by
      intro x
      have h1 : numOp 1 x * GN1 * numOp 1 x =
          fermionCre (N := 0) x * (fermionAnn (N := 0) x * GN1 * fermionCre (N := 0) x) *
            fermionAnn (N := 0) x := by
        rw [← fermionCre_mul_fermionAnn]; simp [Matrix.mul_assoc]
      have hmid : fermionAnn (N := 0) x * GN1 * fermionCre (N := 0) x = (G x x : ℂ) • GN := by
        rw [show GN1 = extPow 1 Gc from rfl, fermionAnn_mul_extPow, Matrix.mul_assoc,
          Matrix.sum_mul]
        have hsum : ∑ y : S, Gc x y • fermionAnn (N := 0) y * fermionCre (N := 0) x =
            (G x x : ℂ) • (1 : Matrix (FockBasis S 0) (FockBasis S 0) ℂ) := by
          simp_rw [Matrix.smul_mul, fermionAnn_mul_fermionCre_zero]
          rw [Finset.sum_eq_single x]
          · simp [Gc]
          · intro y _ hyx; simp [Ne.symm hyx]
          · intro h; exact absurd (Finset.mem_univ x) h
        rw [hsum, Matrix.mul_smul, Matrix.mul_one]
      rw [h1, hmid, Matrix.mul_smul, Matrix.smul_mul]
    have htotal :
        K * GN1 + GN1 * K - (U : ℂ) • (∑ x : S, numOp 1 x * GN1 * numOp 1 x) +
          ((2 * ((0 + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) • GN1 =
        ∑ x : S, ((2 - U * G x x : ℝ) : ℂ) •
          ((fermionAnn (N := 0) x)ᴴ * GN * fermionAnn (N := 0) x) := by
      rw [sub_add_eq_add_sub, hanticomm]
      simp_rw [hL]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_smul, ← sub_smul]
      push_cast
      rfl
    rw [htotal]
    apply Matrix.posSemidef_sum
    intro x _
    exact (hGN_psd.conjTranspose_mul_mul_same (fermionAnn (N := 0) x)).smul
      (complex_ofReal_nonneg (sub_nonneg.mpr (hUG x)))
  | succ n =>
    set Gn := extPow n Gc
    have hGn_psd : Gn.PosSemidef := (extPow_posDef n hGpd).posSemidef
    have hL : ∀ x : S,
        let Cx : Matrix (FockBasis S n) (FockBasis S (n + 1)) ℂ :=
          ∑ y : S, Gc x y • fermionAnn (N := n) y
        numOp (n + 2) x * GN1 * numOp (n + 2) x =
          (G x x : ℂ) • (fermionCre (N := n + 1) x * GN * fermionAnn (N := n + 1) x) -
          (Cx * fermionAnn (N := n + 1) x)ᴴ * Gn * (Cx * fermionAnn (N := n + 1) x) := by
      intro x Cx
      have h1 : numOp (n + 2) x * GN1 * numOp (n + 2) x =
          fermionCre (N := n + 1) x * (fermionAnn (N := n + 1) x * GN1 * fermionCre (N := n + 1) x) *
            fermionAnn (N := n + 1) x := by
        rw [← fermionCre_mul_fermionAnn]; simp [Matrix.mul_assoc]
      have hmid : fermionAnn (N := n + 1) x * GN1 * fermionCre (N := n + 1) x =
          (G x x : ℂ) • GN - Cxᴴ * Gn * Cx := by
        rw [show GN1 = extPow (n + 2) Gc from rfl, fermionAnn_mul_extPow, Matrix.mul_assoc,
          Matrix.sum_mul]
        have hcar : ∀ y : S,
            fermionAnn (N := n + 1) y * fermionCre (N := n + 1) x =
              (if x = y then 1 else 0) - fermionCre (N := n) x * fermionAnn (N := n) y := by
          intro y; exact eq_sub_of_add_eq (fermion_CAR (N := n) x y)
        have hsplit :
            ∑ y : S, Gc x y • fermionAnn (N := n + 1) y * fermionCre (N := n + 1) x =
              (G x x : ℂ) • (1 : Matrix (FockBasis S (n + 1)) (FockBasis S (n + 1)) ℂ) -
              fermionCre (N := n) x * Cx := by
          simp_rw [Matrix.smul_mul, hcar, smul_sub, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_eq_single x]
            · simp [Gc]
            · intro y _ hyx; simp [Ne.symm hyx]
            · intro h; exact absurd (Finset.mem_univ x) h
          · rw [Matrix.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by rw [Matrix.mul_smul]
        rw [hsplit, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
          show GN = extPow (n + 1) Gc from rfl, extPow_mul_fermionCre]
        congr 2
        have hCxH : Cxᴴ = ∑ y : S, Gc y x • fermionCre (N := n) y := by
          simp only [Cx, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, fermionCre]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hyx : star (Gc x y) = Gc y x := by
            have := congr_fun (congr_fun hGsym.eq y) x
            simpa [Matrix.conjTranspose_apply] using this
          rw [hyx]
        rw [hCxH]
      rw [h1, hmid, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [Matrix.conjTranspose_mul, fermionCre]
      simp [Matrix.mul_assoc]
    have htotal :
        K * GN1 + GN1 * K - (U : ℂ) • (∑ x : S, numOp (n + 2) x * GN1 * numOp (n + 2) x) +
          ((2 * ((n + 1 + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) • GN1 =
        (∑ x : S, ((2 - U * G x x : ℝ) : ℂ) •
          ((fermionAnn (N := n + 1) x)ᴴ * GN * fermionAnn (N := n + 1) x)) +
        (U : ℂ) • ∑ x : S,
          ((∑ y : S, Gc x y • fermionAnn (N := n) y) * fermionAnn (N := n + 1) x)ᴴ * Gn *
            ((∑ y : S, Gc x y • fermionAnn (N := n) y) * fermionAnn (N := n + 1) x) := by
      rw [sub_add_eq_add_sub, hanticomm]
      set S1 := ∑ x : S, (G x x : ℂ) • (fermionCre (N := n + 1) x * GN * fermionAnn (N := n + 1) x)
      set S2 := ∑ x : S,
          ((∑ y : S, Gc x y • fermionAnn (N := n) y) * fermionAnn (N := n + 1) x)ᴴ * Gn *
            ((∑ y : S, Gc x y • fermionAnn (N := n) y) * fermionAnn (N := n + 1) x)
      have hsumL : ∑ x : S, numOp (n + 2) x * GN1 * numOp (n + 2) x = S1 - S2 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => hL x
      have hrearr :
          (2 : ℂ) • (∑ x : S, fermionCre (N := n + 1) x * GN * fermionAnn (N := n + 1) x) -
            (U : ℂ) • (S1 - S2) =
          ((2 : ℂ) • (∑ x : S, fermionCre (N := n + 1) x * GN * fermionAnn (N := n + 1) x) -
            (U : ℂ) • S1) + (U : ℂ) • S2 := by
        rw [smul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
      rw [hsumL, hrearr]
      congr 1
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_smul, ← sub_smul]
      push_cast
      rfl
    rw [htotal]
    refine Matrix.PosSemidef.add ?_ ?_
    · apply Matrix.posSemidef_sum
      intro x _
      exact (hGN_psd.conjTranspose_mul_mul_same (fermionAnn (N := n + 1) x)).smul
        (complex_ofReal_nonneg (sub_nonneg.mpr (hUG x)))
    · refine (Matrix.posSemidef_sum Finset.univ fun x _ => ?_).smul (complex_ofReal_nonneg hU0)
      exact hGn_psd.conjTranspose_mul_mul_same _

/-! ### Part 5: Vectorization of superoperator `Q` and proof of Proposition 2.1 -/

private def vecMat {ι : Type*} (W : Matrix ι ι ℂ) : ι × ι → ℂ :=
  fun p => W p.1 p.2

private def unvecMat {ι : Type*} (v : ι × ι → ℂ) : Matrix ι ι ℂ :=
  fun a b => v (a, b)

private lemma vecMat_unvecMat {ι : Type*} (v : ι × ι → ℂ) : vecMat (unvecMat v) = v := by
  ext ⟨a, b⟩; rfl

private lemma unvecMat_vecMat {ι : Type*} (W : Matrix ι ι ℂ) : unvecMat (vecMat W) = W := by
  ext a b; rfl

private lemma dotProduct_vecMat {ι : Type*} [Fintype ι] (V W : Matrix ι ι ℂ) :
    star (vecMat V) ⬝ᵥ vecMat W = (Vᴴ * W).trace := by
  simp only [dotProduct, vecMat, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

private def superopQ (N : ℕ) (T : Matrix S S ℝ) (U : ℝ)
    (W : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ) :
    Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ :=
  let K := secondQuantHop N T
  K * W + W * K - (U : ℂ) • (∑ x : S, numOp (N + 1) x * W * numOp (N + 1) x)

private def superopQMat (N : ℕ) (T : Matrix S S ℝ) (U : ℝ) :
    Matrix (FockBasis S (N + 1) × FockBasis S (N + 1))
      (FockBasis S (N + 1) × FockBasis S (N + 1)) ℂ :=
  fun p q =>
    secondQuantHop N T p.1 q.1 * (if p.2 = q.2 then 1 else 0) +
    (if p.1 = q.1 then 1 else 0) * secondQuantHop N T q.2 p.2 -
    (U : ℂ) * ∑ x : S, numOp (N + 1) x p.1 q.1 * numOp (N + 1) x q.2 p.2

private lemma superopQMat_mulVec (N : ℕ) (T : Matrix S S ℝ) (U : ℝ)
    (W : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ) :
    superopQMat N T U *ᵥ vecMat W = vecMat (superopQ N T U W) := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, superopQMat, vecMat, superopQ, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, smul_eq_mul]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    · rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun b' _ => by simp [mul_comm]
      · intro a' _ ha'; simp [Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ a) h
  · have hLHS :
        ∑ a', ∑ b', (U : ℂ) * (∑ x : S, numOp (N + 1) x a a' * numOp (N + 1) x b' b) * W a' b' =
        ∑ x : S, ∑ b', ∑ a',
          (U : ℂ) * (numOp (N + 1) x a a' * W a' b' * numOp (N + 1) x b' b) := by
      have h1 : ∀ a' b',
          (U : ℂ) * (∑ x : S, numOp (N + 1) x a a' * numOp (N + 1) x b' b) * W a' b' =
          ∑ x : S, (U : ℂ) * (numOp (N + 1) x a a' * W a' b' * numOp (N + 1) x b' b) := by
        intro a' b'
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
      simp_rw [h1]
      trans (∑ a', ∑ x : S, ∑ b',
        (U : ℂ) * (numOp (N + 1) x a a' * W a' b' * numOp (N + 1) x b' b))
      · refine Finset.sum_congr rfl fun a' _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hLHS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]

private lemma superopQMat_isHermitian (N : ℕ) {T : Matrix S S ℝ} (hTsym : T.IsSymm) (U : ℝ) :
    (superopQMat N T U).IsHermitian := by
  have hK := secondQuantHop_isHermitian N hTsym
  change (superopQMat N T U)ᴴ = superopQMat N T U
  ext ⟨a, b⟩ ⟨a', b'⟩
  have hstar_real : star (U : ℂ) = (U : ℂ) := by simp
  simp only [Matrix.conjTranspose_apply, superopQMat, star_sub, star_add, star_mul', star_sum,
    hstar_real]
  have hKaa : star (secondQuantHop N T a' a) = secondQuantHop N T a a' := by
    have := congr_fun (congr_fun hK.eq a) a'
    simpa [Matrix.conjTranspose_apply] using this
  have hKbb : star (secondQuantHop N T b b') = secondQuantHop N T b' b := by
    have := congr_fun (congr_fun hK.eq b') b
    simpa [Matrix.conjTranspose_apply] using this
  have hL : ∀ x : S,
      star (numOp (N + 1) x a' a) = numOp (N + 1) x a a' ∧
      star (numOp (N + 1) x b b') = numOp (N + 1) x b' b := by
    intro x
    have hLx := numOp_isHermitian (S := S) (N + 1) x
    exact ⟨by simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hLx.eq a) a',
      by simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hLx.eq b') b⟩
  have hite1 : star (if b' = b then (1 : ℂ) else 0) = if b = b' then 1 else 0 := by
    by_cases h : b = b'
    · subst h; simp
    · simp [h, Ne.symm h]
  have hite2 : star (if a' = a then (1 : ℂ) else 0) = if a = a' then 1 else 0 := by
    by_cases h : a = a'
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hKaa, hKbb, hite1, hite2]
  have hsum : ∑ x : S, star (numOp (N + 1) x a' a) * star (numOp (N + 1) x b b') =
      ∑ x : S, numOp (N + 1) x a a' * numOp (N + 1) x b' b := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(hL x).1, (hL x).2]
  rw [hsum]

private lemma superopQ_conjTranspose (N : ℕ) {T : Matrix S S ℝ} (hTsym : T.IsSymm) (U : ℝ)
    (W : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ) :
    superopQ N T U Wᴴ = (superopQ N T U W)ᴴ := by
  have hK := secondQuantHop_isHermitian N hTsym
  unfold superopQ
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, hK.eq, Complex.star_def,
    Complex.conj_ofReal]
  have hsum : ∑ x : S, numOp (N + 1) x * Wᴴ * numOp (N + 1) x =
      ∑ x : S, (numOp (N + 1) x)ᴴ * (Wᴴ * (numOp (N + 1) x)ᴴ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(numOp_isHermitian (S := S) (N + 1) x).eq, Matrix.mul_assoc]
  rw [hsum, add_comm (secondQuantHop N T * Wᴴ)]

private lemma latticeEnergy_eq_dotProduct (N : ℕ) (T : Matrix S S ℝ) (U : ℝ)
    (W : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ) :
    latticeEnergy T T U W = (star (vecMat W) ⬝ᵥ (superopQMat N T U *ᵥ vecMat W)).re := by
  rw [superopQMat_mulVec, dotProduct_vecMat]
  unfold latticeEnergy superopQ
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum,
    Complex.sub_re, Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  have h1 : (Wᴴ * (secondQuantHop N T * W)).trace = (secondQuantHop N T * W * Wᴴ).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : (Wᴴ * (W * secondQuantHop N T)).trace = (secondQuantHop N T * Wᴴ * W).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h3 : ∀ x : S, (Wᴴ * (numOp (N + 1) x * W * numOp (N + 1) x)).trace =
      (Wᴴ * numOp (N + 1) x * W * numOp (N + 1) x).trace := by
    intro x; simp [Matrix.mul_assoc]
  rw [h1, h2]
  simp_rw [h3]

end LatticeHelpers

/-- Finite-lattice step of Proposition 2.1 (`(N+1)+(N+1)` modified spin-reflection positivity, Eq. (2.6)):
for any finite ordered lattice `S`, real symmetric positive semidefinite one-body hopping matrix `T`,
`μ > 0`, resolvent `G` satisfying `(T + μ I) G = I`, and `0 ≤ U` with `∀ x, U * G x x ≤ 2`,
the attractive Hubbard energy satisfies `E_{N+1, N+1, U}(W) ≥ -2 (N + 1) μ Tr(Wᴴ W)`. -/
theorem prop_lattice_NN {S : Type*} [Fintype S] [LinearOrder S] (N : ℕ)
    (T G : Matrix S S ℝ) (μ U : ℝ)
    (hTsym : T.IsSymm) (hTpsd : T.PosSemidef) (hμ : 0 < μ)
    (hG : (T + μ • (1 : Matrix S S ℝ)) * G = 1)
    (hU0 : 0 ≤ U) (hUG : ∀ x : S, U * G x x ≤ 2)
    (W : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ) :
    -(2 * ((N + 1 : ℕ) : ℝ) * μ) * (Wᴴ * W).trace.re ≤ latticeEnergy T T U W := by
  classical
  by_cases hne : Nonempty (FockBasis S (N + 1))
  · have hA_pd : (T + μ • (1 : Matrix S S ℝ)).PosDef := by
      rw [add_comm]; exact (Matrix.PosDef.one.smul hμ).add_posSemidef hTpsd
    have hG_eq_inv : G = (T + μ • (1 : Matrix S S ℝ))⁻¹ :=
      (Matrix.inv_eq_right_inv hG).symm
    have hGpd : G.PosDef := by
      rw [hG_eq_inv]; exact hA_pd.inv
    let Qmat := superopQMat N T U
    have hQherm : Qmat.IsHermitian := superopQMat_isHermitian N hTsym U
    have hneProd : Nonempty (FockBasis S (N + 1) × FockBasis S (N + 1)) :=
      ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩
    obtain ⟨p0, _, hp0_min⟩ := Finset.exists_min_image Finset.univ hQherm.eigenvalues
      (@Finset.univ_nonempty _ _ hneProd)
    let Emin : ℝ := hQherm.eigenvalues p0
    have hQshift_psd : (Qmat - (Emin : ℂ) • (1 : Matrix _ _ ℂ)).PosSemidef := by
      let Uq : Matrix (FockBasis S (N + 1) × FockBasis S (N + 1))
          (FockBasis S (N + 1) × FockBasis S (N + 1)) ℂ := hQherm.eigenvectorUnitary.1
      have hU_mul : Uq * Uqᴴ = 1 := by
        simpa [Uq, Matrix.star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hQherm.eigenvectorUnitary
      have hspec : Qmat = Uq * Matrix.diagonal (Complex.ofReal ∘ hQherm.eigenvalues) * Uqᴴ := by
        simpa [Uq, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hQherm.spectral_theorem
      have hsub : Qmat - (Emin : ℂ) • 1 =
          Uq * Matrix.diagonal (fun p => ((hQherm.eigenvalues p - Emin : ℝ) : ℂ)) * Uqᴴ := by
        conv_lhs => rw [hspec]
        have h1 : (Emin : ℂ) • (1 : Matrix _ _ ℂ) =
            Uq * Matrix.diagonal (fun _ => (Emin : ℂ)) * Uqᴴ := by
          have hD : Matrix.diagonal (fun _ : FockBasis S (N + 1) × FockBasis S (N + 1) =>
              (Emin : ℂ)) = (Emin : ℂ) • (1 : Matrix _ _ ℂ) := by
            ext p q; by_cases h : p = q <;> simp [h]
          rw [hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_mul]
        conv_lhs => rw [h1]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext p q
        by_cases h : p = q <;> simp [h]
      rw [hsub]
      refine (Matrix.posSemidef_diagonal_iff.mpr fun p => ?_).mul_mul_conjTranspose_same Uq
      exact complex_ofReal_nonneg (sub_nonneg.mpr (hp0_min p (Finset.mem_univ p)))
    let v0 : FockBasis S (N + 1) × FockBasis S (N + 1) → ℂ := ⇑(hQherm.eigenvectorBasis p0)
    have hv0_ne : v0 ≠ 0 := by
      intro h0
      have hnorm := hQherm.eigenvectorBasis.orthonormal.1 p0
      have : ‖hQherm.eigenvectorBasis p0‖ = 0 := by
        rw [norm_eq_zero]
        exact PiLp.ext fun p => congr_fun h0 p
      linarith
    have hv0_eig : Qmat *ᵥ v0 = (Emin : ℂ) • v0 := by
      simpa [v0, Emin, Qmat, RCLike.real_smul_eq_coe_smul] using hQherm.mulVec_eigenvectorBasis p0
    let W0 : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ := unvecMat v0
    have hW0_ne : W0 ≠ 0 := fun h => hv0_ne (by
      have := congrArg vecMat h
      rw [show vecMat W0 = v0 from vecMat_unvecMat v0] at this
      exact this)
    have hW0_eig : superopQ N T U W0 = (Emin : ℂ) • W0 := by
      have h1 : vecMat (superopQ N T U W0) = vecMat ((Emin : ℂ) • W0) := by
        rw [← superopQMat_mulVec, vecMat_unvecMat, hv0_eig]
        rfl
      rw [← unvecMat_vecMat (superopQ N T U W0), ← unvecMat_vecMat ((Emin : ℂ) • W0), h1]
    have hW0H_eig : superopQ N T U W0ᴴ = (Emin : ℂ) • W0ᴴ := by
      rw [superopQ_conjTranspose N hTsym U W0, hW0_eig, Matrix.conjTranspose_smul]
      simp
    have hQ_add : ∀ X Y, superopQ N T U (X + Y) = superopQ N T U X + superopQ N T U Y := by
      intro X Y; unfold superopQ
      simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
      abel
    have hQ_sub : ∀ X Y, superopQ N T U (X - Y) = superopQ N T U X - superopQ N T U Y := by
      intro X Y; unfold superopQ
      simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, smul_sub]
      abel
    have hQ_smul : ∀ (c : ℂ) X, superopQ N T U (c • X) = c • superopQ N T U X := by
      intro c X; unfold superopQ
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, Finset.smul_sum,
        smul_comm c (U : ℂ)]
    let H1 := W0 + W0ᴴ
    let H2 := (-Complex.I) • (W0 - W0ᴴ)
    have hH1_herm : H1.IsHermitian := by
      change (W0 + W0ᴴ)ᴴ = W0 + W0ᴴ
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
      exact add_comm W0ᴴ W0
    have hH2_herm : H2.IsHermitian := by
      change ((-Complex.I) • (W0 - W0ᴴ))ᴴ = (-Complex.I) • (W0 - W0ᴴ)
      ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        Complex.star_def, map_mul, map_neg, Complex.conj_I, map_sub,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    have hH1_eig : superopQ N T U H1 = (Emin : ℂ) • H1 := by
      rw [hQ_add, hW0_eig, hW0H_eig, smul_add]
    have hH2_eig : superopQ N T U H2 = (Emin : ℂ) • H2 := by
      simp only [H2, hQ_smul, hQ_sub, hW0_eig, hW0H_eig, smul_sub, smul_smul, mul_comm]
    have hexH : ∃ H : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ,
        H.IsHermitian ∧ H ≠ 0 ∧ superopQ N T U H = (Emin : ℂ) • H := by
      by_cases h1 : H1 ≠ 0
      · exact ⟨H1, hH1_herm, h1, hH1_eig⟩
      · push Not at h1
        refine ⟨H2, hH2_herm, ?_, hH2_eig⟩
        intro h2
        apply hW0_ne
        have hsum : H1 + Complex.I • H2 = (2 : ℂ) • W0 := by
          simp only [H1, H2, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
          ext a b; simp [two_mul]
        rw [h1, h2, smul_zero, add_zero] at hsum
        exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) (by simpa using hsum.symm)
    rcases hexH with ⟨H, hHherm, hHne, hHeig⟩
    rcases exists_absMat_of_hermitian hHherm with ⟨A, hApsd, hAsq, hAlieb⟩
    have hAne : A ≠ 0 := by
      intro hA0
      have hHsq0 : Hᴴ * H = 0 := by rw [hHherm.eq, ← hAsq, hA0, zero_mul]
      have htr0 : (Hᴴ * H).trace = 0 := by rw [hHsq0, Matrix.trace_zero]
      exact hHne (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr0)
    have hE_A_le : latticeEnergy T T U A ≤ latticeEnergy T T U H := by
      unfold latticeEnergy
      have hAh : Aᴴ = A := hApsd.1.eq
      have hHh : Hᴴ = H := hHherm.eq
      rw [hAh, hHh, Matrix.mul_assoc, Matrix.mul_assoc, hAsq]
      have hsum : ∑ x : S, (H * numOp (N + 1) x * H * numOp (N + 1) x).trace.re ≤
          ∑ x : S, (A * numOp (N + 1) x * A * numOp (N + 1) x).trace.re :=
        Finset.sum_le_sum fun x _ => hAlieb _ (numOp_isHermitian (N + 1) x)
      linarith [mul_le_mul_of_nonneg_left hsum hU0]
    have hE_H_eq : latticeEnergy T T U H = Emin * (Hᴴ * H).trace.re := by
      rw [latticeEnergy_eq_dotProduct, superopQMat_mulVec, hHeig, dotProduct_vecMat,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      simp
    have htr_AH : (Aᴴ * A).trace.re = (Hᴴ * H).trace.re := by
      rw [hApsd.1.eq, hHherm.eq, hAsq]
    have hQshift_A_nonneg :
        0 ≤ (star (vecMat A) ⬝ᵥ ((Qmat - (Emin : ℂ) • 1) *ᵥ vecMat A)).re :=
      hQshift_psd.re_dotProduct_nonneg (vecMat A)
    have hQshift_A_eq :
        (star (vecMat A) ⬝ᵥ ((Qmat - (Emin : ℂ) • 1) *ᵥ vecMat A)).re =
          latticeEnergy T T U A - Emin * (Aᴴ * A).trace.re := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, Complex.sub_re, ← latticeEnergy_eq_dotProduct,
        dotProduct_vecMat]
      simp
    have hQshift_A_re0 :
        (star (vecMat A) ⬝ᵥ ((Qmat - (Emin : ℂ) • 1) *ᵥ vecMat A)).re = 0 := by
      rw [← htr_AH] at hE_H_eq
      linarith [hQshift_A_nonneg, hQshift_A_eq, hE_A_le, hE_H_eq]
    have hQshift_A_zero :
        star (vecMat A) ⬝ᵥ ((Qmat - (Emin : ℂ) • 1) *ᵥ vecMat A) = 0 := by
      have hge0 : (0 : ℂ) ≤ star (vecMat A) ⬝ᵥ ((Qmat - (Emin : ℂ) • 1) *ᵥ vecMat A) :=
        hQshift_psd.dotProduct_mulVec_nonneg (vecMat A)
      apply Complex.ext
      · exact hQshift_A_re0
      · exact (Complex.le_def.mp hge0).2.symm
    have hQA_vec : (Qmat - (Emin : ℂ) • 1) *ᵥ vecMat A = 0 :=
      hQshift_psd.dotProduct_mulVec_zero_iff.mp hQshift_A_zero
    have hQA : superopQ N T U A = (Emin : ℂ) • A := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hQA_vec
      rw [superopQMat_mulVec] at hQA_vec
      have h1 : vecMat (superopQ N T U A) = vecMat ((Emin : ℂ) • A) := hQA_vec
      rw [← unvecMat_vecMat (superopQ N T U A), ← unvecMat_vecMat ((Emin : ℂ) • A), h1]
    let GN1 := extPow (N + 1) (G.map Complex.ofReal)
    have hGN1_pd : GN1.PosDef := extPow_posDef (N + 1) hGpd
    have hQGN1_psd : (superopQ N T U GN1 + ((2 * ((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) • GN1).PosSemidef :=
      Q_extPow_posSemidef N hTsym hG hGpd hU0 hUG
    have htr_nonneg : 0 ≤ (A * (superopQ N T U GN1 +
        ((2 * ((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) • GN1)).trace.re :=
      posSemidef_trace_mul_nonneg hApsd hQGN1_psd
    have htr_pos : 0 < (A * GN1).trace.re :=
      posSemidef_posDef_trace_mul_pos hApsd hAne hGN1_pd
    have htr_sym : (A * superopQ N T U GN1).trace = (Emin : ℂ) * (A * GN1).trace := by
      have h1 : (A * superopQ N T U GN1).trace = star (vecMat A) ⬝ᵥ (Qmat *ᵥ vecMat GN1) := by
        rw [superopQMat_mulVec, dotProduct_vecMat, hApsd.1.eq]
      have h2 : star (vecMat A) ⬝ᵥ (Qmat *ᵥ vecMat GN1) =
          star (Qmat *ᵥ vecMat A) ⬝ᵥ vecMat GN1 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hq := congr_fun (congr_fun hQherm.eq q) p
        simp only [Matrix.conjTranspose_apply] at hq
        rw [hq]
        ring
      rw [h1, h2, superopQMat_mulVec, hQA, dotProduct_vecMat, Matrix.conjTranspose_smul,
        hApsd.1.eq, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul]
    have htr_eval :
        (A * (superopQ N T U GN1 + ((2 * ((N + 1 : ℕ) : ℝ) * μ : ℝ) : ℂ) • GN1)).trace.re =
          (Emin + 2 * ((N + 1 : ℕ) : ℝ) * μ) * (A * GN1).trace.re := by
      rw [Matrix.mul_add, Matrix.trace_add, htr_sym, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.add_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hEmin_ge : -(2 * ((N + 1 : ℕ) : ℝ) * μ) ≤ Emin := by
      rw [htr_eval] at htr_nonneg
      have hsum_nn : 0 ≤ Emin + 2 * ((N + 1 : ℕ) : ℝ) * μ :=
        nonneg_of_mul_nonneg_left htr_nonneg htr_pos
      linarith
    have hW_psd : 0 ≤ (star (vecMat W) ⬝ᵥ ((Qmat - (Emin : ℂ) • 1) *ᵥ vecMat W)).re :=
      hQshift_psd.re_dotProduct_nonneg (vecMat W)
    have hW_eq : (star (vecMat W) ⬝ᵥ ((Qmat - (Emin : ℂ) • 1) *ᵥ vecMat W)).re =
        latticeEnergy T T U W - Emin * (Wᴴ * W).trace.re := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, Complex.sub_re, ← latticeEnergy_eq_dotProduct,
        dotProduct_vecMat]
      simp
    have hW_tr_nn : 0 ≤ (Wᴴ * W).trace.re := by
      have h1 : (Wᴴ * W).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self W
      exact (Complex.le_def.mp h1.trace_nonneg).1
    nlinarith
  · have hEmpty : IsEmpty (FockBasis S (N + 1)) := not_nonempty_iff.mp hne
    have htr0 : (Wᴴ * W).trace = 0 := by simp [Matrix.trace]
    have hE0 : latticeEnergy T T U W = 0 := by
      unfold latticeEnergy
      simp [Matrix.trace]
    rw [htr0, hE0]
    simp

private lemma rank1_trace {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (p₁ q₁ : ι₁ → ℂ) (p₂ q₂ : ι₂ → ℂ)
    (M₁ : Matrix ι₁ ι₁ ℂ) (M₂ : Matrix ι₂ ι₂ ℂ) :
    ((Matrix.of fun b a => p₂ b * star (p₁ a)) * M₁ *
      (Matrix.of fun a b => q₁ a * star (q₂ b)) * M₂).trace =
    (star p₁ ⬝ᵥ (M₁ *ᵥ q₁)) * (star q₂ ⬝ᵥ (M₂ *ᵥ p₂)) := by
  have hmid :
      (Matrix.of fun b a => p₂ b * star (p₁ a)) * M₁ *
        (Matrix.of fun a b => q₁ a * star (q₂ b)) =
      (star p₁ ⬝ᵥ (M₁ *ᵥ q₁)) • (Matrix.of fun b b' => p₂ b * star (q₂ b')) := by
    ext b b'
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
  rw [hmid, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => by ring

/-- Proposition 2.2 (finite-lattice `(N+1)+(M+1)` species-dependent SVD decoupling):
for any two real symmetric PSD hopping matrices `TUp, TDown`, `μUp, μDown > 0`, resolvents
`GUp, GDown` with uniform diagonal bounds `0 < gUp`, `0 < gDown` (`∀ x, GUp x x ≤ gUp`,
`∀ x, GDown x x ≤ gDown`), and `0 ≤ U ≤ 2 / √(gUp * gDown)`,
`E_{N+1, M+1, U}(W) ≥ -((N + 1) μUp + (M + 1) μDown) Tr(Wᴴ W)`. -/
theorem prop_lattice_NM {S : Type*} [Fintype S] [LinearOrder S] (N M : ℕ)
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
  classical
  let P := W * Wᴴ
  have hPpsd : P.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose W
  let σ : FockBasis S (N + 1) → ℝ := fun i => Real.sqrt (hPpsd.1.eigenvalues i)
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i => Real.sqrt_nonneg _
  have hσ_sq : ∀ i, σ i ^ 2 = hPpsd.1.eigenvalues i := fun i =>
    Real.sq_sqrt (hPpsd.eigenvalues_nonneg i)
  let u : FockBasis S (N + 1) → (FockBasis S (N + 1) → ℂ) := fun i => ⇑(hPpsd.1.eigenvectorBasis i)
  let v : FockBasis S (N + 1) → (FockBasis S (M + 1) → ℂ) := fun i =>
    if σ i = 0 then 0 else ((σ i)⁻¹ : ℂ) • (Wᴴ *ᵥ u i)
  have hu_orth : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    have h := hPpsd.1.eigenvectorBasis.orthonormal
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, h.1 i]
      simp
    · simp only [hij, ↓reduceIte]
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
      exact h.2 hij
  have hP_eig : ∀ i, P *ᵥ u i = ((σ i ^ 2 : ℝ) : ℂ) • u i := by
    intro i
    rw [hσ_sq i]
    simpa [u, RCLike.real_smul_eq_coe_smul] using hPpsd.1.mulVec_eigenvectorBasis i
  have hWH_inner : ∀ i j, star (Wᴴ *ᵥ u i) ⬝ᵥ (Wᴴ *ᵥ u j) = star (u i) ⬝ᵥ (P *ᵥ u j) := by
    intro i j
    have h1 : star (Wᴴ *ᵥ u i) = star (u i) ᵥ* W := by
      ext b
      simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hWH_u_zero : ∀ i, σ i = 0 → Wᴴ *ᵥ u i = 0 := by
    intro i hσ0
    have hnorm0 : star (Wᴴ *ᵥ u i) ⬝ᵥ (Wᴴ *ᵥ u i) = 0 := by
      rw [hWH_inner i i, hP_eig i]
      simp [hσ0]
    exact dotProduct_star_self_eq_zero.mp hnorm0
  have hv_orth : ∀ i j, star (v i) ⬝ᵥ v j = if i = j ∧ σ i ≠ 0 then 1 else 0 := by
    intro i j
    by_cases hi : σ i = 0
    · simp [v, hi]
    · by_cases hj : σ j = 0
      · by_cases hij : i = j
        · subst hij; exact absurd hj hi
        · simp [v, hi, hj, hij]
      · simp only [v, hi, hj, ↓reduceIte, star_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]
        have hinner : star (Wᴴ *ᵥ u i) ⬝ᵥ (Wᴴ *ᵥ u j) =
            ((σ j ^ 2 : ℝ) : ℂ) * (if i = j then 1 else 0) := by
          rw [hWH_inner i j, hP_eig j, dotProduct_smul, smul_eq_mul, hu_orth i j]
        rw [hinner]
        by_cases hij : i = j
        · subst hij
          have hst : star ((σ i)⁻¹ : ℂ) = ((σ i)⁻¹ : ℂ) := by simp
          simp only [↓reduceIte, hi, ne_eq, not_false_eq_true, and_self, mul_one, hst]
          norm_cast
          field_simp [hi]
        · simp [hij]
  let A : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ :=
    Matrix.of fun a a' => ∑ i, (σ i : ℂ) * u i a * star (u i a')
  let B : Matrix (FockBasis S (M + 1)) (FockBasis S (M + 1)) ℂ :=
    Matrix.of fun b b' => ∑ i, (σ i : ℂ) * v i b * star (v i b')
  have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by simp
  have hA_herm : Aᴴ = A := by
    ext a a'
    simp only [Matrix.conjTranspose_apply, A, Matrix.of_apply, star_sum, star_mul', star_star,
      hstar_real]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hB_herm : Bᴴ = B := by
    ext b b'
    simp only [Matrix.conjTranspose_apply, B, Matrix.of_apply, star_sum, star_mul', star_star,
      hstar_real]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hW_svd : ∀ a b, W a b = ∑ i, (σ i : ℂ) * u i a * star (v i b) := by
    let W' : Matrix (FockBasis S (N + 1)) (FockBasis S (M + 1)) ℂ :=
      Matrix.of fun a b => ∑ i, (σ i : ℂ) * u i a * star (v i b)
    have hWH_eq : ∀ k, W'ᴴ *ᵥ u k = Wᴴ *ᵥ u k := by
      intro k
      ext b
      have hLHS : (W'ᴴ *ᵥ u k) b = (σ k : ℂ) * v k b := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, W', Matrix.of_apply,
          star_sum, star_mul', star_star, hstar_real, Finset.sum_mul]
        rw [Finset.sum_comm]
        trans (∑ i, (σ i : ℂ) * v i b * (star (u i) ⬝ᵥ u k))
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        · simp_rw [hu_orth]
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik; simp [hik]
          · intro h; exact absurd (Finset.mem_univ k) h
      rw [hLHS]
      by_cases hk : σ k = 0
      · rw [show v k = 0 by simp [v, hk], hWH_u_zero k hk]
        simp
      · rw [show v k = ((σ k)⁻¹ : ℂ) • (Wᴴ *ᵥ u k) by simp [v, hk], Pi.smul_apply, smul_eq_mul,
          ← mul_assoc]
        have : (σ k : ℂ) * ((σ k)⁻¹ : ℂ) = 1 := by
          norm_cast; exact mul_inv_cancel₀ hk
        rw [this, one_mul]
    have hW'_eq : W' = W := by
      let Umat : Matrix (FockBasis S (N + 1)) (FockBasis S (N + 1)) ℂ :=
        hPpsd.1.eigenvectorUnitary.1
      have hmat : W'ᴴ * Umat = Wᴴ * Umat := by
        ext b k
        have hk := congr_fun (hWH_eq k) b
        simpa [Umat, Matrix.mul_apply, Matrix.mulVec, dotProduct, u] using hk
      have hU_inv : Umat * Umatᴴ = 1 := by
        simpa [Umat, Matrix.star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hPpsd.1.eigenvectorUnitary
      have hWH : W'ᴴ = Wᴴ := by
        calc W'ᴴ = W'ᴴ * (Umat * Umatᴴ) := by rw [hU_inv, Matrix.mul_one]
          _ = (W'ᴴ * Umat) * Umatᴴ := by rw [Matrix.mul_assoc]
          _ = (Wᴴ * Umat) * Umatᴴ := by rw [hmat]
          _ = Wᴴ := by rw [Matrix.mul_assoc, hU_inv, Matrix.mul_one]
      have := congrArg Matrix.conjTranspose hWH
      simpa using this
    intro a b
    exact congr_fun (congr_fun hW'_eq.symm a) b
  have hAA : A * A = W * Wᴴ := by
    ext a a'
    simp only [Matrix.mul_apply, A, Matrix.of_apply, hW_svd, Matrix.conjTranspose_apply,
      star_sum, star_mul', star_star, hstar_real]
    have hL : ∑ c, (∑ i, (σ i : ℂ) * u i a * star (u i c)) *
        (∑ j, (σ j : ℂ) * u j c * star (u j a')) =
        ∑ i, ((σ i : ℂ) * (σ i : ℂ)) * u i a * star (u i a') := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · have h1 : ∑ c, (σ i : ℂ) * u i a * star (u i c) *
              ((σ i : ℂ) * u i c * star (u i a')) =
            (σ i : ℂ) * (σ i : ℂ) * u i a * star (u i a') * (star (u i) ⬝ᵥ u i) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [h1, hu_orth i i]; simp
      · intro j _ hji
        have h1 : ∑ c, (σ i : ℂ) * u i a * star (u i c) *
              ((σ j : ℂ) * u j c * star (u j a')) =
            (σ i : ℂ) * (σ j : ℂ) * u i a * star (u j a') * (star (u i) ⬝ᵥ u j) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [h1, hu_orth i j]
        simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hR : ∑ b, (∑ i, (σ i : ℂ) * u i a * star (v i b)) *
        (∑ j, (σ j : ℂ) * star (u j a') * v j b) =
        ∑ i, ((σ i : ℂ) * (σ i : ℂ)) * u i a * star (u i a') := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · have h1 : ∑ b, (σ i : ℂ) * u i a * star (v i b) *
              ((σ i : ℂ) * star (u i a') * v i b) =
            (σ i : ℂ) * (σ i : ℂ) * u i a * star (u i a') * (star (v i) ⬝ᵥ v i) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [h1, hv_orth i i]
        by_cases hi : σ i = 0 <;> simp [hi]
      · intro j _ hji
        have h1 : ∑ b, (σ i : ℂ) * u i a * star (v i b) *
              ((σ j : ℂ) * star (u j a') * v j b) =
            (σ i : ℂ) * (σ j : ℂ) * u i a * star (u j a') * (star (v i) ⬝ᵥ v j) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [h1, hv_orth i j]
        simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hL, hR]
  have hBB : B * B = Wᴴ * W := by
    ext b b'
    simp only [Matrix.mul_apply, B, Matrix.of_apply, hW_svd, Matrix.conjTranspose_apply,
      star_sum, star_mul', star_star, hstar_real]
    have hL : ∑ c, (∑ i, (σ i : ℂ) * v i b * star (v i c)) *
        (∑ j, (σ j : ℂ) * v j c * star (v j b')) =
        ∑ i, ((σ i : ℂ) * (σ i : ℂ)) * v i b * star (v i b') := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · have h1 : ∑ c, (σ i : ℂ) * v i b * star (v i c) *
              ((σ i : ℂ) * v i c * star (v i b')) =
            (σ i : ℂ) * (σ i : ℂ) * v i b * star (v i b') * (star (v i) ⬝ᵥ v i) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [h1, hv_orth i i]
        by_cases hi : σ i = 0 <;> simp [hi]
      · intro j _ hji
        have h1 : ∑ c, (σ i : ℂ) * v i b * star (v i c) *
              ((σ j : ℂ) * v j c * star (v j b')) =
            (σ i : ℂ) * (σ j : ℂ) * v i b * star (v j b') * (star (v i) ⬝ᵥ v j) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [h1, hv_orth i j]
        simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hR : ∑ a, (∑ i, (σ i : ℂ) * star (u i a) * v i b) *
        (∑ j, (σ j : ℂ) * u j a * star (v j b')) =
        ∑ i, ((σ i : ℂ) * (σ i : ℂ)) * v i b * star (v i b') := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · have h1 : ∑ a, (σ i : ℂ) * star (u i a) * v i b *
              ((σ i : ℂ) * u i a * star (v i b')) =
            (σ i : ℂ) * (σ i : ℂ) * v i b * star (v i b') * (star (u i) ⬝ᵥ u i) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [h1, hu_orth i i]; simp
      · intro j _ hji
        have h1 : ∑ a, (σ i : ℂ) * star (u i a) * v i b *
              ((σ j : ℂ) * u j a * star (v j b')) =
            (σ i : ℂ) * (σ j : ℂ) * v i b * star (v j b') * (star (u i) ⬝ᵥ u j) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [h1, hu_orth i j]
        simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hL, hR]
  let s : ℝ := Real.sqrt (gDown / gUp)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hgDown hgUp)
  have hdecouple : ∀ x : S,
      2 * (Wᴴ * numOp (N + 1) x * W * numOp (M + 1) x).trace.re ≤
        s * (Aᴴ * numOp (N + 1) x * A * numOp (N + 1) x).trace.re +
        s⁻¹ * (Bᴴ * numOp (M + 1) x * B * numOp (M + 1) x).trace.re := by
    intro x
    let LN := numOp (S := S) (N + 1) x
    let LM := numOp (S := S) (M + 1) x
    let α : FockBasis S (N + 1) → FockBasis S (N + 1) → ℂ :=
      fun i j => star (u i) ⬝ᵥ (LN *ᵥ u j)
    let β : FockBasis S (N + 1) → FockBasis S (N + 1) → ℂ :=
      fun i j => star (v j) ⬝ᵥ (LM *ᵥ v i)
    have hα_sym : ∀ i j, α j i = star (α i j) := by
      intro i j
      simp only [α, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      have hLN := numOp_isHermitian (S := S) (N + 1) x
      have haa : star (LN a a') = LN a' a := by
        simpa [LN, Matrix.conjTranspose_apply] using congr_fun (congr_fun hLN.eq a') a
      rw [haa]; ring
    have hβ_sym : ∀ i j, β j i = star (β i j) := by
      intro i j
      simp only [β, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      have hLM := numOp_isHermitian (S := S) (M + 1) x
      have hbb : star (LM b b') = LM b' b := by
        simpa [LM, Matrix.conjTranspose_apply] using congr_fun (congr_fun hLM.eq b') b
      rw [hbb]; ring
    have hW_sum : W = ∑ j, (σ j : ℂ) • Matrix.of (fun a b => u j a * star (v j b)) := by
      ext a b; simp [hW_svd, Matrix.sum_apply, mul_assoc]
    have hWH_sum : Wᴴ = ∑ i, (σ i : ℂ) • Matrix.of (fun b a => v i b * star (u i a)) := by
      ext b a
      simp only [Matrix.conjTranspose_apply, hW_svd, star_sum, star_mul', star_star, hstar_real,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hA_sum : A = ∑ j, (σ j : ℂ) • Matrix.of (fun a a' => u j a * star (u j a')) := by
      ext a a'; simp [A, Matrix.sum_apply, mul_assoc]
    have hB_sum : B = ∑ j, (σ j : ℂ) • Matrix.of (fun b b' => v j b * star (v j b')) := by
      ext b b'; simp [B, Matrix.sum_apply, mul_assoc]
    have htrW : (Wᴴ * LN * W * LM).trace =
        ∑ i, ∑ j, (σ i : ℂ) * (σ j : ℂ) * α i j * β i j := by
      conv_lhs => rw [hWH_sum, hW_sum]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rank1_trace (u j) (u i) (v j) (v i) LN LM]
      simp only [α, β]; ring
    have htrA : (Aᴴ * LN * A * LN).trace =
        ∑ i, ∑ j, (σ i : ℂ) * (σ j : ℂ) * (Complex.normSq (α i j) : ℂ) := by
      rw [hA_herm]
      conv_lhs => rw [hA_sum]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rank1_trace (u j) (u i) (u j) (u i) LN LN]
      change (σ i : ℂ) * ((σ j : ℂ) * (α j i * α i j)) = _
      rw [hα_sym i j, mul_comm (star (α i j)), Complex.star_def, Complex.mul_conj,
        Complex.normSq_conj]
      ring
    have htrB : (Bᴴ * LM * B * LM).trace =
        ∑ i, ∑ j, (σ i : ℂ) * (σ j : ℂ) * (Complex.normSq (β i j) : ℂ) := by
      rw [hB_herm]
      conv_lhs => rw [hB_sum]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rank1_trace (v j) (v i) (v j) (v i) LM LM]
      change (σ i : ℂ) * ((σ j : ℂ) * (β i j * β j i)) = _
      rw [hβ_sym i j, Complex.star_def, Complex.mul_conj, Complex.normSq_conj]
      ring
    show 2 * (Wᴴ * LN * W * LM).trace.re ≤
      s * (Aᴴ * LN * A * LN).trace.re + s⁻¹ * (Bᴴ * LM * B * LM).trace.re
    rw [htrW, htrA, htrB]
    simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hre1 : ((σ i : ℂ) * (σ j : ℂ) * α i j * β i j).re =
        σ i * σ j * (α i j * β i j).re := by
      rw [mul_assoc ((σ i : ℂ) * (σ j : ℂ)), ← Complex.ofReal_mul]
      simp
    have hre2 : ((σ i : ℂ) * (σ j : ℂ) * (Complex.normSq (α i j) : ℂ)).re =
        σ i * σ j * Complex.normSq (α i j) := by
      norm_cast
    have hre3 : ((σ i : ℂ) * (σ j : ℂ) * (Complex.normSq (β i j) : ℂ)).re =
        σ i * σ j * Complex.normSq (β i j) := by
      norm_cast
    rw [hre1, hre2, hre3]
    have hzw : 2 * (α i j * β i j).re ≤
        s * Complex.normSq (α i j) + s⁻¹ * Complex.normSq (β i j) := by
      have hsq : 0 ≤ (s * (α i j).re - (β i j).re) ^ 2 + (s * (α i j).im + (β i j).im) ^ 2 := by
        positivity
      have hmul : s * (2 * (α i j * β i j).re) ≤
          s * (s * Complex.normSq (α i j) + s⁻¹ * Complex.normSq (β i j)) := by
        have hsinv : s * s⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hs_pos)
        simp only [Complex.mul_re, Complex.normSq_apply]
        nlinarith [hsq, hsinv]
      exact le_of_mul_le_mul_left hmul hs_pos
    have hσσ : 0 ≤ σ i * σ j := mul_nonneg (hσ_nn i) (hσ_nn j)
    nlinarith [mul_le_mul_of_nonneg_left hzw hσσ]
  have hsU_nn : 0 ≤ s * U := mul_nonneg (le_of_lt hs_pos) hU0
  have hUs_nn : 0 ≤ U / s := div_nonneg hU0 (le_of_lt hs_pos)
  have hsUG : ∀ x : S, (s * U) * GUp x x ≤ 2 := by
    intro x
    have hGUp_nn : 0 ≤ GUp x x := by
      have hA_pd : (TUp + μUp • (1 : Matrix S S ℝ)).PosDef := by
        rw [add_comm]; exact (Matrix.PosDef.one.smul hμUp).add_posSemidef hTUpPsd
      have hGpd : GUp.PosDef := by
        rw [(Matrix.inv_eq_right_inv hGUp).symm]; exact hA_pd.inv
      exact le_of_lt hGpd.diag_pos
    have hprod : s * (2 / Real.sqrt (gUp * gDown)) * gUp = 2 := by
      rw [show s = Real.sqrt gDown / Real.sqrt gUp from Real.sqrt_div (le_of_lt hgDown) gUp,
        Real.sqrt_mul (le_of_lt hgUp) gDown]
      have h1 : Real.sqrt gUp ≠ 0 := Real.sqrt_ne_zero'.mpr hgUp
      have h2 : Real.sqrt gDown ≠ 0 := Real.sqrt_ne_zero'.mpr hgDown
      have hsq : Real.sqrt gUp * Real.sqrt gUp = gUp := Real.mul_self_sqrt (le_of_lt hgUp)
      field_simp [h1, h2]
      linarith [hsq]
    calc (s * U) * GUp x x
        ≤ (s * (2 / Real.sqrt (gUp * gDown))) * gUp := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hU (le_of_lt hs_pos))
            (hGUpDiag x) hGUp_nn (mul_nonneg (le_of_lt hs_pos) (by positivity))
      _ = 2 := hprod
  have hUsG : ∀ x : S, (U / s) * GDown x x ≤ 2 := by
    intro x
    have hGDown_nn : 0 ≤ GDown x x := by
      have hA_pd : (TDown + μDown • (1 : Matrix S S ℝ)).PosDef := by
        rw [add_comm]; exact (Matrix.PosDef.one.smul hμDown).add_posSemidef hTDownPsd
      have hGpd : GDown.PosDef := by
        rw [(Matrix.inv_eq_right_inv hGDown).symm]; exact hA_pd.inv
      exact le_of_lt hGpd.diag_pos
    have hprod : (2 / Real.sqrt (gUp * gDown)) / s * gDown = 2 := by
      rw [show s = Real.sqrt gDown / Real.sqrt gUp from Real.sqrt_div (le_of_lt hgDown) gUp,
        Real.sqrt_mul (le_of_lt hgUp) gDown]
      have h1 : Real.sqrt gUp ≠ 0 := Real.sqrt_ne_zero'.mpr hgUp
      have h2 : Real.sqrt gDown ≠ 0 := Real.sqrt_ne_zero'.mpr hgDown
      have hsq : Real.sqrt gDown * Real.sqrt gDown = gDown := Real.mul_self_sqrt (le_of_lt hgDown)
      field_simp [h1, h2]
      linarith [hsq]
    calc (U / s) * GDown x x
        ≤ ((2 / Real.sqrt (gUp * gDown)) / s) * gDown := by
          refine mul_le_mul (div_le_div_of_nonneg_right hU (le_of_lt hs_pos))
            (hGDownDiag x) hGDown_nn (div_nonneg (by positivity) (le_of_lt hs_pos))
      _ = 2 := hprod
  have hNN_up := prop_lattice_NN N TUp GUp μUp (s * U) hTUpSym hTUpPsd hμUp hGUp hsU_nn hsUG A
  have hNN_down := prop_lattice_NN M TDown GDown μDown (U / s) hTDownSym hTDownPsd hμDown hGDown
    hUs_nn hUsG B
  have htrA : (Aᴴ * A).trace.re = (Wᴴ * W).trace.re := by
    rw [hA_herm, hAA, Matrix.trace_mul_comm]
  have htrB : (Bᴴ * B).trace.re = (Wᴴ * W).trace.re := by
    rw [hB_herm, hBB]
  have hkinA1 : (secondQuantHop N TUp * A * Aᴴ).trace.re =
      (secondQuantHop N TUp * W * Wᴴ).trace.re := by
    rw [hA_herm, Matrix.mul_assoc, hAA, Matrix.mul_assoc]
  have hkinA2 : (secondQuantHop N TUp * Aᴴ * A).trace.re =
      (secondQuantHop N TUp * W * Wᴴ).trace.re := by
    rw [hA_herm, Matrix.mul_assoc, hAA, Matrix.mul_assoc]
  have hkinB1 : (secondQuantHop M TDown * B * Bᴴ).trace.re =
      (secondQuantHop M TDown * Wᴴ * W).trace.re := by
    rw [hB_herm, Matrix.mul_assoc, hBB, Matrix.mul_assoc]
  have hkinB2 : (secondQuantHop M TDown * Bᴴ * B).trace.re =
      (secondQuantHop M TDown * Wᴴ * W).trace.re := by
    rw [hB_herm, Matrix.mul_assoc, hBB, Matrix.mul_assoc]
  have hsum_dec :
      2 * ∑ x : S, (Wᴴ * numOp (N + 1) x * W * numOp (M + 1) x).trace.re ≤
        s * ∑ x : S, (Aᴴ * numOp (N + 1) x * A * numOp (N + 1) x).trace.re +
        s⁻¹ * ∑ x : S, (Bᴴ * numOp (M + 1) x * B * numOp (M + 1) x).trace.re := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => hdecouple x
  have hcomp :
      (1 / 2 : ℝ) * latticeEnergy TUp TUp (s * U) A +
      (1 / 2 : ℝ) * latticeEnergy TDown TDown (U / s) B ≤
      latticeEnergy TUp TDown U W := by
    unfold latticeEnergy
    rw [hkinA1, hkinA2, hkinB1, hkinB2]
    have hUdec :
        U * (2 * ∑ x : S, (Wᴴ * numOp (N + 1) x * W * numOp (M + 1) x).trace.re) ≤
        U * (s * ∑ x : S, (Aᴴ * numOp (N + 1) x * A * numOp (N + 1) x).trace.re +
          s⁻¹ * ∑ x : S, (Bᴴ * numOp (M + 1) x * B * numOp (M + 1) x).trace.re) :=
      mul_le_mul_of_nonneg_left hsum_dec hU0
    have hdiv : U / s = U * s⁻¹ := div_eq_mul_inv U s
    rw [hdiv]
    linarith [hUdec]
  rw [htrA] at hNN_up
  rw [htrB] at hNN_down
  linarith

/-- Step 2 of Propositions 2.1 and 2.2: pointwise symmetrization-clamping contraction and
resolvent Lipschitz estimate used to pass from continuous to general bounded measurable even `h`. -/
theorem prop_lattice_approx_bounds {E h_val g_pos g_neg lam : ℝ}
    (hE : 0 ≤ E) (hh0 : 0 ≤ h_val) (hhE : h_val ≤ E) (hlam : 0 < lam) :
    let hn := min (max ((g_pos + g_neg) / 2) 0) E
    0 ≤ hn ∧ hn ≤ E ∧
      |hn - h_val| ≤ (|g_pos - h_val| + |g_neg - h_val|) / 2 ∧
      |1 / (E - hn + lam) - 1 / (E - h_val + lam)| ≤ |hn - h_val| / lam ^ 2 := by
  intro hn
  have hhn0 : 0 ≤ hn := le_min (le_max_right _ _) hE
  have hhnE : hn ≤ E := min_le_right _ _
  refine ⟨hhn0, hhnE, ?_, ?_⟩
  · set m := (g_pos + g_neg) / 2
    have hclamp : |hn - h_val| ≤ |m - h_val| := by
      rw [abs_le]
      constructor
      · have h1 : min m h_val ≤ min (max m 0) E := by
          refine le_min ?_ ?_
          · exact le_trans (min_le_left m h_val) (le_max_left m 0)
          · exact le_trans (min_le_right m h_val) hhE
        rcases le_total m h_val with hmh | hhm
        · have habs : |m - h_val| = -(m - h_val) := abs_of_nonpos (sub_nonpos.mpr hmh)
          have hmin : min m h_val = m := min_eq_left hmh
          linarith
        · have habs : |m - h_val| = m - h_val := abs_of_nonneg (sub_nonneg.mpr hhm)
          have hmin : min m h_val = h_val := min_eq_right hhm
          linarith
      · have h2 : min (max m 0) E ≤ max m h_val := by
          refine le_trans (min_le_left _ _) ?_
          exact max_le (le_max_left m h_val) (le_trans hh0 (le_max_right m h_val))
        rcases le_total m h_val with hmh | hhm
        · have habs : |m - h_val| = -(m - h_val) := abs_of_nonpos (sub_nonpos.mpr hmh)
          have hmax : max m h_val = h_val := max_eq_right hmh
          linarith
        · have habs : |m - h_val| = m - h_val := abs_of_nonneg (sub_nonneg.mpr hhm)
          have hmax : max m h_val = m := max_eq_left hhm
          linarith
    have htri : |m - h_val| ≤ (|g_pos - h_val| + |g_neg - h_val|) / 2 := by
      have heq : m - h_val = ((g_pos - h_val) + (g_neg - h_val)) / 2 := by simp [m]; ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    exact le_trans hclamp htri
  · have hd1 : lam ≤ E - hn + lam := by linarith
    have hd2 : lam ≤ E - h_val + lam := by linarith
    have hd1p : 0 < E - hn + lam := by linarith
    have hd2p : 0 < E - h_val + lam := by linarith
    have hdiff : 1 / (E - hn + lam) - 1 / (E - h_val + lam) =
        (hn - h_val) / ((E - hn + lam) * (E - h_val + lam)) := by
      field_simp [ne_of_gt hd1p, ne_of_gt hd2p]
      ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos hd1p hd2p)]
    have hden : lam ^ 2 ≤ (E - hn + lam) * (E - h_val + lam) := by
      rw [sq]
      exact mul_le_mul hd1 hd2 (le_of_lt hlam) (le_of_lt hd1p)
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hlam 2) hden

end BertschFermiGas
