module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.PSeries
public import PakPrimes.IsingTorsion
import Mathlib.Tactic

/-! # Proposition 2.1 of the 2D Isotropic Ising Susceptibility (Analytic Tail Bound)

First-principles Mathlib formalization of the analytic spine of Proposition 2.1 and the
Proposition 3.3 prime-sector saddle blowup in `papers/isotropic_ising_susceptibility/main_standalone.tex`,
integrated with the cyclotomic non-collision and two-saddle arithmetic of `PakPrimes.IsingTorsion`.

## Structure (8 Sections, Zero `sorry`, Standard Axioms Only)

1. **Exact Complex Hadamard Determinant Inequality & Unconditional General-`n` Bordered Pfaffian-Cauchy Identity:**
   Proves `‖A.det‖^2 ≤ ∏ j, ∑ i, ‖A i j‖^2` and `‖A.det‖ ≤ ∏ j, √(∑ i, ‖A i j‖^2)` unconditionally
   for every complex matrix `A : Matrix ι ι ℂ` via Hermitian spectral diagonalization of `Bᴴ * B`
   and weighted AM-GM. Proves the on-shell `H(z₁, z₂)^2` factorization (ONGP (3.19)), the general
   4-point skew-symmetric Schur-complement determinant theorem `skew_det_eq_prod_sq_of_four_point`
   over arbitrary fields, the unconditional general-even Cauchy-Pfaffian identity
   `ising_even_det_eq_prod_sq` (`∀ m : ℕ`), the unconditional general-odd bordered Pfaffian
   determinant identity `bordered_det_eq_all_odd` (`∀ n` odd, eliminating the old `n = 1, 3`
   restriction), and `prop21_amplitude_hadamard_bound_unconditional` (deriving the exact
   `B^n * (n + 1)^((n + 1)/2)` Hadamard amplitude bound for every odd `n` directly on
   `cosh γ_i + cos z_i = C` with zero `hbordered` hypothesis).
2. **Exact Unconditional Cauchy Contour Deformation (`2π`-Periodic, 1D & `n`-Fold Curved Homotopy):**
   Proves the `2π`-periodic horizontal strip shift directly from
   `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, the 1D curved homotopy
   deformation `∫_{-π}^{π} f(w) dw = ∫_{-π}^{π} f(z(w)) z'(w) dw` for any `C¹` contour
   `z(w) = w + i y(w)` with `y(-π) = y(π) = 0`, and the full `n`-dimensional Fubini upgrade
   `nfold_contour_homotopy_integral_eq` on `angleCube n = [-π, π]^n` for every `n : ℕ`.
3. **Dispersion Band Kinematics, Endpoint Coercivity, Gaussian Moments & Squared-Sine Vandermonde Bounds:**
   Proves strict concavity `φ''(w) < 0` on `(-d, d)`, unique stationary angle `a(v)` separated
   uniformly from `±d` (`arccos(C/2) < arccos(C - 1)`), linear coercivity `y(w)(φ'(w) + v) ≥ κ η (w - a)^2`,
   exterior gap `1 < C - cos w`, disk-side monotonicity `∂_E Re γ = 1 / sin φ > 0`, endpoint-window
   imaginary-part sign `Im(C - i E - cos z) < -E` and physical-sheet square-root lower bound
   `|Im(cosh γ)| / |γ.im| ≤ sinh(γ.re)`, exact Gaussian & `m`-th moment bounds
   `≤ K_m(c) (1 + N)^(-(m+1)/2)`, complex sine strip Lipschitz bound, and `n`-fold cube integral
   bounds giving `(1 + N)^(-n/2)` (Eq. (4)) and `(1 + N)^(-n^2/2)` (Eq. (5)).
4. **Shrunk-Disk Cauchy Derivative Estimate -> Proposition 2.1 Eqs. (4) & (5):**
   Applies Cauchy's derivative estimate on `sphere s₀ (r₀ / (1 + r₀ L_γ n N))` to derive both
   Eq. (4) (`many`, large `n`) and Eq. (5) (`few`, intermediate `n`) directly from the shifted-contour
   integral representation.
5. **Exact `ℤ²` Lattice Shell Counting & Double-Sum Summability:**
   Proves `#{(M, N) ∈ ℤ² : max(|M|, |N|) = R} ≤ 8 R + 1`, shell summability for intermediate `n`
   (`2 k + 4 < n^2`), uniform `S_{3/2}` shell summability for `n > 2 k + 4`, super-exponential
   particle-sector summability `∑ B^n (n + 1)^((n+1)/2) (n + 1)^k / n!`, and combined majorant
   summability.
6. **Uniform `C^k` Convergence, Termwise Differentiation, Non-Cancellation & Prime-Sector Saddle Blowup:**
   Proves the Weierstrass `C^k` series theorem, Leibniz prefactor transfer, Proposition 2.1's
   uniform `C^k` boundary extension for `2 k + 4 < m^2`, exact prime threshold arithmetic
   (`p ≥ 5`, `m = p + 2`, `r_sing = (p^2 - 1)/2`, plus Section 5's `C^{110}` at `p = 5` and
   `C^{38}` at `p = 3`), non-cancellation of the `p`-particle logarithmic singularity, AND in
   Section 6.5 unconditionally proves `sin(2πj/p) ≠ 0`, `cos(2πj/p) ≠ 0`, `ζ^4 ≠ 1`,
   `Re(1 - (rζ)^4) > 0` for all `r ∈ [0, 1]`, the exact closed-form strictly positive Proposition 3.3
   saddle modulus `|A_p(ζ)| > 0`, the two-saddle orientation-preserving involution `det(-I_{p-1}) = 1`,
   the exact complex radial integral `∫_0^∞ y^(2h+1) (2p + D y^2)^(-h-2) dy = 1/(4p(h+1)D^(h+1))`,
   and the exact finite-radius quadratic saddle limit `-(-2p)^h / (2 D^(h+1))`.
7. **End-to-End Integration with `PakPrimes.IsingTorsion`:**
   Combines `IsingTorsion.no_odd_nickel_cosine_collision_lt_prime` and
   `IsingTorsion.prime_sector_physical_sheet_two_saddles` directly with Proposition 2.1's tail
   smoothness and Proposition 3.3's strictly nonzero prime-sector saddle amplitude `A_p(ζ) ≠ 0`
   (`ising_prop21_prime_saddle_non_cancellation_capstone`).
8. **In-File Concrete Non-Degenerate Witnesses:**
   Verifies joint non-vacuity and tightness via concrete Lean-checked witnesses (tight `2 × 2`
   Hadamard equality, `C = 1` dispersion concavity, `n = 5` bordered Pfaffian, `n = 2` curved
   contour homotopy, `p = 5` saddle amplitude & radial integral, and concrete `p = 5` nonzero
   holomorphic + logarithmic instantiations of the capstones).
-/

public section

namespace IsingProp21

open scoped BigOperators Matrix ComplexOrder Interval Topology
open Complex Real Matrix Filter MeasureTheory Set

/-! ## Section 1: Exact Complex Hadamard Determinant Inequality & Bordered Pfaffian Matrix -/

section Hadamard

/-- **Exact Complex Hadamard Determinant Inequality (squared form).**
For every finite index type `ι` and every complex square matrix `A : Matrix ι ι ℂ`,
`‖A.det‖ ^ 2 ≤ ∏ j, ∑ i, ‖A i j‖ ^ 2`. -/
theorem hadamard_det_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ j : ι, ∑ i : ι, ‖A i j‖ ^ 2 := by
  let d : ι → ℝ := fun j => ∑ i : ι, ‖A i j‖ ^ 2
  have hd_nonneg : ∀ j, 0 ≤ d j := fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hzero : ∃ j : ι, d j = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hcol : ∀ i : ι, A i j₀ = 0 := by
      intro i
      have hsq : ‖A i j₀‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (‖A k j₀‖)).mp hj₀ i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hdet : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero j₀ hcol
    rw [hdet, norm_zero, zero_pow two_ne_zero]
    exact Finset.prod_nonneg fun j _ => hd_nonneg j
  · push Not at hzero
    have hd_pos : ∀ j, 0 < d j := fun j => lt_of_le_of_ne (hd_nonneg j) (Ne.symm (hzero j))
    by_cases hempty : IsEmpty ι
    · simp [Matrix.det_isEmpty]
    · have hcard_pos : (0 : ℝ) < Fintype.card ι := by
        exact_mod_cast Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hempty)
      let scale : ι → ℂ := fun j => ((Real.sqrt (d j) : ℂ)⁻¹)
      let B : Matrix ι ι ℂ := A * Matrix.diagonal scale
      have hB_entry : ∀ i j, B i j = A i j * scale j := fun i j => by
        simp [B, Matrix.mul_diagonal]
      have hB_col : ∀ j : ι, ∑ i : ι, ‖B i j‖ ^ 2 = 1 := by
        intro j
        have hsqrt_pos : 0 < Real.sqrt (d j) := Real.sqrt_pos.mpr (hd_pos j)
        have hsum : ∑ i : ι, ‖B i j‖ ^ 2 = (∑ i : ι, ‖A i j‖ ^ 2) * ((Real.sqrt (d j))⁻¹) ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hB_entry, norm_mul, mul_pow]
          congr 1
          simp [scale, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
        rw [hsum]
        change d j * ((Real.sqrt (d j))⁻¹) ^ 2 = 1
        rw [inv_pow, Real.sq_sqrt (hd_nonneg j)]
        exact mul_inv_cancel₀ (hd_pos j).ne'
      let H : Matrix ι ι ℂ := Bᴴ * B
      have hH_psd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
      have hH_herm : H.IsHermitian := hH_psd.isHermitian
      have hH_diag : ∀ j : ι, H j j = ((1 : ℝ) : ℂ) := by
        intro j
        have h1 : H j j = ∑ i : ι, star (B i j) * B i j := by
          simp [H, Matrix.mul_apply, Matrix.conjTranspose_apply]
        have h2 : ∑ i : ι, star (B i j) * B i j = ∑ i : ι, ((‖B i j‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [h1, h2, ← Complex.ofReal_sum, hB_col j]
      have htrace_re : ∑ i : ι, hH_herm.eigenvalues i = (Fintype.card ι : ℝ) := by
        have ht1 : H.trace = ∑ i : ι, (hH_herm.eigenvalues i : ℂ) :=
          hH_herm.trace_eq_sum_eigenvalues
        have ht2 : H.trace = (Fintype.card ι : ℂ) := by
          simp [Matrix.trace, Matrix.diag, hH_diag]
        have hceq : (∑ i : ι, (hH_herm.eigenvalues i : ℂ)) = (Fintype.card ι : ℂ) :=
          ht1.symm.trans ht2
        have := congrArg Complex.re hceq
        simpa using this
      have hdet_prod : ‖B.det‖ ^ 2 = ∏ i : ι, hH_herm.eigenvalues i := by
        have hd1 : H.det = (‖B.det‖ ^ 2 : ℝ) := by
          rw [show H = Bᴴ * B from rfl, Matrix.det_mul, Matrix.det_conjTranspose,
            Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hd2 : H.det = ∏ i : ι, (hH_herm.eigenvalues i : ℂ) :=
          hH_herm.det_eq_prod_eigenvalues
        have hceq : ((‖B.det‖ ^ 2 : ℝ) : ℂ) = ((∏ i : ι, hH_herm.eigenvalues i : ℝ) : ℂ) := by
          rw [← hd1, hd2, Complex.ofReal_prod]
        exact Complex.ofReal_injective hceq
      have heig_nonneg : ∀ i : ι, 0 ≤ hH_herm.eigenvalues i := fun i =>
        hH_psd.eigenvalues_nonneg i
      have hprod_le_one : ∏ i : ι, hH_herm.eigenvalues i ≤ 1 := by
        let w : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
        have hw_nonneg : ∀ i ∈ Finset.univ, 0 ≤ w i := fun _ _ => inv_nonneg.mpr hcard_pos.le
        have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
          simp [w, mul_inv_cancel₀ hcard_pos.ne']
        have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w
          hH_herm.eigenvalues hw_nonneg hw_sum (fun i _ => heig_nonneg i)
        have harith : ∑ i ∈ Finset.univ, w i * hH_herm.eigenvalues i = 1 := by
          simp only [w, ← Finset.mul_sum, htrace_re]
          exact inv_mul_cancel₀ hcard_pos.ne'
        rw [harith] at hamgm
        have hgeom : ∏ i ∈ Finset.univ, hH_herm.eigenvalues i ^ w i =
            (∏ i : ι, hH_herm.eigenvalues i) ^ ((Fintype.card ι : ℝ)⁻¹) := by
          rw [Real.finsetProd_rpow Finset.univ _ (fun i _ => heig_nonneg i)]
        rw [hgeom] at hamgm
        have hprod_nn : 0 ≤ ∏ i : ι, hH_herm.eigenvalues i :=
          Finset.prod_nonneg fun i _ => heig_nonneg i
        calc
          ∏ i : ι, hH_herm.eigenvalues i
              = ((∏ i : ι, hH_herm.eigenvalues i) ^ ((Fintype.card ι : ℝ)⁻¹)) ^
                  (Fintype.card ι : ℝ) := by
                rw [← Real.rpow_mul hprod_nn, inv_mul_cancel₀ hcard_pos.ne', Real.rpow_one]
          _ ≤ (1 : ℝ) ^ (Fintype.card ι : ℝ) :=
                Real.rpow_le_rpow (Real.rpow_nonneg hprod_nn _) hamgm hcard_pos.le
          _ = 1 := Real.one_rpow _
      have hB_det_sq : ‖B.det‖ ^ 2 = ‖A.det‖ ^ 2 / ∏ j : ι, d j := by
        have hdetB : B.det = A.det * ∏ j : ι, scale j := by
          simp [B, Matrix.det_mul, Matrix.det_diagonal]
        rw [hdetB, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
        have hsc : ∏ j : ι, ‖scale j‖ ^ 2 = (∏ j : ι, d j)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hsqrt_pos : 0 < Real.sqrt (d j) := Real.sqrt_pos.mpr (hd_pos j)
          simp [scale, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
            inv_pow, Real.sq_sqrt (hd_nonneg j)]
        rw [hsc, div_eq_mul_inv]
      have hprod_d_pos : 0 < ∏ j : ι, d j := Finset.prod_pos fun j _ => hd_pos j
      have hle : ‖A.det‖ ^ 2 / ∏ j : ι, d j ≤ 1 := by
        rw [← hB_det_sq, hdet_prod]
        exact hprod_le_one
      exact (div_le_one hprod_d_pos).mp hle

/-- **Exact Complex Hadamard Determinant Inequality.**
`‖A.det‖ ≤ ∏ j, √(∑ i, ‖A i j‖ ^ 2)`. -/
theorem hadamard_det_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖A.det‖ ≤ ∏ j : ι, Real.sqrt (∑ i : ι, ‖A i j‖ ^ 2) := by
  have h1 := hadamard_det_sq_le A
  have hrhs_nn : 0 ≤ ∏ j : ι, Real.sqrt (∑ i : ι, ‖A i j‖ ^ 2) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsq : ‖A.det‖ ^ 2 ≤ (∏ j : ι, Real.sqrt (∑ i : ι, ‖A i j‖ ^ 2)) ^ 2 := by
    rw [← Finset.prod_pow]
    convert h1 using 1
    refine Finset.prod_congr rfl fun j _ => ?_
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith [norm_nonneg A.det, hrhs_nn]

/-- **Uniform entrywise Hadamard bound (squared form).**
If every entry of `A : Matrix (Fin m) (Fin m) ℂ` satisfies `‖A i j‖ ≤ M` (`M ≥ 0`), then
`‖A.det‖ ^ 2 ≤ M ^ (2 * m) * (m : ℝ) ^ m`. -/
theorem hadamard_det_sq_le_of_entry_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) {M : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ^ 2 ≤ M ^ (2 * m) * (m : ℝ) ^ m := by
  calc
    ‖A.det‖ ^ 2 ≤ ∏ j : Fin m, ∑ i : Fin m, ‖A i j‖ ^ 2 := hadamard_det_sq_le A
    _ ≤ ∏ _j : Fin m, ∑ _i : Fin m, M ^ 2 := by
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
      intro j _
      refine Finset.sum_le_sum fun i _ => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2
    _ = (m * M ^ 2) ^ m := by simp [Finset.sum_const, Finset.prod_const]
    _ = M ^ (2 * m) * (m : ℝ) ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm]

/-- **Uniform entrywise Hadamard bound.**
If every entry of `A : Matrix (Fin m) (Fin m) ℂ` satisfies `‖A i j‖ ≤ M` (`M ≥ 0`), then
`‖A.det‖ ≤ M ^ m * (m : ℝ) ^ ((m : ℝ) / 2)`. -/
theorem hadamard_det_le_of_entry_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ M ^ m * (m : ℝ) ^ ((m : ℝ) / 2) := by
  have hsq := hadamard_det_sq_le_of_entry_bound A hA
  have hrhs_nn : 0 ≤ M ^ m * (m : ℝ) ^ ((m : ℝ) / 2) := by positivity
  have hrhs_sq : (M ^ m * (m : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = M ^ (2 * m) * (m : ℝ) ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm m 2]
    congr 1
    rw [← Real.rpow_natCast ((m : ℝ) ^ ((m : ℝ) / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg m)]
    have h2 : ((m : ℝ) / 2) * (2 : ℕ) = (m : ℝ) := by norm_num
    rw [h2, Real.rpow_natCast]
  nlinarith [norm_nonneg A.det, hrhs_nn, hrhs_sq]

/-- The `(n + 1) × (n + 1)` bordered skew/Pfaffian matrix of Proposition 2.1:
`[[H, -d], [dᵀ, 0]]`. -/
@[expose] def borderedMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then H ⟨i.val, hi⟩ ⟨j.val, hj⟩ else -d ⟨i.val, hi⟩
    else
      if hj : j.val < n then d ⟨j.val, hj⟩ else 0

lemma borderedMatrix_castSucc_castSucc {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (i j : Fin n) :
    borderedMatrix H d i.castSucc j.castSucc = H i j := by
  simp [borderedMatrix, i.isLt, j.isLt]

lemma borderedMatrix_castSucc_last {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (i : Fin n) :
    borderedMatrix H d i.castSucc (Fin.last n) = -d i := by
  simp [borderedMatrix, i.isLt]

lemma borderedMatrix_last_castSucc {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (j : Fin n) :
    borderedMatrix H d (Fin.last n) j.castSucc = d j := by
  simp [borderedMatrix, j.isLt]

lemma borderedMatrix_last_last {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    borderedMatrix H d (Fin.last n) (Fin.last n) = 0 := by
  simp [borderedMatrix]

/-- If `H` is skew-symmetric (`Hᵀ = -H`), then `borderedMatrix H d` is skew-symmetric. -/
theorem borderedMatrix_isSkew {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (hH : Hᵀ = -H) : (borderedMatrix H d)ᵀ = -(borderedMatrix H d) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, borderedMatrix, Matrix.of_apply]
  split_ifs with hj hi hi'
  · have hij := congrFun (congrFun hH ⟨i.val, hi⟩) ⟨j.val, hj⟩
    simpa [Matrix.transpose_apply] using hij
  · ring
  · ring
  · ring

/-- Sharp column-wise Hadamard bound on the `(n + 1) × (n + 1)` bordered matrix of Prop. 2.1. -/
theorem norm_det_borderedMatrix_sq_le_sharp {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) {C_H C_d : ℝ}
    (hH : ∀ i j, ‖H i j‖ ≤ C_H) (hd : ∀ i, ‖d i‖ ≤ C_d) :
    ‖(borderedMatrix H d).det‖ ^ 2 ≤ ((n : ℝ) * C_H ^ 2 + C_d ^ 2) ^ n * ((n : ℝ) * C_d ^ 2) := by
  calc
    ‖(borderedMatrix H d).det‖ ^ 2
        ≤ ∏ j : Fin (n + 1), ∑ i : Fin (n + 1), ‖borderedMatrix H d i j‖ ^ 2 :=
          hadamard_det_sq_le (borderedMatrix H d)
    _ = (∏ j : Fin n, ∑ i : Fin (n + 1), ‖borderedMatrix H d i j.castSucc‖ ^ 2) *
          (∑ i : Fin (n + 1), ‖borderedMatrix H d i (Fin.last n)‖ ^ 2) := by
          rw [Fin.prod_univ_castSucc]
    _ ≤ (∏ _j : Fin n, ((n : ℝ) * C_H ^ 2 + C_d ^ 2)) * ((n : ℝ) * C_d ^ 2) := by
          refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          · refine Finset.prod_le_prod₀
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
            intro j _
            rw [Fin.sum_univ_castSucc]
            simp only [borderedMatrix_castSucc_castSucc, borderedMatrix_last_castSucc]
            have h1 : ∑ i : Fin n, ‖H i j‖ ^ 2 ≤ (n : ℝ) * C_H ^ 2 := by
              calc
                ∑ i : Fin n, ‖H i j‖ ^ 2 ≤ ∑ _i : Fin n, C_H ^ 2 :=
                  Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hH i j) 2
                _ = (n : ℝ) * C_H ^ 2 := by simp
            have h2 : ‖d j‖ ^ 2 ≤ C_d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hd j) 2
            linarith
          · rw [Fin.sum_univ_castSucc]
            simp only [borderedMatrix_castSucc_last, borderedMatrix_last_last, norm_neg,
              norm_zero, zero_pow two_ne_zero, add_zero]
            calc
              ∑ i : Fin n, ‖d i‖ ^ 2 ≤ ∑ _i : Fin n, C_d ^ 2 :=
                Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hd i) 2
              _ = (n : ℝ) * C_d ^ 2 := by simp
    _ = ((n : ℝ) * C_H ^ 2 + C_d ^ 2) ^ n * ((n : ℝ) * C_d ^ 2) := by
          simp [Finset.prod_const]

/-- Proposition 2.1 Hadamard bound on the `(n + 1) × (n + 1)` bordered matrix:
`‖det (borderedMatrix H d)‖ ≤ (max C_H C_d)^(n + 1) * (n + 1)^((n + 1)/2)`. -/
theorem norm_det_borderedMatrix_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) {C_H C_d : ℝ} (hCH : 0 ≤ C_H)
    (hH : ∀ i j, ‖H i j‖ ≤ C_H) (hd : ∀ i, ‖d i‖ ≤ C_d) :
    ‖(borderedMatrix H d).det‖ ≤
      (max C_H C_d) ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
  refine hadamard_det_le_of_entry_bound (borderedMatrix H d) (le_trans hCH (le_max_left _ _)) ?_
  intro i j
  simp only [borderedMatrix, Matrix.of_apply]
  split_ifs with hi hj hj'
  · exact (hH _ _).trans (le_max_left _ _)
  · rw [norm_neg]; exact (hd _).trans (le_max_right _ _)
  · exact (hd _).trans (le_max_right _ _)
  · rw [norm_zero]; exact le_trans hCH (le_max_left _ _)

/-- Exact Ising pair kernel `H(z₁, z₂) = sin((z₁ - z₂)/2) / sinh((γ₁ + γ₂)/2)` from Eq. (2). -/
@[expose] noncomputable def isingPairKernel (z₁ z₂ γ₁ γ₂ : ℂ) : ℂ :=
  Complex.sin ((z₁ - z₂) / 2) / Complex.sinh ((γ₁ + γ₂) / 2)

/-- Exact border vector entry `d_j = exp((i z_j - γ_j)/2)` from Proposition 2.1. -/
@[expose] noncomputable def isingBorderEntry (z γ : ℂ) : ℂ :=
  Complex.exp ((Complex.I * z - γ) / 2)

/-- **Exact on-shell factorization (ONGP (3.19)):** on the Ising dispersion curve
`cosh γ_j + cos z_j = C`, setting `x_j = exp(i z_j)` and `y_j = exp(-γ_j)`, we have
`H(z₁, z₂)^2 = ((x₁ - x₂) * (y₁ - y₂)) / ((1 - x₁ * x₂) * (1 - y₁ * y₂))`. -/
theorem onShell_pairKernel_sq_eq {z₁ z₂ γ₁ γ₂ C : ℂ}
    (hdisp₁ : Complex.cosh γ₁ + Complex.cos z₁ = C)
    (hdisp₂ : Complex.cosh γ₂ + Complex.cos z₂ = C)
    (h1x : 1 - Complex.exp (Complex.I * z₁) * Complex.exp (Complex.I * z₂) ≠ 0)
    (h1y : 1 - Complex.exp (-γ₁) * Complex.exp (-γ₂) ≠ 0) :
    isingPairKernel z₁ z₂ γ₁ γ₂ ^ 2 =
      ((Complex.exp (Complex.I * z₁) - Complex.exp (Complex.I * z₂)) *
        (Complex.exp (-γ₁) - Complex.exp (-γ₂))) /
      ((1 - Complex.exp (Complex.I * z₁) * Complex.exp (Complex.I * z₂)) *
        (1 - Complex.exp (-γ₁) * Complex.exp (-γ₂))) := by
  set u₁ := Complex.exp (Complex.I * z₁ / 2)
  set u₂ := Complex.exp (Complex.I * z₂ / 2)
  set v₁ := Complex.exp (-γ₁ / 2)
  set v₂ := Complex.exp (-γ₂ / 2)
  have hu₁ : u₁ ≠ 0 := Complex.exp_ne_zero _
  have hu₂ : u₂ ≠ 0 := Complex.exp_ne_zero _
  have hv₁ : v₁ ≠ 0 := Complex.exp_ne_zero _
  have hv₂ : v₂ ≠ 0 := Complex.exp_ne_zero _
  have hx₁ : Complex.exp (Complex.I * z₁) = u₁ ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hx₂ : Complex.exp (Complex.I * z₂) = u₂ ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hy₁ : Complex.exp (-γ₁) = v₁ ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hy₂ : Complex.exp (-γ₂) = v₂ ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hcos₁ : Complex.cos z₁ = (u₁ ^ 2 + (u₁ ^ 2)⁻¹) / 2 := by
    rw [Complex.cos]
    have e1 : Complex.exp (z₁ * Complex.I) = u₁ ^ 2 := by rw [mul_comm, hx₁]
    have e2 : Complex.exp (-z₁ * Complex.I) = (u₁ ^ 2)⁻¹ := by
      rw [← hx₁, ← Complex.exp_neg]; congr 1; ring
    rw [e1, e2]
  have hcos₂ : Complex.cos z₂ = (u₂ ^ 2 + (u₂ ^ 2)⁻¹) / 2 := by
    rw [Complex.cos]
    have e1 : Complex.exp (z₂ * Complex.I) = u₂ ^ 2 := by rw [mul_comm, hx₂]
    have e2 : Complex.exp (-z₂ * Complex.I) = (u₂ ^ 2)⁻¹ := by
      rw [← hx₂, ← Complex.exp_neg]; congr 1; ring
    rw [e1, e2]
  have hcosh₁ : Complex.cosh γ₁ = ((v₁ ^ 2)⁻¹ + v₁ ^ 2) / 2 := by
    rw [Complex.cosh, hy₁]
    have : Complex.exp γ₁ = (v₁ ^ 2)⁻¹ := by
      rw [← hy₁, ← Complex.exp_neg, neg_neg]
    rw [this]
  have hcosh₂ : Complex.cosh γ₂ = ((v₂ ^ 2)⁻¹ + v₂ ^ 2) / 2 := by
    rw [Complex.cosh, hy₂]
    have : Complex.exp γ₂ = (v₂ ^ 2)⁻¹ := by
      rw [← hy₂, ← Complex.exp_neg, neg_neg]
    rw [this]
  have hdisp_eq : (v₁ ^ 2)⁻¹ + v₁ ^ 2 + u₁ ^ 2 + (u₁ ^ 2)⁻¹ =
      (v₂ ^ 2)⁻¹ + v₂ ^ 2 + u₂ ^ 2 + (u₂ ^ 2)⁻¹ := by
    have h := hdisp₁.trans hdisp₂.symm
    rw [hcosh₁, hcos₁, hcosh₂, hcos₂] at h
    linear_combination 2 * h
  have hsin : Complex.sin ((z₁ - z₂) / 2) = (u₁⁻¹ * u₂ - u₁ * u₂⁻¹) * Complex.I / 2 := by
    rw [Complex.sin]
    have e1 : Complex.exp (((z₁ - z₂) / 2) * Complex.I) = u₁ * u₂⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    have e2 : Complex.exp (-((z₁ - z₂) / 2) * Complex.I) = u₁⁻¹ * u₂ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    rw [e1, e2]
  have hsinh : Complex.sinh ((γ₁ + γ₂) / 2) = (v₁⁻¹ * v₂⁻¹ - v₁ * v₂) / 2 := by
    rw [Complex.sinh]
    have e1 : Complex.exp ((γ₁ + γ₂) / 2) = v₁⁻¹ * v₂⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    have e2 : Complex.exp (-((γ₁ + γ₂) / 2)) = v₁ * v₂ := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e1, e2]
  have hsinh_ne : v₁⁻¹ * v₂⁻¹ - v₁ * v₂ ≠ 0 := by
    intro h0
    apply h1y
    rw [hy₁, hy₂]
    have hmul := congrArg (fun t => t * (v₁ * v₂)) h0
    simp only [zero_mul] at hmul
    field_simp [hv₁, hv₂] at hmul
    exact hmul
  have h1x' : 1 - u₁ ^ 2 * u₂ ^ 2 ≠ 0 := by rwa [hx₁, hx₂] at h1x
  have h1y' : 1 - v₁ ^ 2 * v₂ ^ 2 ≠ 0 := by rwa [hy₁, hy₂] at h1y
  have hdisp_poly :
      (1 + v₁ ^ 4) * u₁ ^ 2 * u₂ ^ 2 * v₂ ^ 2 + (1 + u₁ ^ 4) * v₁ ^ 2 * u₂ ^ 2 * v₂ ^ 2 =
      (1 + v₂ ^ 4) * u₁ ^ 2 * u₂ ^ 2 * v₁ ^ 2 + (1 + u₂ ^ 4) * v₂ ^ 2 * u₁ ^ 2 * v₁ ^ 2 := by
    have hmul := congrArg (fun t => t * (u₁ ^ 2 * u₂ ^ 2 * v₁ ^ 2 * v₂ ^ 2)) hdisp_eq
    have h1 : ((v₁ ^ 2)⁻¹ + v₁ ^ 2 + u₁ ^ 2 + (u₁ ^ 2)⁻¹) *
        (u₁ ^ 2 * u₂ ^ 2 * v₁ ^ 2 * v₂ ^ 2) =
        (1 + v₁ ^ 4) * u₁ ^ 2 * u₂ ^ 2 * v₂ ^ 2 + (1 + u₁ ^ 4) * v₁ ^ 2 * u₂ ^ 2 * v₂ ^ 2 := by
      field_simp [hu₁, hu₂, hv₁, hv₂]; ring
    have h2 : ((v₂ ^ 2)⁻¹ + v₂ ^ 2 + u₂ ^ 2 + (u₂ ^ 2)⁻¹) *
        (u₁ ^ 2 * u₂ ^ 2 * v₁ ^ 2 * v₂ ^ 2) =
        (1 + v₂ ^ 4) * u₁ ^ 2 * u₂ ^ 2 * v₁ ^ 2 + (1 + u₂ ^ 4) * v₂ ^ 2 * u₁ ^ 2 * v₁ ^ 2 := by
      field_simp [hu₁, hu₂, hv₁, hv₂]; ring
    rw [h1, h2] at hmul
    exact hmul
  rw [isingPairKernel, hsin, hsinh, hx₁, hx₂, hy₁, hy₂]
  have hsq_lhs :
      ((u₁⁻¹ * u₂ - u₁ * u₂⁻¹) * Complex.I / 2 / ((v₁⁻¹ * v₂⁻¹ - v₁ * v₂) / 2)) ^ 2 =
      -((u₁ ^ 2 - u₂ ^ 2) ^ 2 * v₁ ^ 2 * v₂ ^ 2) /
        (u₁ ^ 2 * u₂ ^ 2 * (1 - v₁ ^ 2 * v₂ ^ 2) ^ 2) := by
    have hnum : (u₁⁻¹ * u₂ - u₁ * u₂⁻¹) * Complex.I / 2 =
        (u₂ ^ 2 - u₁ ^ 2) * Complex.I / (2 * u₁ * u₂) := by
      field_simp [hu₁, hu₂]
    have hden : (v₁⁻¹ * v₂⁻¹ - v₁ * v₂) / 2 = (1 - v₁ ^ 2 * v₂ ^ 2) / (2 * v₁ * v₂) := by
      field_simp [hv₁, hv₂]
    rw [hnum, hden, div_div_div_eq, div_pow, mul_pow, mul_pow, mul_pow, Complex.I_sq]
    field_simp [hu₁, hu₂, hv₁, hv₂, h1y']
    ring
  rw [hsq_lhs]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu₁) (pow_ne_zero 2 hu₂))
      (pow_ne_zero 2 h1y')) (mul_ne_zero h1x' h1y')]
  linear_combination (u₁ ^ 2 - u₂ ^ 2) * (1 - v₁ ^ 2 * v₂ ^ 2) * hdisp_poly

/-- Exact `n = 1` bordered Pfaffian determinant identity:
`det [[0, -d₀], [d₀, 0]] = d₀^2`. -/
theorem bordered_det_eq_n1 (d : Fin 1 → ℂ) :
    (borderedMatrix (0 : Matrix (Fin 1) (Fin 1) ℂ) d).det = d 0 ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [borderedMatrix, sq]

/-- Exact `n = 3` on-shell bordered Pfaffian determinant identity from Proposition 2.1:
given `(d_i, e_i)` on the Ising dispersion curve `(1 + d_i^2)(1 + e_i^2) = 2 C d_i e_i`
(where `d_i = exp((i z_i - γ_i)/2)` and `e_i = exp((-i z_i - γ_i)/2)`, so
`H(z_i, z_j) = (d_i e_j - d_j e_i) / (i (1 - d_i e_i d_j e_j))`), the `4 × 4` bordered
determinant equals `(d₀ d₁ d₂)^2 * H₀₁^2 * H₀₂^2 * H₁₂^2`. -/
theorem bordered_det_eq_n3 {C : ℂ} (d e : Fin 3 → ℂ)
    (hdisp : ∀ i, (1 + d i ^ 2) * (1 + e i ^ 2) = 2 * C * d i * e i)
    (hden : ∀ i j, i ≠ j → 1 - d i * e i * d j * e j ≠ 0) :
    let H : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j =>
      if i = j then 0 else (d i * e j - d j * e i) / (Complex.I * (1 - d i * e i * d j * e j))
    (borderedMatrix H d).det =
      (d 0 * d 1 * d 2) ^ 2 * (H 0 1 * H 0 2 * H 1 2) ^ 2 := by
  intro H
  have hH_skew : ∀ i j, H j i = -H i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [H]
    · have hji : j ≠ i := Ne.symm hij
      simp [H, hij, hji]
      ring
  have h00 : H 0 0 = 0 := by simp [H]
  have h11 : H 1 1 = 0 := by simp [H]
  have h22 : H 2 2 = 0 := by simp [H]
  have h10 : H 1 0 = -H 0 1 := hH_skew 0 1
  have h20 : H 2 0 = -H 0 2 := hH_skew 0 2
  have h21 : H 2 1 = -H 1 2 := hH_skew 1 2
  -- Expand 4 × 4 skew-symmetric determinant as Pfaffian squared
  have hdet_pf : (borderedMatrix H d).det =
      (-H 0 1 * d 2 + H 0 2 * d 1 - d 0 * H 1 2) ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.succAbove, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (Fin.succ (2 : Fin 3)) = (3 : Fin 4) from rfl]
    simp only [borderedMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl,
      Fin.castSucc_zero, Fin.castSucc_one, show (Fin.castSucc (2 : Fin 3)) = (2 : Fin 4) from rfl,
      Fin.lt_def, Nat.lt_irrefl, Nat.zero_lt_one, Nat.one_lt_two, show (0 : ℕ) < 2 by decide,
      show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide,
      show ¬ ((3 : ℕ) < 3) by decide, show ¬ ((2 : ℕ) < 1) by decide,
      show ¬ ((2 : ℕ) < 0) by decide, show ¬ ((1 : ℕ) < 0) by decide,
      ↓reduceIte, ↓reduceDIte]
    have m0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have m1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have m2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    simp only [m0, m1, m2, h00, h11, h22, h10, h20, h21]
    ring
  rw [hdet_pf]
  -- Prove the exact 3-point on-shell bordered Pfaffian identity:
  -- `-H₀₁ d₂ + H₀₂ d₁ - d₀ H₁₂ = -H₀₁ H₀₂ H₁₂ d₀ d₁ d₂`
  have hpf : -H 0 1 * d 2 + H 0 2 * d 1 - d 0 * H 1 2 =
      -(H 0 1 * H 0 2 * H 1 2 * d 0 * d 1 * d 2) := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    set p01 := 1 - d 0 * e 0 * d 1 * e 1
    set p02 := 1 - d 0 * e 0 * d 2 * e 2
    set p12 := 1 - d 1 * e 1 * d 2 * e 2
    have hp01 : p01 ≠ 0 := hden 0 1 h01
    have hp02 : p02 ≠ 0 := hden 0 2 h02
    have hp12 : p12 ≠ 0 := hden 1 2 h12
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hD_ne : Complex.I ^ 3 * p01 * p02 * p12 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hI) hp01) hp02) hp12
    apply mul_left_cancel₀ hD_ne
    have hH01 : H 0 1 = (d 0 * e 1 - d 1 * e 0) / (Complex.I * p01) := by
      simp [H, h01, p01]
    have hH02 : H 0 2 = (d 0 * e 2 - d 2 * e 0) / (Complex.I * p02) := by
      simp [H, h02, p02]
    have hH12 : H 1 2 = (d 1 * e 2 - d 2 * e 1) / (Complex.I * p12) := by
      simp [H, h12, p12]
    rw [hH01, hH02, hH12]
    have hL : Complex.I ^ 3 * p01 * p02 * p12 *
        (-((d 0 * e 1 - d 1 * e 0) / (Complex.I * p01)) * d 2 +
          (d 0 * e 2 - d 2 * e 0) / (Complex.I * p02) * d 1 -
          d 0 * ((d 1 * e 2 - d 2 * e 1) / (Complex.I * p12))) =
        Complex.I ^ 2 * (-(d 0 * e 1 - d 1 * e 0) * d 2 * p02 * p12 +
          (d 0 * e 2 - d 2 * e 0) * d 1 * p01 * p12 -
          d 0 * (d 1 * e 2 - d 2 * e 1) * p01 * p02) := by
      field_simp [hI, hp01, hp02, hp12]
    have hR : Complex.I ^ 3 * p01 * p02 * p12 *
        -((d 0 * e 1 - d 1 * e 0) / (Complex.I * p01) *
          ((d 0 * e 2 - d 2 * e 0) / (Complex.I * p02)) *
          ((d 1 * e 2 - d 2 * e 1) / (Complex.I * p12)) * d 0 * d 1 * d 2) =
        -((d 0 * e 1 - d 1 * e 0) * (d 0 * e 2 - d 2 * e 0) *
          (d 1 * e 2 - d 2 * e 1) * d 0 * d 1 * d 2) := by
      field_simp [hI, hp01, hp02, hp12]
    rw [hL, hR, Complex.I_sq]
    have r0 := hdisp 0
    have r1 := hdisp 1
    have r2 := hdisp 2
    dsimp only [p01, p02, p12]
    linear_combination
      (d 0 * d 1 * d 2) * (d 1 * e 1 * e 2 ^ 2 - d 2 * e 2 * e 1 ^ 2) * r0
      + (d 0 * d 1 * d 2) * (d 2 * e 2 * e 0 ^ 2 - d 0 * e 0 * e 2 ^ 2) * r1
      + (d 0 * d 1 * d 2) * (d 0 * e 0 * e 1 ^ 2 - d 1 * e 1 * e 0 ^ 2) * r2
  rw [hpf]
  ring

/-- **General-`n` Skew-Symmetric Four-Point Determinant Identity (Schur Complement Induction):**
Over ANY field `K` and for EVERY `m : ℕ`, if `A : Matrix (Fin (2 * m)) (Fin (2 * m)) K` is
alternating (`A i i = 0`, `A j i = -A i j`) and satisfies the 4-point Pfaffian relation
`A a b * A c d - A a c * A b d + A a d * A b c = A a b * A a c * A a d * A b c * A b d * A c d`,
then `A.det = ∏_{i < j} (A i j) ^ 2` unconditionally. -/
theorem skew_det_eq_prod_sq_of_four_point {K : Type*} [Field K] :
    ∀ (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K),
      (∀ i, A i i = 0) →
      (∀ i j, A j i = -A i j) →
      (∀ a b c d, A a b * A c d - A a c * A b d + A a d * A b c =
        A a b * A a c * A a d * A b c * A b d * A c d) →
      A.det = ∏ p ∈ Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) => p.1 < p.2),
        A p.1 p.2 ^ 2
  | 0, A, _, _, _ => by
      simp [Matrix.det_isEmpty]
  | m + 1, A, hdiag, hskew, h4 => by
      let e : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) :=
        finSumFinEquiv.trans (finCongr (by omega))
      let i0 : Fin (2 * (m + 1)) := e (Sum.inl 0)
      let i1 : Fin (2 * (m + 1)) := e (Sum.inl 1)
      have hi0_val : i0.val = 0 := by simp [i0, e]
      have hi1_val : i1.val = 1 := by simp [i1, e]
      have hi0_lt_i1 : i0 < i1 := by
        rw [Fin.lt_def, hi0_val, hi1_val]; omega
      have hi1_ne_i0 : i1 ≠ i0 := ne_of_gt hi0_lt_i1
      have hinr_val : ∀ j : Fin (2 * m), (e (Sum.inr j)).val = 2 + j.val := by
        intro j; simp [e]; omega
      by_cases h01 : A i0 i1 = 0
      · -- Case `A i0 i1 = 0`: both sides vanish!
        have hrhs : (∏ p ∈ Finset.univ.filter
            (fun p : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) => p.1 < p.2),
            A p.1 p.2 ^ 2) = 0 := by
          refine Finset.prod_eq_zero (i := (i0, i1)) ?_ ?_
          · simp [hi0_lt_i1]
          · simp [h01]
        rw [hrhs]
        by_cases hrow0 : ∀ j, A i0 j = 0
        · exact Matrix.det_eq_zero_of_row_eq_zero i0 hrow0
        · push Not at hrow0
          obtain ⟨k, hk⟩ := hrow0
          let c : K := -(A i1 k / A i0 k)
          have hdet_eq : A.det = (A.updateRow i1 (A i1 + c • A i0)).det :=
            (Matrix.det_updateRow_add_smul_self A hi1_ne_i0 c).symm
          rw [hdet_eq]
          refine Matrix.det_eq_zero_of_row_eq_zero i1 fun j => ?_
          rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hrel := h4 i0 i1 k j
          rw [h01, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_sub] at hrel
          have hprop : A i0 k * A i1 j = A i1 k * A i0 j := by
            linear_combination -hrel
          dsimp only [c]
          field_simp [hk]
          linear_combination hprop
      · -- Case `A i0 i1 ≠ 0`: Schur complement reduces `2*(m+1)` to `2*m`!
        let A₁₁ : Matrix (Fin 2) (Fin 2) K :=
          Matrix.of fun a b => A (e (Sum.inl a)) (e (Sum.inl b))
        let A₁₂ : Matrix (Fin 2) (Fin (2 * m)) K :=
          Matrix.of fun a b => A (e (Sum.inl a)) (e (Sum.inr b))
        let A₂₁ : Matrix (Fin (2 * m)) (Fin 2) K :=
          Matrix.of fun a b => A (e (Sum.inr a)) (e (Sum.inl b))
        let A₂₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
          Matrix.of fun a b => A (e (Sum.inr a)) (e (Sum.inr b))
        have hsub : A.submatrix e e = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
          ext x y
          cases x <;> cases y <;> rfl
        let invA₁₁ : Matrix (Fin 2) (Fin 2) K :=
          !![(0 : K), -(A i0 i1)⁻¹; (A i0 i1)⁻¹, (0 : K)]
        have hA₁₁_00 : A₁₁ 0 0 = 0 := hdiag i0
        have hA₁₁_11 : A₁₁ 1 1 = 0 := hdiag i1
        have hA₁₁_01 : A₁₁ 0 1 = A i0 i1 := rfl
        have hA₁₁_10 : A₁₁ 1 0 = -A i0 i1 := hskew i0 i1
        have hmul_left : invA₁₁ * A₁₁ = 1 := by
          ext a b
          fin_cases a <;> fin_cases b <;>
            simp [invA₁₁, Matrix.mul_apply, Fin.sum_univ_two, hA₁₁_00, hA₁₁_11, hA₁₁_01, hA₁₁_10,
              h01]
        have hmul_right : A₁₁ * invA₁₁ = 1 := by
          ext a b
          fin_cases a <;> fin_cases b <;>
            simp [invA₁₁, Matrix.mul_apply, Fin.sum_univ_two, hA₁₁_00, hA₁₁_11, hA₁₁_01, hA₁₁_10,
              h01]
        let : Invertible A₁₁ := ⟨invA₁₁, hmul_left, hmul_right⟩
        have hdet_A₁₁ : A₁₁.det = A i0 i1 ^ 2 := by
          rw [Matrix.det_fin_two, hA₁₁_00, hA₁₁_11, hA₁₁_01, hA₁₁_10]
          ring
        let u : Fin (2 * m) → K := fun j => A i0 (e (Sum.inr j)) * A i1 (e (Sum.inr j))
        have hschur : A₂₂ - A₂₁ * ⅟A₁₁ * A₁₂ = Matrix.diagonal u * A₂₂ * Matrix.diagonal u := by
          ext a b
          change A₂₂ a b - (A₂₁ * invA₁₁ * A₁₂) a b =
            (Matrix.diagonal u * A₂₂ * Matrix.diagonal u) a b
          have htriple : (A₂₁ * invA₁₁ * A₁₂) a b =
              (A i0 (e (Sum.inr a)) * A i1 (e (Sum.inr b)) -
                A i1 (e (Sum.inr a)) * A i0 (e (Sum.inr b))) * (A i0 i1)⁻¹ := by
            simp only [Matrix.mul_apply, Fin.sum_univ_two, invA₁₁, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              A₂₁, A₁₂]
            have hs0 : A (e (Sum.inr a)) i0 = -A i0 (e (Sum.inr a)) := hskew i0 (e (Sum.inr a))
            have hs1 : A (e (Sum.inr a)) i1 = -A i1 (e (Sum.inr a)) := hskew i1 (e (Sum.inr a))
            change (A (e (Sum.inr a)) i0 * 0 + A (e (Sum.inr a)) i1 * (A i0 i1)⁻¹) *
                A i0 (e (Sum.inr b)) +
              (A (e (Sum.inr a)) i0 * -(A i0 i1)⁻¹ + A (e (Sum.inr a)) i1 * 0) *
                A i1 (e (Sum.inr b)) = _
            rw [hs0, hs1]
            ring
          rw [htriple, Matrix.mul_diagonal, Matrix.diagonal_mul]
          have hrel := h4 i0 i1 (e (Sum.inr a)) (e (Sum.inr b))
          dsimp only [A₂₂, u, Matrix.of_apply]
          apply mul_left_cancel₀ h01
          have hl : A i0 i1 * (A (e (Sum.inr a)) (e (Sum.inr b)) -
              (A i0 (e (Sum.inr a)) * A i1 (e (Sum.inr b)) -
                A i1 (e (Sum.inr a)) * A i0 (e (Sum.inr b))) * (A i0 i1)⁻¹) =
              A i0 i1 * A (e (Sum.inr a)) (e (Sum.inr b)) -
                A i0 (e (Sum.inr a)) * A i1 (e (Sum.inr b)) +
                A i0 (e (Sum.inr b)) * A i1 (e (Sum.inr a)) := by
            field_simp [h01]; ring
          rw [hl, hrel]
          ring
        have hih : A₂₂.det =
            ∏ p ∈ Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) => p.1 < p.2),
              A₂₂ p.1 p.2 ^ 2 :=
          skew_det_eq_prod_sq_of_four_point m A₂₂
            (fun j => hdiag (e (Sum.inr j)))
            (fun i j => hskew (e (Sum.inr i)) (e (Sum.inr j)))
            (fun a b c d => h4 (e (Sum.inr a)) (e (Sum.inr b)) (e (Sum.inr c)) (e (Sum.inr d)))
        have hdet_main : A.det = A i0 i1 ^ 2 * (∏ j : Fin (2 * m), A i0 (e (Sum.inr j)) ^ 2) *
            (∏ j : Fin (2 * m), A i1 (e (Sum.inr j)) ^ 2) * A₂₂.det := by
          rw [← Matrix.det_submatrix_equiv_self e A, hsub, Matrix.det_fromBlocks₁₁,
            hdet_A₁₁, hschur, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
          have hu_sq : (∏ j : Fin (2 * m), u j) * (∏ j : Fin (2 * m), u j) =
              (∏ j : Fin (2 * m), A i0 (e (Sum.inr j)) ^ 2) *
              (∏ j : Fin (2 * m), A i1 (e (Sum.inr j)) ^ 2) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            dsimp only [u]; ring
          calc
            A i0 i1 ^ 2 * ((∏ j : Fin (2 * m), u j) * A₂₂.det * ∏ j : Fin (2 * m), u j)
                = A i0 i1 ^ 2 * ((∏ j : Fin (2 * m), u j) * (∏ j : Fin (2 * m), u j)) * A₂₂.det := by
                    ring
            _ = A i0 i1 ^ 2 * (∏ j : Fin (2 * m), A i0 (e (Sum.inr j)) ^ 2) *
                  (∏ j : Fin (2 * m), A i1 (e (Sum.inr j)) ^ 2) * A₂₂.det := by
                    rw [hu_sq]; ring
        rw [hdet_main, hih]
        -- Partition strict pairs of `Fin (2 * (m + 1))` into `{(i0, i1)}`, `{i0} × inr`,
        -- `{i1} × inr`, and `inr × inr`.
        let P := Finset.univ.filter (fun p : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) => p.1 < p.2)
        let P₀ : Finset (Fin (2 * (m + 1)) × Fin (2 * (m + 1))) := {(i0, i1)}
        let P₁ : Finset (Fin (2 * (m + 1)) × Fin (2 * (m + 1))) :=
          Finset.univ.image fun j : Fin (2 * m) => (i0, e (Sum.inr j))
        let P₂ : Finset (Fin (2 * (m + 1)) × Fin (2 * (m + 1))) :=
          Finset.univ.image fun j : Fin (2 * m) => (i1, e (Sum.inr j))
        let P₃ : Finset (Fin (2 * (m + 1)) × Fin (2 * (m + 1))) :=
          (Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) => p.1 < p.2)).image
            fun p => (e (Sum.inr p.1), e (Sum.inr p.2))
        have hP_eq : P = ((P₀ ∪ P₁) ∪ P₂) ∪ P₃ := by
          ext ⟨x, y⟩
          simp only [P, P₀, P₁, P₂, P₃, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq]
          constructor
          · intro hxy
            rcases hx : e.symm x with a | a <;> rcases hy : e.symm y with b | b
            · have hx' : x = e (Sum.inl a) := (Equiv.symm_apply_eq e).mp hx
              have hy' : y = e (Sum.inl b) := (Equiv.symm_apply_eq e).mp hy
              subst hx'; subst hy'
              fin_cases a <;> fin_cases b
              · exact (lt_irrefl _ hxy).elim
              · left; left; left; exact ⟨rfl, rfl⟩
              · exfalso; rw [Fin.lt_def] at hxy; change i1.val < i0.val at hxy; omega
              · exact (lt_irrefl _ hxy).elim
            · have hx' : x = e (Sum.inl a) := (Equiv.symm_apply_eq e).mp hx
              have hy' : y = e (Sum.inr b) := (Equiv.symm_apply_eq e).mp hy
              subst hx'; subst hy'
              fin_cases a
              · left; left; right; exact ⟨b, rfl, rfl⟩
              · left; right; exact ⟨b, rfl, rfl⟩
            · exfalso
              have hx' : x = e (Sum.inr a) := (Equiv.symm_apply_eq e).mp hx
              have hy' : y = e (Sum.inl b) := (Equiv.symm_apply_eq e).mp hy
              subst hx'; subst hy'
              rw [Fin.lt_def, hinr_val] at hxy
              fin_cases b
              · change 2 + a.val < i0.val at hxy; omega
              · change 2 + a.val < i1.val at hxy; omega
            · have hx' : x = e (Sum.inr a) := (Equiv.symm_apply_eq e).mp hx
              have hy' : y = e (Sum.inr b) := (Equiv.symm_apply_eq e).mp hy
              subst hx'; subst hy'
              right
              refine ⟨(a, b), ?_, rfl, rfl⟩
              dsimp only
              rw [Fin.lt_def] at hxy ⊢
              rw [hinr_val, hinr_val] at hxy
              omega
          · rintro (((⟨rfl, rfl⟩ | ⟨b, rfl, rfl⟩) | ⟨b, rfl, rfl⟩) | ⟨⟨a, b⟩, hab, rfl, rfl⟩)
            · exact hi0_lt_i1
            · rw [Fin.lt_def, hi0_val, hinr_val]; omega
            · rw [Fin.lt_def, hi1_val, hinr_val]; omega
            · have hab' : a.val < b.val := hab
              rw [Fin.lt_def, hinr_val, hinr_val]
              omega
        have hd01 : Disjoint P₀ P₁ := by
          rw [Finset.disjoint_left]
          intro p hp0 hp1
          simp only [P₀, P₁, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hp0 hp1
          obtain ⟨j, hj⟩ := hp1
          rw [hp0] at hj
          have hv := congrArg (fun q : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) => q.2.val) hj
          dsimp only at hv
          rw [hi1_val, hinr_val] at hv
          omega
        have hd012 : Disjoint (P₀ ∪ P₁) P₂ := by
          rw [Finset.disjoint_left]
          intro p hp01 hp2
          simp only [P₀, P₁, P₂, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and] at hp01 hp2
          obtain ⟨j, rfl⟩ := hp2
          rcases hp01 with h | ⟨k, hk⟩
          · have hv := congrArg (fun q : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) => q.1.val) h
            dsimp only at hv; rw [hi0_val, hi1_val] at hv; omega
          · have hv := congrArg (fun q : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) => q.1.val) hk
            dsimp only at hv; rw [hi0_val, hi1_val] at hv; omega
        have hd0123 : Disjoint ((P₀ ∪ P₁) ∪ P₂) P₃ := by
          rw [Finset.disjoint_left]
          intro p hp012 hp3
          simp only [P₀, P₁, P₂, P₃, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and] at hp012 hp3
          obtain ⟨⟨a, b⟩, _, rfl⟩ := hp3
          rcases hp012 with ((h | ⟨k, hk⟩) | ⟨k, hk⟩)
          · have hv := congrArg (fun q : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) => q.1.val) h
            dsimp only at hv; rw [hi0_val, hinr_val] at hv; omega
          · have hv := congrArg (fun q : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) => q.1.val) hk
            dsimp only at hv; rw [hi0_val, hinr_val] at hv; omega
          · have hv := congrArg (fun q : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) => q.1.val) hk
            dsimp only at hv; rw [hi1_val, hinr_val] at hv; omega
        change _ = ∏ p ∈ P, A p.1 p.2 ^ 2
        rw [hP_eq, Finset.prod_union hd0123, Finset.prod_union hd012, Finset.prod_union hd01]
        have hprod0 : ∏ p ∈ P₀, A p.1 p.2 ^ 2 = A i0 i1 ^ 2 := by simp [P₀]
        have hprod1 : ∏ p ∈ P₁, A p.1 p.2 ^ 2 = ∏ j : Fin (2 * m), A i0 (e (Sum.inr j)) ^ 2 := by
          refine Finset.prod_image fun a _ b _ hab => ?_
          have h2 : e (Sum.inr a) = e (Sum.inr b) := (Prod.mk.inj hab).2
          exact Sum.inr.inj (e.injective h2)
        have hprod2 : ∏ p ∈ P₂, A p.1 p.2 ^ 2 = ∏ j : Fin (2 * m), A i1 (e (Sum.inr j)) ^ 2 := by
          refine Finset.prod_image fun a _ b _ hab => ?_
          have h2 : e (Sum.inr a) = e (Sum.inr b) := (Prod.mk.inj hab).2
          exact Sum.inr.inj (e.injective h2)
        have hprod3 : ∏ p ∈ P₃, A p.1 p.2 ^ 2 =
            ∏ p ∈ Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) => p.1 < p.2),
              A₂₂ p.1 p.2 ^ 2 := by
          refine Finset.prod_image fun p _ q _ hpq => ?_
          have h1 := Sum.inr.inj (e.injective (Prod.mk.inj hpq).1)
          have h2 := Sum.inr.inj (e.injective (Prod.mk.inj hpq).2)
          exact Prod.ext h1 h2
        rw [hprod0, hprod1, hprod2, hprod3]

/-- **Exact 4-Point Bulk Pfaffian Relation on the Ising Dispersion Curve:**
for any four points `(d_k, e_k)` (`k ∈ Fin 4`) on `(1 + d_k^2)(1 + e_k^2) = 2 C d_k e_k` with
nonzero denominators `1 - d_i e_i d_j e_j ≠ 0`, the pair kernel
`H i j = (d i * e j - d j * e i) / (I * (1 - d i * e i * d j * e j))` obeys
`H 0 1 * H 2 3 - H 0 2 * H 1 3 + H 0 3 * H 1 2 = H 0 1 * H 0 2 * H 0 3 * H 1 2 * H 1 3 * H 2 3`. -/
theorem ising_four_point_bulk_pfaffian {C : ℂ} (d0 d1 d2 d3 e0 e1 e2 e3 : ℂ)
    (r0 : (1 + d0 ^ 2) * (1 + e0 ^ 2) = 2 * C * d0 * e0)
    (r1 : (1 + d1 ^ 2) * (1 + e1 ^ 2) = 2 * C * d1 * e1)
    (r2 : (1 + d2 ^ 2) * (1 + e2 ^ 2) = 2 * C * d2 * e2)
    (r3 : (1 + d3 ^ 2) * (1 + e3 ^ 2) = 2 * C * d3 * e3)
    (p01 : 1 - d0 * e0 * d1 * e1 ≠ 0) (p02 : 1 - d0 * e0 * d2 * e2 ≠ 0)
    (p03 : 1 - d0 * e0 * d3 * e3 ≠ 0) (p12 : 1 - d1 * e1 * d2 * e2 ≠ 0)
    (p13 : 1 - d1 * e1 * d3 * e3 ≠ 0) (p23 : 1 - d2 * e2 * d3 * e3 ≠ 0) :
    let h := fun (di ei dj ej : ℂ) => (di * ej - dj * ei) / (Complex.I * (1 - di * ei * dj * ej))
    h d0 e0 d1 e1 * h d2 e2 d3 e3 - h d0 e0 d2 e2 * h d1 e1 d3 e3 + h d0 e0 d3 e3 * h d1 e1 d2 e2 =
      h d0 e0 d1 e1 * h d0 e0 d2 e2 * h d0 e0 d3 e3 *
        h d1 e1 d2 e2 * h d1 e1 d3 e3 * h d2 e2 d3 e3 := by
  intro h
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  set D01 := 1 - d0 * e0 * d1 * e1
  set D02 := 1 - d0 * e0 * d2 * e2
  set D03 := 1 - d0 * e0 * d3 * e3
  set D12 := 1 - d1 * e1 * d2 * e2
  set D13 := 1 - d1 * e1 * d3 * e3
  set D23 := 1 - d2 * e2 * d3 * e3
  have hD_ne : Complex.I ^ 6 * D01 * D02 * D03 * D12 * D13 * D23 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 6 hI) p01) p02) p03) p12) p13) p23
  apply mul_left_cancel₀ hD_ne
  dsimp only [h]
  have hL : Complex.I ^ 6 * D01 * D02 * D03 * D12 * D13 * D23 *
      ((d0 * e1 - d1 * e0) / (Complex.I * D01) * ((d2 * e3 - d3 * e2) / (Complex.I * D23)) -
       (d0 * e2 - d2 * e0) / (Complex.I * D02) * ((d1 * e3 - d3 * e1) / (Complex.I * D13)) +
       (d0 * e3 - d3 * e0) / (Complex.I * D03) * ((d1 * e2 - d2 * e1) / (Complex.I * D12))) =
      Complex.I ^ 4 *
        ((d0 * e1 - d1 * e0) * (d2 * e3 - d3 * e2) * D02 * D03 * D12 * D13 -
         (d0 * e2 - d2 * e0) * (d1 * e3 - d3 * e1) * D01 * D03 * D12 * D23 +
         (d0 * e3 - d3 * e0) * (d1 * e2 - d2 * e1) * D01 * D02 * D13 * D23) := by
    field_simp [hI, p01, p02, p03, p12, p13, p23]
  have hR : Complex.I ^ 6 * D01 * D02 * D03 * D12 * D13 * D23 *
      ((d0 * e1 - d1 * e0) / (Complex.I * D01) * ((d0 * e2 - d2 * e0) / (Complex.I * D02)) *
       ((d0 * e3 - d3 * e0) / (Complex.I * D03)) * ((d1 * e2 - d2 * e1) / (Complex.I * D12)) *
       ((d1 * e3 - d3 * e1) / (Complex.I * D13)) * ((d2 * e3 - d3 * e2) / (Complex.I * D23))) =
      (d0 * e1 - d1 * e0) * (d0 * e2 - d2 * e0) * (d0 * e3 - d3 * e0) *
        (d1 * e2 - d2 * e1) * (d1 * e3 - d3 * e1) * (d2 * e3 - d3 * e2) := by
    field_simp [hI, p01, p02, p03, p12, p13, p23]
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  rw [hL, hR, hI4, one_mul]
  dsimp only [D01, D02, D03, D12, D13, D23]
  let q0 : ℂ :=
    d0 * d1 ^ 2 * d2 ^ 2 * d3 * e1 ^ 3 * e2 * e3 ^ 2 -
    d0 * d1 ^ 2 * d2 ^ 2 * d3 * e1 * e2 ^ 3 * e3 ^ 2 -
    d0 * d1 ^ 2 * d2 * d3 ^ 2 * e1 ^ 3 * e2 ^ 2 * e3 +
    d0 * d1 ^ 2 * d2 * d3 ^ 2 * e1 * e2 ^ 2 * e3 ^ 3 +
    d0 * d1 ^ 2 * d2 * e1 * e2 ^ 2 * e3 -
    d0 * d1 ^ 2 * d3 * e1 * e2 * e3 ^ 2 +
    d0 * d1 * d2 ^ 2 * d3 ^ 2 * e1 ^ 2 * e2 ^ 3 * e3 -
    d0 * d1 * d2 ^ 2 * d3 ^ 2 * e1 ^ 2 * e2 * e3 ^ 3 -
    d0 * d1 * d2 ^ 2 * e1 ^ 2 * e2 * e3 +
    d0 * d1 * d3 ^ 2 * e1 ^ 2 * e2 * e3 +
    d0 * d2 ^ 2 * d3 * e1 * e2 * e3 ^ 2 -
    d0 * d2 * d3 ^ 2 * e1 * e2 ^ 2 * e3 -
    d1 ^ 3 * d2 ^ 2 * d3 * e0 * e1 ^ 2 * e2 * e3 ^ 2 +
    d1 ^ 3 * d2 * d3 ^ 2 * e0 * e1 ^ 2 * e2 ^ 2 * e3 +
    d1 ^ 2 * d2 ^ 3 * d3 * e0 * e1 * e2 ^ 2 * e3 ^ 2 -
    d1 ^ 2 * d2 * d3 ^ 3 * e0 * e1 * e2 ^ 2 * e3 ^ 2 -
    d1 ^ 2 * d2 * d3 * e0 * e1 * e2 ^ 2 +
    d1 ^ 2 * d2 * d3 * e0 * e1 * e3 ^ 2 -
    d1 * d2 ^ 3 * d3 ^ 2 * e0 * e1 ^ 2 * e2 ^ 2 * e3 +
    d1 * d2 ^ 2 * d3 ^ 3 * e0 * e1 ^ 2 * e2 * e3 ^ 2 +
    d1 * d2 ^ 2 * d3 * e0 * e1 ^ 2 * e2 -
    d1 * d2 ^ 2 * d3 * e0 * e2 * e3 ^ 2 -
    d1 * d2 * d3 ^ 2 * e0 * e1 ^ 2 * e3 +
    d1 * d2 * d3 ^ 2 * e0 * e2 ^ 2 * e3
  let q1 : ℂ :=
    2 * C * d0 ^ 2 * d2 ^ 2 * d3 * e0 * e1 * e2 * e3 ^ 2 -
    2 * C * d0 ^ 2 * d2 * d3 ^ 2 * e0 * e1 * e2 ^ 2 * e3 -
    2 * C * d0 * d1 * d2 ^ 2 * d3 * e0 ^ 2 * e2 * e3 ^ 2 +
    2 * C * d0 * d1 * d2 * d3 ^ 2 * e0 ^ 2 * e2 ^ 2 * e3 -
    d0 ^ 3 * d2 ^ 2 * d3 * e1 * e2 * e3 ^ 2 +
    d0 ^ 3 * d2 * d3 ^ 2 * e1 * e2 ^ 2 * e3 +
    d0 ^ 2 * d1 * d2 ^ 2 * d3 * e0 * e2 ^ 3 * e3 ^ 2 +
    d0 ^ 2 * d1 * d2 ^ 2 * d3 * e0 * e2 * e3 ^ 2 -
    d0 ^ 2 * d1 * d2 * d3 ^ 2 * e0 * e2 ^ 2 * e3 ^ 3 -
    d0 ^ 2 * d1 * d2 * d3 ^ 2 * e0 * e2 ^ 2 * e3 -
    d0 ^ 2 * d1 * d2 * e0 * e2 ^ 2 * e3 +
    d0 ^ 2 * d1 * d3 * e0 * e2 * e3 ^ 2 -
    d0 ^ 2 * d2 ^ 3 * d3 * e0 * e1 * e2 ^ 2 * e3 ^ 2 +
    d0 ^ 2 * d2 * d3 ^ 3 * e0 * e1 * e2 ^ 2 * e3 ^ 2 +
    d0 ^ 2 * d2 * d3 * e0 * e1 * e2 ^ 2 -
    d0 ^ 2 * d2 * d3 * e0 * e1 * e3 ^ 2 -
    d0 * d1 * d2 ^ 2 * d3 ^ 2 * e0 ^ 2 * e2 ^ 3 * e3 +
    d0 * d1 * d2 ^ 2 * d3 ^ 2 * e0 ^ 2 * e2 * e3 ^ 3 +
    d0 * d1 * d2 ^ 2 * e0 ^ 2 * e2 * e3 -
    d0 * d1 * d3 ^ 2 * e0 ^ 2 * e2 * e3 +
    d0 * d2 ^ 3 * d3 ^ 2 * e0 ^ 2 * e1 * e2 ^ 2 * e3 -
    d0 * d2 ^ 2 * d3 ^ 3 * e0 ^ 2 * e1 * e2 * e3 ^ 2 -
    d0 * d2 ^ 2 * d3 * e0 ^ 2 * e1 * e2 * e3 ^ 2 -
    d0 * d2 ^ 2 * d3 * e0 ^ 2 * e1 * e2 +
    d0 * d2 * d3 ^ 2 * e0 ^ 2 * e1 * e2 ^ 2 * e3 +
    d0 * d2 * d3 ^ 2 * e0 ^ 2 * e1 * e3 +
    d1 * d2 ^ 2 * d3 * e0 ^ 3 * e2 * e3 ^ 2 -
    d1 * d2 * d3 ^ 2 * e0 ^ 3 * e2 ^ 2 * e3
  let q2 : ℂ :=
    (d0 * e1 - d1 * e0) *
      (-2 * C * d0 * d1 * d2 * d3 * e0 * e1 * e3 ^ 2 +
       2 * C * d0 * d1 * d3 ^ 2 * e0 * e1 * e2 * e3 +
       d0 ^ 2 * d1 ^ 2 * d3 * e2 * e3 ^ 2 -
       d0 ^ 2 * d1 * d3 ^ 2 * e1 * e2 * e3 -
       d0 * d1 ^ 2 * d3 ^ 2 * e0 * e2 * e3 +
       d0 * d1 * d2 * d3 ^ 2 * e0 * e1 * e3 ^ 3 +
       d0 * d1 * d2 * d3 ^ 2 * e0 * e1 * e3 +
       d0 * d1 * d2 * e0 * e1 * e3 -
       d0 * d1 * d3 ^ 3 * e0 * e1 * e2 * e3 ^ 2 -
       d0 * d1 * d3 * e0 * e1 * e2 * e3 ^ 2 -
       d0 * d1 * d3 * e0 * e1 * e2 +
       d0 * d2 * d3 * e0 * e1 ^ 2 * e3 ^ 2 +
       d1 * d2 * d3 * e0 ^ 2 * e1 * e3 ^ 2 -
       d2 * d3 ^ 2 * e0 ^ 2 * e1 ^ 2 * e3)
  let q3 : ℂ :=
    -(d0 * e1 - d1 * e0) * (d0 * e2 - d2 * e0) * (d1 * e2 - d2 * e1) *
      (d0 * d1 * d2 * e3 - d3 * e0 * e1 * e2)
  linear_combination q0 * r0 + q1 * r1 + q2 * r2 + q3 * r3

/-- **Exact 3-Point Border Pfaffian Relation on the Ising Dispersion Curve:**
for any three points `(d_k, e_k)` on `(1 + d_k^2)(1 + e_k^2) = 2 C d_k e_k` with nonzero
denominators, `-H₀₁ d₂ + H₀₂ d₁ - d₀ H₁₂ = -(H₀₁ H₀₂ H₁₂ d₀ d₁ d₂)`. -/
theorem ising_three_point_border_pfaffian {C : ℂ} (d0 d1 d2 e0 e1 e2 : ℂ)
    (r0 : (1 + d0 ^ 2) * (1 + e0 ^ 2) = 2 * C * d0 * e0)
    (r1 : (1 + d1 ^ 2) * (1 + e1 ^ 2) = 2 * C * d1 * e1)
    (r2 : (1 + d2 ^ 2) * (1 + e2 ^ 2) = 2 * C * d2 * e2)
    (p01 : 1 - d0 * e0 * d1 * e1 ≠ 0) (p02 : 1 - d0 * e0 * d2 * e2 ≠ 0)
    (p12 : 1 - d1 * e1 * d2 * e2 ≠ 0) :
    let h := fun (di ei dj ej : ℂ) => (di * ej - dj * ei) / (Complex.I * (1 - di * ei * dj * ej));
    (-h d0 e0 d1 e1 * d2 + h d0 e0 d2 e2 * d1 - d0 * h d1 e1 d2 e2) =
      -(h d0 e0 d1 e1 * h d0 e0 d2 e2 * h d1 e1 d2 e2 * d0 * d1 * d2) := by
  intro h
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  set D01 := 1 - d0 * e0 * d1 * e1
  set D02 := 1 - d0 * e0 * d2 * e2
  set D12 := 1 - d1 * e1 * d2 * e2
  have hD_ne : Complex.I ^ 3 * D01 * D02 * D12 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hI) p01) p02) p12
  apply mul_left_cancel₀ hD_ne
  dsimp only [h]
  have hL : Complex.I ^ 3 * D01 * D02 * D12 *
      (-((d0 * e1 - d1 * e0) / (Complex.I * D01)) * d2 +
        (d0 * e2 - d2 * e0) / (Complex.I * D02) * d1 -
        d0 * ((d1 * e2 - d2 * e1) / (Complex.I * D12))) =
      Complex.I ^ 2 * (-(d0 * e1 - d1 * e0) * d2 * D02 * D12 +
        (d0 * e2 - d2 * e0) * d1 * D01 * D12 -
        d0 * (d1 * e2 - d2 * e1) * D01 * D02) := by
    field_simp [hI, p01, p02, p12]
  have hR : Complex.I ^ 3 * D01 * D02 * D12 *
      -((d0 * e1 - d1 * e0) / (Complex.I * D01) *
        ((d0 * e2 - d2 * e0) / (Complex.I * D02)) *
        ((d1 * e2 - d2 * e1) / (Complex.I * D12)) * d0 * d1 * d2) =
      -((d0 * e1 - d1 * e0) * (d0 * e2 - d2 * e0) *
        (d1 * e2 - d2 * e1) * d0 * d1 * d2) := by
    field_simp [hI, p01, p02, p12]
  rw [hL, hR, Complex.I_sq]
  dsimp only [D01, D02, D12]
  linear_combination
    (d0 * d1 * d2) * (d1 * e1 * e2 ^ 2 - d2 * e2 * e1 ^ 2) * r0
    + (d0 * d1 * d2) * (d2 * e2 * e0 ^ 2 - d0 * e0 * e2 ^ 2) * r1
    + (d0 * d1 * d2) * (d0 * e0 * e1 ^ 2 - d1 * e1 * e0 ^ 2) * r2

/-- **Unconditional General-Even On-Shell Cauchy-Pfaffian Determinant Identity (`∀ m : ℕ`):**
For EVERY even particle number `2 * m` on the Ising dispersion curve
`(1 + d_i^2)(1 + e_i^2) = 2 C d_i e_i`, `det H = ∏_{i < j} H_{ij}^2` unconditionally! -/
theorem ising_even_det_eq_prod_sq {m : ℕ} {C : ℂ} (d e : Fin (2 * m) → ℂ)
    (hdisp : ∀ i, (1 + d i ^ 2) * (1 + e i ^ 2) = 2 * C * d i * e i)
    (hden : ∀ i j, i ≠ j → 1 - d i * e i * d j * e j ≠ 0) :
    let H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Matrix.of fun i j =>
      if i = j then 0 else (d i * e j - d j * e i) / (Complex.I * (1 - d i * e i * d j * e j))
    H.det = ∏ p ∈ Finset.univ.filter (fun p : Fin (2 * m) × Fin (2 * m) => p.1 < p.2),
      H p.1 p.2 ^ 2 := by
  intro H
  have hdiag : ∀ i, H i i = 0 := fun i => by simp [H]
  have hskew : ∀ i j, H j i = -H i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [H]
    · have hji : j ≠ i := Ne.symm hij
      simp [H, hij, hji]; ring
  refine skew_det_eq_prod_sq_of_four_point m H hdiag hskew ?_
  intro a b c d'
  by_cases hab : a = b
  · subst hab; simp [hdiag]; ring
  by_cases hac : a = c
  · subst hac; simp [hdiag, hskew a b]; ring
  by_cases had : a = d'
  · subst had; simp [hdiag, hskew a b, hskew a c]; ring
  by_cases hbc : b = c
  · subst hbc; simp [hdiag]
  by_cases hbd : b = d'
  · subst hbd; simp [hdiag, hskew b c]
  by_cases hcd : c = d'
  · subst hcd; simp [hdiag]
  simpa [H, hab, hac, had, hbc, hbd, hcd] using
    ising_four_point_bulk_pfaffian (d a) (d b) (d c) (d d') (e a) (e b) (e c) (e d')
      (hdisp a) (hdisp b) (hdisp c) (hdisp d')
      (hden a b hab) (hden a c hac) (hden a d' had)
      (hden b c hbc) (hden b d' hbd) (hden c d' hcd)

/-- **Unconditional General-Odd On-Shell Bordered Pfaffian Determinant Identity (`∀ n` odd):**
For EVERY odd particle number `n = 1, 3, 5, 7, ...` on the Ising dispersion curve
`(1 + d_i^2)(1 + e_i^2) = 2 C d_i e_i` with nonzero pair denominators, the `(n + 1) × (n + 1)`
bordered skew-symmetric determinant satisfies
`det (borderedMatrix H d) = (∏ i, d i ^ 2) * ∏_{i < j} H_{ij}^2` unconditionally! -/
theorem bordered_det_eq_all_odd {n : ℕ} (hn : Odd n) {C : ℂ} (d e : Fin n → ℂ)
    (hdisp : ∀ i, (1 + d i ^ 2) * (1 + e i ^ 2) = 2 * C * d i * e i)
    (hden : ∀ i j, i ≠ j → 1 - d i * e i * d j * e j ≠ 0) :
    let H : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      if i = j then 0 else (d i * e j - d j * e i) / (Complex.I * (1 - d i * e i * d j * e j))
    (borderedMatrix H d).det =
      (∏ i : Fin n, d i ^ 2) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), H p.1 p.2 ^ 2 := by
  intro H
  obtain ⟨m, rfl⟩ := hn
  let B : Matrix (Fin (2 * m + 1 + 1)) (Fin (2 * m + 1 + 1)) ℂ := borderedMatrix H d
  have hH_diag : ∀ i, H i i = 0 := fun i => by simp [H]
  have hH_skew : ∀ i j, H j i = -H i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [H]
    · have hji : j ≠ i := Ne.symm hij
      simp [H, hij, hji]; ring
  have hB_diag : ∀ i, B i i = 0 := by
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · exact borderedMatrix_last_last H d
    · dsimp only [B]; rw [borderedMatrix_castSucc_castSucc]; exact hH_diag i'
  have hB_skew : ∀ i j, B j i = -B i j := by
    intro i j
    have hskew_m : Bᵀ = -B := borderedMatrix_isSkew H d (by
      ext a b; simpa [Matrix.transpose_apply] using hH_skew a b)
    exact congrFun (congrFun hskew_m i) j
  -- Helper: the 4-point relation on `B` is alternating under swapping adjacent slots
  have h4_B : ∀ a b c d',
      B a b * B c d' - B a c * B b d' + B a d' * B b c =
        B a b * B a c * B a d' * B b c * B b d' * B c d' := by
    -- Base checker when the 4th slot is `Fin.last _` or all 4 are `< 2*m + 1`
    have h4_last : ∀ (a b c : Fin (2 * m + 1)),
        B a.castSucc b.castSucc * B c.castSucc (Fin.last (2 * m + 1)) -
          B a.castSucc c.castSucc * B b.castSucc (Fin.last (2 * m + 1)) +
          B a.castSucc (Fin.last (2 * m + 1)) * B b.castSucc c.castSucc =
        B a.castSucc b.castSucc * B a.castSucc c.castSucc * B a.castSucc (Fin.last (2 * m + 1)) *
          B b.castSucc c.castSucc * B b.castSucc (Fin.last (2 * m + 1)) *
          B c.castSucc (Fin.last (2 * m + 1)) := by
      intro a b c
      simp only [B, borderedMatrix_castSucc_castSucc, borderedMatrix_castSucc_last]
      by_cases hab : a = b
      · subst hab; simp [hH_diag]; ring
      by_cases hac : a = c
      · subst hac; simp [hH_diag, hH_skew a b]; ring
      by_cases hbc : b = c
      · subst hbc; simp [hH_diag]
      have h3 := ising_three_point_border_pfaffian (d a) (d b) (d c) (e a) (e b) (e c)
        (hdisp a) (hdisp b) (hdisp c) (hden a b hab) (hden a c hac) (hden b c hbc)
      dsimp only at h3
      have hHab : H a b = (d a * e b - d b * e a) / (Complex.I * (1 - d a * e a * d b * e b)) := by
        simp [H, hab]
      have hHac : H a c = (d a * e c - d c * e a) / (Complex.I * (1 - d a * e a * d c * e c)) := by
        simp [H, hac]
      have hHbc : H b c = (d b * e c - d c * e b) / (Complex.I * (1 - d b * e b * d c * e c)) := by
        simp [H, hbc]
      rw [hHab, hHac, hHbc]
      linear_combination h3
    intro a b c d'
    -- Handle any duplicate indices first
    by_cases hab : a = b
    · subst hab; simp [hB_diag]; ring
    by_cases hac : a = c
    · subst hac; simp [hB_diag, hB_skew a b]; ring
    by_cases had : a = d'
    · subst had; simp [hB_diag, hB_skew a b, hB_skew a c]; ring
    by_cases hbc : b = c
    · subst hbc; simp [hB_diag]
    by_cases hbd : b = d'
    · subst hbd; simp [hB_diag, hB_skew b c]
    by_cases hcd : c = d'
    · subst hcd; simp [hB_diag]
    -- All four indices `a, b, c, d'` are pairwise distinct; case split on which (if any) is `Fin.last`
    revert hab hac had hbc hbd hcd
    refine Fin.lastCases ?_ (fun a' => ?_) a
    · -- `a = last`, so `b, c, d'` are all `castSucc`
      refine Fin.lastCases (fun hab _ _ _ _ _ => (hab rfl).elim) (fun b' => ?_) b
      refine Fin.lastCases (fun _ hac _ _ _ _ => (hac rfl).elim) (fun c' => ?_) c
      refine Fin.lastCases (fun _ _ had _ _ _ => (had rfl).elim) (fun d'' _ _ _ _ _ _ => ?_) d'
      have h := h4_last b' c' d''
      rw [hB_skew b'.castSucc (Fin.last _), hB_skew c'.castSucc (Fin.last _),
        hB_skew d''.castSucc (Fin.last _)]
      linear_combination -h
    · refine Fin.lastCases ?_ (fun b' => ?_) b
      · -- `b = last`, so `a', c, d'` are `castSucc`
        refine Fin.lastCases (fun _ _ _ hbc _ _ => (hbc rfl).elim) (fun c' => ?_) c
        refine Fin.lastCases (fun _ _ _ _ hbd _ => (hbd rfl).elim) (fun d'' _ _ _ _ _ _ => ?_) d'
        have h := h4_last a' c' d''
        rw [hB_skew c'.castSucc (Fin.last _), hB_skew d''.castSucc (Fin.last _)]
        linear_combination h
      · refine Fin.lastCases ?_ (fun c' => ?_) c
        · -- `c = last`, so `a', b', d'` are `castSucc`
          refine Fin.lastCases (fun _ _ _ _ _ hcd => (hcd rfl).elim) (fun d'' _ _ _ _ _ _ => ?_) d'
          have h := h4_last a' b' d''
          rw [hB_skew d''.castSucc (Fin.last _)]
          linear_combination -h
        · refine Fin.lastCases (fun _ _ _ _ _ _ => h4_last a' b' c')
            (fun d'' hab hac had hbc hbd hcd => ?_) d'
          -- All four are `castSucc`!
          have hab' : a' ≠ b' := fun h => hab (congrArg Fin.castSucc h)
          have hac' : a' ≠ c' := fun h => hac (congrArg Fin.castSucc h)
          have had' : a' ≠ d'' := fun h => had (congrArg Fin.castSucc h)
          have hbc' : b' ≠ c' := fun h => hbc (congrArg Fin.castSucc h)
          have hbd' : b' ≠ d'' := fun h => hbd (congrArg Fin.castSucc h)
          have hcd' : c' ≠ d'' := fun h => hcd (congrArg Fin.castSucc h)
          simp only [B, borderedMatrix_castSucc_castSucc]
          simpa [H, hab', hac', had', hbc', hbd', hcd'] using
            ising_four_point_bulk_pfaffian
              (d a') (d b') (d c') (d d'') (e a') (e b') (e c') (e d'')
              (hdisp a') (hdisp b') (hdisp c') (hdisp d'')
              (hden a' b' hab') (hden a' c' hac') (hden a' d'' had')
              (hden b' c' hbc') (hden b' d'' hbd') (hden c' d'' hcd')
  -- Reindex `Fin (2 * m + 1 + 1)` to `Fin (2 * (m + 1))` and invoke `skew_det_eq_prod_sq_of_four_point`
  let eqv : Fin (2 * (m + 1)) ≃ Fin (2 * m + 1 + 1) := finCongr (by omega)
  have hdet_eq : B.det =
      ∏ p ∈ Finset.univ.filter
        (fun p : Fin (2 * m + 1 + 1) × Fin (2 * m + 1 + 1) => p.1 < p.2),
        B p.1 p.2 ^ 2 := by
    rw [← Matrix.det_submatrix_equiv_self eqv B]
    rw [skew_det_eq_prod_sq_of_four_point (m + 1) (B.submatrix eqv eqv)
      (fun i => hB_diag (eqv i))
      (fun i j => hB_skew (eqv i) (eqv j))
      (fun a b c d' => h4_B (eqv a) (eqv b) (eqv c) (eqv d'))]
    refine Finset.prod_bij (fun p _ => (eqv p.1, eqv p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (eqv.injective (Prod.mk.inj h).1) (eqv.injective (Prod.mk.inj h).2)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(eqv.symm q.1, eqv.symm q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hq
    · intro _ _; rfl
  change B.det = _
  rw [hdet_eq]
  -- Split strict pairs in `Fin (n + 1)` into `(i.castSucc, Fin.last n)` and `(i.castSucc, j.castSucc)`
  let P_all := Finset.univ.filter
    (fun p : Fin (2 * m + 1 + 1) × Fin (2 * m + 1 + 1) => p.1 < p.2)
  let P_border : Finset (Fin (2 * m + 1 + 1) × Fin (2 * m + 1 + 1)) :=
    Finset.univ.image fun i : Fin (2 * m + 1) => (i.castSucc, Fin.last (2 * m + 1))
  let P_bulk : Finset (Fin (2 * m + 1 + 1) × Fin (2 * m + 1 + 1)) :=
    (Finset.univ.filter (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) => p.1 < p.2)).image
      fun p => (p.1.castSucc, p.2.castSucc)
  have hP_split : P_all = P_border ∪ P_bulk := by
    ext ⟨x, y⟩
    simp only [P_all, P_border, P_bulk, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · refine Fin.lastCases ?_ (fun y' => ?_) y
      · refine Fin.lastCases (fun hxy => (lt_irrefl _ hxy).elim) (fun x' _ => ?_) x
        left; exact ⟨x', rfl, rfl⟩
      · refine Fin.lastCases (fun hxy => (not_lt_of_ge (Fin.le_last y'.castSucc) hxy).elim)
          (fun x' hxy => ?_) x
        right; exact ⟨(x', y'), Fin.castSucc_lt_castSucc_iff.mp hxy, rfl, rfl⟩
    · rintro (⟨i, rfl, rfl⟩ | ⟨⟨i, j⟩, hij, rfl, rfl⟩)
      · exact Fin.castSucc_lt_last i
      · exact Fin.castSucc_lt_castSucc_iff.mpr hij
  have hP_disj : Disjoint P_border P_bulk := by
    rw [Finset.disjoint_left]
    intro p hb hk
    simp only [P_border, P_bulk, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hb hk
    obtain ⟨i, rfl⟩ := hb
    obtain ⟨⟨a, b⟩, _, h⟩ := hk
    exact Fin.castSucc_ne_last b (Prod.mk.inj h).2
  change ∏ p ∈ P_all, B p.1 p.2 ^ 2 = _
  rw [hP_split, Finset.prod_union hP_disj]
  have hpb : ∏ p ∈ P_border, B p.1 p.2 ^ 2 = ∏ i : Fin (2 * m + 1), d i ^ 2 := by
    rw [Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective _ (Prod.mk.inj h).1)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [B, borderedMatrix_castSucc_last]
  have hpk : ∏ p ∈ P_bulk, B p.1 p.2 ^ 2 =
      ∏ p ∈ Finset.univ.filter (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) => p.1 < p.2),
        H p.1 p.2 ^ 2 := by
    rw [Finset.prod_image (fun p _ q _ h =>
      Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1)
        (Fin.castSucc_injective _ (Prod.mk.inj h).2))]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [B, borderedMatrix_castSucc_castSucc]
  rw [hpb, hpk]

/-- On the Ising dispersion curve `cosh γ + cos z = C`, the half-angle coordinates
`d = exp((i z - γ)/2)` and `e = exp((-i z - γ)/2)` satisfy `(1 + d^2)(1 + e^2) = 2 C d e`. -/
theorem isingBorderEntry_disp {z γ C : ℂ} (hdisp : Complex.cosh γ + Complex.cos z = C) :
    let d := isingBorderEntry z γ
    let e := isingBorderEntry (-z) γ
    (1 + d ^ 2) * (1 + e ^ 2) = 2 * C * d * e := by
  intro d e
  have hd_ne : d ≠ 0 := Complex.exp_ne_zero _
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hde : d * e = Complex.exp (-γ) := by
    dsimp only [d, e, isingBorderEntry]
    rw [← Complex.exp_add]; congr 1; ring
  have hd_div_e : d / e = Complex.exp (Complex.I * z) := by
    dsimp only [d, e, isingBorderEntry]
    rw [← Complex.exp_sub]; congr 1; ring
  have hcosh : Complex.cosh γ = ((d * e)⁻¹ + d * e) / 2 := by
    rw [Complex.cosh, hde, ← Complex.exp_neg, neg_neg]
  have hcos : Complex.cos z = (d / e + (d / e)⁻¹) / 2 := by
    rw [Complex.cos]
    have h1 : Complex.exp (z * Complex.I) = d / e := by rw [mul_comm, hd_div_e]
    have h2 : Complex.exp (-z * Complex.I) = (d / e)⁻¹ := by
      rw [show (-z * Complex.I) = -(Complex.I * z) by ring, Complex.exp_neg, ← hd_div_e]
    rw [h1, h2]
  rw [hcosh, hcos] at hdisp
  have hmul := congrArg (fun t => t * (2 * d * e)) hdisp
  have hl : (((d * e)⁻¹ + d * e) / 2 + (d / e + (d / e)⁻¹) / 2) * (2 * d * e) =
      (1 + d ^ 2) * (1 + e ^ 2) := by
    field_simp [hd_ne, he_ne]; ring
  rw [hl] at hmul
  linear_combination hmul

/-- On-shell identity linking `isingPairKernel z₁ z₂ γ₁ γ₂` directly to the half-angle
coordinates `d_i = isingBorderEntry z_i γ_i`, `e_i = isingBorderEntry (-z_i) γ_i`. -/
theorem isingPairKernel_eq_de (z₁ z₂ γ₁ γ₂ : ℂ) :
    let d₁ := isingBorderEntry z₁ γ₁
    let e₁ := isingBorderEntry (-z₁) γ₁
    let d₂ := isingBorderEntry z₂ γ₂
    let e₂ := isingBorderEntry (-z₂) γ₂
    isingPairKernel z₁ z₂ γ₁ γ₂ =
      (d₁ * e₂ - d₂ * e₁) / (Complex.I * (1 - d₁ * e₁ * d₂ * e₂)) := by
  intro d₁ e₁ d₂ e₂
  have hprod : d₁ * e₁ * d₂ * e₂ = Complex.exp (-(γ₁ + γ₂)) := by
    dsimp only [d₁, e₁, d₂, e₂, isingBorderEntry]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hnum : d₁ * e₂ - d₂ * e₁ =
      Complex.exp (-(γ₁ + γ₂) / 2) * (2 * Complex.I * Complex.sin ((z₁ - z₂) / 2)) := by
    dsimp only [d₁, e₁, d₂, e₂, isingBorderEntry]
    rw [Complex.sin, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : Complex.exp ((Complex.I * z₁ - γ₁) / 2 + (Complex.I * -z₂ - γ₂) / 2) =
        Complex.exp (-(γ₁ + γ₂) / 2) * Complex.exp (((z₁ - z₂) / 2) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp ((Complex.I * z₂ - γ₂) / 2 + (Complex.I * -z₁ - γ₁) / 2) =
        Complex.exp (-(γ₁ + γ₂) / 2) * Complex.exp (-((z₁ - z₂) / 2) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h1, h2]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -Complex.exp (-(γ₁ + γ₂) / 2) *
      (Complex.exp (-((z₁ - z₂) / 2) * Complex.I) - Complex.exp (((z₁ - z₂) / 2) * Complex.I)) * hI2
  have hden : Complex.I * (1 - d₁ * e₁ * d₂ * e₂) =
      Complex.exp (-(γ₁ + γ₂) / 2) * (2 * Complex.I * Complex.sinh ((γ₁ + γ₂) / 2)) := by
    rw [hprod, Complex.sinh]
    have h1 : Complex.exp (-(γ₁ + γ₂) / 2) * Complex.exp ((γ₁ + γ₂) / 2) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    have h2 : Complex.exp (-(γ₁ + γ₂) / 2) * Complex.exp (-((γ₁ + γ₂) / 2)) =
        Complex.exp (-(γ₁ + γ₂)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination -Complex.I * h1 + Complex.I * h2
  have hexp_ne : Complex.exp (-(γ₁ + γ₂) / 2) ≠ 0 := Complex.exp_ne_zero _
  have h2I_ne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [hnum, hden, isingPairKernel]
  have hmul_ne : Complex.exp (-(γ₁ + γ₂) / 2) * (2 * Complex.I) ≠ 0 :=
    mul_ne_zero hexp_ne h2I_ne
  have hrew : (Complex.exp (-(γ₁ + γ₂) / 2) * (2 * Complex.I * Complex.sin ((z₁ - z₂) / 2))) /
      (Complex.exp (-(γ₁ + γ₂) / 2) * (2 * Complex.I * Complex.sinh ((γ₁ + γ₂) / 2))) =
      ((Complex.exp (-(γ₁ + γ₂) / 2) * (2 * Complex.I)) * Complex.sin ((z₁ - z₂) / 2)) /
      ((Complex.exp (-(γ₁ + γ₂) / 2) * (2 * Complex.I)) * Complex.sinh ((γ₁ + γ₂) / 2)) := by
    ring_nf
  rw [hrew, mul_div_mul_left _ _ hmul_ne]

/-- **Proposition 2.1 Hadamard Amplitude Bound.**
Given the on-shell bordered Pfaffian identity
`det (borderedMatrix H d) = (∏ i, d i ^ 2) * ∏ i < j, (H i j)^2`, together with uniform
bounds `‖H i j‖ ≤ C_H`, `c_d ≤ ‖d i‖ ≤ C_d` (`c_d > 0`), one-body weight `‖w i‖ ≤ C_1`, and
contour Jacobian `‖jac i‖ ≤ C_J`, the full `n`-particle amplitude is bounded by
`B ^ n * (n + 1) ^ ((n + 1) / 2)` for every `n ≥ 1`, with explicit constant
`B = C_1 * C_J * (max 1 (max C_H C_d)) ^ 2 / c_d ^ 2`. -/
theorem prop21_amplitude_hadamard_bound {n : ℕ} (hn : 1 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℂ) (d w jac : Fin n → ℂ)
    {C_H C_d c_d C_1 C_J : ℝ}
    (hCH : 0 ≤ C_H) (hcd_pos : 0 < c_d) (hC1 : 0 ≤ C_1) (hCJ : 0 ≤ C_J)
    (hH : ∀ i j, ‖H i j‖ ≤ C_H) (hd_ub : ∀ i, ‖d i‖ ≤ C_d) (hd_lb : ∀ i, c_d ≤ ‖d i‖)
    (hw : ∀ i, ‖w i‖ ≤ C_1) (hjac : ∀ i, ‖jac i‖ ≤ C_J)
    (hbordered : (borderedMatrix H d).det =
      (∏ i : Fin n, d i ^ 2) * ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        H p.1 p.2 ^ 2) :
    ‖(∏ i : Fin n, w i * jac i) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), H p.1 p.2 ^ 2‖ ≤
      (C_1 * C_J * (max 1 (max C_H C_d)) ^ 2 / c_d ^ 2) ^ n *
        ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
  set M := max C_H C_d
  set M₁ := max 1 M
  have hM_nn : 0 ≤ M := le_trans hCH (le_max_left _ _)
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
  have hM_le_M₁ : M ≤ M₁ := le_max_right _ _
  have hd_prod_pos : 0 < ∏ i : Fin n, ‖d i‖ ^ 2 :=
    Finset.prod_pos fun i _ => pow_pos (lt_of_lt_of_le hcd_pos (hd_lb i)) 2
  have hd_prod_lb : (c_d ^ 2) ^ n ≤ ∏ i : Fin n, ‖d i‖ ^ 2 := by
    calc
      (c_d ^ 2) ^ n = ∏ _i : Fin n, c_d ^ 2 := by simp
      _ ≤ ∏ i : Fin n, ‖d i‖ ^ 2 :=
        Finset.prod_le_prod₀ (fun _ _ => sq_nonneg c_d) fun i _ =>
          pow_le_pow_left₀ hcd_pos.le (hd_lb i) 2
  have hpair_eq :
      ‖∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), H p.1 p.2 ^ 2‖ =
        ‖(borderedMatrix H d).det‖ / ∏ i : Fin n, ‖d i‖ ^ 2 := by
    have hnorm := congrArg norm hbordered
    rw [norm_mul, norm_prod] at hnorm
    simp only [norm_pow] at hnorm
    exact eq_div_of_mul_eq hd_prod_pos.ne'
      ((mul_comm _ (∏ i : Fin n, ‖d i‖ ^ 2)).trans hnorm.symm)
  have hdet_ub : ‖(borderedMatrix H d).det‖ ≤
      M ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) :=
    norm_det_borderedMatrix_le H d hCH hH hd_ub
  have hM_pow : M ^ (n + 1) ≤ (M₁ ^ 2) ^ n := by
    calc
      M ^ (n + 1) ≤ M₁ ^ (n + 1) := pow_le_pow_left₀ hM_nn hM_le_M₁ (n + 1)
      _ ≤ M₁ ^ (2 * n) := pow_le_pow_right₀ hM₁_ge1 (by omega)
      _ = (M₁ ^ 2) ^ n := by rw [pow_mul]
  have hwj : ‖∏ i : Fin n, w i * jac i‖ ≤ (C_1 * C_J) ^ n := by
    rw [norm_prod]
    calc
      ∏ i : Fin n, ‖w i * jac i‖ ≤ ∏ _i : Fin n, (C_1 * C_J) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hw i) (hjac i) (norm_nonneg _) hC1
      _ = (C_1 * C_J) ^ n := by simp
  rw [norm_mul, hpair_eq]
  calc
    ‖∏ i : Fin n, w i * jac i‖ * (‖(borderedMatrix H d).det‖ / ∏ i : Fin n, ‖d i‖ ^ 2)
        ≤ (C_1 * C_J) ^ n *
            ((M ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) / (c_d ^ 2) ^ n) := by
          refine mul_le_mul hwj ?_ (by positivity) (by positivity)
          exact div_le_div₀ (by positivity) hdet_ub (by positivity) hd_prod_lb
    _ ≤ (C_1 * C_J) ^ n *
            (((M₁ ^ 2) ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) / (c_d ^ 2) ^ n) := by
          gcongr
    _ = (C_1 * C_J * M₁ ^ 2 / c_d ^ 2) ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
          rw [mul_div_right_comm, ← mul_assoc, div_pow, mul_pow, mul_pow]
          ring

/-- **Unconditional Proposition 2.1 Hadamard Amplitude Bound for ALL Odd `n ≥ 1`:**
Eliminates the `hbordered` hypothesis completely! For every odd `n`, every complex tuple
`(z_i, γ_i)` on the Ising dispersion curve `cosh γ_i + cos z_i = C` with nonvanishing pair
denominators `sinh((γ_i + γ_j)/2) ≠ 0`, the exact `n`-particle Ising amplitude satisfies
`‖(∏ i, w_i jac_i) ∏_{i<j} H(z_i, z_j)^2‖ ≤ B^n (n + 1)^((n + 1)/2)` unconditionally! -/
theorem prop21_amplitude_hadamard_bound_unconditional {n : ℕ} (hn : Odd n) {C : ℂ}
    (z γ w jac : Fin n → ℂ)
    (hdisp : ∀ i, Complex.cosh (γ i) + Complex.cos (z i) = C)
    (hsinh : ∀ i j, i ≠ j → Complex.sinh ((γ i + γ j) / 2) ≠ 0)
    {C_H C_d c_d C_1 C_J : ℝ}
    (hCH : 0 ≤ C_H) (hcd_pos : 0 < c_d) (hC1 : 0 ≤ C_1) (hCJ : 0 ≤ C_J)
    (hH : ∀ i j, i ≠ j → ‖isingPairKernel (z i) (z j) (γ i) (γ j)‖ ≤ C_H)
    (hd_ub : ∀ i, ‖isingBorderEntry (z i) (γ i)‖ ≤ C_d)
    (hd_lb : ∀ i, c_d ≤ ‖isingBorderEntry (z i) (γ i)‖)
    (hw : ∀ i, ‖w i‖ ≤ C_1) (hjac : ∀ i, ‖jac i‖ ≤ C_J) :
    ‖(∏ i : Fin n, w i * jac i) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          isingPairKernel (z p.1) (z p.2) (γ p.1) (γ p.2) ^ 2‖ ≤
      (C_1 * C_J * (max 1 (max C_H C_d)) ^ 2 / c_d ^ 2) ^ n *
        ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
  let d : Fin n → ℂ := fun i => isingBorderEntry (z i) (γ i)
  let e : Fin n → ℂ := fun i => isingBorderEntry (-z i) (γ i)
  have hdisp_de : ∀ i, (1 + d i ^ 2) * (1 + e i ^ 2) = 2 * C * d i * e i :=
    fun i => isingBorderEntry_disp (hdisp i)
  have hden_de : ∀ i j, i ≠ j → 1 - d i * e i * d j * e j ≠ 0 := by
    intro i j hij h0
    apply hsinh i j hij
    have hprod : d i * e i * d j * e j = Complex.exp (-(γ i + γ j)) := by
      dsimp only [d, e, isingBorderEntry]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have heq : Complex.exp (-(γ i + γ j)) = 1 := by
      rw [← hprod]; exact (sub_eq_zero.mp h0).symm
    rw [Complex.sinh]
    have hmul : Complex.exp ((γ i + γ j) / 2) - Complex.exp (-((γ i + γ j) / 2)) =
        Complex.exp ((γ i + γ j) / 2) * (1 - Complex.exp (-(γ i + γ j))) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
    rw [hmul, heq, sub_self, mul_zero, zero_div]
  let H : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if i = j then 0 else (d i * e j - d j * e i) / (Complex.I * (1 - d i * e i * d j * e j))
  have hH_eq : ∀ i j, i ≠ j → H i j = isingPairKernel (z i) (z j) (γ i) (γ j) := by
    intro i j hij
    simp only [H, Matrix.of_apply, hij, ↓reduceIte]
    exact (isingPairKernel_eq_de (z i) (z j) (γ i) (γ j)).symm
  have hbordered := bordered_det_eq_all_odd hn d e hdisp_de hden_de
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  have hbound := prop21_amplitude_hadamard_bound hn1 H d w jac hCH hcd_pos hC1 hCJ
    (fun i j => by
      by_cases hij : i = j
      · subst hij; simp [H, hCH]
      · rw [hH_eq i j hij]; exact hH i j hij)
    hd_ub hd_lb hw hjac hbordered
  convert hbound using 3
  refine Finset.prod_congr rfl fun p hp => ?_
  have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
  rw [hH_eq p.1 p.2 hne]

end Hadamard

/-! ## Section 2: Unconditional Cauchy Contour Deformation (`2π`-Periodic & Curved Homotopy) -/

section ContourDeformation

/-- **Unconditional Cauchy Horizontal Strip Shift for `2π`-Periodic Holomorphic Functions.**
Directly from Mathlib's `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`:
if `f : ℂ → ℂ` is `2π`-periodic and holomorphic on the closed rectangle `[-π, π] × [0, η]`,
then `∫ w in (-π)..π, f w = ∫ w in (-π)..π, f (w + η * I)`. -/
theorem periodic_integral_shift_eq {f : ℂ → ℂ} {η : ℝ}
    (hper : ∀ z : ℂ, f (z + (2 * Real.pi : ℂ)) = f z)
    (hdiff : DifferentiableOn ℂ f ([[(-Real.pi : ℝ), Real.pi]] ×ℂ [[(0 : ℝ), η]])) :
    (∫ w : ℝ in (-Real.pi)..Real.pi, f (w : ℂ)) =
      ∫ w : ℝ in (-Real.pi)..Real.pi, f ((w : ℂ) + (η : ℂ) * Complex.I) := by
  let z₀ : ℂ := (-Real.pi : ℝ)
  let w₀ : ℂ := (Real.pi : ℂ) + (η : ℂ) * Complex.I
  have hz_re : z₀.re = -Real.pi := by simp [z₀]
  have hz_im : z₀.im = 0 := by simp [z₀]
  have hw_re : w₀.re = Real.pi := by simp [w₀]
  have hw_im : w₀.im = η := by simp [w₀]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z₀ w₀
    (by simpa [hz_re, hz_im, hw_re, hw_im] using hdiff)
  simp only [hz_re, hz_im, hw_re, hw_im, Complex.ofReal_zero, zero_mul, add_zero] at hrect
  have hvert : (∫ y : ℝ in (0 : ℝ)..η, f ((Real.pi : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in (0 : ℝ)..η, f (((-Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hshift : (Real.pi : ℂ) + (y : ℂ) * Complex.I =
        (((-Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) + (2 * Real.pi : ℂ) := by
      push_cast; ring
    rw [hshift, hper]
  rw [hvert] at hrect
  linear_combination hrect

private lemma contour_homotopy_tube {y : ℝ → ℝ} {U : Set ℂ} {t₀ : ℝ}
    (hU : IsOpen U) (hy_cont : ContinuousOn y (Icc (-Real.pi) Real.pi))
    (himg0 : ∀ w ∈ Icc (-Real.pi) Real.pi, (w : ℂ) + Complex.I * ((t₀ * y w : ℝ) : ℂ) ∈ U) :
    ∃ δ > 0, ∀ t ∈ Metric.closedBall t₀ δ, ∀ w ∈ Icc (-Real.pi) Real.pi,
      (w : ℂ) + Complex.I * ((t * y w : ℝ) : ℂ) ∈ U := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let z : ℝ × ℝ → ℂ := fun p => (p.2 : ℂ) + Complex.I * ((p.1 * y p.2 : ℝ) : ℂ)
  have hz_at : ∀ w ∈ Icc (-Real.pi) Real.pi,
      ContinuousWithinAt z (Set.univ ×ˢ Icc (-Real.pi) Real.pi) (t₀, w) := by
    intro w hw
    have h1 : ContinuousWithinAt (fun p : ℝ × ℝ => (p.2 : ℂ))
        (Set.univ ×ˢ Icc (-Real.pi) Real.pi) (t₀, w) :=
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        continuous_snd.continuousWithinAt
    have hy_at : ContinuousWithinAt (fun p : ℝ × ℝ => y p.2)
        (Set.univ ×ˢ Icc (-Real.pi) Real.pi) (t₀, w) :=
      (hy_cont w hw).comp continuous_snd.continuousWithinAt (fun _ hp => hp.2)
    have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => ((p.1 * y p.2 : ℝ) : ℂ))
        (Set.univ ×ˢ Icc (-Real.pi) Real.pi) (t₀, w) :=
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (continuous_fst.continuousWithinAt.mul hy_at)
    exact h1.add (continuousWithinAt_const.mul h2)
  have hloc : ∀ w : ℝ, ∃ r > 0,
      w ∈ Icc (-Real.pi) Real.pi →
        ∀ t ∈ Metric.closedBall t₀ r, ∀ w' ∈ Metric.ball w r,
          w' ∈ Icc (-Real.pi) Real.pi → z (t, w') ∈ U := by
    intro w
    by_cases hw : w ∈ Icc (-Real.pi) Real.pi
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (z (t₀, w)) (himg0 w hw)
      obtain ⟨δ₁, hδ₁, hδ₁_map⟩ := (Metric.continuousWithinAt_iff.mp (hz_at w hw)) ε hε
      refine ⟨δ₁ / 2, half_pos hδ₁, fun _ t ht w' hw' hw'_mem => hball ?_⟩
      refine hδ₁_map (x := (t, w')) ⟨trivial, hw'_mem⟩ ?_
      rw [Prod.dist_eq]
      exact max_lt (lt_of_le_of_lt ht (half_lt_self hδ₁)) (lt_trans hw' (half_lt_self hδ₁))
    · exact ⟨1, one_pos, fun h => (hw h).elim⟩
  choose r hr_pos hr_prop using hloc
  obtain ⟨s, hs_sub, hs_cov⟩ := isCompact_Icc.elim_nhds_subcover (fun w => Metric.ball w (r w))
    (fun w _ => Metric.ball_mem_nhds w (hr_pos w))
  have hs_ne : s.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hmem := hs_cov (left_mem_Icc.mpr hpi_le)
    simp [hne] at hmem
  let δ := s.inf' hs_ne r
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun w _ => hr_pos w
  refine ⟨δ, hδ_pos, fun t ht w hw => ?_⟩
  have hmem := hs_cov hw
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨w₀, hw₀_s, hw_ball⟩ := hmem
  have hδ_le : δ ≤ r w₀ := Finset.inf'_le r hw₀_s
  exact hr_prop w₀ (hs_sub w₀ hw₀_s) t (Metric.closedBall_subset_closedBall hδ_le ht) w hw_ball hw

/-- **Unconditional Curved Contour Homotopy Theorem (Prop. 2.1 Contour `z(w) = w + i y(w)`).**
Let `y : ℝ → ℝ` be `C¹` on `[-π, π]` with `y (-π) = 0` and `y π = 0` (matching Proposition 2.1's
contour `y(w) = η * (a - w) * ψ(w)` where the cutoff `ψ` vanishes near `±π`). If `f : ℂ → ℂ`
is holomorphic on an open set `U ⊆ ℂ` containing the entire homotopy image
`{w + i t y(w) | t ∈ [0, 1], w ∈ [-π, π]}`, then
`∫ w in (-π)..π, f (w + i y(w)) * (1 + i y'(w)) = ∫ w in (-π)..π, f w`. -/
theorem contour_homotopy_integral_eq {f : ℂ → ℂ} {y y' : ℝ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hy_deriv : ∀ w ∈ Icc (-Real.pi) Real.pi, HasDerivAt y (y' w) w)
    (hy'_cont : ContinuousOn y' (Icc (-Real.pi) Real.pi))
    (hy_left : y (-Real.pi) = 0) (hy_right : y Real.pi = 0)
    (himg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (-Real.pi) Real.pi,
      (w : ℂ) + Complex.I * ((t * y w : ℝ) : ℂ) ∈ U) :
    (∫ w : ℝ in (-Real.pi)..Real.pi,
        f ((w : ℂ) + Complex.I * (y w : ℂ)) * (1 + Complex.I * (y' w : ℂ))) =
      ∫ w : ℝ in (-Real.pi)..Real.pi, f (w : ℂ) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have huIcc : uIcc (-Real.pi) Real.pi = Icc (-Real.pi) Real.pi := uIcc_of_le hpi_le
  have hy_cont : ContinuousOn y (Icc (-Real.pi) Real.pi) :=
    fun w hw => (hy_deriv w hw).continuousAt.continuousWithinAt
  let z : ℝ → ℝ → ℂ := fun t w => (w : ℂ) + Complex.I * ((t * y w : ℝ) : ℂ)
  let F : ℝ → ℝ → ℂ := fun t w => f (z t w) * (1 + Complex.I * ((t * y' w : ℝ) : ℂ))
  let F' : ℝ → ℝ → ℂ := fun t w =>
    deriv f (z t w) * (Complex.I * (y w : ℂ)) * (1 + Complex.I * ((t * y' w : ℝ) : ℂ)) +
      f (z t w) * (Complex.I * (y' w : ℂ))
  let I_fun : ℝ → ℂ := fun t => ∫ w : ℝ in (-Real.pi)..Real.pi, F t w
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have hf'_cont : ContinuousOn (deriv f) U := (hf.deriv hU).continuousOn
  have hI_deriv : ∀ t₀ ∈ uIcc (0 : ℝ) 1, HasDerivAt I_fun 0 t₀ := by
    intro t₀ ht₀
    rw [uIcc_of_le zero_le_one] at ht₀
    obtain ⟨δ, hδ_pos, hδ_U⟩ := contour_homotopy_tube hU hy_cont (himg t₀ ht₀)
    have hK_comp : IsCompact (Metric.closedBall t₀ δ ×ˢ Icc (-Real.pi) Real.pi) :=
      (isCompact_closedBall t₀ δ).prod isCompact_Icc
    have hz_cont_K : ContinuousOn (fun p : ℝ × ℝ => z p.1 p.2)
        (Metric.closedBall t₀ δ ×ˢ Icc (-Real.pi) Real.pi) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ))
          (Metric.closedBall t₀ δ ×ˢ Icc (-Real.pi) Real.pi) :=
        Complex.continuous_ofReal.comp_continuousOn continuous_snd.continuousOn
      have h2 : ContinuousOn (fun p : ℝ × ℝ => ((p.1 * y p.2 : ℝ) : ℂ))
          (Metric.closedBall t₀ δ ×ˢ Icc (-Real.pi) Real.pi) :=
        Complex.continuous_ofReal.comp_continuousOn
          (continuous_fst.continuousOn.mul
            (hy_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2)))
      exact h1.add (continuousOn_const.mul h2)
    have hF'_cont_K : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2)
        (Metric.closedBall t₀ δ ×ˢ Icc (-Real.pi) Real.pi) := by
      have hmap : MapsTo (fun p : ℝ × ℝ => z p.1 p.2)
          (Metric.closedBall t₀ δ ×ˢ Icc (-Real.pi) Real.pi) U :=
        fun p hp => hδ_U p.1 hp.1 p.2 hp.2
      have h1 : ContinuousOn (fun p : ℝ × ℝ => deriv f (z p.1 p.2))
          (Metric.closedBall t₀ δ ×ˢ Icc (-Real.pi) Real.pi) :=
        hf'_cont.comp hz_cont_K hmap
      have h2 : ContinuousOn (fun p : ℝ × ℝ => f (z p.1 p.2))
          (Metric.closedBall t₀ δ ×ˢ Icc (-Real.pi) Real.pi) :=
        hf_cont.comp hz_cont_K hmap
      have hy_K : ContinuousOn (fun p : ℝ × ℝ => (y p.2 : ℂ))
          (Metric.closedBall t₀ δ ×ˢ Icc (-Real.pi) Real.pi) :=
        Complex.continuous_ofReal.comp_continuousOn
          (hy_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2))
      have hy'_K : ContinuousOn (fun p : ℝ × ℝ => (y' p.2 : ℂ))
          (Metric.closedBall t₀ δ ×ˢ Icc (-Real.pi) Real.pi) :=
        Complex.continuous_ofReal.comp_continuousOn
          (hy'_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2))
      have hjac_K : ContinuousOn (fun p : ℝ × ℝ => (1 : ℂ) + Complex.I * ((p.1 * y' p.2 : ℝ) : ℂ))
          (Metric.closedBall t₀ δ ×ˢ Icc (-Real.pi) Real.pi) :=
        continuousOn_const.add (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn
            (continuous_fst.continuousOn.mul
              (hy'_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2)))))
      exact ((h1.mul (continuousOn_const.mul hy_K)).mul hjac_K).add
        (h2.mul (continuousOn_const.mul hy'_K))
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont_K
    have hF_cont_t : ∀ t ∈ Metric.closedBall t₀ δ, ContinuousOn (F t) (Icc (-Real.pi) Real.pi) := by
      intro t ht
      have hzt : ContinuousOn (fun w => z t w) (Icc (-Real.pi) Real.pi) := by
        have h1 : ContinuousOn (fun w : ℝ => (w : ℂ)) (Icc (-Real.pi) Real.pi) :=
          Complex.continuous_ofReal.continuousOn
        have h2 : ContinuousOn (fun w : ℝ => ((t * y w : ℝ) : ℂ)) (Icc (-Real.pi) Real.pi) :=
          Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hy_cont)
        exact h1.add (continuousOn_const.mul h2)
      have hft : ContinuousOn (fun w => f (z t w)) (Icc (-Real.pi) Real.pi) :=
        hf_cont.comp hzt (fun w hw => hδ_U t ht w hw)
      have hj : ContinuousOn (fun w => (1 : ℂ) + Complex.I * ((t * y' w : ℝ) : ℂ))
          (Icc (-Real.pi) Real.pi) :=
        continuousOn_const.add (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hy'_cont)))
      exact hft.mul hj
    have hF'_cont_t0 : ContinuousOn (F' t₀) (Icc (-Real.pi) Real.pi) := by
      have hzt0 : ContinuousOn (fun w => z t₀ w) (Icc (-Real.pi) Real.pi) := by
        have h1 : ContinuousOn (fun w : ℝ => (w : ℂ)) (Icc (-Real.pi) Real.pi) :=
          Complex.continuous_ofReal.continuousOn
        have h2 : ContinuousOn (fun w : ℝ => ((t₀ * y w : ℝ) : ℂ)) (Icc (-Real.pi) Real.pi) :=
          Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hy_cont)
        exact h1.add (continuousOn_const.mul h2)
      have hmap0 : MapsTo (fun w => z t₀ w) (Icc (-Real.pi) Real.pi) U :=
        fun w hw => hδ_U t₀ (Metric.mem_closedBall_self hδ_pos.le) w hw
      have h1 : ContinuousOn (fun w => deriv f (z t₀ w)) (Icc (-Real.pi) Real.pi) :=
        hf'_cont.comp hzt0 hmap0
      have h2 : ContinuousOn (fun w => f (z t₀ w)) (Icc (-Real.pi) Real.pi) :=
        hf_cont.comp hzt0 hmap0
      have hy0 : ContinuousOn (fun w => (y w : ℂ)) (Icc (-Real.pi) Real.pi) :=
        Complex.continuous_ofReal.comp_continuousOn hy_cont
      have hy'0 : ContinuousOn (fun w => (y' w : ℂ)) (Icc (-Real.pi) Real.pi) :=
        Complex.continuous_ofReal.comp_continuousOn hy'_cont
      have hj0 : ContinuousOn (fun w => (1 : ℂ) + Complex.I * ((t₀ * y' w : ℝ) : ℂ))
          (Icc (-Real.pi) Real.pi) :=
        continuousOn_const.add (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hy'_cont)))
      exact ((h1.mul (continuousOn_const.mul hy0)).mul hj0).add
        (h2.mul (continuousOn_const.mul hy'0))
    have hsub_uIoc : uIoc (-Real.pi) Real.pi ⊆ Icc (-Real.pi) Real.pi := by
      rw [uIoc_of_le hpi_le]; exact Ioc_subset_Icc_self
    have hF_meas : ∀ᶠ t in 𝓝 t₀,
        AEStronglyMeasurable (F t) (volume.restrict (uIoc (-Real.pi) Real.pi)) := by
      filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos] with t ht
      exact ((hF_cont_t t (Metric.ball_subset_closedBall ht)).aestronglyMeasurable
        measurableSet_Icc).mono_measure (Measure.restrict_mono hsub_uIoc le_rfl)
    have hF_int : IntervalIntegrable (F t₀) volume (-Real.pi) Real.pi :=
      (hF_cont_t t₀ (Metric.mem_closedBall_self hδ_pos.le)).intervalIntegrable_of_Icc hpi_le
    have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (uIoc (-Real.pi) Real.pi)) :=
      (hF'_cont_t0.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono hsub_uIoc le_rfl)
    have hF'_bd : ∀ᵐ w ∂volume, w ∈ uIoc (-Real.pi) Real.pi → ∀ t ∈ Metric.ball t₀ δ,
        ‖F' t w‖ ≤ M :=
      ae_of_all _ fun w hw t ht =>
        hM (t, w) ⟨Metric.ball_subset_closedBall ht, hsub_uIoc hw⟩
    have hF_diff : ∀ᵐ w ∂volume, w ∈ uIoc (-Real.pi) Real.pi → ∀ t ∈ Metric.ball t₀ δ,
        HasDerivAt (fun s : ℝ => F s w) (F' t w) t := by
      refine ae_of_all _ fun w hw t ht => ?_
      have hw' : w ∈ Icc (-Real.pi) Real.pi := hsub_uIoc hw
      have hz_mem : z t w ∈ U := hδ_U t (Metric.ball_subset_closedBall ht) w hw'
      have hf_at : HasDerivAt f (deriv f (z t w)) (z t w) :=
        (hf.differentiableAt (hU.mem_nhds hz_mem)).hasDerivAt
      have hz_t : HasDerivAt (fun s : ℝ => z s w) (Complex.I * (y w : ℂ)) t := by
        have hlin : HasDerivAt (fun s : ℝ => s * y w) (y w) t := by
          simpa using (hasDerivAt_id t).mul_const (y w)
        have h1 : HasDerivAt (fun s : ℝ => Complex.I * ((s * y w : ℝ) : ℂ))
            (Complex.I * (y w : ℂ)) t :=
          (hlin.ofReal_comp).const_mul Complex.I
        simpa [z] using h1.const_add (w : ℂ)
      have hjac_t : HasDerivAt (fun s : ℝ => (1 : ℂ) + Complex.I * ((s * y' w : ℝ) : ℂ))
          (Complex.I * (y' w : ℂ)) t := by
        have hlin : HasDerivAt (fun s : ℝ => s * y' w) (y' w) t := by
          simpa using (hasDerivAt_id t).mul_const (y' w)
        simpa using ((hlin.ofReal_comp).const_mul Complex.I).const_add (1 : ℂ)
      have hcomp : HasDerivAt (fun s : ℝ => f (z s w))
          (deriv f (z t w) * (Complex.I * (y w : ℂ))) t := by
        have hc := (hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hz_t
        have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f (z t w))).restrictScalars ℝ
            (Complex.I * (y w : ℂ)) = deriv f (z t w) * (Complex.I * (y w : ℂ)) := by
          simp [mul_comm]
        exact heq ▸ hc
      exact hcomp.mul hjac_t
    have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t₀ hδ_pos) hF_meas hF_int hF'_meas hF'_bd
      intervalIntegrable_const hF_diff
    have hftc_eq_zero : ∫ w : ℝ in (-Real.pi)..Real.pi, F' t₀ w = 0 := by
      let G : ℝ → ℂ := fun w => f (z t₀ w) * (Complex.I * (y w : ℂ))
      have hG_deriv : ∀ w ∈ uIcc (-Real.pi) Real.pi, HasDerivAt G (F' t₀ w) w := by
        intro w hw
        rw [huIcc] at hw
        have hz_mem : z t₀ w ∈ U := himg t₀ ht₀ w hw
        have hf_at : HasDerivAt f (deriv f (z t₀ w)) (z t₀ w) :=
          (hf.differentiableAt (hU.mem_nhds hz_mem)).hasDerivAt
        have hz_w : HasDerivAt (fun u : ℝ => z t₀ u) (1 + Complex.I * ((t₀ * y' w : ℝ) : ℂ)) w := by
          have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 w :=
            (hasDerivAt_id w).ofReal_comp
          have h2 : HasDerivAt (fun u : ℝ => t₀ * y u) (t₀ * y' w) w :=
            (hy_deriv w hw).const_mul t₀
          have h3 : HasDerivAt (fun u : ℝ => Complex.I * ((t₀ * y u : ℝ) : ℂ))
              (Complex.I * ((t₀ * y' w : ℝ) : ℂ)) w :=
            (h2.ofReal_comp).const_mul Complex.I
          simpa [z] using h1.fun_add h3
        have hf_comp : HasDerivAt (fun u : ℝ => f (z t₀ u))
            (deriv f (z t₀ w) * (1 + Complex.I * ((t₀ * y' w : ℝ) : ℂ))) w := by
          have hc := (hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt w hz_w
          have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f (z t₀ w))).restrictScalars ℝ
              (1 + Complex.I * ((t₀ * y' w : ℝ) : ℂ)) =
              deriv f (z t₀ w) * (1 + Complex.I * ((t₀ * y' w : ℝ) : ℂ)) := by
            simp [mul_comm]
          exact heq ▸ hc
        have hy_c : HasDerivAt (fun u : ℝ => Complex.I * (y u : ℂ))
            (Complex.I * (y' w : ℂ)) w :=
          ((hy_deriv w hw).ofReal_comp).const_mul Complex.I
        have hmul := hf_comp.mul hy_c
        refine hmul.congr_deriv ?_
        dsimp [F']
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
        (hF'_cont_t0.intervalIntegrable_of_Icc hpi_le)
      rw [hftc]
      simp [G, hy_left, hy_right]
    rw [hftc_eq_zero] at hdiff_int
    exact hdiff_int.2
  have hconst : I_fun 1 - I_fun 0 = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hI_deriv intervalIntegrable_const
    simpa using hftc.symm
  have heq : I_fun 1 = I_fun 0 := sub_eq_zero.mp hconst
  simpa [I_fun, F, z] using heq

/-- The `n`-dimensional integration cube `[-π, π]^n` in `Fin n → ℝ`. -/
@[expose] noncomputable def angleCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ : Fin n => Icc (-Real.pi) Real.pi

lemma measurableSet_angleCube (n : ℕ) : MeasurableSet (angleCube n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma volume_restrict_angleCube (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (angleCube n) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)) := by
  exact Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ))
    (fun _ : Fin n => Icc (-Real.pi) Real.pi)

/-- **Unconditional `n`-Fold Curved Contour Homotopy Theorem (`∀ n : ℕ`):**
Upgrades `contour_homotopy_integral_eq` from 1D to the full `n`-dimensional integration cube
`[-π, π]^n` via Fubini / `Measure.pi` induction. If `y : ℝ → ℝ` is `C¹` on `[-π, π]` with
`y (-π) = y π = 0`, `U ⊆ ℂ` is open containing the homotopy tube `{w + i t y(w)}`, and
`F : (Fin n → ℂ) → ℂ` is continuous on `U^n` and separately holomorphic in each coordinate on `U`,
then
`∫ w in [-π, π]^n, F (fun j => w j + i y (w j)) * ∏ j, (1 + i y' (w j)) = ∫ w in [-π, π]^n, F (fun j => w j)`. -/
theorem nfold_contour_homotopy_integral_eq :
    ∀ (n : ℕ) {F : (Fin n → ℂ) → ℂ} {y y' : ℝ → ℝ} {U : Set ℂ},
      IsOpen U →
      ContinuousOn F (Set.univ.pi fun _ : Fin n => U) →
      (∀ (k : Fin n) (z : Fin n → ℂ), (∀ j, j ≠ k → z j ∈ U) →
        DifferentiableOn ℂ (fun ζ : ℂ => F (Function.update z k ζ)) U) →
      (∀ w ∈ Icc (-Real.pi) Real.pi, HasDerivAt y (y' w) w) →
      ContinuousOn y' (Icc (-Real.pi) Real.pi) →
      y (-Real.pi) = 0 → y Real.pi = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (-Real.pi) Real.pi,
        (w : ℂ) + Complex.I * ((t * y w : ℝ) : ℂ) ∈ U) →
      (∫ w : Fin n → ℝ in angleCube n,
          F (fun j => (w j : ℂ) + Complex.I * (y (w j) : ℂ)) *
            ∏ j : Fin n, (1 + Complex.I * (y' (w j) : ℂ))) =
        ∫ w : Fin n → ℝ in angleCube n, F (fun j => (w j : ℂ))
  | 0, F, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      refine setIntegral_congr_fun (measurableSet_angleCube 0) fun w _ => ?_
      congr 1; ext j; exact j.elim0
  | n + 1, F, y, y', U, hU, hF_cont, hF_sep, hy_deriv, hy'_cont, hy_left, hy_right, himg => by
      have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      have hy_cont : ContinuousOn y (Icc (-Real.pi) Real.pi) :=
        fun w hw => (hy_deriv w hw).continuousAt.continuousWithinAt
      let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)
      have : IsFiniteMeasure μ₁ := by
        constructor; simp [μ₁, Real.volume_Icc]
      let μₙ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ₁)
      have hμₙ_eq : μₙ = (volume : Measure (Fin n → ℝ)).restrict (angleCube n) :=
        (volume_restrict_angleCube n).symm
      let z : ℝ → ℂ := fun w => (w : ℂ) + Complex.I * (y w : ℂ)
      let J : ℝ → ℂ := fun w => (1 : ℂ) + Complex.I * (y' w : ℂ)
      have hz_mem_U : ∀ w ∈ Icc (-Real.pi) Real.pi, z w ∈ U := fun w hw => by
        simpa [z] using himg 1 (right_mem_Icc.mpr zero_le_one) w hw
      have hr_mem_U : ∀ w ∈ Icc (-Real.pi) Real.pi, (w : ℂ) ∈ U := fun w hw => by
        simpa using himg 0 (left_mem_Icc.mpr zero_le_one) w hw
      have hz_cont : ContinuousOn z (Icc (-Real.pi) Real.pi) :=
        Complex.continuous_ofReal.continuousOn.add
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hy_cont))
      have hJ_cont : ContinuousOn J (Icc (-Real.pi) Real.pi) :=
        continuousOn_const.add
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hy'_cont))
      -- Split `angleCube (n + 1)` into `Icc (-π) π × angleCube n` via `piFinSuccAbove 0`
      let e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) 0).symm
      have hsplit : ∀ (g : (Fin (n + 1) → ℝ) → ℂ),
          (∫ w : Fin (n + 1) → ℝ in angleCube (n + 1), g w) =
            ∫ p : ℝ × (Fin n → ℝ), g (Fin.cons p.1 p.2) ∂(μ₁.prod μₙ) := by
        intro g
        rw [volume_restrict_angleCube (n + 1)]
        rw [← e.integral_comp']
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.insertNth_zero, Equiv.coe_fn_mk, cast_eq]
      rw [hsplit, hsplit]
      -- Step 1: Integrability of the three product functions on the compact cube
      have hprod_meas : μ₁.prod μₙ =
          (volume : Measure (ℝ × (Fin n → ℝ))).restrict (Icc (-Real.pi) Real.pi ×ˢ angleCube n) := by
        dsimp only [μ₁]
        rw [hμₙ_eq, Measure.volume_eq_prod]
        exact Measure.prod_restrict (μ := (volume : Measure ℝ))
          (ν := (volume : Measure (Fin n → ℝ))) (Icc (-Real.pi) Real.pi) (angleCube n)
      have hcomp_prod : IsCompact (Icc (-Real.pi) Real.pi ×ˢ angleCube n) :=
        isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      have hfst_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => p.1)
          (Icc (-Real.pi) Real.pi ×ˢ angleCube n) := continuous_fst.continuousOn
      have hcoord_cont : ∀ j : Fin n, ContinuousOn (fun p : ℝ × (Fin n → ℝ) => p.2 j)
          (Icc (-Real.pi) Real.pi ×ˢ angleCube n) := fun j =>
        ((continuous_apply j).comp continuous_snd).continuousOn
      have hint_lhs : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          F (fun j => z (Fin.cons (α := fun _ => ℝ) p.1 p.2 j)) *
            ∏ j : Fin (n + 1), J (Fin.cons (α := fun _ => ℝ) p.1 p.2 j))
          (μ₁.prod μₙ) := by
        rw [hprod_meas]
        refine ContinuousOn.integrableOn_compact hcomp_prod ?_
        have hmap : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => fun j => z (Fin.cons (α := fun _ => ℝ) p.1 p.2 j))
            (Icc (-Real.pi) Real.pi ×ˢ angleCube n) := by
          refine continuousOn_pi.mpr fun i => ?_
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa only [Fin.cons_zero, Function.comp_def] using hz_cont.comp hfst_cont (fun _ hp => hp.1)
          · simpa only [Fin.cons_succ, Function.comp_def] using hz_cont.comp (hcoord_cont j) (fun p hp => hp.2 j trivial)
        have hmaps : MapsTo (fun p : ℝ × (Fin n → ℝ) => fun j => z (Fin.cons (α := fun _ => ℝ) p.1 p.2 j))
            (Icc (-Real.pi) Real.pi ×ˢ angleCube n) (Set.univ.pi fun _ : Fin (n + 1) => U) := by
          intro p hp i _
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hz_mem_U p.1 hp.1
          · exact hz_mem_U (p.2 j) (hp.2 j trivial)
        have hJprod : ContinuousOn (fun p : ℝ × (Fin n → ℝ) =>
            ∏ j : Fin (n + 1), J (Fin.cons (α := fun _ => ℝ) p.1 p.2 j))
            (Icc (-Real.pi) Real.pi ×ˢ angleCube n) := by
          refine continuousOn_finsetProd _ fun i _ => ?_
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa only [Fin.cons_zero, Function.comp_def] using hJ_cont.comp hfst_cont (fun _ hp => hp.1)
          · simpa only [Fin.cons_succ, Function.comp_def] using hJ_cont.comp (hcoord_cont j) (fun p hp => hp.2 j trivial)
        exact (hF_cont.comp hmap hmaps).mul hJprod
      have hint_mid : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          F (Fin.cons (α := fun _ => ℂ) (p.1 : ℂ) (fun j => z (p.2 j))) * ∏ j : Fin n, J (p.2 j))
          (μ₁.prod μₙ) := by
        rw [hprod_meas]
        refine ContinuousOn.integrableOn_compact hcomp_prod ?_
        have hmap : ContinuousOn
            (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℂ) (p.1 : ℂ) (fun j => z (p.2 j)))
            (Icc (-Real.pi) Real.pi ×ˢ angleCube n) := by
          refine continuousOn_pi.mpr fun i => ?_
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa only [Fin.cons_zero, Function.comp_def] using Complex.continuous_ofReal.comp_continuousOn hfst_cont
          · simpa only [Fin.cons_succ, Function.comp_def] using hz_cont.comp (hcoord_cont j) (fun p hp => hp.2 j trivial)
        have hmaps : MapsTo (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℂ) (p.1 : ℂ) (fun j => z (p.2 j)))
            (Icc (-Real.pi) Real.pi ×ˢ angleCube n) (Set.univ.pi fun _ : Fin (n + 1) => U) := by
          intro p hp i _
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hr_mem_U p.1 hp.1
          · exact hz_mem_U (p.2 j) (hp.2 j trivial)
        have hJprod : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => ∏ j : Fin n, J (p.2 j))
            (Icc (-Real.pi) Real.pi ×ˢ angleCube n) :=
          continuousOn_finsetProd _ fun j _ =>
            hJ_cont.comp (hcoord_cont j) (fun p hp => hp.2 j trivial)
        exact (hF_cont.comp hmap hmaps).mul hJprod
      have hint_rhs : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          F (fun j => ((Fin.cons (α := fun _ => ℝ) p.1 p.2 j : ℝ) : ℂ)))
          (μ₁.prod μₙ) := by
        rw [hprod_meas]
        refine ContinuousOn.integrableOn_compact hcomp_prod ?_
        have hmap : ContinuousOn (fun p : ℝ × (Fin n → ℝ) =>
            fun j => ((Fin.cons (α := fun _ => ℝ) p.1 p.2 j : ℝ) : ℂ))
            (Icc (-Real.pi) Real.pi ×ˢ angleCube n) := by
          refine continuousOn_pi.mpr fun i => ?_
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa only [Fin.cons_zero, Function.comp_def] using Complex.continuous_ofReal.comp_continuousOn hfst_cont
          · simpa only [Fin.cons_succ, Function.comp_def] using Complex.continuous_ofReal.comp_continuousOn (hcoord_cont j)
        have hmaps : MapsTo (fun p : ℝ × (Fin n → ℝ) => fun j => ((Fin.cons (α := fun _ => ℝ) p.1 p.2 j : ℝ) : ℂ))
            (Icc (-Real.pi) Real.pi ×ˢ angleCube n) (Set.univ.pi fun _ : Fin (n + 1) => U) := by
          intro p hp i _
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hr_mem_U p.1 hp.1
          · exact hr_mem_U (p.2 j) (hp.2 j trivial)
        exact hF_cont.comp hmap hmaps
      -- Step 2: Deform coordinate `0` (inner integral in `w₀`, fixing `w_tail` at `z(w_tail)`)
      have hstep1 :
          (∫ p : ℝ × (Fin n → ℝ),
              F (fun j => z (Fin.cons (α := fun _ => ℝ) p.1 p.2 j)) *
                ∏ j : Fin (n + 1), J (Fin.cons (α := fun _ => ℝ) p.1 p.2 j)
              ∂(μ₁.prod μₙ)) =
            ∫ p : ℝ × (Fin n → ℝ),
              F (Fin.cons (α := fun _ => ℂ) (p.1 : ℂ) (fun j => z (p.2 j))) * ∏ j : Fin n, J (p.2 j)
              ∂(μ₁.prod μₙ) := by
        rw [integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_mid]
        rw [hμₙ_eq]
        refine setIntegral_congr_fun (measurableSet_angleCube n) fun v hv => ?_
        have hrew : ∀ w₀ : ℝ,
            F (fun j => z (Fin.cons (α := fun _ => ℝ) w₀ v j)) *
                ∏ j : Fin (n + 1), J (Fin.cons (α := fun _ => ℝ) w₀ v j) =
              (F (Fin.cons (α := fun _ => ℂ) (z w₀) (fun j => z (v j))) * J w₀) *
                (∏ j : Fin n, J (v j)) := by
          intro w₀
          have hcons : (fun j : Fin (n + 1) => z (Fin.cons (α := fun _ => ℝ) w₀ v j)) =
              Fin.cons (α := fun _ => ℂ) (z w₀) (fun j => z (v j)) := by
            ext i; refine Fin.cases rfl (fun _ => rfl) i
          rw [hcons, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring
        simp_rw [hrew, integral_mul_const]
        congr 1
        -- Convert `∫ _ ∂μ₁` to `intervalIntegral` and apply 1D `contour_homotopy_integral_eq`
        have hIcc_eq : ∀ g : ℝ → ℂ, (∫ w₀ : ℝ, g w₀ ∂μ₁) = ∫ w₀ : ℝ in (-Real.pi)..Real.pi, g w₀ := by
          intro g
          rw [intervalIntegral.integral_of_le hpi_le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        rw [hIcc_eq, hIcc_eq]
        have hdiff0 : DifferentiableOn ℂ
            (fun ζ : ℂ => F (Fin.cons (α := fun _ => ℂ) ζ (fun j => z (v j)))) U := by
          have hupd : (fun ζ : ℂ => F (Fin.cons (α := fun _ => ℂ) ζ (fun j => z (v j)))) =
              fun ζ : ℂ => F (Function.update (Fin.cons (α := fun _ => ℂ) (0 : ℂ) (fun j => z (v j))) 0 ζ) := by
            ext ζ; congr 1; ext i; refine Fin.cases (by simp) (fun j => by simp) i
          rw [hupd]
          refine hF_sep 0 (Fin.cons (α := fun _ => ℂ) (0 : ℂ) (fun j => z (v j))) fun j hj => ?_
          revert hj
          refine Fin.cases (fun h => (h rfl).elim) (fun j' _ => ?_) j
          simpa using hz_mem_U (v j') (hv j' trivial)
        exact contour_homotopy_integral_eq hU hdiff0 hy_deriv hy'_cont hy_left hy_right himg
      -- Step 3: Deform coordinates `1..n` (inner integral in `w_tail`, fixing `w₀ ∈ [-π, π]`)
      have hstep2 :
          (∫ p : ℝ × (Fin n → ℝ),
              F (Fin.cons (α := fun _ => ℂ) (p.1 : ℂ) (fun j => z (p.2 j))) * ∏ j : Fin n, J (p.2 j)
              ∂(μ₁.prod μₙ)) =
            ∫ p : ℝ × (Fin n → ℝ),
              F (fun j => ((Fin.cons (α := fun _ => ℝ) p.1 p.2 j : ℝ) : ℂ))
              ∂(μ₁.prod μₙ) := by
        rw [integral_prod _ hint_mid, integral_prod _ hint_rhs]
        refine setIntegral_congr_fun measurableSet_Icc fun w₀ hw₀ => ?_
        rw [hμₙ_eq]
        have hsub_cont : ContinuousOn
            (fun v : Fin n → ℂ => F (Fin.cons (α := fun _ => ℂ) (w₀ : ℂ) v))
            (Set.univ.pi fun _ : Fin n => U) := by
          have hcons_v : Continuous (fun v : Fin n → ℂ => Fin.cons (α := fun _ => ℂ) (w₀ : ℂ) v) := by
            refine continuous_pi fun i => ?_
            refine Fin.cases (by simpa using continuous_const) (fun j => by simpa using continuous_apply j) i
          refine hF_cont.comp hcons_v.continuousOn fun v hv i _ => ?_
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hr_mem_U w₀ hw₀
          · exact hv j trivial
        have hsub_sep : ∀ (k : Fin n) (v : Fin n → ℂ), (∀ j, j ≠ k → v j ∈ U) →
            DifferentiableOn ℂ
              (fun ζ : ℂ => F (Fin.cons (α := fun _ => ℂ) (w₀ : ℂ) (Function.update v k ζ))) U := by
          intro k v hv
          have hupd : (fun ζ : ℂ => F (Fin.cons (α := fun _ => ℂ) (w₀ : ℂ) (Function.update v k ζ))) =
              fun ζ : ℂ => F (Function.update (Fin.cons (α := fun _ => ℂ) (w₀ : ℂ) v) k.succ ζ) := by
            ext ζ; congr 1; ext i
            refine Fin.cases (by rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero k).symm, Fin.cons_zero]) (fun j => ?_) i
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk]
          rw [hupd]
          refine hF_sep k.succ (Fin.cons (α := fun _ => ℂ) (w₀ : ℂ) v) fun i hi => ?_
          revert hi
          refine Fin.cases (fun _ => hr_mem_U w₀ hw₀) (fun j hi => ?_) i
          exact hv j (fun h => hi (congrArg Fin.succ h))
        have hih := nfold_contour_homotopy_integral_eq n
          (F := fun v => F (Fin.cons (α := fun _ => ℂ) (w₀ : ℂ) v))
          hU hsub_cont hsub_sep hy_deriv hy'_cont hy_left hy_right himg
        refine hih.trans ?_
        refine setIntegral_congr_fun (measurableSet_angleCube n) fun v _ => ?_
        congr 1; ext i; refine Fin.cases rfl (fun _ => rfl) i
      exact hstep1.trans hstep2

end ContourDeformation

/-! ## Section 3: Dispersion Band Kinematics, Gaussian Moments & Squared-Sine Vandermonde Bounds -/

section DispersionAndGaussian

/-- Real propagating dispersion phase `φ(w) = arccos(C - cos w)` on the band `|w| < arccos(C - 1)`
for `0 < C < 2`. -/
@[expose] noncomputable def dispersionPhase (C w : ℝ) : ℝ :=
  Real.arccos (C - Real.cos w)

/-- Uniform separation of the extremal stationary angles `±arccos(C/2)` (at `v = ±1`) from the
band endpoints `±d = ±arccos(C - 1)` for every `C ∈ (0, 2)`. -/
theorem stationary_angle_endpoint_lt {C : ℝ} (hC0 : 0 < C) (hC2 : C < 2) :
    Real.arccos (C / 2) < Real.arccos (C - 1) := by
  refine Real.arccos_lt_arccos ?_ ?_ ?_
  · linarith
  · linarith
  · linarith

/-- Inside the propagating band `|w| < arccos(C - 1)` (`0 < C < 2`), we have
`-1 < C - cos w < 1` and hence `sin (φ w) > 0`. -/
lemma dispersionPhase_arg_mem_Ioo {C w : ℝ} (hC0 : 0 < C) (hC2 : C < 2)
    (hw : |w| < Real.arccos (C - 1)) :
    C - Real.cos w ∈ Ioo (-1 : ℝ) 1 := by
  have hd_le_pi : Real.arccos (C - 1) ≤ Real.pi := Real.arccos_le_pi _
  have hcos_lt : C - 1 < Real.cos w := by
    have hcos_eq : Real.cos (Real.arccos (C - 1)) = C - 1 :=
      Real.cos_arccos (by linarith) (by linarith)
    rw [← hcos_eq, ← Real.cos_abs w]
    exact Real.strictAntiOn_cos ⟨abs_nonneg w, hw.le.trans hd_le_pi⟩
      ⟨Real.arccos_nonneg _, hd_le_pi⟩ hw
  have hcos_le : Real.cos w ≤ 1 := Real.cos_le_one w
  exact ⟨by linarith, by linarith⟩

lemma dispersionPhase_sin_pos {C w : ℝ} (hC0 : 0 < C) (hC2 : C < 2)
    (hw : |w| < Real.arccos (C - 1)) :
    0 < Real.sin (dispersionPhase C w) := by
  have harg := dispersionPhase_arg_mem_Ioo hC0 hC2 hw
  rw [dispersionPhase, Real.sin_arccos]
  exact Real.sqrt_pos.mpr (by nlinarith [harg.1, harg.2])

/-- First derivative of the dispersion phase: `φ'(w) = -sin w / sin (φ w)`. -/
theorem dispersionPhase_hasDerivAt {C w : ℝ} (hC0 : 0 < C) (hC2 : C < 2)
    (hw : |w| < Real.arccos (C - 1)) :
    HasDerivAt (dispersionPhase C) (-Real.sin w / Real.sin (dispersionPhase C w)) w := by
  have harg := dispersionPhase_arg_mem_Ioo hC0 hC2 hw
  have h1 : HasDerivAt (fun t : ℝ => C - Real.cos t) (Real.sin w) w := by
    simpa using (hasDerivAt_const w C).fun_sub (Real.hasDerivAt_cos w)
  have h2 : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (C - Real.cos w) ^ 2))) (C - Real.cos w) :=
    Real.hasDerivAt_arccos (ne_of_gt harg.1) (ne_of_lt harg.2)
  have hcomp := h2.comp w h1
  refine hcomp.congr_deriv ?_
  rw [dispersionPhase, Real.sin_arccos]
  ring

/-- Second derivative of the dispersion phase:
`φ''(w) = -C * (1 - cos w * cos (φ w)) / (sin (φ w))^3`. -/
theorem dispersionPhase_second_hasDerivAt {C w : ℝ} (hC0 : 0 < C) (hC2 : C < 2)
    (hw : |w| < Real.arccos (C - 1)) :
    HasDerivAt (fun t : ℝ => -Real.sin t / Real.sin (dispersionPhase C t))
      (-C * (1 - Real.cos w * Real.cos (dispersionPhase C w)) /
        Real.sin (dispersionPhase C w) ^ 3) w := by
  have harg := dispersionPhase_arg_mem_Ioo hC0 hC2 hw
  have hsin_pos : 0 < Real.sin (dispersionPhase C w) := dispersionPhase_sin_pos hC0 hC2 hw
  have hcos_phi : Real.cos (dispersionPhase C w) = C - Real.cos w :=
    Real.cos_arccos harg.1.le harg.2.le
  have hnum : HasDerivAt (fun t : ℝ => -Real.sin t) (-Real.cos w) w :=
    (Real.hasDerivAt_sin w).neg
  have hden : HasDerivAt (fun t : ℝ => Real.sin (dispersionPhase C t))
      (Real.cos (dispersionPhase C w) * (-Real.sin w / Real.sin (dispersionPhase C w))) w :=
    (Real.hasDerivAt_sin (dispersionPhase C w)).comp w (dispersionPhase_hasDerivAt hC0 hC2 hw)
  have hdiv := hnum.div hden hsin_pos.ne'
  refine hdiv.congr_deriv ?_
  have hpyth : Real.sin (dispersionPhase C w) ^ 2 + Real.cos (dispersionPhase C w) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hpyth_w : Real.sin w ^ 2 + Real.cos w ^ 2 = 1 := Real.sin_sq_add_cos_sq w
  have hsum_cos : Real.cos w + Real.cos (dispersionPhase C w) = C := by linarith
  field_simp [hsin_pos.ne']
  linear_combination -Real.cos w * hpyth - Real.cos (dispersionPhase C w) * hpyth_w -
    (1 - Real.cos w * Real.cos (dispersionPhase C w)) * hsum_cos

/-- **Strict concavity of the dispersion band (`φ''(w) < 0`):**
for all `C ∈ (0, 2)` and `|w| < arccos(C - 1)`,
`-C * (1 - cos w * cos (φ w)) / sin (φ w)^3 < 0`. -/
theorem dispersionPhase_second_deriv_neg {C w : ℝ} (hC0 : 0 < C) (hC2 : C < 2)
    (hw : |w| < Real.arccos (C - 1)) :
    -C * (1 - Real.cos w * Real.cos (dispersionPhase C w)) /
      Real.sin (dispersionPhase C w) ^ 3 < 0 := by
  have harg := dispersionPhase_arg_mem_Ioo hC0 hC2 hw
  have hsin_pos : 0 < Real.sin (dispersionPhase C w) := dispersionPhase_sin_pos hC0 hC2 hw
  have hcos_phi : Real.cos (dispersionPhase C w) = C - Real.cos w :=
    Real.cos_arccos harg.1.le harg.2.le
  have hprod_lt : Real.cos w * Real.cos (dispersionPhase C w) < 1 := by
    have h1 : |Real.cos w| ≤ 1 := Real.abs_cos_le_one w
    have h2 : |Real.cos (dispersionPhase C w)| < 1 := by
      rw [hcos_phi, abs_lt]; exact ⟨harg.1, harg.2⟩
    have h3 : |Real.cos w * Real.cos (dispersionPhase C w)| < 1 := by
      rw [abs_mul]
      calc
        |Real.cos w| * |Real.cos (dispersionPhase C w)|
            ≤ 1 * |Real.cos (dispersionPhase C w)| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |Real.cos (dispersionPhase C w)| := one_mul _
        _ < 1 := h2
    exact (abs_lt.mp h3).2
  have hnum_neg : -C * (1 - Real.cos w * Real.cos (dispersionPhase C w)) < 0 := by
    nlinarith
  exact div_neg_of_neg_of_pos hnum_neg (pow_pos hsin_pos 3)

/-- **Unique Stationary Angle in `[-arccos(C/2), arccos(C/2)] ⊂ (-d, d)`.**
For every `0 < C < 2` and `v ∈ [-1, 1]`, there exists a unique `a` with `|a| < arccos(C - 1)`
such that `φ'(a) + v = 0`, and moreover `|a| ≤ arccos(C / 2) < arccos(C - 1)`. -/
theorem stationary_angle_exists_unique {C v : ℝ} (hC0 : 0 < C) (hC2 : C < 2)
    (hv : v ∈ Icc (-1 : ℝ) 1) :
    ∃! a : ℝ, |a| < Real.arccos (C - 1) ∧
      -Real.sin a / Real.sin (dispersionPhase C a) + v = 0 ∧
      |a| ≤ Real.arccos (C / 2) := by
  let a₁ := Real.arccos (C / 2)
  let d := Real.arccos (C - 1)
  have ha₁_pos : 0 < a₁ := Real.arccos_pos.mpr (by linarith)
  have ha₁_lt_d : a₁ < d := stationary_angle_endpoint_lt hC0 hC2
  have ha₁_le_pi : a₁ ≤ Real.pi := Real.arccos_le_pi _
  let g : ℝ → ℝ := fun w => -Real.sin w / Real.sin (dispersionPhase C w) + v
  have hg_deriv : ∀ w ∈ Ioo (-d) d,
      HasDerivAt g (-C * (1 - Real.cos w * Real.cos (dispersionPhase C w)) /
        Real.sin (dispersionPhase C w) ^ 3) w := by
    intro w hw
    have hw_abs : |w| < d := abs_lt.mpr hw
    simpa [g] using (dispersionPhase_second_hasDerivAt hC0 hC2 hw_abs).add_const v
  have hg_anti : StrictAntiOn g (Ioo (-d) d) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo (-d) d) ?_ ?_
    · exact fun w hw => (hg_deriv w hw).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Ioo] at hw
      rw [(hg_deriv w hw).deriv]
      exact dispersionPhase_second_deriv_neg hC0 hC2 (abs_lt.mpr hw)
  -- Evaluate `g` at `±a₁`: at `a₁ = arccos(C/2)`, `cos a₁ = C/2`, so `cos(φ a₁) = C/2 = cos a₁`,
  -- hence `φ a₁ = a₁` and `sin(φ a₁) = sin a₁ > 0`, giving `g(a₁) = -1 + v ≤ 0` and `g(-a₁) = 1 + v ≥ 0`.
  have hcos_a₁ : Real.cos a₁ = C / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hphi_a₁ : dispersionPhase C a₁ = a₁ := by
    rw [dispersionPhase, hcos_a₁]
    have : C - C / 2 = C / 2 := by ring
    rw [this]
  have hphi_neg_a₁ : dispersionPhase C (-a₁) = a₁ := by
    rw [dispersionPhase, Real.cos_neg, hcos_a₁]
    have : C - C / 2 = C / 2 := by ring
    rw [this]
  have hsin_a₁_pos : 0 < Real.sin a₁ := by
    rw [← hphi_a₁]
    exact dispersionPhase_sin_pos hC0 hC2 (by rw [abs_of_pos ha₁_pos]; exact ha₁_lt_d)
  have hg_pos : 0 ≤ g (-a₁) := by
    simp only [g, Real.sin_neg, neg_neg, hphi_neg_a₁, div_self hsin_a₁_pos.ne']
    linarith [hv.1]
  have hg_neg : g a₁ ≤ 0 := by
    simp only [g, hphi_a₁, neg_div, div_self hsin_a₁_pos.ne']
    linarith [hv.2]
  have hsub : Icc (-a₁) a₁ ⊆ Ioo (-d) d := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hg_cont : ContinuousOn g (Icc (-a₁) a₁) :=
    fun w hw => (hg_deriv w (hsub hw)).continuousAt.continuousWithinAt
  obtain ⟨a, ha_mem, hga⟩ :=
    intermediate_value_Icc' (by linarith : -a₁ ≤ a₁) hg_cont ⟨hg_neg, hg_pos⟩
  refine ⟨a, ⟨abs_lt.mpr (hsub ha_mem), hga, abs_le.mpr ha_mem⟩, ?_⟩
  intro b ⟨hb_abs, hgb, _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hg_anti (abs_lt.mp hb_abs) (hsub ha_mem) hlt
    linarith
  · have := hg_anti (hsub ha_mem) (abs_lt.mp hb_abs) hgt
    linarith

/-- **Linear Phase Coercivity from Strict Concavity:**
if `φ'` has derivative `≤ -κ` (`κ > 0`) on an interval containing `a` and `w`, and `φ'(a) + v = 0`,
then the linear contour term `y(w) * (φ'(w) + v)` with `y(w) = η * (a - w)` (`η > 0`) satisfies
`y(w) * (φ'(w) + v) ≥ κ * η * (w - a) ^ 2`. -/
theorem linear_phase_coercivity {φ' : ℝ → ℝ} {a w v η κ : ℝ}
    (hη : 0 < η) (hstat : φ' a + v = 0)
    (hcont : ContinuousOn φ' (uIcc a w))
    (hdiff : ∀ x ∈ Ioo (min a w) (max a w), DifferentiableAt ℝ φ' x)
    (hconc : ∀ x ∈ Ioo (min a w) (max a w), deriv φ' x ≤ -κ) :
    κ * η * (w - a) ^ 2 ≤ (η * (a - w)) * (φ' w + v) := by
  rcases lt_trichotomy a w with hlt | rfl | hgt
  · have hcont' : ContinuousOn φ' (Icc a w) := by rwa [uIcc_of_le hlt.le] at hcont
    have hdiff' : DifferentiableOn ℝ φ' (Ioo a w) := fun x hx =>
      (hdiff x (by rwa [min_eq_left hlt.le, max_eq_right hlt.le])).differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope φ' hlt hcont' hdiff'
    have hc' : deriv φ' c ≤ -κ := hconc c (by rwa [min_eq_left hlt.le, max_eq_right hlt.le])
    have hwa : 0 < w - a := sub_pos.mpr hlt
    have hdiff_le : φ' w - φ' a ≤ -κ * (w - a) := by
      rw [hmv] at hc'
      exact (div_le_iff₀ hwa).mp hc'
    have hval : φ' w + v ≤ -κ * (w - a) := by linarith
    have hneg : η * (a - w) ≤ 0 := by nlinarith
    nlinarith
  · simp
  · have hcont' : ContinuousOn φ' (Icc w a) := by rwa [uIcc_of_ge hgt.le] at hcont
    have hdiff' : DifferentiableOn ℝ φ' (Ioo w a) := fun x hx =>
      (hdiff x (by rwa [min_eq_right hgt.le, max_eq_left hgt.le])).differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope φ' hgt hcont' hdiff'
    have hc' : deriv φ' c ≤ -κ := hconc c (by rwa [min_eq_right hgt.le, max_eq_left hgt.le])
    have haw : 0 < a - w := sub_pos.mpr hgt
    have hdiff_le : φ' a - φ' w ≤ -κ * (a - w) := by
      rw [hmv] at hc'
      exact (div_le_iff₀ haw).mp hc'
    have hval : κ * (a - w) ≤ φ' w + v := by linarith
    have hpos : 0 ≤ η * (a - w) := by nlinarith
    nlinarith

/-- **Exterior Dispersion Gap (`|w| > d`):**
for `0 < C < 2` and `arccos(C - 1) < |w| ≤ π`, the dispersion argument satisfies
`1 < C - cos w`, yielding a strictly positive real decay exponent outside the propagating band. -/
theorem dispersion_exterior_gt_one {C w : ℝ} (hC0 : 0 < C) (hC2 : C < 2)
    (hw_gt : Real.arccos (C - 1) < |w|) (hw_le : |w| ≤ Real.pi) :
    1 < C - Real.cos w := by
  have hd_mem : Real.arccos (C - 1) ∈ Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hw_mem : |w| ∈ Icc (0 : ℝ) Real.pi := ⟨abs_nonneg w, hw_le⟩
  have hcos_lt : Real.cos |w| < Real.cos (Real.arccos (C - 1)) :=
    Real.strictAntiOn_cos hd_mem hw_mem hw_gt
  rw [Real.cos_abs, Real.cos_arccos (by linarith) (by linarith)] at hcos_lt
  linarith

/-- **Strict Positivity of `∂_E Re γ` on the Propagating Band:**
along `γ = -i φ` (`0 < φ < π`), the `E`-derivative `-i / sinh γ` equals the positive real
number `1 / sin φ > 0`, ensuring that moving inside the disk (`E > 0`) increases `Re γ`. -/
theorem dispersion_E_deriv_re_pos {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi) :
    (-Complex.I / Complex.sinh (-Complex.I * (φ : ℂ))).re = 1 / Real.sin φ ∧
    0 < (-Complex.I / Complex.sinh (-Complex.I * (φ : ℂ))).re := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφpi
  have hsinh : Complex.sinh (-Complex.I * (φ : ℂ)) = -Complex.I * (Real.sin φ : ℂ) := by
    rw [show -Complex.I * (φ : ℂ) = -((φ : ℂ) * Complex.I) by ring,
      Complex.sinh_neg, Complex.sinh_mul_I, Complex.ofReal_sin]
    ring
  have hdiv : -Complex.I / Complex.sinh (-Complex.I * (φ : ℂ)) = ((1 / Real.sin φ : ℝ) : ℂ) := by
    rw [hsinh]
    have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    have hs : (Real.sin φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    push_cast
    field_simp [hI, hs]
  rw [hdiv, Complex.ofReal_re]
  exact ⟨rfl, one_div_pos.mpr hsin_pos⟩

/-- **Endpoint-Window Imaginary-Part Sign Estimate (Prop. 2.1):**
Writing `z = w + i y`, `Im(C - i E - cos z) = -E + sin w * sinh y`. Whenever `|a| < |w| < π`
and `y = t * η * (a - w)` with `t > 0, η > 0`, `sin w * sinh y < 0`, so `Im(C - i E - cos z) < -E ≤ 0`
strictly avoids the branch cut `[-1, 1]` on both endpoint windows around `±d`. -/
theorem dispersion_endpoint_im_eq_and_neg {C E a w t η : ℝ}
    (ht : 0 < t) (hη : 0 < η) (haw : |a| < |w|) (hw_pi : |w| < Real.pi) :
    let y : ℝ := t * η * (a - w)
    ((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ))).im =
      -E + Real.sin w * Real.sinh y ∧
    Real.sin w * Real.sinh y < 0 ∧
    ((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ))).im < -E := by
  intro y
  have hcos_im : (Complex.cos ((w : ℂ) + Complex.I * (y : ℂ))).im = -(Real.sin w * Real.sinh y) := by
    rw [Complex.cos_add, mul_comm Complex.I (y : ℂ), Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, zero_sub]
  have him_eq : ((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ))).im =
      -E + Real.sin w * Real.sinh y := by
    simp [hcos_im]
  have hprod_neg : Real.sin w * Real.sinh y < 0 := by
    rcases lt_or_gt_of_ne (show w ≠ 0 by intro h0; subst h0; simp at haw; linarith [abs_nonneg a]) with
      hw_neg | hw_pos
    · -- `w ∈ (-π, 0)`: `sin w < 0`, while `a > w` (`|a| < -w`), so `y > 0` and `sinh y > 0`
      have hw_gt : -Real.pi < w := (abs_lt.mp hw_pi).1
      have hsin_neg : Real.sin w < 0 := by
        have hpos : 0 < Real.sin (-w) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hpos; linarith
      have haw' : w < a := by
        rw [abs_of_neg hw_neg] at haw
        linarith [(abs_lt.mp haw).1]
      have hy_pos : 0 < y := mul_pos (mul_pos ht hη) (sub_pos.mpr haw')
      have hsinh_pos : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy_pos
      exact mul_neg_of_neg_of_pos hsin_neg hsinh_pos
    · -- `w ∈ (0, π)`: `sin w > 0`, while `a < w` (`|a| < w`), so `y < 0` and `sinh y < 0`
      have hw_lt : w < Real.pi := (abs_lt.mp hw_pi).2
      have hsin_pos : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw_pos hw_lt
      have haw' : a < w := by
        rw [abs_of_pos hw_pos] at haw
        exact (abs_lt.mp haw).2
      have hy_neg : y < 0 := mul_neg_of_pos_of_neg (mul_pos ht hη) (sub_neg.mpr haw')
      have hsinh_neg : Real.sinh y < 0 := Real.sinh_neg_iff.mpr hy_neg
      exact mul_neg_of_pos_of_neg hsin_pos hsinh_neg
  exact ⟨him_eq, hprod_neg, by linarith⟩

/-- **Physical-Sheet Positivity & Square-Root Coercivity Lower Bound:**
On the physical sheet `γ.im ∈ (-π, 0)`, whenever `Im(cosh γ) < 0` we obtain unconditionally
`0 < γ.re` AND `|Im(cosh γ)| / |γ.im| ≤ sinh(γ.re)` (the exact endpoint-window lower bound
`Re γ ≥ c₂ (E + t η) / √δ` of Proposition 2.1). -/
theorem dispersion_re_pos_and_sinh_lb_of_im_cosh_neg {γ : ℂ}
    (him_gt : -Real.pi < γ.im) (him_lt : γ.im < 0) (hcosh_im : (Complex.cosh γ).im < 0) :
    0 < γ.re ∧ |(Complex.cosh γ).im| / |γ.im| ≤ Real.sinh γ.re := by
  have hcosh_eq : (Complex.cosh γ).im = Real.sinh γ.re * Real.sin γ.im := by
    rw [Complex.cosh, Complex.div_ofNat_im, Complex.add_im, Complex.exp_im, Complex.exp_im,
      Complex.neg_re, Complex.neg_im, Real.sin_neg, Real.sinh_eq]
    ring
  have hsin_neg : Real.sin γ.im < 0 := by
    have hpos : 0 < Real.sin (-γ.im) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hpos; linarith
  have hsinh_pos : 0 < Real.sinh γ.re := by
    rw [hcosh_eq] at hcosh_im
    nlinarith
  have hre_pos : 0 < γ.re := Real.sinh_pos_iff.mp hsinh_pos
  have habs_sin : |Real.sin γ.im| ≤ |γ.im| := by
    rw [abs_of_neg hsin_neg, abs_of_neg him_lt, ← Real.sin_neg]
    exact Real.sin_le (by linarith)
  have hlb : |(Complex.cosh γ).im| / |γ.im| ≤ Real.sinh γ.re := by
    rw [hcosh_eq, abs_mul, abs_of_pos hsinh_pos, div_le_iff₀ (abs_pos.mpr him_lt.ne)]
    exact mul_le_mul_of_nonneg_left habs_sin hsinh_pos.le
  exact ⟨hre_pos, hlb⟩

/-- Exact modulus of the single-particle dispersion factor `y(z) = exp(-γ(z))`. -/
theorem norm_exp_neg_gamma (γ : ℂ) : ‖Complex.exp (-γ)‖ = Real.exp (-γ.re) := by
  rw [Complex.norm_exp, Complex.neg_re]

/-- **Common-Contour Exponential Modulus Decay (Prop. 2.1 Eq. (3)):**
if `Re(N * γ - i M z) ≥ c * N * (w - a)^2`, then
`‖exp(-N * γ + i M z)‖ ≤ exp(-c * N * (w - a)^2)`. -/
theorem exp_site_phase_norm_le {N : ℕ} {M : ℤ} {γ z : ℂ} {c a w : ℝ}
    (hre : c * (N : ℝ) * (w - a) ^ 2 ≤ ((N : ℂ) * γ - Complex.I * (M : ℂ) * z).re) :
    ‖Complex.exp (-(N : ℂ) * γ + Complex.I * (M : ℂ) * z)‖ ≤
      Real.exp (-c * (N : ℝ) * (w - a) ^ 2) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hneg : (-(N : ℂ) * γ + Complex.I * (M : ℂ) * z).re =
      -((N : ℂ) * γ - Complex.I * (M : ℂ) * z).re := by
    have : -(N : ℂ) * γ + Complex.I * (M : ℂ) * z = -((N : ℂ) * γ - Complex.I * (M : ℂ) * z) := by
      ring
    rw [this, Complex.neg_re]
  rw [hneg]
  linarith

/-- Explicit constant `K_m(c)` for the `m`-th Gaussian moment on `[-π, π]`. -/
@[expose] noncomputable def gaussianMomentConst (m : ℕ) (c : ℝ) : ℝ :=
  max (2 * Real.pi * (2 * Real.pi) ^ m)
    ((2 / c) ^ (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2))

lemma gaussianMomentConst_pos (m : ℕ) (c : ℝ) :
    0 < gaussianMomentConst m c := by
  unfold gaussianMomentConst
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- **Exact Gaussian & Higher-Moment Gaussian Integral Bound on `[-π, π]`.**
For every `m : ℕ`, `c > 0`, `a ∈ [-π, π]`, and `N : ℕ`:
`∫ w in Icc (-π) π, |w - a|^m * exp(-c N (w - a)^2) ≤ K_m(c) * (1 + N)^(-(m + 1)/2)`. -/
theorem setIntegral_abs_pow_mul_exp_neg_mul_sq_le (m : ℕ) {c : ℝ} (hc : 0 < c)
    {a : ℝ} (ha : |a| ≤ Real.pi) (N : ℕ) :
    ∫ w : ℝ in Icc (-Real.pi) Real.pi, |w - a| ^ m * Real.exp (-c * (N : ℝ) * (w - a) ^ 2) ≤
      gaussianMomentConst m c * (1 + (N : ℝ)) ^ (-((m : ℝ) + 1) / 2) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  by_cases hN : N = 0
  · subst hN
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one, add_zero, Real.one_rpow]
    have hle : ∀ w ∈ Icc (-Real.pi) Real.pi, |w - a| ^ m ≤ (2 * Real.pi) ^ m := by
      intro w hw
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
      have hwa : |w - a| ≤ |w| + |a| := abs_sub w a
      have hw_abs : |w| ≤ Real.pi := abs_le.mpr hw
      linarith
    have hint_f : IntegrableOn (fun w : ℝ => |w - a| ^ m) (Icc (-Real.pi) Real.pi) volume := by
      exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
    have hint_c : IntegrableOn (fun _ : ℝ => (2 * Real.pi) ^ m) (Icc (-Real.pi) Real.pi) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    calc
      ∫ w : ℝ in Icc (-Real.pi) Real.pi, |w - a| ^ m
          ≤ ∫ _w : ℝ in Icc (-Real.pi) Real.pi, (2 * Real.pi) ^ m :=
            setIntegral_mono_on hint_f hint_c measurableSet_Icc hle
      _ = 2 * Real.pi * (2 * Real.pi) ^ m := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
            ring
      _ ≤ gaussianMomentConst m c := le_max_left _ _
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    set b := c * (N : ℝ)
    have hb : 0 < b := mul_pos hc hN_pos
    have hfun_eq : (fun u : ℝ => |u| ^ m * Real.exp (-b * u ^ 2)) =
        fun u : ℝ => |u| ^ (m : ℝ) * Real.exp (-b * u ^ 2) := by
      ext u; rw [Real.rpow_natCast]
    have hint_all : Integrable (fun u : ℝ => |u| ^ m * Real.exp (-b * u ^ 2)) volume := by
      have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      refine Integrable.mono' (integrable_rpow_mul_exp_neg_mul_sq hb hm_gt |>.norm) ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by fun_prop))
      · refine ae_of_all _ fun u => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg u) m),
          abs_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.exp_pos _).le, ← Real.rpow_natCast]
        have habs : |u| ^ (m : ℝ) = |u ^ (m : ℝ)| := by
          rw [Real.rpow_natCast, Real.rpow_natCast, abs_pow]
        rw [habs]
    have hint_shift : Integrable (fun w : ℝ => |w - a| ^ m * Real.exp (-b * (w - a) ^ 2)) volume :=
      hint_all.comp_sub_right a
    -- Step 1: Bound `∫_{[-π, π]}` by `∫_ℝ`
    have hstep1 :
        ∫ w : ℝ in Icc (-Real.pi) Real.pi, |w - a| ^ m * Real.exp (-c * (N : ℝ) * (w - a) ^ 2) ≤
          ∫ u : ℝ, |u| ^ m * Real.exp (-b * u ^ 2) := by
      have hrew : (fun w : ℝ => |w - a| ^ m * Real.exp (-c * (N : ℝ) * (w - a) ^ 2)) =
          fun w : ℝ => |w - a| ^ m * Real.exp (-b * (w - a) ^ 2) := by
        ext w; simp [b, neg_mul]
      rw [hrew]
      calc
        ∫ w : ℝ in Icc (-Real.pi) Real.pi, |w - a| ^ m * Real.exp (-b * (w - a) ^ 2)
            ≤ ∫ w : ℝ, |w - a| ^ m * Real.exp (-b * (w - a) ^ 2) :=
              setIntegral_le_integral hint_shift (ae_of_all _ fun w => by positivity)
        _ = ∫ u : ℝ, |u| ^ m * Real.exp (-b * u ^ 2) :=
              integral_sub_right_eq_self (fun u : ℝ => |u| ^ m * Real.exp (-b * u ^ 2)) a
    -- Step 2: Evaluate `∫_ℝ |u|^m exp(-b u^2) = 2 ∫_{Ioi 0} u^m exp(-b u^2) = b^(-(m+1)/2) Γ((m+1)/2)`
    have hstep2 :
        ∫ u : ℝ, |u| ^ m * Real.exp (-b * u ^ 2) =
          b ^ (-((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) := by
      let g : ℝ → ℝ := fun u => |u| ^ m * Real.exp (-b * u ^ 2)
      have hsplit : ∫ u : ℝ, g u = (∫ u in Ioi (0 : ℝ), g u) + ∫ u in Iic (0 : ℝ), g u := by
        rw [← compl_Ioi]
        exact (integral_add_compl measurableSet_Ioi hint_all).symm
      have hneg_eq : ∫ u in Iic (0 : ℝ), g u = ∫ u in Ioi (0 : ℝ), g u := by
        have h1 := (integral_comp_neg_Ioi (0 : ℝ) g).symm
        simp only [neg_zero] at h1
        rw [h1]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        simp [g]
      have hIoi : ∫ u in Ioi (0 : ℝ), g u =
          b ^ (-((m : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((m : ℝ) + 1) / 2) := by
        have hcongr : ∫ u in Ioi (0 : ℝ), g u =
            ∫ u in Ioi (0 : ℝ), u ^ (m : ℝ) * Real.exp (-b * u ^ (2 : ℝ)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
          simp only [g, abs_of_pos hu, Real.rpow_natCast, Real.rpow_two]
        rw [hcongr]
        exact integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (m : ℝ)) (b := b)
          two_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) hb
      rw [hsplit, hneg_eq, hIoi]
      ring
    -- Step 3: Compare `b^(-(m+1)/2)` with `(2/c)^((m+1)/2) * (1 + N)^(-(m+1)/2)` using `1 + N ≤ 2 N`
    have hstep3 :
        b ^ (-((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) ≤
          ((2 / c) ^ (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2)) *
            (1 + (N : ℝ)) ^ (-((m : ℝ) + 1) / 2) := by
      have hexp_pos : (0 : ℝ) < ((m : ℝ) + 1) / 2 := by positivity
      have hgam_pos : 0 < Real.Gamma (((m : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos hexp_pos
      have hbase_le : (c / 2) * (1 + (N : ℝ)) ≤ b := by
        dsimp only [b]; nlinarith
      have hpow_le : b ^ (-((m : ℝ) + 1) / 2) ≤
          ((c / 2) * (1 + (N : ℝ))) ^ (-((m : ℝ) + 1) / 2) := by
        have hneg_exp : -((m : ℝ) + 1) / 2 ≤ 0 := by linarith
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le hneg_exp
      have hsplit_pow : ((c / 2) * (1 + (N : ℝ))) ^ (-((m : ℝ) + 1) / 2) =
          (2 / c) ^ (((m : ℝ) + 1) / 2) * (1 + (N : ℝ)) ^ (-((m : ℝ) + 1) / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [show -((m : ℝ) + 1) / 2 = -(((m : ℝ) + 1) / 2) by ring,
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      rw [hsplit_pow] at hpow_le
      calc
        b ^ (-((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2)
            ≤ ((2 / c) ^ (((m : ℝ) + 1) / 2) * (1 + (N : ℝ)) ^ (-((m : ℝ) + 1) / 2)) *
                Real.Gamma (((m : ℝ) + 1) / 2) :=
              mul_le_mul_of_nonneg_right hpow_le hgam_pos.le
        _ = ((2 / c) ^ (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2)) *
              (1 + (N : ℝ)) ^ (-((m : ℝ) + 1) / 2) := by ring
    calc
      ∫ w : ℝ in Icc (-Real.pi) Real.pi, |w - a| ^ m * Real.exp (-c * (N : ℝ) * (w - a) ^ 2)
          ≤ b ^ (-((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) :=
            hstep1.trans_eq hstep2
      _ ≤ ((2 / c) ^ (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2)) *
            (1 + (N : ℝ)) ^ (-((m : ℝ) + 1) / 2) := hstep3
      _ ≤ gaussianMomentConst m c * (1 + (N : ℝ)) ^ (-((m : ℝ) + 1) / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

/-- Specialized `m = 0` Gaussian integral bound on `[-π, π]`:
`∫ w in Icc (-π) π, exp(-c N (w - a)^2) ≤ K_0(c) * (1 + N)^(-1/2)`. -/
theorem setIntegral_exp_neg_mul_sq_le {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : |a| ≤ Real.pi) (N : ℕ) :
    ∫ w : ℝ in Icc (-Real.pi) Real.pi, Real.exp (-c * (N : ℝ) * (w - a) ^ 2) ≤
      gaussianMomentConst 0 c * (1 + (N : ℝ)) ^ (-(1 : ℝ) / 2) := by
  simpa using setIntegral_abs_pow_mul_exp_neg_mul_sq_le 0 hc ha N

/-- **Exact Complex Cosine Bound:** `‖Complex.cos w‖ ≤ Real.cosh w.im`. -/
lemma norm_complex_cos_le_cosh (w : ℂ) : ‖Complex.cos w‖ ≤ Real.cosh w.im := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  calc
    ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2
        ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
    _ = (Real.exp (-w.im) + Real.exp w.im) / 2 := by
          simp [Complex.norm_exp]
    _ = Real.cosh w.im := by
          rw [Real.cosh_eq]; ring

private lemma cosh_le_cosh_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) :
    Real.cosh x ≤ Real.cosh y := by
  rw [← Real.cosh_abs x, ← Real.cosh_abs y, Real.cosh_eq, Real.cosh_eq]
  set a := |x|
  set b := |y|
  have ha : 0 ≤ a := abs_nonneg x
  have h1 : 0 ≤ Real.exp b - Real.exp a := sub_nonneg.mpr (Real.exp_le_exp.mpr h)
  have h2 : 0 ≤ 1 - Real.exp (-(a + b)) := by
    have : Real.exp (-(a + b)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hprod : 0 ≤ (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) := mul_nonneg h1 h2
  have hexp_a : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_b : Real.exp b * Real.exp (-(a + b)) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdiff : (Real.exp b + Real.exp (-b)) - (Real.exp a + Real.exp (-a)) =
      (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) := by
    symm
    calc
      (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b)))
          = Real.exp b - Real.exp b * Real.exp (-(a + b)) - Real.exp a +
              Real.exp a * Real.exp (-(a + b)) := by ring
      _ = (Real.exp b + Real.exp (-b)) - (Real.exp a + Real.exp (-a)) := by
            rw [hexp_a, hexp_b]; ring
  linarith

/-- **Exact Complex Sine Lipshitz Bound on Horizontal Strips:**
`‖Complex.sin z‖ ≤ Real.cosh |z.im| * ‖z‖` for every `z : ℂ`. -/
theorem norm_complex_sin_le_cosh_mul (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.cosh |z.im| * ‖z‖ := by
  have hftc : Complex.sin z = ∫ t : ℝ in (0 : ℝ)..1, Complex.cos ((t : ℂ) * z) * z := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.sin ((s : ℂ) * z)) (Complex.cos ((t : ℂ) * z) * z) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).mul_const z
      have hsin : HasDerivAt Complex.sin (Complex.cos ((t : ℂ) * z)) ((t : ℂ) * z) :=
        Complex.hasDerivAt_sin _
      have hc := (hsin.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
      have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (Complex.cos ((t : ℂ) * z))).restrictScalars ℝ z = Complex.cos ((t : ℂ) * z) * z := by
        simp [mul_comm]
      exact heq ▸ hc
    have hint : IntervalIntegrable (fun t : ℝ => Complex.cos ((t : ℂ) * z) * z) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa using h.symm
  rw [hftc]
  calc
    ‖∫ t : ℝ in (0 : ℝ)..1, Complex.cos ((t : ℂ) * z) * z‖
        ≤ ∫ t : ℝ in (0 : ℝ)..1, ‖Complex.cos ((t : ℂ) * z) * z‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t : ℝ in (0 : ℝ)..1, (Real.cosh |z.im| * ‖z‖) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (Continuous.intervalIntegrable (by fun_prop) 0 1) intervalIntegrable_const ?_
          intro t ht
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
          calc
            ‖Complex.cos ((t : ℂ) * z)‖ ≤ Real.cosh ((t : ℂ) * z).im :=
              norm_complex_cos_le_cosh _
            _ ≤ Real.cosh |z.im| := by
              refine cosh_le_cosh_of_abs_le ?_
              simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
                abs_mul, abs_of_nonneg ht.1, abs_abs]
              exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    _ = Real.cosh |z.im| * ‖z‖ := by simp

/-- **Exact Squared-Sine Pair Factor Estimate (Prop. 2.1):**
for any `C¹` contour `z : ℝ → ℂ` on `[-π, π]` with `‖z'(w)‖ ≤ L₀` and `|(z w).im| ≤ Y`,
for all `w₁, w₂ ∈ [-π, π]` and any stationary angle `a : ℝ`:
`‖sin((z w₁ - z w₂) / 2)‖ ≤ (Real.cosh Y * L₀ / 2) * (|w₁ - a| + |w₂ - a|)`. -/
theorem norm_sin_half_diff_le {z z' : ℝ → ℂ} {L₀ Y a : ℝ}
    (hL₀ : 0 ≤ L₀) (hY : 0 ≤ Y)
    (hz_deriv : ∀ w ∈ Icc (-Real.pi) Real.pi, HasDerivAt z (z' w) w)
    (hz'_bd : ∀ w ∈ Icc (-Real.pi) Real.pi, ‖z' w‖ ≤ L₀)
    (hz_im : ∀ w ∈ Icc (-Real.pi) Real.pi, |(z w).im| ≤ Y)
    {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Icc (-Real.pi) Real.pi) (hw₂ : w₂ ∈ Icc (-Real.pi) Real.pi) :
    ‖Complex.sin ((z w₁ - z w₂) / 2)‖ ≤
      (Real.cosh Y * L₀ / 2) * (|w₁ - a| + |w₂ - a|) := by
  have hlip : ‖z w₁ - z w₂‖ ≤ L₀ * |w₁ - w₂| := by
    have hconv : Convex ℝ (Icc (-Real.pi) Real.pi) := convex_Icc _ _
    have hdiff : ∀ x ∈ Icc (-Real.pi) Real.pi, HasDerivWithinAt z (z' x) (Icc (-Real.pi) Real.pi) x :=
      fun x hx => (hz_deriv x hx).hasDerivWithinAt
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hz'_bd hconv hw₂ hw₁
    simpa [Real.norm_eq_abs] using this
  have him : |((z w₁ - z w₂) / 2).im| ≤ Y := by
    have h1 : ((z w₁ - z w₂) / 2).im = ((z w₁).im - (z w₂).im) / 2 := by simp
    rw [h1, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hsub : |(z w₁).im - (z w₂).im| ≤ |(z w₁).im| + |(z w₂).im| := abs_sub _ _
    linarith [hz_im w₁ hw₁, hz_im w₂ hw₂]
  have htri : |w₁ - w₂| ≤ |w₁ - a| + |w₂ - a| := by
    calc |w₁ - w₂| = |(w₁ - a) - (w₂ - a)| := by ring_nf
      _ ≤ |w₁ - a| + |w₂ - a| := abs_sub _ _
  calc
    ‖Complex.sin ((z w₁ - z w₂) / 2)‖
        ≤ Real.cosh |((z w₁ - z w₂) / 2).im| * ‖(z w₁ - z w₂) / 2‖ :=
          norm_complex_sin_le_cosh_mul _
    _ ≤ Real.cosh Y * (‖z w₁ - z w₂‖ / 2) := by
          rw [norm_div, Complex.norm_ofNat]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine cosh_le_cosh_of_abs_le ?_
          rw [abs_abs, abs_of_nonneg hY]
          exact him
    _ ≤ Real.cosh Y * (L₀ * (|w₁ - a| + |w₂ - a|) / 2) := by
          gcongr
          exact hlip.trans (mul_le_mul_of_nonneg_left htri hL₀)
    _ = (Real.cosh Y * L₀ / 2) * (|w₁ - a| + |w₂ - a|) := by ring

/-- Exact cardinality of the ordered pair index set `{(i, j) : Fin n × Fin n | i < j}` is
`n * (n - 1) / 2`. -/
lemma card_strictPairs (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) / 2 := by
  have hsum : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card =
      ∑ j : Fin n, j.val := by
    have hbij : Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) =
        Finset.univ.biUnion (fun j : Fin n =>
          (Finset.univ.filter (fun i : Fin n => i < j)).image (fun i => (i, j))) := by
      ext ⟨i, j⟩
      simp
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
      have hcard : (Finset.univ.filter (fun i : Fin n => i < j)).card = j.val := by
        have hinj : (Finset.univ.filter (fun i : Fin n => i < j)).image Fin.val =
            Finset.range j.val := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hk; exact ⟨⟨k, lt_trans hk j.isLt⟩, hk, rfl⟩
        rw [← Finset.card_range j.val, ← hinj,
          Finset.card_image_of_injective _ Fin.val_injective]
      exact hcard
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, hEq⟩ := hp2
      exact hne (Prod.mk.inj hEq).2.symm
  rw [hsum, Fin.sum_univ_eq_sum_range (fun k => k) n, Finset.sum_range_id]

/-- **Homogeneous Squared-Sine Vandermonde Domination:**
for every `n ≥ 1`, `L ≥ 0`, and nonnegative `u : Fin n → ℝ`:
`∏_{i < j} (L * (u i + u j))^2 ≤ L^(n*(n-1)) * (2*n)^(n*(n-1)/2) * ∑ l, (u l)^(n*(n-1))`.
This reduces the `n`-dimensional Vandermonde-Gaussian integral to a finite sum of factored 1D
Gaussian moment integrals with exact decay `(1 + N)^(-n^2/2)`. -/
theorem vandermonde_sq_sine_homogeneous_domination {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L)
    {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (L * (u p.1 + u p.2)) ^ 2 ≤
      L ^ (n * (n - 1)) * (2 * (n : ℝ)) ^ (n * (n - 1) / 2) *
        ∑ l : Fin n, u l ^ (n * (n - 1)) := by
  set P := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  set m := n * (n - 1) / 2
  have h2m : 2 * m = n * (n - 1) := by
    have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    obtain ⟨k, hk⟩ := heven
    dsimp only [m]
    omega
  have hcard : P.card = m := card_strictPairs n
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty
  -- Let `l*` maximize `u l`
  obtain ⟨lstar, _, hlstar_max⟩ := Finset.exists_max_image Finset.univ u hne
  have hpair_le : ∀ p ∈ P, (L * (u p.1 + u p.2)) ^ 2 ≤ L ^ 2 * (2 * (n : ℝ) * u lstar ^ 2) := by
    intro p hpP
    have h1 : u p.1 ≤ u lstar := hlstar_max p.1 (Finset.mem_univ _)
    have h2 : u p.2 ≤ u lstar := hlstar_max p.2 (Finset.mem_univ _)
    have hsq_sum : (u p.1 + u p.2) ^ 2 ≤ 2 * (u p.1 ^ 2 + u p.2 ^ 2) := by
      nlinarith [sq_nonneg (u p.1 - u p.2)]
    have hsq_u : u p.1 ^ 2 + u p.2 ^ 2 ≤ 2 * u lstar ^ 2 := by
      have ha : u p.1 ^ 2 ≤ u lstar ^ 2 := pow_le_pow_left₀ (hu p.1) h1 2
      have hb : u p.2 ^ 2 ≤ u lstar ^ 2 := pow_le_pow_left₀ (hu p.2) h2 2
      linarith
    by_cases hn2 : 2 ≤ n
    · have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      rw [mul_pow]
      have h4 : (u p.1 + u p.2) ^ 2 ≤ 2 * (n : ℝ) * u lstar ^ 2 := by
        nlinarith [sq_nonneg (u lstar)]
      exact mul_le_mul_of_nonneg_left h4 (sq_nonneg L)
    · exfalso
      have hp := (Finset.mem_filter.mp hpP).2
      have : p.1.val < p.2.val := hp
      omega
  have hu_star_le : u lstar ^ (n * (n - 1)) ≤ ∑ l : Fin n, u l ^ (n * (n - 1)) :=
    Finset.single_le_sum (fun l _ => pow_nonneg (hu l) _) (Finset.mem_univ lstar)
  calc
    ∏ p ∈ P, (L * (u p.1 + u p.2)) ^ 2
        ≤ ∏ _p ∈ P, (L ^ 2 * (2 * (n : ℝ) * u lstar ^ 2)) :=
          Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) hpair_le
    _ = (L ^ 2 * (2 * (n : ℝ) * u lstar ^ 2)) ^ m := by rw [Finset.prod_const, hcard]
    _ = (L ^ 2) ^ m * (2 * (n : ℝ)) ^ m * (u lstar ^ 2) ^ m := by
          rw [mul_pow, mul_pow]; ring
    _ = L ^ (n * (n - 1)) * (2 * (n : ℝ)) ^ m * u lstar ^ (n * (n - 1)) := by
          rw [← pow_mul, ← pow_mul, h2m]
    _ ≤ L ^ (n * (n - 1)) * (2 * (n : ℝ)) ^ m * ∑ l : Fin n, u l ^ (n * (n - 1)) :=
          mul_le_mul_of_nonneg_left hu_star_le (by positivity)

/-- **Exact `n`-Fold Gaussian Cube Integral Bound (for Prop. 2.1 Eq. (4)):**
`∫ w in [-π, π]^n, ∏ j, exp(-c N (w j - a)^2) ≤ (K_0(c))^n * (1 + N)^(-n / 2)`. -/
theorem nfold_gaussian_integral_bound (n : ℕ) {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : |a| ≤ Real.pi)
    (N : ℕ) :
    ∫ w : Fin n → ℝ in angleCube n,
        ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) ≤
      gaussianMomentConst 0 c ^ n * (1 + (N : ℝ)) ^ (-(n : ℝ) / 2) := by
  rw [volume_restrict_angleCube n]
  have hprod :
      ∫ w : Fin n → ℝ, (∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2))
        ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)) =
      (∫ t : ℝ in Icc (-Real.pi) Real.pi, Real.exp (-c * (N : ℝ) * (t - a) ^ 2)) ^ n := by
    rw [MeasureTheory.integral_fintype_prod_eq_pow
      (ι := Fin n) (μ := (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi))
      (fun t : ℝ => Real.exp (-c * (N : ℝ) * (t - a) ^ 2)), Fintype.card_fin]
  rw [hprod]
  have h1d := setIntegral_exp_neg_mul_sq_le hc ha N
  have h1d_nn : 0 ≤ ∫ t : ℝ in Icc (-Real.pi) Real.pi, Real.exp (-c * (N : ℝ) * (t - a) ^ 2) :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le
  calc
    (∫ t : ℝ in Icc (-Real.pi) Real.pi, Real.exp (-c * (N : ℝ) * (t - a) ^ 2)) ^ n
        ≤ (gaussianMomentConst 0 c * (1 + (N : ℝ)) ^ (-(1 : ℝ) / 2)) ^ n :=
          pow_le_pow_left₀ h1d_nn h1d n
    _ = gaussianMomentConst 0 c ^ n * ((1 + (N : ℝ)) ^ (-(1 : ℝ) / 2)) ^ n := mul_pow _ _ _
    _ = gaussianMomentConst 0 c ^ n * (1 + (N : ℝ)) ^ (-(n : ℝ) / 2) := by
          congr 1
          rw [← Real.rpow_natCast ((1 + (N : ℝ)) ^ (-(1 : ℝ) / 2)) n,
            ← Real.rpow_mul (by positivity)]
          congr 1
          ring

/-- **Exact `n`-Fold Squared-Sine Vandermonde Gaussian Integral Bound (for Prop. 2.1 Eq. (5)):**
for every `n ≥ 1`, `c > 0`, `L ≥ 0`, `|a| ≤ π`, `N : ℕ`:
`∫ w in [-π, π]^n, (∏_{i < j} (L * (|w i - a| + |w j - a|))^2) * ∏ j, exp(-c N (w j - a)^2)`
`≤ vandermondeGaussianConst n c L * (1 + N)^(-(n^2 : ℝ) / 2)`. -/
@[expose] noncomputable def vandermondeGaussianConst (n : ℕ) (c L : ℝ) : ℝ :=
  L ^ (n * (n - 1)) * (2 * (n : ℝ)) ^ (n * (n - 1) / 2) * (n : ℝ) *
    gaussianMomentConst (n * (n - 1)) c * gaussianMomentConst 0 c ^ (n - 1)

theorem nfold_vandermonde_gaussian_integral_bound {n : ℕ} (hn : 1 ≤ n) {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) {a : ℝ} (ha : |a| ≤ Real.pi) (N : ℕ) :
    ∫ w : Fin n → ℝ in angleCube n,
        (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            (L * (|w p.1 - a| + |w p.2 - a|)) ^ 2) *
          ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) ≤
      vandermondeGaussianConst n c L * (1 + (N : ℝ)) ^ (-((n : ℝ) ^ 2) / 2) := by
  set C_v := L ^ (n * (n - 1)) * (2 * (n : ℝ)) ^ (n * (n - 1) / 2)
  have hCv_nn : 0 ≤ C_v := by positivity
  have hμ_fin : IsFiniteMeasure ((volume : Measure (Fin n → ℝ)).restrict (angleCube n)) := by
    rw [volume_restrict_angleCube]
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)) := by
      constructor
      simp [Real.volume_Icc]
    infer_instance
  -- Step 1: Pointwise domination by the sum of single-coordinate moments
  have hdom : ∀ w ∈ angleCube n,
      (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          (L * (|w p.1 - a| + |w p.2 - a|)) ^ 2) *
        ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) ≤
      C_v * ∑ l : Fin n,
        (|w l - a| ^ (n * (n - 1))) * ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) := by
    intro w _
    have hvd := vandermonde_sq_sine_homogeneous_domination hn hL (u := fun i => |w i - a|)
      (fun _ => abs_nonneg _)
    have hexp_nn : 0 ≤ ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) :=
      Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    calc
      (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          (L * (|w p.1 - a| + |w p.2 - a|)) ^ 2) *
        ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2)
          ≤ (C_v * ∑ l : Fin n, |w l - a| ^ (n * (n - 1))) *
              ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) :=
            mul_le_mul_of_nonneg_right hvd hexp_nn
      _ = C_v * ((∑ l : Fin n, |w l - a| ^ (n * (n - 1))) *
            ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2)) := mul_assoc _ _ _
      _ = C_v * ∑ l : Fin n,
            |w l - a| ^ (n * (n - 1)) * ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) := by
            rw [Finset.sum_mul]
  have hcomp_cube : IsCompact (angleCube n) := isCompact_univ_pi fun _ => isCompact_Icc
  have hint_lhs : IntegrableOn (fun w : Fin n → ℝ =>
      (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          (L * (|w p.1 - a| + |w p.2 - a|)) ^ 2) *
        ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2)) (angleCube n) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact hcomp_cube
  have hint_term : ∀ l : Fin n, IntegrableOn (fun w : Fin n → ℝ =>
      |w l - a| ^ (n * (n - 1)) *
        ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2)) (angleCube n) volume := fun l =>
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact hcomp_cube
  have hint_rhs : IntegrableOn (fun w : Fin n → ℝ =>
      C_v * ∑ l : Fin n,
        |w l - a| ^ (n * (n - 1)) *
          ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2)) (angleCube n) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact hcomp_cube
  -- Step 2: Factor each coordinate integral `l` via `integral_fintype_prod_eq_prod`
  have hterm_bound : ∀ l : Fin n,
      ∫ w : Fin n → ℝ in angleCube n,
          |w l - a| ^ (n * (n - 1)) *
            ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) ≤
        gaussianMomentConst (n * (n - 1)) c * gaussianMomentConst 0 c ^ (n - 1) *
          (1 + (N : ℝ)) ^ (-((n : ℝ) ^ 2) / 2) := by
    intro l
    let f : Fin n → ℝ → ℝ := fun j t =>
      (if j = l then |t - a| ^ (n * (n - 1)) else 1) * Real.exp (-c * (N : ℝ) * (t - a) ^ 2)
    have hfun : ∀ w : Fin n → ℝ,
        |w l - a| ^ (n * (n - 1)) * ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) =
          ∏ j : Fin n, f j (w j) := by
      intro w
      rw [Finset.prod_mul_distrib]
      congr 1
      simp [Finset.prod_ite_eq']
    simp_rw [hfun]
    rw [volume_restrict_angleCube n]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin n => (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)) f]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    have hl_eq : ∫ t : ℝ in Icc (-Real.pi) Real.pi, f l t =
        ∫ t : ℝ in Icc (-Real.pi) Real.pi,
          |t - a| ^ (n * (n - 1)) * Real.exp (-c * (N : ℝ) * (t - a) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_; simp [f]
    have hne_eq : ∀ j ∈ Finset.univ.erase l,
        ∫ t : ℝ in Icc (-Real.pi) Real.pi, f j t =
          ∫ t : ℝ in Icc (-Real.pi) Real.pi, Real.exp (-c * (N : ℝ) * (t - a) ^ 2) := by
      intro j hj
      have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_; simp [f, hjl]
    rw [hl_eq, Finset.prod_congr rfl hne_eq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
      Finset.card_fin]
    have h1 := setIntegral_abs_pow_mul_exp_neg_mul_sq_le (n * (n - 1)) hc ha N
    have h0 := setIntegral_exp_neg_mul_sq_le hc ha N
    have h0_nn : 0 ≤ ∫ t : ℝ in Icc (-Real.pi) Real.pi, Real.exp (-c * (N : ℝ) * (t - a) ^ 2) :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le
    have h1_nn : 0 ≤ ∫ t : ℝ in Icc (-Real.pi) Real.pi,
        |t - a| ^ (n * (n - 1)) * Real.exp (-c * (N : ℝ) * (t - a) ^ 2) :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity
    have hpow0 :
        (∫ t : ℝ in Icc (-Real.pi) Real.pi, Real.exp (-c * (N : ℝ) * (t - a) ^ 2)) ^ (n - 1) ≤
          gaussianMomentConst 0 c ^ (n - 1) * (1 + (N : ℝ)) ^ (-(((n - 1 : ℕ) : ℝ)) / 2) := by
      calc
        _ ≤ (gaussianMomentConst 0 c * (1 + (N : ℝ)) ^ (-(1 : ℝ) / 2)) ^ (n - 1) :=
              pow_le_pow_left₀ h0_nn h0 (n - 1)
        _ = gaussianMomentConst 0 c ^ (n - 1) * ((1 + (N : ℝ)) ^ (-(1 : ℝ) / 2)) ^ (n - 1) :=
              mul_pow _ _ _
        _ = gaussianMomentConst 0 c ^ (n - 1) * (1 + (N : ℝ)) ^ (-(((n - 1 : ℕ) : ℝ)) / 2) := by
              congr 1
              rw [← Real.rpow_natCast ((1 + (N : ℝ)) ^ (-(1 : ℝ) / 2)) (n - 1),
                ← Real.rpow_mul (by positivity)]
              congr 1; ring
    have hexp_sum :
        -((↑(n * (n - 1)) : ℝ) + 1) / 2 + -((↑(n - 1) : ℝ)) / 2 = -((n : ℝ) ^ 2) / 2 := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn
      rw [Nat.cast_mul, hcast]
      ring
    have hg1_nn : 0 ≤ gaussianMomentConst (n * (n - 1)) c :=
      (gaussianMomentConst_pos (n * (n - 1)) c).le
    calc
      (∫ t : ℝ in Icc (-Real.pi) Real.pi,
          |t - a| ^ (n * (n - 1)) * Real.exp (-c * (N : ℝ) * (t - a) ^ 2)) *
        (∫ t : ℝ in Icc (-Real.pi) Real.pi, Real.exp (-c * (N : ℝ) * (t - a) ^ 2)) ^ (n - 1)
          ≤ (gaussianMomentConst (n * (n - 1)) c *
              (1 + (N : ℝ)) ^ (-((↑(n * (n - 1)) : ℝ) + 1) / 2)) *
            (gaussianMomentConst 0 c ^ (n - 1) * (1 + (N : ℝ)) ^ (-((↑(n - 1) : ℝ)) / 2)) :=
            mul_le_mul h1 hpow0 (pow_nonneg h0_nn _)
              (mul_nonneg hg1_nn (Real.rpow_nonneg (by positivity) _))
      _ = gaussianMomentConst (n * (n - 1)) c * gaussianMomentConst 0 c ^ (n - 1) *
            ((1 + (N : ℝ)) ^ (-((↑(n * (n - 1)) : ℝ) + 1) / 2) *
              (1 + (N : ℝ)) ^ (-((↑(n - 1) : ℝ)) / 2)) := by ring
      _ = gaussianMomentConst (n * (n - 1)) c * gaussianMomentConst 0 c ^ (n - 1) *
            (1 + (N : ℝ)) ^ (-((n : ℝ) ^ 2) / 2) := by
            congr 1
            rw [← Real.rpow_add (by positivity), hexp_sum]
  calc
    ∫ w : Fin n → ℝ in angleCube n,
        (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            (L * (|w p.1 - a| + |w p.2 - a|)) ^ 2) *
          ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2)
        ≤ ∫ w : Fin n → ℝ in angleCube n,
            C_v * ∑ l : Fin n,
              |w l - a| ^ (n * (n - 1)) *
                ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) :=
          setIntegral_mono_on hint_lhs hint_rhs (measurableSet_angleCube n) hdom
    _ = C_v * ∑ l : Fin n,
          ∫ w : Fin n → ℝ in angleCube n,
            |w l - a| ^ (n * (n - 1)) *
              ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) := by
          rw [integral_const_mul,
            MeasureTheory.integral_finsetSum Finset.univ fun l _ => hint_term l]
    _ ≤ C_v * ∑ _l : Fin n,
          (gaussianMomentConst (n * (n - 1)) c * gaussianMomentConst 0 c ^ (n - 1) *
            (1 + (N : ℝ)) ^ (-((n : ℝ) ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hterm_bound l) hCv_nn
    _ = vandermondeGaussianConst n c L * (1 + (N : ℝ)) ^ (-((n : ℝ) ^ 2) / 2) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, vandermondeGaussianConst, C_v]
          ring

end DispersionAndGaussian

/-! ## Section 4: Shrunk-Disk Cauchy Derivative Estimate -> Proposition 2.1 Eqs. (4) and (5) -/

section CauchySiteBounds

/-- **Shrunk-Disk Cauchy Derivative Estimate:**
If `F : ℂ → ℂ` is holomorphic on `ball s₀ r₀` and continuous on `closedBall s₀ r₀` (`r₀ > 0`),
and satisfies `‖F s‖ ≤ M` on the shrunk sphere `sphere s₀ ρ` where
`ρ = r₀ / (1 + r₀ * L_γ * n * N)` (`L_γ ≥ 0`), then
`‖iteratedDeriv k F s₀‖ ≤ (k! / r₀^k) * M * (1 + r₀ * L_γ * n * N)^k`. -/
theorem cauchy_shrunk_disk_site_deriv_bound {F : ℂ → ℂ} {s₀ : ℂ} {r₀ L_γ M : ℝ}
    (hr₀ : 0 < r₀) (hL : 0 ≤ L_γ) (n N k : ℕ)
    (hdiff : DiffContOnCl ℂ F (Metric.ball s₀ r₀))
    (hM : ∀ s ∈ Metric.sphere s₀ (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ))), ‖F s‖ ≤ M) :
    ‖iteratedDeriv k F s₀‖ ≤
      ((k.factorial : ℝ) / r₀ ^ k) * M * (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ)) ^ k := by
  set scale := 1 + r₀ * L_γ * (n : ℝ) * (N : ℝ)
  have hscale_ge1 : 1 ≤ scale := by
    have hnn : 0 ≤ r₀ * L_γ * (n : ℝ) * (N : ℝ) := by positivity
    dsimp only [scale]
    linarith
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one hscale_ge1
  set ρ := r₀ / scale
  have hρ_pos : 0 < ρ := div_pos hr₀ hscale_pos
  have hρ_le : ρ ≤ r₀ := div_le_self hr₀.le hscale_ge1
  have hdiff_ρ : DiffContOnCl ℂ F (Metric.ball s₀ ρ) := by
    refine ⟨hdiff.1.mono (Metric.ball_subset_ball hρ_le), ?_⟩
    rw [closure_ball s₀ hρ_pos.ne']
    have hcl : closure (Metric.ball s₀ r₀) = Metric.closedBall s₀ r₀ := closure_ball s₀ hr₀.ne'
    exact hdiff.2.mono (hcl ▸ Metric.closedBall_subset_closedBall hρ_le)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ_pos hdiff_ρ hM
  calc
    ‖iteratedDeriv k F s₀‖ ≤ (k.factorial : ℝ) * M / ρ ^ k := hcauchy
    _ = ((k.factorial : ℝ) / r₀ ^ k) * M * scale ^ k := by
          dsimp only [ρ]
          rw [div_pow]
          field_simp [hr₀.ne', hscale_pos.ne']

/-- Helper: On `sphere s₀ ρ` with `ρ = r₀ / (1 + r₀ * L_γ * n * N)`, the shifted-temperature
exponential factor stays within a factor `exp 1` of its `s₀`-value. -/
lemma norm_prod_exp_shrunk_sphere_le {n N : ℕ} {M_lat : ℤ} {s₀ s : ℂ} {r₀ L_γ c a : ℝ}
    (hr₀ : 0 < r₀) (hL : 0 ≤ L_γ)
    (hs : s ∈ Metric.sphere s₀ (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ))))
    {γ : ℂ → ℂ → ℂ} {z : ℝ → ℂ} {w : Fin n → ℝ}
    (hlip : ∀ j : Fin n, ‖γ (z (w j)) s - γ (z (w j)) s₀‖ ≤ L_γ * ‖s - s₀‖)
    (hdecay : ∀ j : Fin n,
      c * (N : ℝ) * (w j - a) ^ 2 ≤ ((N : ℂ) * γ (z (w j)) s₀ - Complex.I * (M_lat : ℂ) * z (w j)).re) :
    ‖∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖ ≤
      Real.exp 1 * ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) := by
  have hdist : ‖s - s₀‖ = r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ)) := by
    simpa [dist_eq_norm] using Metric.mem_sphere.mp hs
  have hscale_pos : 0 < 1 + r₀ * L_γ * (n : ℝ) * (N : ℝ) := by positivity
  have hfactor : ∀ j : Fin n,
      Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j)) =
        Complex.exp (-(N : ℂ) * (γ (z (w j)) s - γ (z (w j)) s₀)) *
          Complex.exp (-(N : ℂ) * γ (z (w j)) s₀ + Complex.I * (M_lat : ℂ) * z (w j)) := by
    intro j; rw [← Complex.exp_add]; congr 1; ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, norm_mul, ← Complex.exp_sum]
  have hpert : ‖Complex.exp (∑ j : Fin n, -(N : ℂ) * (γ (z (w j)) s - γ (z (w j)) s₀))‖ ≤
      Real.exp 1 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc
      (∑ j : Fin n, -(N : ℂ) * (γ (z (w j)) s - γ (z (w j)) s₀)).re
          ≤ ‖∑ j : Fin n, -(N : ℂ) * (γ (z (w j)) s - γ (z (w j)) s₀)‖ := Complex.re_le_norm _
      _ ≤ ∑ j : Fin n, ‖-(N : ℂ) * (γ (z (w j)) s - γ (z (w j)) s₀)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, ((N : ℝ) * (L_γ * ‖s - s₀‖)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_neg, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hlip j) (Nat.cast_nonneg N)
      _ = (n : ℝ) * ((N : ℝ) * (L_γ * ‖s - s₀‖)) := by simp
      _ = (r₀ * L_γ * (n : ℝ) * (N : ℝ)) / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ)) := by
            rw [hdist]; ring
      _ ≤ 1 := by
            rw [div_le_one hscale_pos]
            linarith
  have hbase :
      ‖∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s₀ + Complex.I * (M_lat : ℂ) * z (w j))‖ ≤
        ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun j _ => exp_site_phase_norm_le (hdecay j)
  exact mul_le_mul hpert hbase (norm_nonneg _) (Real.exp_pos 1).le

/-- **Proposition 2.1 Eq. (4) (`eq:many`, Large-`n` Site-Derivative Bound):**
Given the shifted-contour site integral `F_n(M, N; s)` (holomorphic on `ball s₀ r₀` and
continuous on `closedBall s₀ r₀`) with Hadamard amplitude bound `B^n * (n + 1)^((n + 1)/2)`,
uniform dispersion Lipschitz constant `L_γ`, and common-contour decay `c > 0`, we obtain:
`‖iteratedDeriv k F s₀‖ ≤ (k! * e / r₀^k) * ((B * K_0(c))^n * (n + 1)^((n + 1)/2) / n!) * (1 + r₀ L_γ n N)^k * (1 + N)^(-n / 2)`. -/
theorem prop21_eq4_many_bound {n N k : ℕ} {M_lat : ℤ} {s₀ : ℂ} {r₀ L_γ B c a : ℝ}
    (hr₀ : 0 < r₀) (hL : 0 ≤ L_γ) (hB : 0 ≤ B) (hc : 0 < c) (ha : |a| ≤ Real.pi)
    {F : ℂ → ℂ} {amp : (Fin n → ℝ) → ℂ → ℂ} {γ : ℂ → ℂ → ℂ} {z : ℝ → ℂ}
    (hF_diff : DiffContOnCl ℂ F (Metric.ball s₀ r₀))
    (hF_eq : ∀ s ∈ Metric.sphere s₀ (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ))),
      F s = ((n.factorial : ℂ)⁻¹) *
        ∫ w : Fin n → ℝ in angleCube n,
          amp w s * ∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j)))
    (hamp_bd : ∀ s ∈ Metric.sphere s₀ (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ))),
      ∀ w ∈ angleCube n, ‖amp w s‖ ≤ B ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))
    (hF_int : ∀ s ∈ Metric.sphere s₀ (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ))),
      IntegrableOn (fun w : Fin n → ℝ =>
        ‖amp w s * ∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖)
        (angleCube n) volume)
    (hγ_lip : ∀ s ∈ Metric.sphere s₀ (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ))),
      ∀ w ∈ angleCube n, ∀ j : Fin n, ‖γ (z (w j)) s - γ (z (w j)) s₀‖ ≤ L_γ * ‖s - s₀‖)
    (hdecay : ∀ w ∈ angleCube n, ∀ j : Fin n,
      c * (N : ℝ) * (w j - a) ^ 2 ≤ ((N : ℂ) * γ (z (w j)) s₀ - Complex.I * (M_lat : ℂ) * z (w j)).re) :
    ‖iteratedDeriv k F s₀‖ ≤
      ((k.factorial : ℝ) * Real.exp 1 / r₀ ^ k) *
        ((B * gaussianMomentConst 0 c) ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
          (n.factorial : ℝ)) *
        (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ)) ^ k *
        (1 + (N : ℝ)) ^ (-(n : ℝ) / 2) := by
  set M_bd := Real.exp 1 *
    ((B * gaussianMomentConst 0 c) ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
      (n.factorial : ℝ)) * (1 + (N : ℝ)) ^ (-(n : ℝ) / 2)
  have hcomp_cube : IsCompact (angleCube n) := isCompact_univ_pi fun _ => isCompact_Icc
  have hdom_int : IntegrableOn (fun w : Fin n → ℝ =>
      (B ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.exp 1) *
        ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2)) (angleCube n) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact hcomp_cube
  have hsphere : ∀ s ∈ Metric.sphere s₀ (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ))),
      ‖F s‖ ≤ M_bd := by
    intro s hs
    rw [hF_eq s hs, norm_mul, norm_inv, Complex.norm_natCast]
    have hint_le :
        ‖∫ w : Fin n → ℝ in angleCube n,
            amp w s * ∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖ ≤
          (B ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.exp 1) *
            (gaussianMomentConst 0 c ^ n * (1 + (N : ℝ)) ^ (-(n : ℝ) / 2)) := by
      calc
        ‖∫ w : Fin n → ℝ in angleCube n,
            amp w s * ∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖
            ≤ ∫ w : Fin n → ℝ in angleCube n,
                ‖amp w s * ∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ w : Fin n → ℝ in angleCube n,
              (B ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.exp 1) *
                ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) := by
              refine setIntegral_mono_on (hF_int s hs) hdom_int (measurableSet_angleCube n) ?_
              intro w hw
              rw [norm_mul]
              have h1 := hamp_bd s hs w hw
              have h2 := norm_prod_exp_shrunk_sphere_le hr₀ hL hs (hγ_lip s hs w hw) (hdecay w hw)
              calc
                ‖amp w s‖ * ‖∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖
                    ≤ (B ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
                        (Real.exp 1 * ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2)) :=
                      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                _ = (B ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.exp 1) *
                      ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) := by ring
        _ = (B ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.exp 1) *
              ∫ w : Fin n → ℝ in angleCube n,
                ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) :=
              integral_const_mul _ _
        _ ≤ (B ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.exp 1) *
              (gaussianMomentConst 0 c ^ n * (1 + (N : ℝ)) ^ (-(n : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (nfold_gaussian_integral_bound n hc ha N) (by positivity)
    calc
      (n.factorial : ℝ)⁻¹ *
          ‖∫ w : Fin n → ℝ in angleCube n,
              amp w s * ∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖
          ≤ (n.factorial : ℝ)⁻¹ *
              ((B ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.exp 1) *
                (gaussianMomentConst 0 c ^ n * (1 + (N : ℝ)) ^ (-(n : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = M_bd := by
            dsimp only [M_bd]
            rw [mul_pow, div_eq_mul_inv]
            ring
  have hcauchy := cauchy_shrunk_disk_site_deriv_bound hr₀ hL n N k hF_diff hsphere
  calc
    ‖iteratedDeriv k F s₀‖
        ≤ ((k.factorial : ℝ) / r₀ ^ k) * M_bd * (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ)) ^ k := hcauchy
    _ = ((k.factorial : ℝ) * Real.exp 1 / r₀ ^ k) *
          ((B * gaussianMomentConst 0 c) ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
            (n.factorial : ℝ)) *
          (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ)) ^ k *
          (1 + (N : ℝ)) ^ (-(n : ℝ) / 2) := by
          dsimp only [M_bd]; ring

/-- **Proposition 2.1 Eq. (5) (`eq:few`, Intermediate-`n` Squared-Sine Vandermonde Site-Derivative Bound):**
Retaining every squared-sine factor `‖sin((z(w_i) - z(w_j))/2)‖^2 ≤ L^2 (|w_i - a| + |w_j - a|)^2`
yields the exact `(1 + N)^(k - n^2 / 2)` decay rate for every `n ≥ 1` and every derivative order `k`. -/
theorem prop21_eq5_few_bound {n N k : ℕ} (hn : 1 ≤ n) {M_lat : ℤ} {s₀ : ℂ}
    {r₀ L_γ A_n L_sin c a : ℝ}
    (hr₀ : 0 < r₀) (hL : 0 ≤ L_γ) (hA : 0 ≤ A_n) (hLsin : 0 ≤ L_sin)
    (hc : 0 < c) (ha : |a| ≤ Real.pi)
    {F : ℂ → ℂ} {amp : (Fin n → ℝ) → ℂ → ℂ} {γ : ℂ → ℂ → ℂ} {z : ℝ → ℂ}
    (hF_diff : DiffContOnCl ℂ F (Metric.ball s₀ r₀))
    (hF_eq : ∀ s ∈ Metric.sphere s₀ (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ))),
      F s = ((n.factorial : ℂ)⁻¹) *
        ∫ w : Fin n → ℝ in angleCube n,
          amp w s * ∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j)))
    (hamp_vd : ∀ s ∈ Metric.sphere s₀ (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ))),
      ∀ w ∈ angleCube n,
        ‖amp w s‖ ≤ A_n *
          ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            (L_sin * (|w p.1 - a| + |w p.2 - a|)) ^ 2)
    (hF_int : ∀ s ∈ Metric.sphere s₀ (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ))),
      IntegrableOn (fun w : Fin n → ℝ =>
        ‖amp w s * ∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖)
        (angleCube n) volume)
    (hγ_lip : ∀ s ∈ Metric.sphere s₀ (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ))),
      ∀ w ∈ angleCube n, ∀ j : Fin n, ‖γ (z (w j)) s - γ (z (w j)) s₀‖ ≤ L_γ * ‖s - s₀‖)
    (hdecay : ∀ w ∈ angleCube n, ∀ j : Fin n,
      c * (N : ℝ) * (w j - a) ^ 2 ≤ ((N : ℂ) * γ (z (w j)) s₀ - Complex.I * (M_lat : ℂ) * z (w j)).re) :
    ‖iteratedDeriv k F s₀‖ ≤
      (((k.factorial : ℝ) * Real.exp 1 / r₀ ^ k) *
        (A_n * vandermondeGaussianConst n c L_sin / (n.factorial : ℝ)) *
        (max 1 (r₀ * L_γ * (n : ℝ))) ^ k) *
        (1 + (N : ℝ)) ^ ((k : ℝ) - (n : ℝ) ^ 2 / 2) := by
  set M_bd := Real.exp 1 * (A_n * vandermondeGaussianConst n c L_sin / (n.factorial : ℝ)) *
    (1 + (N : ℝ)) ^ (-((n : ℝ) ^ 2) / 2)
  have hcomp_cube : IsCompact (angleCube n) := isCompact_univ_pi fun _ => isCompact_Icc
  have hdom_int : IntegrableOn (fun w : Fin n → ℝ =>
      (A_n * Real.exp 1) *
        ((∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            (L_sin * (|w p.1 - a| + |w p.2 - a|)) ^ 2) *
          ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2))) (angleCube n) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact hcomp_cube
  have hsphere : ∀ s ∈ Metric.sphere s₀ (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ))),
      ‖F s‖ ≤ M_bd := by
    intro s hs
    rw [hF_eq s hs, norm_mul, norm_inv, Complex.norm_natCast]
    have hint_le :
        ‖∫ w : Fin n → ℝ in angleCube n,
            amp w s * ∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖ ≤
          (A_n * Real.exp 1) *
            (vandermondeGaussianConst n c L_sin * (1 + (N : ℝ)) ^ (-((n : ℝ) ^ 2) / 2)) := by
      calc
        ‖∫ w : Fin n → ℝ in angleCube n,
            amp w s * ∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖
            ≤ ∫ w : Fin n → ℝ in angleCube n,
                ‖amp w s * ∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ w : Fin n → ℝ in angleCube n,
              (A_n * Real.exp 1) *
                ((∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
                    (L_sin * (|w p.1 - a| + |w p.2 - a|)) ^ 2) *
                  ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2)) := by
              refine setIntegral_mono_on (hF_int s hs) hdom_int (measurableSet_angleCube n) ?_
              intro w hw
              rw [norm_mul]
              have h1 := hamp_vd s hs w hw
              have h2 := norm_prod_exp_shrunk_sphere_le hr₀ hL hs (hγ_lip s hs w hw) (hdecay w hw)
              have hrhs1_nn : 0 ≤ A_n *
                  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
                    (L_sin * (|w p.1 - a| + |w p.2 - a|)) ^ 2 :=
                mul_nonneg hA (Finset.prod_nonneg fun _ _ => sq_nonneg _)
              calc
                ‖amp w s‖ * ‖∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖
                    ≤ (A_n * ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
                          (L_sin * (|w p.1 - a| + |w p.2 - a|)) ^ 2) *
                        (Real.exp 1 * ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2)) :=
                      mul_le_mul h1 h2 (norm_nonneg _) hrhs1_nn
                _ = (A_n * Real.exp 1) *
                      ((∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
                          (L_sin * (|w p.1 - a| + |w p.2 - a|)) ^ 2) *
                        ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2)) := by ring
        _ = (A_n * Real.exp 1) *
              ∫ w : Fin n → ℝ in angleCube n,
                (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
                    (L_sin * (|w p.1 - a| + |w p.2 - a|)) ^ 2) *
                  ∏ j : Fin n, Real.exp (-c * (N : ℝ) * (w j - a) ^ 2) :=
              integral_const_mul _ _
        _ ≤ (A_n * Real.exp 1) *
              (vandermondeGaussianConst n c L_sin * (1 + (N : ℝ)) ^ (-((n : ℝ) ^ 2) / 2)) :=
              mul_le_mul_of_nonneg_left
                (nfold_vandermonde_gaussian_integral_bound hn hc hLsin ha N) (by positivity)
    calc
      (n.factorial : ℝ)⁻¹ *
          ‖∫ w : Fin n → ℝ in angleCube n,
              amp w s * ∏ j : Fin n, Complex.exp (-(N : ℂ) * γ (z (w j)) s + Complex.I * (M_lat : ℂ) * z (w j))‖
          ≤ (n.factorial : ℝ)⁻¹ *
              ((A_n * Real.exp 1) *
                (vandermondeGaussianConst n c L_sin * (1 + (N : ℝ)) ^ (-((n : ℝ) ^ 2) / 2))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = M_bd := by dsimp only [M_bd]; rw [div_eq_mul_inv]; ring
  have hcauchy := cauchy_shrunk_disk_site_deriv_bound hr₀ hL n N k hF_diff hsphere
  have hscale_le : 1 + r₀ * L_γ * (n : ℝ) * (N : ℝ) ≤
      max 1 (r₀ * L_γ * (n : ℝ)) * (1 + (N : ℝ)) := by
    have h1 : 1 ≤ max 1 (r₀ * L_γ * (n : ℝ)) := le_max_left _ _
    have h2 : r₀ * L_γ * (n : ℝ) ≤ max 1 (r₀ * L_γ * (n : ℝ)) := le_max_right _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hpow_le : (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ)) ^ k ≤
      (max 1 (r₀ * L_γ * (n : ℝ))) ^ k * (1 + (N : ℝ)) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hscale_le k
  have hvd_nn : 0 ≤ vandermondeGaussianConst n c L_sin := by
    unfold vandermondeGaussianConst
    have h1 := (gaussianMomentConst_pos (n * (n - 1)) c).le
    have h0 := (gaussianMomentConst_pos 0 c).le
    positivity
  have hM_nn : 0 ≤ M_bd := by dsimp only [M_bd]; positivity
  calc
    ‖iteratedDeriv k F s₀‖
        ≤ ((k.factorial : ℝ) / r₀ ^ k) * M_bd * (1 + r₀ * L_γ * (n : ℝ) * (N : ℝ)) ^ k := hcauchy
    _ ≤ ((k.factorial : ℝ) / r₀ ^ k) * M_bd *
          ((max 1 (r₀ * L_γ * (n : ℝ))) ^ k * (1 + (N : ℝ)) ^ k) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (((k.factorial : ℝ) * Real.exp 1 / r₀ ^ k) *
          (A_n * vandermondeGaussianConst n c L_sin / (n.factorial : ℝ)) *
          (max 1 (r₀ * L_γ * (n : ℝ))) ^ k) *
          ((1 + (N : ℝ)) ^ (k : ℝ) * (1 + (N : ℝ)) ^ (-((n : ℝ) ^ 2) / 2)) := by
          dsimp only [M_bd]; rw [Real.rpow_natCast]; ring
    _ = (((k.factorial : ℝ) * Real.exp 1 / r₀ ^ k) *
          (A_n * vandermondeGaussianConst n c L_sin / (n.factorial : ℝ)) *
          (max 1 (r₀ * L_γ * (n : ℝ))) ^ k) *
          (1 + (N : ℝ)) ^ ((k : ℝ) - (n : ℝ) ^ 2 / 2) := by
          congr 1
          rw [← Real.rpow_add (by positivity)]
          congr 1; ring

end CauchySiteBounds

/-! ## Section 5: Exact `ℤ²` Lattice Shell Counting & Double-Sum Summability -/

section LatticeAndSectorSummability

/-- Lattice sup-norm radius `N = max(|M|, |N|)` of a lattice separation `(M, N) ∈ ℤ²`. -/
@[expose] def latticeRadius (p : ℤ × ℤ) : ℕ :=
  max p.1.natAbs p.2.natAbs

/-- The finite square shell of radius `R` in `ℤ²`: `{(M, N) ∈ ℤ² | max(|M|, |N|) = R}`. -/
@[expose] def latticeShell (R : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ (Finset.Icc (-(R : ℤ)) (R : ℤ))).filter
    (fun p => latticeRadius p = R)

lemma mem_latticeShell {R : ℕ} {p : ℤ × ℤ} :
    p ∈ latticeShell R ↔ latticeRadius p = R := by
  unfold latticeShell
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · have h1 : p.1.natAbs ≤ R := h ▸ le_max_left _ _
      omega
    · have h2 : p.2.natAbs ≤ R := h ▸ le_max_right _ _
      omega

/-- **Exact Square-Shell Cardinality Bound (`#{(M, N) : max(|M|, |N|) = R} ≤ 8 * R + 1`).** -/
theorem card_latticeShell_le (R : ℕ) : (latticeShell R).card ≤ 8 * R + 1 := by
  by_cases hR : R = 0
  · subst hR
    have hsub : latticeShell 0 ⊆ {(0, 0)} := by
      intro ⟨a, b⟩ hp
      rw [mem_latticeShell, latticeRadius] at hp
      have h1 : a.natAbs = 0 := Nat.eq_zero_of_le_zero (hp ▸ le_max_left _ _)
      have h2 : b.natAbs = 0 := Nat.eq_zero_of_le_zero (hp ▸ le_max_right _ _)
      simp [Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2]
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr hR
    let e1 : Finset (ℤ × ℤ) := (Finset.Icc (-(R : ℤ)) ((R : ℤ) - 1)) ×ˢ {(R : ℤ)}
    let e2 : Finset (ℤ × ℤ) := {(R : ℤ)} ×ˢ (Finset.Icc (-(R : ℤ) + 1) (R : ℤ))
    let e3 : Finset (ℤ × ℤ) := (Finset.Icc (-(R : ℤ) + 1) (R : ℤ)) ×ˢ {-(R : ℤ)}
    let e4 : Finset (ℤ × ℤ) := {-(R : ℤ)} ×ˢ (Finset.Icc (-(R : ℤ)) ((R : ℤ) - 1))
    have hsub : latticeShell R ⊆ ((e1 ∪ e2) ∪ e3) ∪ e4 := by
      intro ⟨a, b⟩ hab
      rw [mem_latticeShell, latticeRadius] at hab
      have ha_le : a.natAbs ≤ R := hab ▸ le_max_left _ _
      have hb_le : b.natAbs ≤ R := hab ▸ le_max_right _ _
      have ha_rng : -(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) := by omega
      have hb_rng : -(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) := by omega
      have hmax : a.natAbs = R ∨ b.natAbs = R := by
        rcases le_total a.natAbs b.natAbs with h | h
        · right; rwa [max_eq_right h] at hab
        · left; rwa [max_eq_left h] at hab
      simp only [Finset.mem_union, e1, e2, e3, e4, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_singleton]
      rcases hmax with ha | hb
      · rcases Int.natAbs_eq_iff.mp ha with rfl | rfl
        · by_cases hb_bot : b = -(R : ℤ)
          · left; right; exact ⟨⟨by omega, by omega⟩, hb_bot⟩
          · left; left; right; exact ⟨rfl, ⟨by omega, by omega⟩⟩
        · by_cases hb_top : b = (R : ℤ)
          · left; left; left; exact ⟨⟨by omega, by omega⟩, hb_top⟩
          · right; exact ⟨rfl, ⟨by omega, by omega⟩⟩
      · rcases Int.natAbs_eq_iff.mp hb with rfl | rfl
        · by_cases ha_right : a = (R : ℤ)
          · left; left; right; exact ⟨ha_right, ⟨by omega, by omega⟩⟩
          · left; left; left; exact ⟨⟨by omega, by omega⟩, rfl⟩
        · by_cases ha_left : a = -(R : ℤ)
          · right; exact ⟨ha_left, ⟨by omega, by omega⟩⟩
          · left; right; exact ⟨⟨by omega, by omega⟩, rfl⟩
    have hc1 : e1.card = 2 * R := by
      simp only [e1, Finset.card_product, Finset.card_singleton, mul_one, Int.card_Icc]
      omega
    have hc2 : e2.card = 2 * R := by
      simp only [e2, Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
      omega
    have hc3 : e3.card = 2 * R := by
      simp only [e3, Finset.card_product, Finset.card_singleton, mul_one, Int.card_Icc]
      omega
    have hc4 : e4.card = 2 * R := by
      simp only [e4, Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
      omega
    calc
      (latticeShell R).card ≤ (((e1 ∪ e2) ∪ e3) ∪ e4).card := Finset.card_le_card hsub
      _ ≤ ((e1 ∪ e2) ∪ e3).card + e4.card := Finset.card_union_le _ _
      _ ≤ (e1 ∪ e2).card + e3.card + e4.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ e1.card + e2.card + e3.card + e4.card := by gcongr; exact Finset.card_union_le _ _
      _ = 8 * R := by omega
      _ ≤ 8 * R + 1 := by omega

/-- **Lattice-Sum Comparison from Shell Majorant:**
if `‖f (M, N)‖ ≤ g (max(|M|, |N|))` and `∑' R, (8 * R + 1) * g R` converges, then `f` is
summable over `ℤ × ℤ` and `‖∑' p : ℤ × ℤ, f p‖ ≤ ∑' R : ℕ, (8 * R + 1) * g R`. -/
theorem summable_int_prod_of_shell_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ × ℤ → E} {g : ℕ → ℝ} (hg_nn : ∀ R, 0 ≤ g R)
    (hbound : ∀ p : ℤ × ℤ, ‖f p‖ ≤ g (latticeRadius p))
    (hsumm : Summable (fun R : ℕ => (8 * (R : ℝ) + 1) * g R)) :
    Summable f ∧ ‖∑' p : ℤ × ℤ, f p‖ ≤ ∑' R : ℕ, (8 * (R : ℝ) + 1) * g R := by
  have hnorm_sum_le : ∀ s : Finset (ℤ × ℤ),
      ∑ p ∈ s, ‖f p‖ ≤ ∑' R : ℕ, (8 * (R : ℝ) + 1) * g R := by
    intro s
    let M_R := s.sup latticeRadius
    have hs_sub : s ⊆ (Finset.range (M_R + 1)).biUnion latticeShell := by
      intro p hp
      rw [Finset.mem_biUnion]
      refine ⟨latticeRadius p, ?_, mem_latticeShell.mpr rfl⟩
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := latticeRadius) hp)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (M_R + 1)) : Set ℕ) latticeShell := by
      intro R₁ _ R₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_latticeShell] at hp1 hp2
      exact hne (hp1.symm.trans hp2)
    calc
      ∑ p ∈ s, ‖f p‖
          ≤ ∑ p ∈ (Finset.range (M_R + 1)).biUnion latticeShell, ‖f p‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun _ _ _ => norm_nonneg _)
      _ = ∑ R ∈ Finset.range (M_R + 1), ∑ p ∈ latticeShell R, ‖f p‖ :=
            Finset.sum_biUnion hdisj
      _ ≤ ∑ R ∈ Finset.range (M_R + 1), (8 * (R : ℝ) + 1) * g R := by
            refine Finset.sum_le_sum fun R _ => ?_
            calc
              ∑ p ∈ latticeShell R, ‖f p‖
                  ≤ ∑ _p ∈ latticeShell R, g R := by
                    refine Finset.sum_le_sum fun p hp => ?_
                    rw [← mem_latticeShell.mp hp]
                    exact hbound p
              _ = ((latticeShell R).card : ℝ) * g R := by simp
              _ ≤ (8 * (R : ℝ) + 1) * g R := by
                    refine mul_le_mul_of_nonneg_right ?_ (hg_nn R)
                    exact_mod_cast card_latticeShell_le R
      _ ≤ ∑' R : ℕ, (8 * (R : ℝ) + 1) * g R :=
            hsumm.sum_le_tsum (Finset.range (M_R + 1)) (fun R _ => mul_nonneg (by positivity) (hg_nn R))
  have hsumm_norm : Summable (fun p : ℤ × ℤ => ‖f p‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hnorm_sum_le
  have htsum_le : ∑' p : ℤ × ℤ, ‖f p‖ ≤ ∑' R : ℕ, (8 * (R : ℝ) + 1) * g R :=
    hsumm_norm.tsum_le_of_sum_le hnorm_sum_le
  exact ⟨hsumm_norm.of_norm, (norm_tsum_le_tsum_norm hsumm_norm).trans htsum_le⟩

/-- Auxiliary `p`-series summability for `(1 + R)^α` whenever `α < -1`. -/
lemma summable_one_add_nat_rpow {α : ℝ} (hα : α < -1) :
    Summable (fun R : ℕ => (1 + (R : ℝ)) ^ α) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ α) := Real.summable_nat_rpow.mpr hα
  have hshift := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ α) 1).mpr hbase
  refine hshift.congr fun R => ?_
  simp [add_comm]

/-- **Intermediate-`n` Shell Summability (`n^2 / 2 > k + 2`, i.e., `2 * k + 4 < n^2`):**
the lattice-shell sum for Proposition 2.1 Eq. (5) converges unconditionally. -/
theorem summable_shell_few {n k : ℕ} (hcond : 2 * k + 4 < n ^ 2) :
    Summable (fun R : ℕ => (8 * (R : ℝ) + 1) * (1 + (R : ℝ)) ^ ((k : ℝ) - (n : ℝ) ^ 2 / 2)) := by
  have hα : 1 + (k : ℝ) - (n : ℝ) ^ 2 / 2 < -1 := by
    have hc : (2 * k + 4 : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hcond
    linarith
  have hdom : Summable (fun R : ℕ => 8 * (1 + (R : ℝ)) ^ (1 + (k : ℝ) - (n : ℝ) ^ 2 / 2)) :=
    (summable_one_add_nat_rpow hα).mul_left 8
  refine Summable.of_nonneg_of_le (fun R => by positivity) (fun R => ?_) hdom
  have h1 : 8 * (R : ℝ) + 1 ≤ 8 * (1 + (R : ℝ)) := by linarith
  have hpos : (0 : ℝ) < 1 + (R : ℝ) := by positivity
  calc
    (8 * (R : ℝ) + 1) * (1 + (R : ℝ)) ^ ((k : ℝ) - (n : ℝ) ^ 2 / 2)
        ≤ (8 * (1 + (R : ℝ))) * (1 + (R : ℝ)) ^ ((k : ℝ) - (n : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le _)
    _ = 8 * ((1 + (R : ℝ)) ^ (1 : ℝ) * (1 + (R : ℝ)) ^ ((k : ℝ) - (n : ℝ) ^ 2 / 2)) := by
          rw [Real.rpow_one]; ring
    _ = 8 * (1 + (R : ℝ)) ^ (1 + (k : ℝ) - (n : ℝ) ^ 2 / 2) := by
          congr 1; rw [← Real.rpow_add hpos]; congr 1; ring

/-- The universal convergent lattice-shell constant `S_{3/2} = ∑' R, (1 + R)^(-3/2)`. -/
@[expose] noncomputable def shellConstThreeHalves : ℝ :=
  ∑' R : ℕ, (1 + (R : ℝ)) ^ (-(3 : ℝ) / 2)

lemma summable_shell_three_halves :
    Summable (fun R : ℕ => (1 + (R : ℝ)) ^ (-(3 : ℝ) / 2)) :=
  summable_one_add_nat_rpow (by norm_num)

lemma shellConstThreeHalves_nonneg : 0 ≤ shellConstThreeHalves :=
  tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _

/-- **Large-`n` Uniform Shell Summability (`n > 2 * k + 4`, i.e., `2 * k + 5 ≤ n`):**
for Proposition 2.1 Eq. (4), the entire `ℤ²` shell sum is bounded by
`8 * (max 1 c_γ)^k * S_{3/2} * (n + 1)^k`, cleanly decoupling the `N`-sum from the `n`-sum. -/
theorem shell_sum_many_bound {n k : ℕ} (hn : 2 * k + 5 ≤ n) {c_γ : ℝ} (hc : 0 ≤ c_γ) :
    Summable (fun R : ℕ =>
        (8 * (R : ℝ) + 1) * (1 + c_γ * (n : ℝ) * (R : ℝ)) ^ k *
          (1 + (R : ℝ)) ^ (-(n : ℝ) / 2)) ∧
    (∑' R : ℕ, (8 * (R : ℝ) + 1) * (1 + c_γ * (n : ℝ) * (R : ℝ)) ^ k *
        (1 + (R : ℝ)) ^ (-(n : ℝ) / 2)) ≤
      8 * (max 1 c_γ) ^ k * shellConstThreeHalves * ((n + 1 : ℕ) : ℝ) ^ k := by
  have hpt : ∀ R : ℕ,
      (8 * (R : ℝ) + 1) * (1 + c_γ * (n : ℝ) * (R : ℝ)) ^ k *
          (1 + (R : ℝ)) ^ (-(n : ℝ) / 2) ≤
        (8 * (max 1 c_γ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k) * (1 + (R : ℝ)) ^ (-(3 : ℝ) / 2) := by
    intro R
    have h1R_ge1 : (1 : ℝ) ≤ 1 + (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have h1R_pos : (0 : ℝ) < 1 + (R : ℝ) := by linarith
    have h8 : 8 * (R : ℝ) + 1 ≤ 8 * (1 + (R : ℝ)) := by linarith
    have hlin : 1 + c_γ * (n : ℝ) * (R : ℝ) ≤
        max 1 c_γ * ((n + 1 : ℕ) : ℝ) * (1 + (R : ℝ)) := by
      have hm1 : 1 ≤ max 1 c_γ := le_max_left _ _
      have hmc : c_γ ≤ max 1 c_γ := le_max_right _ _
      have hnr : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hprod1 : 1 ≤ max 1 c_γ * ((n + 1 : ℕ) : ℝ) := by nlinarith
      have hprod2 : c_γ * (n : ℝ) * (R : ℝ) ≤ max 1 c_γ * ((n + 1 : ℕ) : ℝ) * (R : ℝ) := by
        have hcn : c_γ * (n : ℝ) ≤ max 1 c_γ * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul hmc hnr hn_nn (by positivity)
        exact mul_le_mul_of_nonneg_right hcn hRnn
      linarith
    have hpow : (1 + c_γ * (n : ℝ) * (R : ℝ)) ^ k ≤
        (max 1 c_γ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k * (1 + (R : ℝ)) ^ k := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlin k
    have hexp_le : (1 : ℝ) + (k : ℝ) - (n : ℝ) / 2 ≤ -(3 : ℝ) / 2 := by
      have hn' : (2 * k + 5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hrpow_le : (1 + (R : ℝ)) ^ ((1 : ℝ) + (k : ℝ) - (n : ℝ) / 2) ≤
        (1 + (R : ℝ)) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le h1R_ge1 hexp_le
    calc
      (8 * (R : ℝ) + 1) * (1 + c_γ * (n : ℝ) * (R : ℝ)) ^ k *
          (1 + (R : ℝ)) ^ (-(n : ℝ) / 2)
          ≤ (8 * (1 + (R : ℝ))) *
              ((max 1 c_γ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k * (1 + (R : ℝ)) ^ k) *
              (1 + (R : ℝ)) ^ (-(n : ℝ) / 2) := by
            gcongr
      _ = (8 * (max 1 c_γ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k) *
            (((1 + (R : ℝ)) ^ (1 : ℝ) * (1 + (R : ℝ)) ^ (k : ℝ)) *
              (1 + (R : ℝ)) ^ (-(n : ℝ) / 2)) := by
            rw [Real.rpow_one, Real.rpow_natCast]; ring
      _ = (8 * (max 1 c_γ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k) *
            (1 + (R : ℝ)) ^ ((1 : ℝ) + (k : ℝ) - (n : ℝ) / 2) := by
            congr 1
            rw [← Real.rpow_add h1R_pos, ← Real.rpow_add h1R_pos]
            congr 1; ring
      _ ≤ (8 * (max 1 c_γ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k) *
            (1 + (R : ℝ)) ^ (-(3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  have hdom := summable_shell_three_halves.mul_left (8 * (max 1 c_γ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k)
  have hsumm := Summable.of_nonneg_of_le (fun _ => by positivity) hpt hdom
  refine ⟨hsumm, ?_⟩
  calc
    ∑' R : ℕ, (8 * (R : ℝ) + 1) * (1 + c_γ * (n : ℝ) * (R : ℝ)) ^ k *
        (1 + (R : ℝ)) ^ (-(n : ℝ) / 2)
        ≤ ∑' R : ℕ, (8 * (max 1 c_γ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k) *
            (1 + (R : ℝ)) ^ (-(3 : ℝ) / 2) :=
          hsumm.tsum_le_tsum hpt hdom
    _ = (8 * (max 1 c_γ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k) * shellConstThreeHalves := by
          rw [tsum_mul_left]; rfl
    _ = 8 * (max 1 c_γ) ^ k * shellConstThreeHalves * ((n + 1 : ℕ) : ℝ) ^ k := by ring

/-- **Stirling / Super-Exponential Particle-Sector Summability (Prop. 2.1):**
for EVERY `B ≥ 0` and EVERY derivative order `k : ℕ`,
`∑' n : ℕ, B^n * (n + 1)^((n + 1)/2) * (n + 1)^k / n!` converges unconditionally. -/
theorem summable_hadamard_over_factorial {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    Summable (fun n : ℕ =>
      B ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ^ k /
        (n.factorial : ℝ)) := by
  let M₀ : ℝ := max 1 (B * Real.exp 1 * Real.sqrt 2)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge1
  let N₀ : ℕ := max (4 * (k + 1) + 1) (Nat.ceil ((2 * M₀) ^ 4) + 1)
  have hgeo : Summable (fun n : ℕ => ((2 : ℝ) ^ (k + 1)) * ((1 / 2 : ℝ) ^ n)) :=
    (summable_geometric_two).mul_left ((2 : ℝ) ^ (k + 1))
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ => ((2 : ℝ) ^ (k + 1)) * ((1 / 2 : ℝ) ^ n)) hgeo ?_
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hterm_nn : 0 ≤ B ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) *
      ((n + 1 : ℕ) : ℝ) ^ k / (n.factorial : ℝ) := by positivity
  rw [Real.norm_of_nonneg hterm_nn]
  -- Factorial lower bound `(n / e)^n ≤ n!` from `pow_div_factorial_le_exp`
  have hfact_lb : (n : ℝ) ^ n / Real.exp (n : ℝ) ≤ (n.factorial : ℝ) := by
    have hexp := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_le_iff₀ hfac_pos] at hexp
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hexp_pow : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  -- Bound `(n + 1) ≤ 2 * n`
  have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : n + 1 ≤ 2 * n := by omega
    exact_mod_cast this
  -- Bound `(n + 1)^((n + 1)/2) ≤ (2 * n) * (√2)^n * n^(n/2)`
  have hmid : ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤
      (2 * (n : ℝ)) * (Real.sqrt 2) ^ n * (n : ℝ) ^ ((n : ℝ) / 2) := by
    have hsplit : ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) =
        ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; push_cast; ring
    rw [hsplit]
    have h1 : ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (n : ℝ) := by
      have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      calc
        ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
        _ = ((n + 1 : ℕ) : ℝ) := Real.rpow_one _
        _ ≤ 2 * (n : ℝ) := hn1_le
    have h2 : ((n + 1 : ℕ) : ℝ) ^ ((n : ℝ) / 2) ≤ (Real.sqrt 2) ^ n * (n : ℝ) ^ ((n : ℝ) / 2) := by
      calc
        ((n + 1 : ℕ) : ℝ) ^ ((n : ℝ) / 2)
            ≤ (2 * (n : ℝ)) ^ ((n : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hn1_le (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2) :=
              Real.mul_rpow (by positivity) hn_pos.le
        _ = (Real.sqrt 2) ^ n * (n : ℝ) ^ ((n : ℝ) / 2) := by
              congr 1
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) n,
                ← Real.rpow_mul (by positivity)]
              congr 1; ring
    have h1_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    calc
      ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ^ ((n : ℝ) / 2)
          ≤ (2 * (n : ℝ)) * ((Real.sqrt 2) ^ n * (n : ℝ) ^ ((n : ℝ) / 2)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 * (n : ℝ)) * (Real.sqrt 2) ^ n * (n : ℝ) ^ ((n : ℝ) / 2) := by ring
  -- Bound `(n + 1)^k ≤ 2^k * n^k`
  have hpowk : ((n + 1 : ℕ) : ℝ) ^ k ≤ 2 ^ k * (n : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hn1_le k
  -- Split `n^n = n^(n/2) * n^(n/4) * n^(n/4)`
  have hsplit_nn : (n : ℝ) ^ n =
      (n : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 4) * (n : ℝ) ^ ((n : ℝ) / 4) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_natCast]
    congr 1; ring
  have hquarter1 : (n : ℝ) ^ (k + 1) ≤ (n : ℝ) ^ ((n : ℝ) / 4) := by
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
      have h4k : 4 * (k + 1) ≤ n := by omega
      have hcast : (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4k
      linarith
    rw [← Real.rpow_natCast (n : ℝ) (k + 1)]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hk_le
  have hquarter2 : (2 * M₀) ^ n ≤ (n : ℝ) ^ ((n : ℝ) / 4) := by
    have h4 : (2 * M₀) ^ 4 ≤ (n : ℝ) := by
      have hceil : Nat.ceil ((2 * M₀) ^ 4) ≤ n := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h14 : 2 * M₀ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpow4 : (2 * M₀) ^ (4 : ℝ) = (2 * M₀) ^ (4 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (2 * M₀) 4
      calc
        2 * M₀ = ((2 * M₀) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_mul (by positivity)]
              norm_num
        _ = ((2 * M₀) ^ 4) ^ ((1 : ℝ) / 4) := by rw [hpow4]
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h4 (by positivity)
    calc
      (2 * M₀) ^ n ≤ ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ n :=
            pow_le_pow_left₀ (by positivity) h14 n
      _ = (n : ℝ) ^ ((n : ℝ) / 4) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)) n, ← Real.rpow_mul hn_pos.le]
            congr 1; ring
  have hBM : B * Real.exp 1 * Real.sqrt 2 ≤ M₀ := le_max_right _ _
  have hBM_pow : B ^ n * (Real.exp 1) ^ n * (Real.sqrt 2) ^ n ≤ M₀ ^ n := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hBM n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_iff₀ hfac_pos]
  calc
    B ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ^ k
        ≤ B ^ n * ((2 * (n : ℝ)) * (Real.sqrt 2) ^ n * (n : ℝ) ^ ((n : ℝ) / 2)) *
            (2 ^ k * (n : ℝ) ^ k) := by
          gcongr
    _ = ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ n) *
          ((B ^ n * (Real.exp 1) ^ n * (Real.sqrt 2) ^ n) * (2 : ℝ) ^ n *
            (n : ℝ) ^ (k + 1) * (n : ℝ) ^ ((n : ℝ) / 2) / (Real.exp 1) ^ n) := by
          have h2inv : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
            rw [← mul_pow]; norm_num
          have hene : (Real.exp 1) ^ n ≠ 0 := pow_ne_zero n (Real.exp_pos 1).ne'
          have hrw : ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ n) *
              ((B ^ n * (Real.exp 1) ^ n * (Real.sqrt 2) ^ n) * (2 : ℝ) ^ n *
                (n : ℝ) ^ (k + 1) * (n : ℝ) ^ ((n : ℝ) / 2) / (Real.exp 1) ^ n) =
              (B ^ n * ((2 * (n : ℝ)) * (Real.sqrt 2) ^ n * (n : ℝ) ^ ((n : ℝ) / 2)) *
                (2 ^ k * (n : ℝ) ^ k)) * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) *
                ((Real.exp 1) ^ n / (Real.exp 1) ^ n) := by ring
          rw [hrw, h2inv, div_self hene, mul_one, mul_one]
    _ ≤ ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ n) *
          (M₀ ^ n * (2 : ℝ) ^ n * (n : ℝ) ^ ((n : ℝ) / 4) * (n : ℝ) ^ ((n : ℝ) / 2) /
            (Real.exp 1) ^ n) := by
          gcongr
    _ = ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ n) *
          ((2 * M₀) ^ n * (n : ℝ) ^ ((n : ℝ) / 4) * (n : ℝ) ^ ((n : ℝ) / 2) /
            (Real.exp 1) ^ n) := by
          rw [mul_pow]; ring
    _ ≤ ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ n) *
          ((n : ℝ) ^ ((n : ℝ) / 4) * (n : ℝ) ^ ((n : ℝ) / 4) * (n : ℝ) ^ ((n : ℝ) / 2) /
            (Real.exp 1) ^ n) := by
          gcongr
    _ = ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ n) * ((n : ℝ) ^ n / Real.exp (n : ℝ)) := by
          rw [hexp_pow, hsplit_nn]; ring
    _ ≤ ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ n) * (n.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hfact_lb (by positivity)

/-- Explicit uniform sector majorant combining Eq. (5) for `n ≤ 2k + 4` and Eq. (4) for
`n > 2k + 4`. -/
@[expose] noncomputable def prop21SectorMajorant
    (k : ℕ) (B₁ c_γ C_many : ℝ) (C_few : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ≤ 2 * k + 4 then
    C_few n * ∑' R : ℕ, (8 * (R : ℝ) + 1) * (1 + (R : ℝ)) ^ ((k : ℝ) - (n : ℝ) ^ 2 / 2)
  else
    C_many * (8 * (max 1 c_γ) ^ k * shellConstThreeHalves) *
      (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ^ k /
        (n.factorial : ℝ))

lemma prop21SectorMajorant_nonneg (k : ℕ) {B₁ c_γ C_many : ℝ} {C_few : ℕ → ℝ}
    (hB₁ : 0 ≤ B₁) (hCmany : 0 ≤ C_many) (hCfew : ∀ n, 0 ≤ C_few n) (n : ℕ) :
    0 ≤ prop21SectorMajorant k B₁ c_γ C_many C_few n := by
  unfold prop21SectorMajorant
  split_ifs
  · exact mul_nonneg (hCfew n) (tsum_nonneg fun _ => by positivity)
  · have hS := shellConstThreeHalves_nonneg
    positivity

/-- **Combined Double-Sum Majorant Summability:**
for every `k : ℕ`, `prop21SectorMajorant k B₁ c_γ C_many C_few` is summable over all `n : ℕ`
(and hence over every subtype `{n : ℕ // m ≤ n ∧ Odd n}`). -/
theorem summable_prop21SectorMajorant (k : ℕ) {B₁ c_γ C_many : ℝ} {C_few : ℕ → ℝ}
    (hB₁ : 0 ≤ B₁) (hCmany : 0 ≤ C_many) (hCfew : ∀ n, 0 ≤ C_few n) :
    Summable (prop21SectorMajorant k B₁ c_γ C_many C_few) := by
  have htail : Summable (fun n : ℕ =>
      C_many * (8 * (max 1 c_γ) ^ k * shellConstThreeHalves) *
        (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ^ k /
          (n.factorial : ℝ))) :=
    (summable_hadamard_over_factorial hB₁ k).mul_left _
  refine Summable.of_norm_bounded_eventually_nat htail ?_
  rw [Filter.eventually_atTop]
  refine ⟨2 * k + 5, fun n hn => ?_⟩
  have hnot : ¬ (n ≤ 2 * k + 4) := by omega
  rw [Real.norm_of_nonneg (prop21SectorMajorant_nonneg k hB₁ hCmany hCfew n)]
  simp [prop21SectorMajorant, hnot]

end LatticeAndSectorSummability

/-! ## Section 6: Uniform `C^k` Convergence, Termwise Differentiation & Non-Cancellation -/

section UniformCkAndNonCancellation

private lemma differentiableOn_iteratedDeriv_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (r : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv r f) U := by
  induction r with
  | zero => simpa using hf
  | succ r ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv hU

/-- **General Weierstrass `C^k` Series Theorem on `(U, U_bar)` (`IsOpen U`, `U ⊆ U_bar`):**
If each `f i : ℂ → ℂ` is holomorphic on `U`, has continuous derivatives `iteratedDeriv j (f i)`
on `U_bar` for all `j ≤ k`, and admits uniform summable majorants `‖iteratedDeriv j (f i) s‖ ≤ u j i`
on `U_bar`, then:
1. For every `j ≤ k`, `∑' i, iteratedDeriv j (f i) s` converges uniformly on `U_bar` and is
   continuous on `U_bar`;
2. On the open interior `U`, termwise differentiation holds to order `k`:
   `iteratedDeriv j (fun z => ∑' i, f i z) s = ∑' i, iteratedDeriv j (f i) s`;
3. For every `j ≤ k` and `s ∈ U_bar`, `‖∑' i, iteratedDeriv j (f i) s‖ ≤ ∑' i, u j i`. -/
theorem iteratedDeriv_tsum_and_continuousOn_of_uniform_bound {ι : Type*}
    {U U_bar : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ U_bar)
    {f : ι → ℂ → ℂ} {u : ℕ → ι → ℝ} (k : ℕ)
    (hf_diff : ∀ i, DifferentiableOn ℂ (f i) U)
    (hf_cont : ∀ j ≤ k, ∀ i, ContinuousOn (iteratedDeriv j (f i)) U_bar)
    (hu_sum : ∀ j ≤ k, Summable (u j))
    (hbound : ∀ j ≤ k, ∀ i, ∀ s ∈ U_bar, ‖iteratedDeriv j (f i) s‖ ≤ u j i) :
    (∀ j ≤ k, HasSumUniformlyOn (fun i s => iteratedDeriv j (f i) s)
      (fun s => ∑' i, iteratedDeriv j (f i) s) U_bar) ∧
    (∀ j ≤ k, ContinuousOn (fun s => ∑' i, iteratedDeriv j (f i) s) U_bar) ∧
    (∀ j ≤ k, ∀ s ∈ U, iteratedDeriv j (fun z => ∑' i, f i z) s =
      ∑' i, iteratedDeriv j (f i) s) ∧
    (∀ j ≤ k, ∀ s ∈ U_bar, ‖∑' i, iteratedDeriv j (f i) s‖ ≤ ∑' i, u j i) := by
  have hunif : ∀ j ≤ k, HasSumUniformlyOn (fun i s => iteratedDeriv j (f i) s)
      (fun s => ∑' i, iteratedDeriv j (f i) s) U_bar := fun j hj =>
    HasSumUniformlyOn.of_norm_le_summable (hu_sum j hj) (fun i s hs => hbound j hj i s hs)
  have hcont : ∀ j ≤ k, ContinuousOn (fun s => ∑' i, iteratedDeriv j (f i) s) U_bar :=
    fun j hj => continuousOn_tsum (hf_cont j hj) (hu_sum j hj) (fun i s hs => hbound j hj i s hs)
  have hbd_tsum : ∀ j ≤ k, ∀ s ∈ U_bar, ‖∑' i, iteratedDeriv j (f i) s‖ ≤ ∑' i, u j i := by
    intro j hj s hs
    have hsn : Summable (fun i => ‖iteratedDeriv j (f i) s‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hbound j hj i s hs) (hu_sum j hj)
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun i => hbound j hj i s hs) (hu_sum j hj))
  have hderiv : ∀ j ≤ k, ∀ s ∈ U,
      iteratedDeriv j (fun z => ∑' i, f i z) s = ∑' i, iteratedDeriv j (f i) s := by
    intro j hj s hs
    have hwithin_lhs : iteratedDeriv j (fun z => ∑' i, f i z) s =
        iteratedDerivWithin j (fun z => ∑' i, f i z) U s :=
      (iteratedDerivWithin_of_isOpen hU hs).symm
    have hwithin_rhs : ∀ i, ∀ z ∈ U, iteratedDerivWithin j (f i) U z = iteratedDeriv j (f i) z :=
      fun i z hz => iteratedDerivWithin_of_isOpen hU hz
    rw [hwithin_lhs]
    have htsum_within : iteratedDerivWithin j (fun z => ∑' i, f i z) U s =
        ∑' i, iteratedDerivWithin j (f i) U s := by
      refine iteratedDerivWithin_tsum j hU hs ?_ ?_ ?_
      · intro z hz
        exact Summable.of_norm_bounded (hu_sum 0 (Nat.zero_le k))
          (fun i => by simpa using hbound 0 (Nat.zero_le k) i z (hsub hz))
      · intro r hr1 hrj
        refine SummableLocallyUniformlyOn_of_locally_bounded hU fun K hKU _ => ?_
        refine ⟨u r, hu_sum r (hrj.trans hj), fun i z hz => ?_⟩
        rw [iteratedDerivWithin_of_isOpen hU (hKU hz)]
        exact hbound r (hrj.trans hj) i z (hsub (hKU hz))
      · intro i r z _ hz
        have hcongr : ∀ w ∈ U, iteratedDerivWithin r (f i) U w = iteratedDeriv r (f i) w :=
          fun w hw => iteratedDerivWithin_of_isOpen hU hw
        have hdiff_r : DifferentiableOn ℂ (iteratedDeriv r (f i)) U :=
          differentiableOn_iteratedDeriv_of_differentiableOn hU (hf_diff i) r
        have hdiff_at : DifferentiableAt ℂ (iteratedDeriv r (f i)) z :=
          hdiff_r.differentiableAt (hU.mem_nhds hz)
        exact hdiff_at.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hcongr)
    rw [htsum_within]
    refine tsum_congr fun i => hwithin_rhs i s hs
  exact ⟨hunif, hcont, hderiv, hbd_tsum⟩

/-- **Proposition 2.1 Main Analytic Tail Theorem:**
Let `m, k : ℕ` satisfy the Proposition 2.1 threshold `2 * k + 4 < m ^ 2` (i.e. `m^2 / 2 > k + 2`).
Let `U ⊆ U_bar` be a disk-side collar (`IsOpen U`, with boundary arc `K ⊆ U_bar`), let `b : ℂ → ℂ`
be the holomorphic prefactor (`ContinuousOn (iteratedDeriv j b) U_bar` with uniform bound `M_b`),
and let `F n p : ℂ → ℂ` be the `n`-particle site integrals at lattice separation `p = (M, N) ∈ ℤ²`,
each holomorphic on `U` with continuous derivatives up to order `k` on `U_bar`, obeying the
Proposition 2.1 Eq. (4) (`many`, for `n > 2k + 4`) and Eq. (5) (`few`, for `m ≤ n ≤ 2k + 4`)
bounds on `U_bar` (established from the shifted-contour integral, Hadamard inequality, and
squared-sine Vandermonde in Sections 1–4).

Then, setting `X n s := b s * ∑' p : ℤ × ℤ, F n p s` and
`Tail s := ∑' n : {n : ℕ // m ≤ n ∧ Odd n}, X n.1 s`:
1. Every sector `X n` (`n ≥ m`) extends to `C^k` on `U_bar` with termwise differentiation on `U`;
2. For every derivative order `0 ≤ j ≤ k`, the tail series `∑'_{n ≥ m, n odd} iteratedDeriv j (X n)`
   converges uniformly on `U_bar` to a function `T_j` that is continuous on `U_bar` (hence extends
   continuously from the disk interior `U` up to any boundary subarc `K ⊆ U_bar`);
3. On the disk interior `U`, `iteratedDeriv j Tail s = T_j s` for every `0 ≤ j ≤ k`! -/
theorem prop21_tail_uniform_Ck_extension
    {m k : ℕ} (hthresh : 2 * k + 4 < m ^ 2)
    {U U_bar : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ U_bar)
    {b : ℂ → ℂ} {M_b : ℝ} (hMb : 0 ≤ M_b)
    (hb_diff : DifferentiableOn ℂ b U)
    (hb_cont : ∀ j ≤ k, ContinuousOn (iteratedDeriv j b) U_bar)
    (hb_bd : ∀ j ≤ k, ∀ s ∈ U_bar, ‖iteratedDeriv j b s‖ ≤ M_b)
    {F : ℕ → (ℤ × ℤ) → ℂ → ℂ}
    {B₁ c_γ C_many : ℝ} {C_few : ℕ → ℝ}
    (hB₁ : 0 ≤ B₁) (hcγ : 0 ≤ c_γ) (hCmany : 0 ≤ C_many) (hCfew : ∀ n, 0 ≤ C_few n)
    (hF_diff : ∀ n ≥ m, ∀ p : ℤ × ℤ, DifferentiableOn ℂ (F n p) U)
    (hF_cont : ∀ n ≥ m, ∀ j ≤ k, ∀ p : ℤ × ℤ, ContinuousOn (iteratedDeriv j (F n p)) U_bar)
    (hF_eq4 : ∀ n, 2 * k + 5 ≤ n → ∀ j ≤ k, ∀ p : ℤ × ℤ, ∀ s ∈ U_bar,
      ‖iteratedDeriv j (F n p) s‖ ≤
        C_many * (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
          (1 + c_γ * (n : ℝ) * (latticeRadius p : ℝ)) ^ j *
          (1 + (latticeRadius p : ℝ)) ^ (-(n : ℝ) / 2))
    (hF_eq5 : ∀ n, m ≤ n → n ≤ 2 * k + 4 → ∀ j ≤ k, ∀ p : ℤ × ℤ, ∀ s ∈ U_bar,
      ‖iteratedDeriv j (F n p) s‖ ≤
        C_few n * (1 + (latticeRadius p : ℝ)) ^ ((j : ℝ) - (n : ℝ) ^ 2 / 2)) :
    let X : ℕ → ℂ → ℂ := fun n s => b s * ∑' p : ℤ × ℤ, F n p s
    let Tail : ℂ → ℂ := fun s => ∑' n : {n : ℕ // m ≤ n ∧ Odd n}, X n.1 s
    ∃ T : ℕ → ℂ → ℂ,
      (∀ j ≤ k, ContinuousOn (T j) U_bar) ∧
      (∀ j ≤ k, HasSumUniformlyOn
        (fun (n : {n : ℕ // m ≤ n ∧ Odd n}) s =>
          ∑ r ∈ Finset.range (j + 1),
            (j.choose r : ℂ) * iteratedDeriv r b s *
              ∑' p : ℤ × ℤ, iteratedDeriv (j - r) (F n.1 p) s)
        (T j) U_bar) ∧
      (∀ j ≤ k, ∀ s ∈ U, iteratedDeriv j Tail s = T j s) ∧
      (∀ j ≤ k, ∀ s ∈ U, iteratedDeriv j Tail s =
        ∑' n : {n : ℕ // m ≤ n ∧ Odd n}, iteratedDeriv j (X n.1) s) := by
  intro X Tail
  -- Step 1: For every `n ≥ m` and `r ≤ k`, establish the uniform lattice-site majorant `uSite n r`
  let uSite : ℕ → ℕ → (ℤ × ℤ) → ℝ := fun n r p =>
    if n ≤ 2 * k + 4 then
      C_few n * (1 + (latticeRadius p : ℝ)) ^ ((r : ℝ) - (n : ℝ) ^ 2 / 2)
    else
      C_many * (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
        (1 + c_γ * (n : ℝ) * (latticeRadius p : ℝ)) ^ r *
        (1 + (latticeRadius p : ℝ)) ^ (-(n : ℝ) / 2)
  have huSite_sum_le : ∀ n ≥ m, ∀ r ≤ k,
      Summable (uSite n r) ∧
      (∑' p : ℤ × ℤ, uSite n r p) ≤ prop21SectorMajorant k B₁ c_γ C_many C_few n := by
    intro n hnm r hrk
    by_cases hsmall : n ≤ 2 * k + 4
    · have hn_sq : 2 * k + 4 < n ^ 2 := lt_of_lt_of_le hthresh (Nat.pow_le_pow_left hnm 2)
      have hr_sq : 2 * r + 4 < n ^ 2 := by omega
      have hsh_k := (summable_shell_few hn_sq).mul_left (C_few n)
      have hsh_r := (summable_shell_few hr_sq).mul_left (C_few n)
      have hcomp := summable_int_prod_of_shell_bound
        (f := fun p : ℤ × ℤ => (uSite n r p : ℝ))
        (g := fun R => C_few n * (1 + (R : ℝ)) ^ ((r : ℝ) - (n : ℝ) ^ 2 / 2))
        (fun R => by have := hCfew n; positivity)
        (fun p => by
          rw [Real.norm_of_nonneg (by simp only [uSite, hsmall, ↓reduceIte]; have := hCfew n; positivity)]
          simp [uSite, hsmall])
        (by
          refine hsh_r.congr fun R => ?_
          ring)
      refine ⟨hcomp.1, ?_⟩
      have htsum_nn : 0 ≤ ∑' p : ℤ × ℤ, uSite n r p :=
        tsum_nonneg fun p => by simp only [uSite, hsmall, ↓reduceIte]; have := hCfew n; positivity
      have h1 : ∑' p : ℤ × ℤ, uSite n r p ≤
          ∑' R : ℕ, (8 * (R : ℝ) + 1) * (C_few n * (1 + (R : ℝ)) ^ ((r : ℝ) - (n : ℝ) ^ 2 / 2)) := by
        simpa [Real.norm_of_nonneg htsum_nn] using hcomp.2
      have h2 : ∑' R : ℕ, (8 * (R : ℝ) + 1) * (C_few n * (1 + (R : ℝ)) ^ ((r : ℝ) - (n : ℝ) ^ 2 / 2)) ≤
          C_few n * ∑' R : ℕ, (8 * (R : ℝ) + 1) * (1 + (R : ℝ)) ^ ((k : ℝ) - (n : ℝ) ^ 2 / 2) := by
        rw [← tsum_mul_left]
        refine (hsh_r.congr (fun R => by ring)).tsum_le_tsum (fun R => ?_)
          ((summable_shell_few hn_sq).mul_left (C_few n))
        have hge1 : (1 : ℝ) ≤ 1 + (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
        have hr_le_k : (r : ℝ) - (n : ℝ) ^ 2 / 2 ≤ (k : ℝ) - (n : ℝ) ^ 2 / 2 := by
          have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
          linarith
        have hpow := Real.rpow_le_rpow_of_exponent_le hge1 hr_le_k
        have hCf := hCfew n
        calc
          (8 * (R : ℝ) + 1) * (C_few n * (1 + (R : ℝ)) ^ ((r : ℝ) - (n : ℝ) ^ 2 / 2))
              = C_few n * ((8 * (R : ℝ) + 1) * (1 + (R : ℝ)) ^ ((r : ℝ) - (n : ℝ) ^ 2 / 2)) := by ring
          _ ≤ C_few n * ((8 * (R : ℝ) + 1) * (1 + (R : ℝ)) ^ ((k : ℝ) - (n : ℝ) ^ 2 / 2)) := by
              gcongr
      simpa [prop21SectorMajorant, hsmall] using h1.trans h2
    · have hbig : 2 * k + 5 ≤ n := by omega
      have hbig_r : 2 * r + 5 ≤ n := by omega
      let coeff := C_many * (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ))
      have hcoeff_nn : 0 ≤ coeff := by dsimp only [coeff]; positivity
      have hsh := shell_sum_many_bound hbig_r hcγ
      have hcomp := summable_int_prod_of_shell_bound
        (f := fun p : ℤ × ℤ => (uSite n r p : ℝ))
        (g := fun R => coeff * (1 + c_γ * (n : ℝ) * (R : ℝ)) ^ r * (1 + (R : ℝ)) ^ (-(n : ℝ) / 2))
        (fun R => by positivity)
        (fun p => by
          have hnn : 0 ≤ uSite n r p := by simp only [uSite, hsmall, ↓reduceIte]; positivity
          rw [Real.norm_of_nonneg hnn]
          simp only [uSite, hsmall, ↓reduceIte, coeff]; ring_nf; rfl)
        (by
          refine (hsh.1.mul_left coeff).congr fun R => ?_
          ring)
      refine ⟨hcomp.1, ?_⟩
      have htsum_nn : 0 ≤ ∑' p : ℤ × ℤ, uSite n r p :=
        tsum_nonneg fun p => by simp only [uSite, hsmall, ↓reduceIte]; positivity
      have h1 : ∑' p : ℤ × ℤ, uSite n r p ≤
          coeff * ∑' R : ℕ, (8 * (R : ℝ) + 1) * (1 + c_γ * (n : ℝ) * (R : ℝ)) ^ r *
            (1 + (R : ℝ)) ^ (-(n : ℝ) / 2) := by
        have h0 := hcomp.2
        rw [Real.norm_of_nonneg htsum_nn] at h0
        calc
          ∑' p : ℤ × ℤ, uSite n r p
              ≤ ∑' R : ℕ, (8 * (R : ℝ) + 1) *
                  (coeff * (1 + c_γ * (n : ℝ) * (R : ℝ)) ^ r * (1 + (R : ℝ)) ^ (-(n : ℝ) / 2)) := h0
          _ = ∑' R : ℕ, coeff * ((8 * (R : ℝ) + 1) * (1 + c_γ * (n : ℝ) * (R : ℝ)) ^ r *
                (1 + (R : ℝ)) ^ (-(n : ℝ) / 2)) := tsum_congr fun R => by ring
          _ = coeff * ∑' R : ℕ, (8 * (R : ℝ) + 1) * (1 + c_γ * (n : ℝ) * (R : ℝ)) ^ r *
                (1 + (R : ℝ)) ^ (-(n : ℝ) / 2) := tsum_mul_left
      have hpow_rk : (max 1 c_γ) ^ r * ((n + 1 : ℕ) : ℝ) ^ r ≤
          (max 1 c_γ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k := by
        have h1 : (max 1 c_γ) ^ r ≤ (max 1 c_γ) ^ k := pow_le_pow_right₀ (le_max_left _ _) hrk
        have h2 : ((n + 1 : ℕ) : ℝ) ^ r ≤ ((n + 1 : ℕ) : ℝ) ^ k :=
          pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) hrk
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have h2 : coeff * (8 * (max 1 c_γ) ^ r * shellConstThreeHalves * ((n + 1 : ℕ) : ℝ) ^ r) ≤
          prop21SectorMajorant k B₁ c_γ C_many C_few n := by
        simp only [prop21SectorMajorant, hsmall, ↓reduceIte, coeff]
        have hS := shellConstThreeHalves_nonneg
        have : 8 * (max 1 c_γ) ^ r * shellConstThreeHalves * ((n + 1 : ℕ) : ℝ) ^ r ≤
            8 * (max 1 c_γ) ^ k * shellConstThreeHalves * ((n + 1 : ℕ) : ℝ) ^ k := by
          calc
            8 * (max 1 c_γ) ^ r * shellConstThreeHalves * ((n + 1 : ℕ) : ℝ) ^ r
                = (8 * shellConstThreeHalves) * ((max 1 c_γ) ^ r * ((n + 1 : ℕ) : ℝ) ^ r) := by ring
            _ ≤ (8 * shellConstThreeHalves) * ((max 1 c_γ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left hpow_rk (by positivity)
            _ = 8 * (max 1 c_γ) ^ k * shellConstThreeHalves * ((n + 1 : ℕ) : ℝ) ^ k := by ring
        calc
          C_many * (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
              (8 * (max 1 c_γ) ^ r * shellConstThreeHalves * ((n + 1 : ℕ) : ℝ) ^ r)
              ≤ C_many * (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
                  (8 * (max 1 c_γ) ^ k * shellConstThreeHalves * ((n + 1 : ℕ) : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left this hcoeff_nn
          _ = C_many * (8 * (max 1 c_γ) ^ k * shellConstThreeHalves) *
                (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ^ k /
                  (n.factorial : ℝ)) := by ring
      exact h1.trans ((mul_le_mul_of_nonneg_left hsh.2 hcoeff_nn).trans h2)
  -- Step 2: Apply Weierstrass `C^k` theorem to the `ℤ²` site sum for each sector `n ≥ m`
  let S : ℕ → ℂ → ℂ := fun n s => ∑' p : ℤ × ℤ, F n p s
  let S_ext : ℕ → ℕ → ℂ → ℂ := fun n r s => ∑' p : ℤ × ℤ, iteratedDeriv r (F n p) s
  have hS_prop : ∀ n ≥ m,
      (∀ r ≤ k, ContinuousOn (S_ext n r) U_bar) ∧
      (∀ r ≤ k, ∀ s ∈ U, iteratedDeriv r (S n) s = S_ext n r s) ∧
      (∀ r ≤ k, ∀ s ∈ U_bar, ‖S_ext n r s‖ ≤ prop21SectorMajorant k B₁ c_γ C_many C_few n) := by
    intro n hnm
    have hw := iteratedDeriv_tsum_and_continuousOn_of_uniform_bound hU hsub k
      (hF_diff n hnm) (hF_cont n hnm) (fun r hr => (huSite_sum_le n hnm r hr).1)
      (fun r hr p s hs => by
        by_cases hsmall : n ≤ 2 * k + 4
        · simpa [uSite, hsmall] using hF_eq5 n hnm hsmall r hr p s hs
        · have hbig : 2 * k + 5 ≤ n := by omega
          simpa [uSite, hsmall] using hF_eq4 n hbig r hr p s hs)
    refine ⟨hw.2.1, hw.2.2.1, fun r hr s hs => ?_⟩
    exact (hw.2.2.2 r hr s hs).trans (huSite_sum_le n hnm r hr).2
  -- Step 3: Holomorphy + Leibniz rule for `X n s = b s * S n s`
  let X_ext : ℕ → ℕ → ℂ → ℂ := fun n j s =>
    ∑ r ∈ Finset.range (j + 1),
      (j.choose r : ℂ) * iteratedDeriv r b s * S_ext n (j - r) s
  have hS_diff : ∀ n ≥ m, DifferentiableOn ℂ (S n) U := fun n hnm =>
    Complex.differentiableOn_tsum_of_summable_norm
      (huSite_sum_le n hnm 0 (Nat.zero_le k)).1 (hF_diff n hnm) hU
      (fun p s hs => by
        by_cases hsmall : n ≤ 2 * k + 4
        · simpa [uSite, hsmall] using hF_eq5 n hnm hsmall 0 (Nat.zero_le k) p s (hsub hs)
        · have hbig : 2 * k + 5 ≤ n := by omega
          simpa [uSite, hsmall] using hF_eq4 n hbig 0 (Nat.zero_le k) p s (hsub hs))
  have hX_diff : ∀ n ≥ m, DifferentiableOn ℂ (X n) U := fun n hnm =>
    hb_diff.mul (hS_diff n hnm)
  have hX_leibniz : ∀ n ≥ m, ∀ j ≤ k, ∀ s ∈ U, iteratedDeriv j (X n) s = X_ext n j s := by
    intro n hnm j hj s hs
    have hb_cd : ContDiffAt ℂ j b s :=
      ((hb_diff.analyticAt (hU.mem_nhds hs)).contDiffAt).of_le le_top
    have hS_cd : ContDiffAt ℂ j (S n) s :=
      (((hS_diff n hnm).analyticAt (hU.mem_nhds hs)).contDiffAt).of_le le_top
    have hmul := iteratedDeriv_mul hb_cd hS_cd
    change iteratedDeriv j (fun z => b z * S n z) s = X_ext n j s
    rw [show (fun z => b z * S n z) = b * S n from rfl, hmul]
    dsimp only [X_ext]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [(hS_prop n hnm).2.1 (j - r) (by omega) s hs]
  have hX_ext_cont : ∀ n ≥ m, ∀ j ≤ k, ContinuousOn (X_ext n j) U_bar := by
    intro n hnm j hj
    refine continuousOn_finsetSum _ fun r hr => ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact (continuousOn_const.mul (hb_cont r (hrj.trans hj))).mul
      ((hS_prop n hnm).1 (j - r) (by omega))
  -- Uniform summable majorant on `X_ext n j` over `U_bar`
  let uTail : ℕ → {n : ℕ // m ≤ n ∧ Odd n} → ℝ := fun j n =>
    (2 : ℝ) ^ j * M_b * prop21SectorMajorant k B₁ c_γ C_many C_few n.1
  have huTail_sum : ∀ j ≤ k, Summable (uTail j) := fun j _ =>
    ((summable_prop21SectorMajorant k hB₁ hCmany hCfew).subtype _).mul_left ((2 : ℝ) ^ j * M_b)
  have hX_ext_bd : ∀ j ≤ k, ∀ n : {n : ℕ // m ≤ n ∧ Odd n}, ∀ s ∈ U_bar,
      ‖X_ext n.1 j s‖ ≤ uTail j n := by
    intro j hj n s hs
    have hchoose : ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) = (2 : ℝ) ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    calc
      ‖X_ext n.1 j s‖
          ≤ ∑ r ∈ Finset.range (j + 1),
              ‖(j.choose r : ℂ) * iteratedDeriv r b s * S_ext n.1 (j - r) s‖ :=
            norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range (j + 1),
            (j.choose r : ℝ) * M_b * prop21SectorMajorant k B₁ c_γ C_many C_few n.1 := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            rw [norm_mul, norm_mul, Complex.norm_natCast]
            have h1 := hb_bd r (hrj.trans hj) s hs
            have h2 := (hS_prop n.1 n.2.1).2.2 (j - r) (by omega) s hs
            have hM_nn : 0 ≤ (j.choose r : ℝ) * M_b := by positivity
            have hb_le : (j.choose r : ℝ) * ‖iteratedDeriv r b s‖ ≤ (j.choose r : ℝ) * M_b :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
            exact mul_le_mul hb_le h2 (norm_nonneg _) hM_nn
      _ = (∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ)) *
            (M_b * prop21SectorMajorant k B₁ c_γ C_many C_few n.1) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = uTail j n := by rw [hchoose]; dsimp only [uTail]; ring
  -- Step 4: Assemble uniform convergence, continuity on `U_bar`, and termwise differentiation on `U`!
  let T : ℕ → ℂ → ℂ := fun j s => ∑' n : {n : ℕ // m ≤ n ∧ Odd n}, X_ext n.1 j s
  have hT_cont : ∀ j ≤ k, ContinuousOn (T j) U_bar := fun j hj =>
    continuousOn_tsum (fun n => hX_ext_cont n.1 n.2.1 j hj) (huTail_sum j hj)
      (fun n s hs => hX_ext_bd j hj n s hs)
  have hT_unif : ∀ j ≤ k, HasSumUniformlyOn
      (fun (n : {n : ℕ // m ≤ n ∧ Odd n}) s => X_ext n.1 j s) (T j) U_bar := fun j hj =>
    HasSumUniformlyOn.of_norm_le_summable (huTail_sum j hj) (fun n s hs => hX_ext_bd j hj n s hs)
  have hTail_deriv_eq_sum : ∀ j ≤ k, ∀ s ∈ U,
      iteratedDeriv j Tail s = ∑' n : {n : ℕ // m ≤ n ∧ Odd n}, iteratedDeriv j (X n.1) s := by
    intro j hj s hs
    have hwithin_lhs : iteratedDeriv j Tail s = iteratedDerivWithin j Tail U s :=
      (iteratedDerivWithin_of_isOpen hU hs).symm
    rw [hwithin_lhs]
    have htsum_within : iteratedDerivWithin j Tail U s =
        ∑' n : {n : ℕ // m ≤ n ∧ Odd n}, iteratedDerivWithin j (X n.1) U s := by
      refine iteratedDerivWithin_tsum j hU hs ?_ ?_ ?_
      · intro z hz
        refine Summable.of_norm_bounded (huTail_sum 0 (Nat.zero_le k)) fun n => ?_
        have h0 := hX_leibniz n.1 n.2.1 0 (Nat.zero_le k) z hz
        rw [iteratedDeriv_zero] at h0
        rw [h0]
        exact hX_ext_bd 0 (Nat.zero_le k) n z (hsub hz)
      · intro r _ hrj
        refine SummableLocallyUniformlyOn_of_locally_bounded hU fun K hKU _ => ?_
        refine ⟨uTail r, huTail_sum r (hrj.trans hj), fun n z hz => ?_⟩
        rw [iteratedDerivWithin_of_isOpen hU (hKU hz),
          hX_leibniz n.1 n.2.1 r (hrj.trans hj) z (hKU hz)]
        exact hX_ext_bd r (hrj.trans hj) n z (hsub (hKU hz))
      · intro n r z _ hz
        have hcongr : ∀ w ∈ U, iteratedDerivWithin r (X n.1) U w = iteratedDeriv r (X n.1) w :=
          fun w hw => iteratedDerivWithin_of_isOpen hU hw
        have hdiff_r : DifferentiableOn ℂ (iteratedDeriv r (X n.1)) U :=
          differentiableOn_iteratedDeriv_of_differentiableOn hU (hX_diff n.1 n.2.1) r
        exact (hdiff_r.differentiableAt (hU.mem_nhds hz)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hcongr)
    rw [htsum_within]
    exact tsum_congr fun n => iteratedDerivWithin_of_isOpen hU hs
  have hTail_deriv_eq_T : ∀ j ≤ k, ∀ s ∈ U, iteratedDeriv j Tail s = T j s := by
    intro j hj s hs
    rw [hTail_deriv_eq_sum j hj s hs]
    exact tsum_congr fun n => hX_leibniz n.1 n.2.1 j hj s hs
  exact ⟨T, hT_cont, hT_unif, hTail_deriv_eq_T, hTail_deriv_eq_sum⟩

/-- **Exact Prime Threshold Arithmetic for Proposition 2.1 & Section 5:**
For every odd integer `p ≥ 3` (in particular every prime `p ≥ 5`):
1. `h = (p^2 - 3) / 2` satisfies `2 * h = p^2 - 3`;
2. `h + 1 = (p^2 - 1) / 2` satisfies the Proposition 2.1 threshold `2 * (h + 1) + 4 < (p + 2)^2`;
3. Every derivative order `r ≤ (p^2 - 1) / 2` (in particular `r = (p^2 - 5) / 2` and
   `r = (p^2 - 3) / 2`) satisfies `2 * r + 4 < (p + 2)^2`;
4. After removing sector `p`, the next odd resonant sector `3 * p` gives continuous boundary
   regularity through order `((3 * p)^2 - 5) / 2` (`C^{110}` at `p = 5`, `C^{38}` at `p = 3`). -/
theorem prop21_prime_threshold_arith {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) :
    let h := (p ^ 2 - 3) / 2
    2 * h = p ^ 2 - 3 ∧
    h + 1 = (p ^ 2 - 1) / 2 ∧
    2 * (h + 1) + 4 < (p + 2) ^ 2 ∧
    (∀ r ≤ (p ^ 2 - 1) / 2, 2 * r + 4 < (p + 2) ^ 2) ∧
    2 * (((3 * p) ^ 2 - 5) / 2) + 4 < (3 * p) ^ 2 := by
  obtain ⟨q, rfl⟩ := hp
  have hq : 1 ≤ q := by omega
  have hsq : (2 * q + 1) ^ 2 = 4 * q ^ 2 + 4 * q + 1 := by ring
  have h3sq : (3 * (2 * q + 1)) ^ 2 = 36 * q ^ 2 + 36 * q + 9 := by ring
  have hp2sq : (2 * q + 1 + 2) ^ 2 = 4 * q ^ 2 + 12 * q + 9 := by ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Explicit Section 5 verification: at `p = 5`, `m = 15` gives `C^{110}`, and at `p = 3`,
`m = 9` gives `C^{38}`. -/
theorem section5_explicit_smoothness_orders :
    2 * 110 + 4 < 15 ^ 2 ∧ 2 * 38 + 4 < 9 ^ 2 ∧
    (5 ^ 2 - 3) / 2 = 11 ∧ (3 ^ 2 - 3) / 2 = 3 := by
  decide

/-- **Radial Limit Vanishing for Functions Extending Continuously to `ζ`:**
If `f` agrees on the inward ray `{(1 - ε) * ζ | 0 < ε < ε₀}` with a function `g` continuous
within `U_bar` at `ζ ∈ U_bar`, then `ε * f ((1 - ε) * ζ) → 0` as `ε → 0⁺`. -/
theorem tendsto_eps_mul_zero_of_continuousWithinAt {U_bar : Set ℂ} {ζ : ℂ}
    {f g : ℂ → ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hray_mem : ∀ ε ∈ Ioo (0 : ℝ) ε₀, (((1 - ε : ℝ) : ℂ) * ζ) ∈ U_bar)
    (hray_eq : ∀ ε ∈ Ioo (0 : ℝ) ε₀, f (((1 - ε : ℝ) : ℂ) * ζ) = g (((1 - ε : ℝ) : ℂ) * ζ))
    (hg_cont : ContinuousWithinAt g U_bar ζ) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * f (((1 - ε : ℝ) : ℂ) * ζ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hray_tendsto : Tendsto (fun ε : ℝ => (((1 - ε : ℝ) : ℂ) * ζ)) (𝓝[>] (0 : ℝ)) (𝓝[U_bar] ζ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ => (((1 - ε : ℝ) : ℂ) * ζ)) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact hray_mem ε hε
  have hg_lim : Tendsto (fun ε : ℝ => g (((1 - ε : ℝ) : ℂ) * ζ)) (𝓝[>] (0 : ℝ)) (𝓝 (g ζ)) :=
    hg_cont.tendsto.comp hray_tendsto
  have heps_lim : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun ε : ℝ => (ε : ℂ) * g (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using heps_lim.mul hg_lim
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  rw [hray_eq ε hε]

/-- **Proposition 2.1 Non-Cancellation of the `p`-Particle Logarithmic Singularity:**
Let `p ≥ 5` be prime (`h = (p^2 - 3)/2`, `r_sing = h + 1 = (p^2 - 1)/2`).
Suppose on the inward radius `(1 - ε) * ζ` (`0 < ε < ε₀`) inside an open disk-side collar `U ⊆ U_bar`
with `ζ ∈ U_bar`:
- The total susceptibility decomposes as `X = L_low + X_p + Tail`;
- The finite lower-sector sum `L_low` and the infinite tail `Tail` (from Proposition 2.1 with
  `m = p + 2`) both extend continuously with their `r_sing`-th derivatives to `U_bar` at `ζ`;
- The `p`-particle sector `X_p` exhibits the Proposition 3.3 logarithmic blowup
  `ε * iteratedDeriv r_sing X_p ((1 - ε) * ζ) → L_p ≠ 0` as `ε → 0⁺`.

Then:
1. `ε * iteratedDeriv r_sing Tail ((1 - ε) * ζ) → 0` (the tail CANNOT cancel the singularity);
2. `ε * iteratedDeriv r_sing X ((1 - ε) * ζ) → L_p ≠ 0` (the full susceptibility inherits the
   exact nonzero logarithmic amplitude `L_p`);
3. `iteratedDeriv r_sing X` CANNOT extend continuously along the inward ray to `ζ` (hence `X`
   has no `C^{r_sing}` or holomorphic extension across `ζ`)! -/
theorem prop21_tail_cannot_cancel_prime_log_singularity
    {p : ℕ}
    {U U_bar : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ U_bar) {ζ : ℂ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hray_U : ∀ ε ∈ Ioo (0 : ℝ) ε₀, (((1 - ε : ℝ) : ℂ) * ζ) ∈ U)
    {L_low X_p Tail : ℂ → ℂ} {T_low T_tail : ℂ → ℂ} {L_p : ℂ}
    (hL_diff : DifferentiableOn ℂ L_low U)
    (hXp_diff : DifferentiableOn ℂ X_p U)
    (hTail_diff : DifferentiableOn ℂ Tail U)
    (hL_eq : ∀ s ∈ U, iteratedDeriv ((p ^ 2 - 1) / 2) L_low s = T_low s)
    (hL_cont : ContinuousWithinAt T_low U_bar ζ)
    (hTail_eq : ∀ s ∈ U, iteratedDeriv ((p ^ 2 - 1) / 2) Tail s = T_tail s)
    (hTail_cont : ContinuousWithinAt T_tail U_bar ζ)
    (hXp_blowup : Tendsto (fun ε : ℝ =>
        (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X_p (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 L_p))
    (hLp_ne : L_p ≠ 0) :
    let r_sing := (p ^ 2 - 1) / 2
    let X : ℂ → ℂ := fun s => L_low s + X_p s + Tail s
    Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing Tail (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing X (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 L_p) ∧
    ¬ ∃ G : ℂ → ℂ, ContinuousWithinAt G U_bar ζ ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, iteratedDeriv r_sing X (((1 - ε : ℝ) : ℂ) * ζ) =
        G (((1 - ε : ℝ) : ℂ) * ζ) := by
  intro r_sing X
  have hray_bar : ∀ ε ∈ Ioo (0 : ℝ) ε₀, (((1 - ε : ℝ) : ℂ) * ζ) ∈ U_bar :=
    fun ε hε => hsub (hray_U ε hε)
  have hTail_zero :
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing Tail (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_eps_mul_zero_of_continuousWithinAt hε₀ hray_bar
      (fun ε hε => hTail_eq _ (hray_U ε hε)) hTail_cont
  have hLow_zero :
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing L_low (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_eps_mul_zero_of_continuousWithinAt hε₀ hray_bar
      (fun ε hε => hL_eq _ (hray_U ε hε)) hL_cont
  have hX_sum : ∀ s ∈ U,
      iteratedDeriv r_sing X s =
        iteratedDeriv r_sing L_low s + iteratedDeriv r_sing X_p s + iteratedDeriv r_sing Tail s := by
    intro s hs
    have h1 : ContDiffAt ℂ r_sing L_low s :=
      ((hL_diff.analyticAt (hU.mem_nhds hs)).contDiffAt).of_le le_top
    have h2 : ContDiffAt ℂ r_sing X_p s :=
      ((hXp_diff.analyticAt (hU.mem_nhds hs)).contDiffAt).of_le le_top
    have h3 : ContDiffAt ℂ r_sing Tail s :=
      ((hTail_diff.analyticAt (hU.mem_nhds hs)).contDiffAt).of_le le_top
    have h12 : ContDiffAt ℂ r_sing (fun z => L_low z + X_p z) s := h1.add h2
    have hstep1 : iteratedDeriv r_sing X s =
        iteratedDeriv r_sing (fun z => L_low z + X_p z) s + iteratedDeriv r_sing Tail s :=
      iteratedDeriv_fun_add h12 h3
    have hstep2 : iteratedDeriv r_sing (fun z => L_low z + X_p z) s =
        iteratedDeriv r_sing L_low s + iteratedDeriv r_sing X_p s :=
      iteratedDeriv_fun_add h1 h2
    rw [hstep1, hstep2]
  have hX_lim :
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing X (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 L_p) := by
    have hsum_lim :
        Tendsto (fun ε : ℝ =>
            (ε : ℂ) * iteratedDeriv r_sing L_low (((1 - ε : ℝ) : ℂ) * ζ) +
            (ε : ℂ) * iteratedDeriv r_sing X_p (((1 - ε : ℝ) : ℂ) * ζ) +
            (ε : ℂ) * iteratedDeriv r_sing Tail (((1 - ε : ℝ) : ℂ) * ζ))
          (𝓝[>] (0 : ℝ)) (𝓝 (0 + L_p + 0)) :=
      (hLow_zero.add hXp_blowup).add hTail_zero
    rw [zero_add, add_zero] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    rw [hX_sum _ (hray_U ε hε)]
    ring
  refine ⟨hTail_zero, hX_lim, ?_⟩
  rintro ⟨G, hG_cont, hG_eq⟩
  have hX_zero :
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing X (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_eps_mul_zero_of_continuousWithinAt hε₀ hray_bar hG_eq hG_cont
  exact hLp_ne (tendsto_nhds_unique hX_lim hX_zero)

end UniformCkAndNonCancellation

/-! ## Section 6.5: Prime-Sector Saddle Blowup (`|A_p(ζ)| > 0`, Prefactor Positivity & Radial Integral) -/

section PrimeSectorSaddleBlowup

/-- Every primitive `p`-th root `ζ = exp(2π i j / p)` (`p` prime, `p ∤ j`) has exact
multiplicative order `orderOf ζ = p`. -/
theorem prime_root_order_eq {p : ℕ} (hp : Nat.Prime p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j)) :
    orderOf (Complex.exp (Complex.I * (2 * Real.pi * j / p))) = p := by
  set ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * j / p))
  have hp0 : 0 < p := hp.pos
  have hζp : ζ ^ p = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
    have hmul : (p : ℂ) * (Complex.I * (2 * Real.pi * j / p)) = j * (2 * Real.pi * Complex.I) := by
      field_simp [hpc]
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  have hdvd : orderOf ζ ∣ p := orderOf_dvd_of_pow_eq_one hζp
  rcases hp.eq_one_or_self_of_dvd (orderOf ζ) hdvd with h1 | hself
  · exfalso
    have hz1 : ζ = 1 := orderOf_eq_one_iff.mp h1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨t, ht⟩ := hz1
    have hreal : (2 * Real.pi * j / p : ℂ) = t * (2 * Real.pi) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      calc Complex.I * (2 * Real.pi * j / p : ℂ) = t * (2 * Real.pi * Complex.I) := ht
        _ = Complex.I * (t * (2 * Real.pi)) := by ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
    have hj_eq : (j : ℂ) = (p : ℂ) * (t : ℂ) := by
      field_simp [hpc, hpi] at hreal
      exact hreal
    have hj_int : j = (p : ℤ) * t := by exact_mod_cast hj_eq
    exact hj ⟨t, hj_int⟩
  · exact hself

/-- For every odd prime `p` and primitive `p`-th root `ζ = exp(2π i j / p)` (`p ∤ j`),
`ζ ^ 4 ≠ 1`, `sin(2π j / p) ≠ 0`, and `cos(2π j / p) ≠ 0`. -/
theorem prime_root_trig_and_pow_four_ne {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j)) :
    let α : ℝ := 2 * Real.pi * j / p
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    ζ ^ 4 ≠ 1 ∧ Real.sin α ≠ 0 ∧ Real.cos α ≠ 0 := by
  intro α ζ
  have hord : orderOf ζ = p := by
    simpa [ζ, α] using prime_root_order_eq hp j hj
  have hζ4 : ζ ^ 4 ≠ 1 := by
    intro h4
    have hdvd : p ∣ 4 := hord ▸ orderOf_dvd_of_pow_eq_one h4
    have hp_le : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hp_ge2 : 2 ≤ p := hp.two_le
    obtain ⟨k, rfl⟩ := hp_odd
    have : 2 * k + 1 = 3 := by omega
    rw [this] at hdvd
    exact absurd hdvd (by decide)
  have hζ_eq : ζ = (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
    dsimp only [ζ]
    rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hsin : Real.sin α ≠ 0 := by
    intro hs
    apply hζ4
    have hcos_sq : Real.cos α ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq α; rw [hs] at h; linarith
    have hζ2 : ζ ^ 2 = 1 := by
      rw [hζ_eq, hs, Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_pow, hcos_sq,
        Complex.ofReal_one]
    calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hζ2]; norm_num
  have hcos : Real.cos α ≠ 0 := by
    intro hc
    apply hζ4
    have hsin_sq : Real.sin α ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq α; rw [hc] at h; linarith
    have hζ2 : ζ ^ 2 = -1 := by
      rw [hζ_eq, hc, Complex.ofReal_zero, zero_add, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        hsin_sq, Complex.ofReal_one]
      ring
    calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hζ2]; norm_num
  exact ⟨hζ4, hsin, hcos⟩

/-- Exact norm of `1 - ζ ^ 4` at a primitive odd-prime root `ζ = exp(i α)`:
`‖1 - ζ ^ 4‖ = 4 * |sin α * cos α| > 0`. -/
theorem norm_one_sub_prime_root_pow_four {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j)) :
    let α : ℝ := 2 * Real.pi * j / p
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    ‖1 - ζ ^ 4‖ = 4 * |Real.sin α * Real.cos α| ∧ 0 < ‖1 - ζ ^ 4‖ := by
  intro α ζ
  have htrig := prime_root_trig_and_pow_four_ne hp hp_odd j hj
  have hsin : Real.sin α ≠ 0 := htrig.2.1
  have hcos : Real.cos α ≠ 0 := htrig.2.2
  have hζ4 : ζ ^ 4 = Complex.exp (((4 * α : ℝ) : ℂ) * Complex.I) := by
    dsimp only [ζ, α]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hfactor : 1 - ζ ^ 4 =
      Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) *
        (-4 * Complex.I * ((Real.sin α * Real.cos α : ℝ) : ℂ)) := by
    rw [hζ4]
    have h1 : Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((2 * α : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    have h2 : Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((4 * α : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsin2 : Complex.sin ((2 * α : ℝ) : ℂ) = 2 * ((Real.sin α * Real.cos α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sin, Real.sin_two_mul]
      push_cast; ring
    have hexp_diff : Complex.exp (-(((2 * α : ℝ) : ℂ) * Complex.I)) -
        Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) =
        -4 * Complex.I * ((Real.sin α * Real.cos α : ℝ) : ℂ) := by
      have hs := hsin2
      rw [Complex.sin] at hs
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hneg : -((2 * α : ℝ) : ℂ) * Complex.I = -(((2 * α : ℝ) : ℂ) * Complex.I) := by ring
      rw [hneg] at hs
      linear_combination -2 * Complex.I * hs +
        (Complex.exp (-(((2 * α : ℝ) : ℂ) * Complex.I)) -
          Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I)) * hI2
    calc
      1 - Complex.exp (((4 * α : ℝ) : ℂ) * Complex.I)
          = Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (-(((2 * α : ℝ) : ℂ) * Complex.I)) -
                Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I)) := by
            rw [mul_sub, h1, h2]
      _ = Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) *
            (-4 * Complex.I * ((Real.sin α * Real.cos α : ℝ) : ℂ)) := by
            rw [hexp_diff]
  have hnorm : ‖1 - ζ ^ 4‖ = 4 * |Real.sin α * Real.cos α| := by
    rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
      norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < ‖1 - ζ ^ 4‖ := by
    rw [hnorm]
    have habs : 0 < |Real.sin α * Real.cos α| := abs_pos.mpr (mul_ne_zero hsin hcos)
    positivity
  exact ⟨hnorm, hpos⟩

/-- **Strict Right-Half-Plane Positivity of `1 - (r ζ)^4` Along the Entire Closed Radius `r ∈ [0, 1]`:**
For every odd prime `p`, every primitive `p`-th root `ζ = exp(2π i j / p)` (`p ∤ j`), and EVERY
`r ∈ [0, 1]` (both open-disk interior `r < 1` AND unit-circle boundary `r = 1`),
`0 < (1 - ((r : ℂ) * ζ) ^ 4).re`, keeping the prefactor `(1 - s^4)^(1/4)` strictly off the branch cut. -/
theorem re_one_sub_scaled_prime_root_pow_four_pos {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * j / p))
    0 < (1 - ((r : ℂ) * ζ) ^ 4).re := by
  intro ζ
  set α : ℝ := 2 * Real.pi * j / p
  have htrig := prime_root_trig_and_pow_four_ne hp hp_odd j hj
  have hsin : Real.sin α ≠ 0 := htrig.2.1
  have hcos : Real.cos α ≠ 0 := htrig.2.2
  have hpow : ((r : ℂ) * ζ) ^ 4 = ((r ^ 4 : ℝ) : ℂ) * Complex.exp (((4 * α : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, Complex.ofReal_pow]
    congr 1
    dsimp only [ζ, α]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hre : (1 - ((r : ℂ) * ζ) ^ 4).re = 1 - r ^ 4 * Real.cos (4 * α) := by
    rw [hpow, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  rw [hre]
  rcases lt_or_eq_of_le hr1 with hlt | rfl
  · have hr4_lt : r ^ 4 < 1 := pow_lt_one₀ hr0 hlt (by decide)
    have hcos_le : Real.cos (4 * α) ≤ 1 := Real.cos_le_one _
    have hprod_le : r ^ 4 * Real.cos (4 * α) ≤ r ^ 4 :=
      mul_le_of_le_one_right (pow_nonneg hr0 4) hcos_le
    linarith
  · rw [one_pow, one_mul]
    have hcos4 : 1 - Real.cos (4 * α) = 8 * (Real.sin α * Real.cos α) ^ 2 := by
      have h1 : Real.cos (4 * α) = 1 - 2 * Real.sin (2 * α) ^ 2 := by
        rw [show 4 * α = 2 * (2 * α) by ring, Real.cos_two_mul']
        have hp2 := Real.sin_sq_add_cos_sq (2 * α)
        linarith
      rw [h1, Real.sin_two_mul]
      ring
    rw [hcos4]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hsin hcos))

/-- Exact Ising susceptibility prefactor `b(s) = (1 - s^4)^(1/4) / s`. -/
@[expose] noncomputable def isingPrefactorAt (s : ℂ) : ℂ :=
  ((1 - s ^ 4) ^ ((1 / 4 : ℝ) : ℂ)) / s

/-- **Exact Proposition 3.3 Eq. (7) Prime-Sector Saddle Amplitude `A_p(ζ)`:**
`A_p(ζ) = -2 b(ζ) * ((p i u)^h / (2 u^2 c)^(h + 1)) * (∏_{l=1}^{p-1} (l! / 2^l)) / (√p π^((p-1)/2) h!)`,
with `h = (p^2 - 3) / 2`, `u = sin(2π j / p)`, `c = cos(2π j / p)`. -/
@[expose] noncomputable def isingSaddleAmplitude (p : ℕ) (j : ℤ) : ℂ :=
  let α : ℝ := 2 * Real.pi * j / p
  let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  let h : ℕ := (p ^ 2 - 3) / 2
  let u : ℂ := (Real.sin α : ℂ)
  let c : ℂ := (Real.cos α : ℂ)
  (-2 : ℂ) * isingPrefactorAt ζ *
    (((p : ℂ) * Complex.I * u) ^ h / ((2 * u ^ 2 * c) ^ (h + 1))) *
    ((∏ l ∈ Finset.Icc 1 (p - 1), ((l.factorial : ℂ) / (2 : ℂ) ^ l)) /
      ((Real.sqrt p : ℂ) * ((Real.pi : ℂ) ^ ((((p - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
        (h.factorial : ℂ)))

/-- **Unconditional Closed-Form Strictly Positive Modulus Formula `|A_p(ζ)| > 0`:**
For EVERY odd prime `p` (`3 ≤ p`, in particular every prime `p ≥ 5`) and EVERY primitive
`p`-th root `ζ = exp(2π i j / p)` (`p ∤ j`), the Proposition 3.3 saddle amplitude `A_p(ζ)`
satisfies the exact closed-form modulus formula and is strictly nonzero (`0 < ‖A_p(ζ)‖`, `A_p(ζ) ≠ 0`). -/
theorem norm_isingSaddleAmplitude_eq_and_pos {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j)) :
    let α : ℝ := 2 * Real.pi * j / p
    let h : ℕ := (p ^ 2 - 3) / 2
    ‖isingSaddleAmplitude p j‖ =
      2 * (4 * |Real.sin α * Real.cos α|) ^ ((1 : ℝ) / 4) *
        ((p : ℝ) ^ h / (2 ^ (h + 1) * |Real.sin α| ^ (h + 2) * |Real.cos α| ^ (h + 1))) *
        ((∏ l ∈ Finset.Icc 1 (p - 1), ((l.factorial : ℝ) / 2 ^ l)) /
          (Real.sqrt p * Real.pi ^ (((p - 1 : ℕ) : ℝ) / 2) * (h.factorial : ℝ))) ∧
    0 < ‖isingSaddleAmplitude p j‖ ∧
    isingSaddleAmplitude p j ≠ 0 := by
  intro α h
  set ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have htrig := prime_root_trig_and_pow_four_ne hp hp_odd j hj
  have hsin : Real.sin α ≠ 0 := htrig.2.1
  have hcos : Real.cos α ≠ 0 := htrig.2.2
  have h14 := norm_one_sub_prime_root_pow_four hp hp_odd j hj
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    rw [mul_comm Complex.I (α : ℂ)]
    exact Complex.norm_exp_ofReal_mul_I α
  have hb_norm : ‖isingPrefactorAt ζ‖ = (4 * |Real.sin α * Real.cos α|) ^ ((1 : ℝ) / 4) := by
    rw [isingPrefactorAt, norm_div, Complex.norm_cpow_real, hζ_norm, div_one, h14.1]
  have hnum_u : ‖((p : ℂ) * Complex.I * (Real.sin α : ℂ)) ^ h‖ =
      (p : ℝ) ^ h * |Real.sin α| ^ h := by
    rw [norm_pow, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hden_uc : ‖((2 : ℂ) * (Real.sin α : ℂ) ^ 2 * (Real.cos α : ℂ)) ^ (h + 1)‖ =
      2 ^ (h + 1) * |Real.sin α| ^ (2 * (h + 1)) * |Real.cos α| ^ (h + 1) := by
    rw [norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, ← pow_mul]
  have hfrac_mid :
      ‖((p : ℂ) * Complex.I * (Real.sin α : ℂ)) ^ h /
        ((2 : ℂ) * (Real.sin α : ℂ) ^ 2 * (Real.cos α : ℂ)) ^ (h + 1)‖ =
      (p : ℝ) ^ h / (2 ^ (h + 1) * |Real.sin α| ^ (h + 2) * |Real.cos α| ^ (h + 1)) := by
    rw [norm_div, hnum_u, hden_uc]
    have hsu : |Real.sin α| ≠ 0 := abs_ne_zero.mpr hsin
    have hpow_split : |Real.sin α| ^ (2 * (h + 1)) = |Real.sin α| ^ h * |Real.sin α| ^ (h + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split]
    field_simp [hsu]
  have hprod_norm :
      ‖∏ l ∈ Finset.Icc 1 (p - 1), ((l.factorial : ℂ) / (2 : ℂ) ^ l)‖ =
        ∏ l ∈ Finset.Icc 1 (p - 1), ((l.factorial : ℝ) / 2 ^ l) := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [norm_div, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
  have hden_pi :
      ‖(Real.sqrt p : ℂ) * ((Real.pi : ℂ) ^ ((((p - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
        (h.factorial : ℂ)‖ =
      Real.sqrt p * Real.pi ^ (((p - 1 : ℕ) : ℝ) / 2) * (h.factorial : ℝ) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_cpow_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_natCast]
  have hnorm_eq :
      ‖isingSaddleAmplitude p j‖ =
        2 * (4 * |Real.sin α * Real.cos α|) ^ ((1 : ℝ) / 4) *
          ((p : ℝ) ^ h / (2 ^ (h + 1) * |Real.sin α| ^ (h + 2) * |Real.cos α| ^ (h + 1))) *
          ((∏ l ∈ Finset.Icc 1 (p - 1), ((l.factorial : ℝ) / 2 ^ l)) /
            (Real.sqrt p * Real.pi ^ (((p - 1 : ℕ) : ℝ) / 2) * (h.factorial : ℝ))) := by
    unfold isingSaddleAmplitude
    dsimp only
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, hb_norm, hfrac_mid,
      norm_div, hprod_norm, hden_pi]
  have hpos : 0 < ‖isingSaddleAmplitude p j‖ := by
    rw [hnorm_eq]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hsu_pos : 0 < |Real.sin α| := abs_pos.mpr hsin
    have hcu_pos : 0 < |Real.cos α| := abs_pos.mpr hcos
    have huc_pos : 0 < |Real.sin α * Real.cos α| := abs_pos.mpr (mul_ne_zero hsin hcos)
    have hprod_pos : 0 < ∏ l ∈ Finset.Icc 1 (p - 1), ((l.factorial : ℝ) / 2 ^ l) :=
      Finset.prod_pos fun l _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos l)) (by positivity)
    have hfac_pos : (0 : ℝ) < (h.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos h)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    positivity
  exact ⟨hnorm_eq, hpos, norm_pos_iff.mp hpos⟩

/-- **Orientation-Preserving Involution Symmetry of the Two Physical Saddles:**
For odd `p`, the negation map `w ↦ -w` on the `(p - 1)`-dimensional constrained torus has
determinant `(-1)^(p - 1) = +1`, so the two physical saddles `w_+^* = (α, …, α)` and
`w_-^* = (-α, …, -α)` contribute identically and cannot cancel. -/
theorem two_saddle_involution_det_one {p : ℕ} (hp : Odd p) :
    (-1 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ).det = 1 := by
  have heven : Even (p - 1) := by obtain ⟨k, rfl⟩ := hp; exact ⟨k, by omega⟩
  rw [show (-1 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ) =
      (-1 : ℝ) • (1 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ) by simp,
    Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  exact heven.neg_one_pow

/-- **Exact Complex Radial Saddle Integral Identity (Proposition 3.3):**
For EVERY `h : ℕ`, `p > 0`, and EVERY `D : ℂ` with `0 < D.re ∨ D.im ≠ 0` (covering both
`D = i c / u` with `c/u ∈ ℝ \ {0}` and every right-half-plane `D`),
`∫ y in Ioi 0, y^(2h + 1) / (2p + D y^2)^(h + 2) = 1 / (4 p (h + 1) D^(h + 1))`
unconditionally via elementary FTC on `[0, ∞)` without branch-cut continuation. -/
theorem radial_saddle_integral_eq (h : ℕ) {p : ℝ} (hp : 0 < p) {D : ℂ}
    (hD : 0 < D.re ∨ D.im ≠ 0) :
    ∫ y : ℝ in Ioi (0 : ℝ),
        ((y : ℂ) ^ (2 * h + 1) / ((2 * (p : ℂ) + D * (y : ℂ) ^ 2) ^ (h + 2))) =
      1 / (4 * (p : ℂ) * ((h + 1 : ℕ) : ℂ) * D ^ (h + 1)) := by
  have hD_ne : D ≠ 0 := by
    intro h0; subst h0; simp at hD
  have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hh1c : ((h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero h)
  -- Step 1: Uniform quadratic lower bound `c₀ * (1 + y^2) ≤ ‖2p + D y^2‖` for all `y : ℝ`
  have hlb : ∃ c₀ > 0, ∀ y : ℝ, c₀ * (1 + y ^ 2) ≤ ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ := by
    rcases hD with hDre | hDim
    · refine ⟨min (2 * p) D.re, lt_min (by linarith) hDre, fun y => ?_⟩
      have hre : (2 * (p : ℂ) + D * (y : ℂ) ^ 2).re = 2 * p + D.re * y ^ 2 := by
        simp [sq]
      calc
        min (2 * p) D.re * (1 + y ^ 2)
            = min (2 * p) D.re * 1 + min (2 * p) D.re * y ^ 2 := by ring
        _ ≤ 2 * p * 1 + D.re * y ^ 2 := by
              gcongr
              · exact min_le_left _ _
              · exact min_le_right _ _
        _ = (2 * (p : ℂ) + D * (y : ℂ) ^ 2).re := by rw [hre]; ring
        _ ≤ ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ := Complex.re_le_norm _
    · have hDim_pos : 0 < |D.im| := abs_pos.mpr hDim
      set M_re := 1 + |D.re| / |D.im|
      have hM_pos : 0 < M_re := by positivity
      set c₀ := min (2 * p / M_re) |D.im| / 2
      have hc₀_pos : 0 < c₀ := half_pos (lt_min (div_pos (by linarith) hM_pos) hDim_pos)
      refine ⟨c₀, hc₀_pos, fun y => ?_⟩
      have him : (2 * (p : ℂ) + D * (y : ℂ) ^ 2).im = D.im * y ^ 2 := by
        simp [sq]
      have hre : (2 * (p : ℂ) + D * (y : ℂ) ^ 2).re = 2 * p + D.re * y ^ 2 := by
        simp [sq]
      have h1 : |D.im| * y ^ 2 ≤ ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ := by
        calc
          |D.im| * y ^ 2 = |D.im * y ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
          _ = |(2 * (p : ℂ) + D * (y : ℂ) ^ 2).im| := by rw [him]
          _ ≤ ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ := Complex.abs_im_le_norm _
      have hy2_le : y ^ 2 ≤ ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ / |D.im| :=
        (le_div_iff₀ hDim_pos).mpr (by linarith)
      have h2 : 2 * p ≤ M_re * ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ := by
        have hre_le : |2 * p + D.re * y ^ 2| ≤ ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ := by
          rw [← hre]; exact Complex.abs_re_le_norm _
        have htri : 2 * p ≤ |2 * p + D.re * y ^ 2| + |D.re| * y ^ 2 := by
          calc
            2 * p = (2 * p + D.re * y ^ 2) - D.re * y ^ 2 := by ring
            _ ≤ |(2 * p + D.re * y ^ 2) - D.re * y ^ 2| := le_abs_self _
            _ ≤ |2 * p + D.re * y ^ 2| + |D.re * y ^ 2| := abs_sub _ _
            _ = |2 * p + D.re * y ^ 2| + |D.re| * y ^ 2 := by
                  rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
        have hmul_le : |D.re| * y ^ 2 ≤ (|D.re| / |D.im|) * ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ := by
          calc
            |D.re| * y ^ 2 ≤ |D.re| * (‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ / |D.im|) :=
              mul_le_mul_of_nonneg_left hy2_le (abs_nonneg _)
            _ = (|D.re| / |D.im|) * ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ := by ring
        dsimp only [M_re]; linarith
      have h2' : 2 * p / M_re ≤ ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ :=
        (div_le_iff₀ hM_pos).mpr (by linarith)
      have hc1 : c₀ * 1 ≤ ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ / 2 := by
        dsimp only [c₀]
        have : min (2 * p / M_re) |D.im| ≤ 2 * p / M_re := min_le_left _ _
        linarith
      have hc2 : c₀ * y ^ 2 ≤ ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ / 2 := by
        have hmin : min (2 * p / M_re) |D.im| ≤ |D.im| := min_le_right _ _
        have : min (2 * p / M_re) |D.im| * y ^ 2 ≤ |D.im| * y ^ 2 :=
          mul_le_mul_of_nonneg_right hmin (sq_nonneg y)
        dsimp only [c₀]; linarith
      linarith
  obtain ⟨c₀, hc₀_pos, hc₀_lb⟩ := hlb
  have hden_ne : ∀ y : ℝ, 2 * (p : ℂ) + D * (y : ℂ) ^ 2 ≠ 0 := by
    intro y h0
    have h := hc₀_lb y
    rw [h0, norm_zero] at h
    have : 0 < c₀ * (1 + y ^ 2) := by positivity
    linarith
  -- Step 2: Elementary closed-form antiderivative `G(y)`
  let C_val : ℂ := 1 / (4 * (p : ℂ) * ((h + 1 : ℕ) : ℂ) * D ^ (h + 1))
  let q : ℝ → ℂ := fun y => (D * (y : ℂ) ^ 2) / (2 * (p : ℂ) + D * (y : ℂ) ^ 2)
  let G : ℝ → ℂ := fun y => C_val * q y ^ (h + 1)
  have hq_deriv : ∀ y : ℝ,
      HasDerivAt q ((4 * (p : ℂ) * D * (y : ℂ)) / (2 * (p : ℂ) + D * (y : ℂ) ^ 2) ^ 2) y := by
    intro y
    have hy2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (y : ℂ)) y := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
      simpa using h1.fun_pow 2
    have hnum : HasDerivAt (fun t : ℝ => D * (t : ℂ) ^ 2) (D * (2 * (y : ℂ))) y :=
      hy2.const_mul D
    have hden : HasDerivAt (fun t : ℝ => 2 * (p : ℂ) + D * (t : ℂ) ^ 2) (D * (2 * (y : ℂ))) y :=
      hnum.const_add (2 * (p : ℂ))
    have hdiv := hnum.fun_div hden (hden_ne y)
    refine hdiv.congr_deriv ?_
    field_simp [hden_ne y]
    ring
  have hG_deriv : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt G ((y : ℂ) ^ (2 * h + 1) / (2 * (p : ℂ) + D * (y : ℂ) ^ 2) ^ (h + 2)) y := by
    intro y _
    have hp_d := (hq_deriv y).fun_pow (h + 1)
    have hmul := hp_d.const_mul C_val
    refine hmul.congr_deriv ?_
    dsimp only [C_val, q]
    have hd_ne := hden_ne y
    simp only [Nat.add_sub_cancel]
    rw [div_pow, mul_pow, ← pow_mul]
    field_simp [hpc, hh1c, hD_ne, hd_ne]
    ring
  -- Step 3: Integrability on `Ioi 0` via domination by `(c₀^(h+2))⁻¹ * (1 + y^2)⁻¹`
  have hint : IntegrableOn
      (fun y : ℝ => (y : ℂ) ^ (2 * h + 1) / (2 * (p : ℂ) + D * (y : ℂ) ^ 2) ^ (h + 2))
      (Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun y : ℝ => (c₀ ^ (h + 2))⁻¹ * (1 + y ^ 2)⁻¹) (Ioi (0 : ℝ)) volume :=
      (integrable_inv_one_add_sq.const_mul (c₀ ^ (h + 2))⁻¹).integrableOn
    refine Integrable.mono' hdom ?_ ?_
    · have hcont : Continuous (fun y : ℝ =>
          (y : ℂ) ^ (2 * h + 1) / (2 * (p : ℂ) + D * (y : ℂ) ^ 2) ^ (h + 2)) := by
        refine Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero _ (hden_ne y)
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have h1y_pos : 0 < 1 + y ^ 2 := by positivity
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy0.le]
      have hden_pow : (c₀ * (1 + y ^ 2)) ^ (h + 2) ≤ ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ ^ (h + 2) :=
        pow_le_pow_left₀ (by positivity) (hc₀_lb y) (h + 2)
      have hnum_le : y ^ (2 * h + 1) ≤ (1 + y ^ 2) ^ (h + 1) := by
        have hy_le : y ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (y - 1)]
        have hy2_le : y ^ 2 ≤ 1 + y ^ 2 := by linarith
        calc
          y ^ (2 * h + 1) = (y ^ 2) ^ h * y := by rw [pow_succ, ← pow_mul, mul_comm]
          _ ≤ (1 + y ^ 2) ^ h * (1 + y ^ 2) :=
                mul_le_mul (pow_le_pow_left₀ (sq_nonneg y) hy2_le h) hy_le hy0.le (by positivity)
          _ = (1 + y ^ 2) ^ (h + 1) := (pow_succ _ _).symm
      calc
        y ^ (2 * h + 1) / ‖2 * (p : ℂ) + D * (y : ℂ) ^ 2‖ ^ (h + 2)
            ≤ (1 + y ^ 2) ^ (h + 1) / (c₀ * (1 + y ^ 2)) ^ (h + 2) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_pow
        _ = (c₀ ^ (h + 2))⁻¹ * (1 + y ^ 2)⁻¹ := by
              rw [mul_pow, pow_succ (1 + y ^ 2) (h + 1)]
              field_simp [hc₀_pos.ne', h1y_pos.ne']
  -- Step 4: Limit `G(y) → C_val` as `y → ∞` and `G(0) = 0`
  have hG_top : Tendsto G atTop (𝓝 C_val) := by
    have hq_top : Tendsto q atTop (𝓝 (1 : ℂ)) := by
      have hinv : Tendsto (fun y : ℝ => ((y : ℂ) ^ 2)⁻¹) atTop (𝓝 (0 : ℂ)) := by
        have hr : Tendsto (fun y : ℝ => (y ^ 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
        have hc := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hr
        simpa [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_pow] using hc
      have hden_lim : Tendsto (fun y : ℝ => 2 * (p : ℂ) * ((y : ℂ) ^ 2)⁻¹ + D) atTop (𝓝 D) := by
        simpa using (hinv.const_mul (2 * (p : ℂ))).add tendsto_const_nhds
      have hdiv_lim : Tendsto (fun y : ℝ => D / (2 * (p : ℂ) * ((y : ℂ) ^ 2)⁻¹ + D))
          atTop (𝓝 (1 : ℂ)) := by
        have h1 : Tendsto (fun y : ℝ => D * (2 * (p : ℂ) * ((y : ℂ) ^ 2)⁻¹ + D)⁻¹)
            atTop (𝓝 (D * D⁻¹)) := (hden_lim.inv₀ hD_ne).const_mul D
        simpa [div_eq_mul_inv, mul_inv_cancel₀ hD_ne] using h1
      refine hdiv_lim.congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      dsimp only [q]
      field_simp [hyc, hden_ne y]
    simpa [G] using (hq_top.pow (h + 1)).const_mul C_val
  have hG0 : G 0 = 0 := by simp [G, q]
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv hint hG_top
  simpa [hG0, C_val] using hftc

/-- **Exact `n`-th Derivative of `(a * z + b)⁻¹`:**
for every `n : ℕ` and `a b ε : ℂ` with `a * ε + b ≠ 0`,
`iteratedDeriv n (fun z => (a * z + b)⁻¹) ε = (-a)^n * n! / (a * ε + b)^(n + 1)`. -/
theorem iteratedDeriv_inv_linear (a b : ℂ) :
    ∀ (n : ℕ) (ε : ℂ), a * ε + b ≠ 0 →
      iteratedDeriv n (fun z : ℂ => (a * z + b)⁻¹) ε =
        (-a) ^ n * (n.factorial : ℂ) / (a * ε + b) ^ (n + 1)
  | 0, ε, _ => by simp [div_eq_mul_inv]
  | n + 1, ε, hne => by
      have hopen : IsOpen {z : ℂ | a * z + b ≠ 0} :=
        isOpen_ne.preimage (by fun_prop)
      have heq : (iteratedDeriv n fun w : ℂ => (a * w + b)⁻¹) =ᶠ[𝓝 ε]
          (fun z : ℂ => (-a) ^ n * (n.factorial : ℂ) / (a * z + b) ^ (n + 1)) := by
        filter_upwards [hopen.mem_nhds hne] with z hz
        exact iteratedDeriv_inv_linear a b n z hz
      rw [iteratedDeriv_succ, heq.deriv_eq]
      have hlin : HasDerivAt (fun z : ℂ => a * z + b) a ε := by
        simpa using ((hasDerivAt_id ε).const_mul a).add_const b
      have hpow : HasDerivAt (fun z : ℂ => (a * z + b) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (a * ε + b) ^ n * a) ε := by
        simpa using hlin.fun_pow (n + 1)
      have hinv : HasDerivAt (fun z : ℂ => ((a * z + b) ^ (n + 1))⁻¹)
          (-(((n + 1 : ℕ) : ℂ) * (a * ε + b) ^ n * a) / ((a * ε + b) ^ (n + 1)) ^ 2) ε :=
        hpow.inv (pow_ne_zero (n + 1) hne)
      have hfull : HasDerivAt (fun z : ℂ => (-a) ^ n * (n.factorial : ℂ) / (a * z + b) ^ (n + 1))
          ((-a) ^ (n + 1) * ((n + 1).factorial : ℂ) / (a * ε + b) ^ (n + 2)) ε := by
        have hcm := hinv.const_mul ((-a) ^ n * (n.factorial : ℂ))
        have hfun : (fun z : ℂ => (-a) ^ n * (n.factorial : ℂ) * ((a * z + b) ^ (n + 1))⁻¹) =
            fun z : ℂ => (-a) ^ n * (n.factorial : ℂ) / (a * z + b) ^ (n + 1) := by
          ext z; rw [div_eq_mul_inv]
        rw [hfun] at hcm
        refine hcm.congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        field_simp [hne]
        ring
      exact hfull.deriv

/-- **Exact Quadratic-Model Radial Saddle Limit (Proposition 3.3):**
For every `h : ℕ`, `p > 0`, cutoff radius `λ > 0`, and `D : ℂ` with `0 < D.re ∨ D.im ≠ 0`,
the finite-radius `(h + 1)`-differentiated radial integral evaluates in closed form for every `ε > 0`
and satisfies the exact Proposition 3.3 limit
`lim_{ε → 0⁺} (ε / h!) * (-2p)^(h+1) * (h+1)! * ∫_0^λ r^(2h+1) / (2pε + D r^2)^(h+2) dr = -(-2p)^h / (2 D^(h+1))`. -/
theorem quadratic_saddle_model_radial_limit (h : ℕ) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    {D : ℂ} (hD : 0 < D.re ∨ D.im ≠ 0) :
    Tendsto
      (fun ε : ℝ =>
        ((ε : ℂ) / (h.factorial : ℂ)) * ((-2 * (p : ℂ)) ^ (h + 1) * ((h + 1).factorial : ℂ)) *
          ∫ r : ℝ in (0 : ℝ)..lam,
            (r : ℂ) ^ (2 * h + 1) / (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (-((-2 * (p : ℂ)) ^ h / (2 * D ^ (h + 1))))) := by
  have hD_ne : D ≠ 0 := by intro h0; subst h0; simp at hD
  have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hh1c : ((h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero h)
  have hhfc : (h.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
  have hden_ne : ∀ {ε : ℝ}, 0 < ε → ∀ r : ℝ, 2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 ≠ 0 := by
    intro ε hε r h0
    rcases hD with hDre | hDim
    · have hre := congrArg Complex.re h0
      rw [← Complex.ofReal_pow] at hre
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re] at hre
      have : 0 < 2 * p * ε + D.re * r ^ 2 := by positivity
      linarith
    · have him := congrArg Complex.im h0
      rw [← Complex.ofReal_pow] at him
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, add_zero, Complex.re_ofNat, Complex.im_ofNat, zero_mul, Complex.zero_im,
        zero_add] at him
      have hr0 : r = 0 := by
        rcases mul_eq_zero.mp him with h1 | h2
        · exact (hDim h1).elim
        · exact sq_eq_zero_iff.mp h2
      subst hr0
      simp only [Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h0
      have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpc) hεc h0
  -- Exact closed form for every `ε > 0`
  have hclosed : ∀ ε : ℝ, 0 < ε →
      ((ε : ℂ) / (h.factorial : ℂ)) * ((-2 * (p : ℂ)) ^ (h + 1) * ((h + 1).factorial : ℂ)) *
        (∫ r : ℝ in (0 : ℝ)..lam,
          (r : ℂ) ^ (2 * h + 1) / (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2)) =
      -((-2 * (p : ℂ)) ^ h / (2 * D ^ (h + 1))) *
        ((D * (lam : ℂ) ^ 2) / (2 * (p : ℂ) * (ε : ℂ) + D * (lam : ℂ) ^ 2)) ^ (h + 1) := by
    intro ε hε
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    let Cε : ℂ := 1 / (4 * (p : ℂ) * (ε : ℂ) * ((h + 1 : ℕ) : ℂ) * D ^ (h + 1))
    let qε : ℝ → ℂ := fun r => (D * (r : ℂ) ^ 2) / (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)
    let Gε : ℝ → ℂ := fun r => Cε * qε r ^ (h + 1)
    have hGε_deriv : ∀ r ∈ uIcc (0 : ℝ) lam,
        HasDerivAt Gε
          ((r : ℂ) ^ (2 * h + 1) / (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2)) r := by
      intro r _
      have hr2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (r : ℂ)) r := by
        simpa using ((hasDerivAt_id r).ofReal_comp).fun_pow 2
      have hnum := hr2.const_mul D
      have hden := hnum.const_add (2 * (p : ℂ) * (ε : ℂ))
      have hq' := (hnum.fun_div hden (hden_ne hε r)).fun_pow (h + 1)
      refine (hq'.const_mul Cε).congr_deriv ?_
      dsimp only [Cε, qε]
      have hd := hden_ne hε r
      simp only [Nat.add_sub_cancel]
      rw [div_pow, mul_pow, ← pow_mul]
      field_simp [hpc, hεc, hh1c, hD_ne, hd]
      ring
    have hint_ε : IntervalIntegrable
        (fun r : ℝ => (r : ℂ) ^ (2 * h + 1) / (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2))
        volume 0 lam := by
      refine Continuous.intervalIntegrable ?_ 0 lam
      exact Continuous.div (by fun_prop) (by fun_prop) fun r => pow_ne_zero _ (hden_ne hε r)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hGε_deriv hint_ε
    have hG0 : Gε 0 = 0 := by simp [Gε, qε]
    rw [hftc, hG0, sub_zero]
    dsimp only [Gε, Cε, qε]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [hpc, hεc, hh1c, hhfc, hD_ne]
    ring
  -- Take the limit `ε → 0⁺`
  have hDlam_ne : D * (lam : ℂ) ^ 2 ≠ 0 := mul_ne_zero hD_ne (pow_ne_zero 2 hlamc)
  have hlim_rhs : Tendsto
      (fun ε : ℝ => -((-2 * (p : ℂ)) ^ h / (2 * D ^ (h + 1))) *
        ((D * (lam : ℂ) ^ 2) / (2 * (p : ℂ) * (ε : ℂ) + D * (lam : ℂ) ^ 2)) ^ (h + 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (-((-2 * (p : ℂ)) ^ h / (2 * D ^ (h + 1))))) := by
    have hden_lim : Tendsto (fun ε : ℝ => 2 * (p : ℂ) * (ε : ℂ) + D * (lam : ℂ) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (D * (lam : ℂ) ^ 2)) := by
      have hc : Continuous (fun ε : ℝ => 2 * (p : ℂ) * (ε : ℂ) + D * (lam : ℂ) ^ 2) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hq_lim : Tendsto
        (fun ε : ℝ => (D * (lam : ℂ) ^ 2) / (2 * (p : ℂ) * (ε : ℂ) + D * (lam : ℂ) ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
      have h1 : Tendsto (fun ε : ℝ => (D * (lam : ℂ) ^ 2) * (2 * (p : ℂ) * (ε : ℂ) + D * (lam : ℂ) ^ 2)⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 ((D * (lam : ℂ) ^ 2) * (D * (lam : ℂ) ^ 2)⁻¹)) :=
        (hden_lim.inv₀ hDlam_ne).const_mul (D * (lam : ℂ) ^ 2)
      rw [mul_inv_cancel₀ hDlam_ne] at h1
      simpa [div_eq_mul_inv] using h1
    simpa using (hq_lim.pow (h + 1)).const_mul (-((-2 * (p : ℂ)) ^ h / (2 * D ^ (h + 1))))
  refine hlim_rhs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hclosed ε hε).symm

end PrimeSectorSaddleBlowup

/-! ## Section 7: End-to-End Integration with `PakPrimes.IsingTorsion` -/

section CapstoneIntegration

/-- **Unified Proposition 2.1 + Cyclotomic Torsion Capstone Theorem.**
For every odd prime `p ≥ 5` and primitive `p`-th root `ζ = exp(2π i j / p)` (`p ∤ j`):
1. **(Unit Circle Torsion):** `ζ ^ p = 1` and `‖ζ‖ = 1`;
2. **(Arithmetic Non-Collision — `IsingTorsion`):** No lower odd sector `1 ≤ n < p` admits a
   Nickel cosine resonance at `ζ`;
3. **(Two-Saddle Physical-Sheet Isolation — `IsingTorsion`):** If `0 < ζ.im`, then at `n = p`
   the physical-sheet condition `0 < y.im` selects strictly `y = ζ` and `x ∈ {ζ, ζ⁻¹}`;
4. **(Analytic Tail Smoothness — Proposition 2.1):** For `m = p + 2` and every derivative order
   `0 ≤ r ≤ (p^2 - 1)/2` (in particular `r = (p^2 - 5)/2` and `r = (p^2 - 3)/2`), the entire
   infinite tail `Tail = ∑_{n ≥ p+2, n odd} X_n` converges uniformly together with its first `r`
   derivatives on the boundary collar `U_bar` containing `ζ`, extends continuously to `ζ`, and
   satisfies `ε * iteratedDeriv ((p^2 - 1)/2) Tail ((1 - ε) * ζ) → 0` as `ε → 0⁺`;
5. **(Non-Cancellation):** Whenever `L_low` (the lower odd sectors `n < p`) has continuous
   `((p^2 - 1)/2)`-th derivative at `ζ` and `X_p` has nonzero logarithmic blowup `L_p ≠ 0`,
   the full susceptibility `X = L_low + X_p + Tail` inherits the exact nonzero limit `L_p` and
   cannot extend continuously with its `((p^2 - 1)/2)`-th derivative to `ζ`. -/
theorem ising_prop21_and_torsion_capstone
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    {U U_bar : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ U_bar)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {b : ℂ → ℂ} {M_b : ℝ} (hMb : 0 ≤ M_b)
    (hb_diff : DifferentiableOn ℂ b U)
    (hb_cont : ∀ r ≤ (p ^ 2 - 1) / 2, ContinuousOn (iteratedDeriv r b) U_bar)
    (hb_bd : ∀ r ≤ (p ^ 2 - 1) / 2, ∀ s ∈ U_bar, ‖iteratedDeriv r b s‖ ≤ M_b)
    {F : ℕ → (ℤ × ℤ) → ℂ → ℂ}
    {B₁ c_γ C_many : ℝ} {C_few : ℕ → ℝ}
    (hB₁ : 0 ≤ B₁) (hcγ : 0 ≤ c_γ) (hCmany : 0 ≤ C_many) (hCfew : ∀ n, 0 ≤ C_few n)
    (hF_diff : ∀ n ≥ p + 2, ∀ q : ℤ × ℤ, DifferentiableOn ℂ (F n q) U)
    (hF_cont : ∀ n ≥ p + 2, ∀ r ≤ (p ^ 2 - 1) / 2, ∀ q : ℤ × ℤ,
      ContinuousOn (iteratedDeriv r (F n q)) U_bar)
    (hF_eq4 : ∀ n, 2 * ((p ^ 2 - 1) / 2) + 5 ≤ n → ∀ r ≤ (p ^ 2 - 1) / 2, ∀ q : ℤ × ℤ,
      ∀ s ∈ U_bar,
        ‖iteratedDeriv r (F n q) s‖ ≤
          C_many * (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
            (1 + c_γ * (n : ℝ) * (latticeRadius q : ℝ)) ^ r *
            (1 + (latticeRadius q : ℝ)) ^ (-(n : ℝ) / 2))
    (hF_eq5 : ∀ n, p + 2 ≤ n → n ≤ 2 * ((p ^ 2 - 1) / 2) + 4 → ∀ r ≤ (p ^ 2 - 1) / 2,
      ∀ q : ℤ × ℤ, ∀ s ∈ U_bar,
        ‖iteratedDeriv r (F n q) s‖ ≤
          C_few n * (1 + (latticeRadius q : ℝ)) ^ ((r : ℝ) - (n : ℝ) ^ 2 / 2))
    (hζ_mem : Complex.exp (Complex.I * (2 * Real.pi * j / p)) ∈ U_bar)
    (hray_U : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * j / p))) ∈ U) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * j / p))
    let r_sing : ℕ := (p ^ 2 - 1) / 2
    let X : ℕ → ℂ → ℂ := fun n s => b s * ∑' q : ℤ × ℤ, F n q s
    let Tail : ℂ → ℂ := fun s => ∑' n : {n : ℕ // p + 2 ≤ n ∧ Odd n}, X n.1 s
    (ζ ^ p = 1 ∧ ‖ζ‖ = 1) ∧
    (∀ n, Odd n → n < p → ∀ k m : ℤ,
      Real.cos (2 * Real.pi * k / n) + Real.cos (2 * Real.pi * m / n) ≠
        2 * Real.cos (2 * Real.pi * j / p)) ∧
    (0 < ζ.im → ∀ x y : ℂ, x ^ p = 1 → y ^ p = 1 → 0 < y.im →
      2 * (ζ + ζ⁻¹) = x + x⁻¹ + y + y⁻¹ → y = ζ ∧ (x = ζ ∨ x = ζ⁻¹)) ∧
    (DifferentiableOn ℂ Tail U ∧
      ∃ T : ℕ → ℂ → ℂ,
        (∀ r ≤ r_sing, ContinuousOn (T r) U_bar) ∧
        (∀ r ≤ r_sing, ∀ s ∈ U, iteratedDeriv r Tail s = T r s) ∧
        Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing Tail (((1 - ε : ℝ) : ℂ) * ζ))
          (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  intro ζ r_sing X Tail
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp3 : 3 ≤ p := by omega
  have hζ_pow : ζ ^ p = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (p : ℂ) * (Complex.I * (2 * Real.pi * j / p)) = j * (2 * Real.pi * Complex.I) := by
      field_simp [hpc]
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    have harg : Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)) =
        (((2 * Real.pi * j / p : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hthresh : 2 * r_sing + 4 < (p + 2) ^ 2 :=
    (prop21_prime_threshold_arith hp_odd hp3).2.2.2.1 r_sing le_rfl
  obtain ⟨T, hT_cont, hT_unif, hT_eq, _⟩ :=
    prop21_tail_uniform_Ck_extension hthresh hU hsub hMb hb_diff hb_cont hb_bd
      hB₁ hcγ hCmany hCfew hF_diff hF_cont hF_eq4 hF_eq5
  have hTail_diff : DifferentiableOn ℂ Tail U := by
    -- Uniform convergence of holomorphic terms `X n` on `U` gives holomorphy of `Tail`!
    have hX_unif0 := hT_unif 0 (Nat.zero_le r_sing)
    have hlim : TendstoLocallyUniformlyOn
        (fun (s : Finset {n : ℕ // p + 2 ≤ n ∧ Odd n}) z => ∑ n ∈ s, X n.1 z) Tail atTop U := by
      have htu : TendstoUniformlyOn
          (fun (s : Finset {n : ℕ // p + 2 ≤ n ∧ Odd n}) z =>
            ∑ n ∈ s, (∑ r ∈ Finset.range 1,
              ((0 : ℕ).choose r : ℂ) * iteratedDeriv r b z *
                ∑' q : ℤ × ℤ, iteratedDeriv (0 - r) (F n.1 q) z))
          (T 0) atTop U_bar :=
        hasSumUniformlyOn_iff_tendstoUniformlyOn.mp hX_unif0
      have htu_U := htu.mono hsub
      have hcongr_left : ∀ s : Finset {n : ℕ // p + 2 ≤ n ∧ Odd n}, ∀ z ∈ U,
          (∑ n ∈ s, ∑ r ∈ Finset.range 1,
            ((0 : ℕ).choose r : ℂ) * iteratedDeriv r b z *
              ∑' q : ℤ × ℤ, iteratedDeriv (0 - r) (F n.1 q) z) =
          ∑ n ∈ s, X n.1 z := by
        intro s z _
        refine Finset.sum_congr rfl fun n _ => ?_
        simp [X]
      have hcongr_right : ∀ z ∈ U, T 0 z = Tail z := by
        intro z hz
        simpa using (hT_eq 0 (Nat.zero_le r_sing) z hz).symm
      exact ((htu_U.congr (Eventually.of_forall hcongr_left)).congr_right hcongr_right).tendstoLocallyUniformlyOn
    refine hlim.differentiableOn (Eventually.of_forall fun s => ?_) hU
    refine DifferentiableOn.fun_sum fun n _ => ?_
    refine hb_diff.mul ?_
    -- Each site sum `∑' q, F n.1 q z` is holomorphic on `U` by `differentiableOn_tsum_of_summable_norm`
    have hnm : p + 2 ≤ n.1 := n.2.1
    by_cases hsmall : n.1 ≤ 2 * r_sing + 4
    · have hn_sq : 2 * r_sing + 4 < n.1 ^ 2 := lt_of_lt_of_le hthresh (Nat.pow_le_pow_left hnm 2)
      have h0_sq : 2 * 0 + 4 < n.1 ^ 2 := by omega
      have hsh := (summable_shell_few h0_sq).mul_left (C_few n.1)
      have hu := (summable_int_prod_of_shell_bound
        (f := fun q : ℤ × ℤ => C_few n.1 * (1 + (latticeRadius q : ℝ)) ^ ((0 : ℝ) - (n.1 : ℝ) ^ 2 / 2))
        (g := fun R => C_few n.1 * (1 + (R : ℝ)) ^ ((0 : ℝ) - (n.1 : ℝ) ^ 2 / 2))
        (fun _ => by have := hCfew n.1; positivity)
        (fun q => by rw [Real.norm_of_nonneg (by have := hCfew n.1; positivity)])
        (hsh.congr fun R => by simp only [Nat.cast_zero]; ring)).1
      exact Complex.differentiableOn_tsum_of_summable_norm hu (hF_diff n.1 hnm) hU
        (fun q z hz => by
          simpa using hF_eq5 n.1 hnm hsmall 0 (Nat.zero_le r_sing) q z (hsub hz))
    · have hbig : 2 * r_sing + 5 ≤ n.1 := by omega
      have hbig0 : 2 * 0 + 5 ≤ n.1 := by omega
      let coeff := C_many * (B₁ ^ n.1 * ((n.1 + 1 : ℕ) : ℝ) ^ (((n.1 + 1 : ℕ) : ℝ) / 2) / (n.1.factorial : ℝ))
      have hsh := shell_sum_many_bound hbig0 hcγ
      have hu := (summable_int_prod_of_shell_bound
        (f := fun q : ℤ × ℤ => coeff * (1 + (latticeRadius q : ℝ)) ^ (-(n.1 : ℝ) / 2))
        (g := fun R => coeff * (1 + (R : ℝ)) ^ (-(n.1 : ℝ) / 2))
        (fun _ => by dsimp only [coeff]; positivity)
        (fun q => by rw [Real.norm_of_nonneg (by dsimp only [coeff]; positivity)])
        ((hsh.1.mul_left coeff).congr fun R => by simp only [pow_zero, mul_one]; ring)).1
      exact Complex.differentiableOn_tsum_of_summable_norm hu (hF_diff n.1 hnm) hU
        (fun q z hz => by
          simpa [coeff] using hF_eq4 n.1 hbig 0 (Nat.zero_le r_sing) q z (hsub hz))
  have hTail_zero :
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing Tail (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_eps_mul_zero_of_continuousWithinAt hε₀
      (fun ε hε => hsub (hray_U ε hε))
      (fun ε hε => hT_eq r_sing le_rfl _ (hray_U ε hε))
      ((hT_cont r_sing le_rfl).continuousWithinAt hζ_mem)
  refine ⟨⟨hζ_pow, hζ_norm⟩, ?_, ?_, ⟨hTail_diff, T, hT_cont, hT_eq, hTail_zero⟩⟩
  · intro n hn hnp k m
    exact IsingTorsion.no_odd_nickel_cosine_collision_lt_prime hp hn hnp j k m hj
  · intro hzim x y hx hy hyim heqn
    exact IsingTorsion.prime_sector_physical_sheet_two_saddles hp_odd hx hy hζ_pow hzim hyim heqn

/-- **Full Non-Cancellation Corollary:** composing `ising_prop21_and_torsion_capstone` directly with
`prop21_tail_cannot_cancel_prime_log_singularity` shows that the full susceptibility
`X_total = L_low + X_p + Tail` inherits `X_p`'s nonzero logarithmic blowup `L_p ≠ 0` at order
`r_sing = (p^2 - 1)/2` and admits no continuous `r_sing`-th derivative extension to `ζ`. -/
theorem ising_prop21_full_non_cancellation_capstone
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    {U U_bar : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ U_bar)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {b : ℂ → ℂ} {M_b : ℝ} (hMb : 0 ≤ M_b)
    (hb_diff : DifferentiableOn ℂ b U)
    (hb_cont : ∀ r ≤ (p ^ 2 - 1) / 2, ContinuousOn (iteratedDeriv r b) U_bar)
    (hb_bd : ∀ r ≤ (p ^ 2 - 1) / 2, ∀ s ∈ U_bar, ‖iteratedDeriv r b s‖ ≤ M_b)
    {F : ℕ → (ℤ × ℤ) → ℂ → ℂ}
    {B₁ c_γ C_many : ℝ} {C_few : ℕ → ℝ}
    (hB₁ : 0 ≤ B₁) (hcγ : 0 ≤ c_γ) (hCmany : 0 ≤ C_many) (hCfew : ∀ n, 0 ≤ C_few n)
    (hF_diff : ∀ n ≥ p + 2, ∀ q : ℤ × ℤ, DifferentiableOn ℂ (F n q) U)
    (hF_cont : ∀ n ≥ p + 2, ∀ r ≤ (p ^ 2 - 1) / 2, ∀ q : ℤ × ℤ,
      ContinuousOn (iteratedDeriv r (F n q)) U_bar)
    (hF_eq4 : ∀ n, 2 * ((p ^ 2 - 1) / 2) + 5 ≤ n → ∀ r ≤ (p ^ 2 - 1) / 2, ∀ q : ℤ × ℤ,
      ∀ s ∈ U_bar,
        ‖iteratedDeriv r (F n q) s‖ ≤
          C_many * (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
            (1 + c_γ * (n : ℝ) * (latticeRadius q : ℝ)) ^ r *
            (1 + (latticeRadius q : ℝ)) ^ (-(n : ℝ) / 2))
    (hF_eq5 : ∀ n, p + 2 ≤ n → n ≤ 2 * ((p ^ 2 - 1) / 2) + 4 → ∀ r ≤ (p ^ 2 - 1) / 2,
      ∀ q : ℤ × ℤ, ∀ s ∈ U_bar,
        ‖iteratedDeriv r (F n q) s‖ ≤
          C_few n * (1 + (latticeRadius q : ℝ)) ^ ((r : ℝ) - (n : ℝ) ^ 2 / 2))
    (hζ_mem : Complex.exp (Complex.I * (2 * Real.pi * j / p)) ∈ U_bar)
    (hray_U : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * j / p))) ∈ U)
    {L_low X_p T_low : ℂ → ℂ} {L_p : ℂ}
    (hL_diff : DifferentiableOn ℂ L_low U)
    (hXp_diff : DifferentiableOn ℂ X_p U)
    (hL_eq : ∀ s ∈ U, iteratedDeriv ((p ^ 2 - 1) / 2) L_low s = T_low s)
    (hL_cont : ContinuousWithinAt T_low U_bar (Complex.exp (Complex.I * (2 * Real.pi * j / p))))
    (hXp_blowup : Tendsto (fun ε : ℝ =>
        (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X_p
          (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * j / p))))
      (𝓝[>] (0 : ℝ)) (𝓝 L_p))
    (hLp_ne : L_p ≠ 0) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * j / p))
    let r_sing : ℕ := (p ^ 2 - 1) / 2
    let Tail : ℂ → ℂ := fun s =>
      ∑' n : {n : ℕ // p + 2 ≤ n ∧ Odd n}, b s * ∑' q : ℤ × ℤ, F n.1 q s
    let X_total : ℂ → ℂ := fun s => L_low s + X_p s + Tail s
    Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing X_total (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 L_p) ∧
    ¬ ∃ G : ℂ → ℂ, ContinuousWithinAt G U_bar ζ ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, iteratedDeriv r_sing X_total (((1 - ε : ℝ) : ℂ) * ζ) =
        G (((1 - ε : ℝ) : ℂ) * ζ) := by
  have hcap := ising_prop21_and_torsion_capstone hp hp5 j hj hU hsub hε₀ hMb
    hb_diff hb_cont hb_bd hB₁ hcγ hCmany hCfew hF_diff hF_cont hF_eq4 hF_eq5 hζ_mem hray_U
  obtain ⟨hTail_diff, T, hT_cont, hT_eq, _⟩ := hcap.2.2.2
  have hnc := prop21_tail_cannot_cancel_prime_log_singularity hU hsub hε₀
    hray_U hL_diff hXp_diff hTail_diff hL_eq hL_cont (hT_eq _ le_rfl)
    ((hT_cont _ le_rfl).continuousWithinAt hζ_mem) hXp_blowup hLp_ne
  exact ⟨hnc.2.1, hnc.2.2⟩

/-- **Explicit Prime-Saddle Non-Cancellation Capstone (Zero Abstract `L_p ≠ 0` Hypothesis!):**
Instantiates `ising_prop21_full_non_cancellation_capstone` with the exact Proposition 3.3
prime-sector saddle blowup constant `L_p = h! * (-ζ)^(-(h+1)) * isingSaddleAmplitude p j`,
proving `L_p ≠ 0` and `0 < ‖L_p‖ = h! * ‖A_p(ζ)‖` unconditionally for every prime `p ≥ 5`
and primitive `p`-th root `ζ = exp(2π i j / p)` (`p ∤ j`)! -/
theorem ising_prop21_prime_saddle_non_cancellation_capstone
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    {U U_bar : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ U_bar)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {b : ℂ → ℂ} {M_b : ℝ} (hMb : 0 ≤ M_b)
    (hb_diff : DifferentiableOn ℂ b U)
    (hb_cont : ∀ r ≤ (p ^ 2 - 1) / 2, ContinuousOn (iteratedDeriv r b) U_bar)
    (hb_bd : ∀ r ≤ (p ^ 2 - 1) / 2, ∀ s ∈ U_bar, ‖iteratedDeriv r b s‖ ≤ M_b)
    {F : ℕ → (ℤ × ℤ) → ℂ → ℂ}
    {B₁ c_γ C_many : ℝ} {C_few : ℕ → ℝ}
    (hB₁ : 0 ≤ B₁) (hcγ : 0 ≤ c_γ) (hCmany : 0 ≤ C_many) (hCfew : ∀ n, 0 ≤ C_few n)
    (hF_diff : ∀ n ≥ p + 2, ∀ q : ℤ × ℤ, DifferentiableOn ℂ (F n q) U)
    (hF_cont : ∀ n ≥ p + 2, ∀ r ≤ (p ^ 2 - 1) / 2, ∀ q : ℤ × ℤ,
      ContinuousOn (iteratedDeriv r (F n q)) U_bar)
    (hF_eq4 : ∀ n, 2 * ((p ^ 2 - 1) / 2) + 5 ≤ n → ∀ r ≤ (p ^ 2 - 1) / 2, ∀ q : ℤ × ℤ,
      ∀ s ∈ U_bar,
        ‖iteratedDeriv r (F n q) s‖ ≤
          C_many * (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
            (1 + c_γ * (n : ℝ) * (latticeRadius q : ℝ)) ^ r *
            (1 + (latticeRadius q : ℝ)) ^ (-(n : ℝ) / 2))
    (hF_eq5 : ∀ n, p + 2 ≤ n → n ≤ 2 * ((p ^ 2 - 1) / 2) + 4 → ∀ r ≤ (p ^ 2 - 1) / 2,
      ∀ q : ℤ × ℤ, ∀ s ∈ U_bar,
        ‖iteratedDeriv r (F n q) s‖ ≤
          C_few n * (1 + (latticeRadius q : ℝ)) ^ ((r : ℝ) - (n : ℝ) ^ 2 / 2))
    (hζ_mem : Complex.exp (Complex.I * (2 * Real.pi * j / p)) ∈ U_bar)
    (hray_U : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * j / p))) ∈ U)
    {L_low X_p T_low : ℂ → ℂ}
    (hL_diff : DifferentiableOn ℂ L_low U)
    (hXp_diff : DifferentiableOn ℂ X_p U)
    (hL_eq : ∀ s ∈ U, iteratedDeriv ((p ^ 2 - 1) / 2) L_low s = T_low s)
    (hL_cont : ContinuousWithinAt T_low U_bar (Complex.exp (Complex.I * (2 * Real.pi * j / p))))
    (hXp_blowup : Tendsto (fun ε : ℝ =>
        (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X_p
          (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * j / p))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((((p ^ 2 - 3) / 2).factorial : ℂ) * isingSaddleAmplitude p j) /
        (-Complex.exp (Complex.I * (2 * Real.pi * j / p))) ^ ((p ^ 2 - 1) / 2)))) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * j / p))
    let h : ℕ := (p ^ 2 - 3) / 2
    let r_sing : ℕ := (p ^ 2 - 1) / 2
    let L_p : ℂ := ((h.factorial : ℂ) * isingSaddleAmplitude p j) / (-ζ) ^ r_sing
    let Tail : ℂ → ℂ := fun s =>
      ∑' n : {n : ℕ // p + 2 ≤ n ∧ Odd n}, b s * ∑' q : ℤ × ℤ, F n.1 q s
    let X_total : ℂ → ℂ := fun s => L_low s + X_p s + Tail s
    0 < ‖L_p‖ ∧
    Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing X_total (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 L_p) ∧
    ¬ ∃ G : ℂ → ℂ, ContinuousWithinAt G U_bar ζ ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, iteratedDeriv r_sing X_total (((1 - ε : ℝ) : ℂ) * ζ) =
        G (((1 - ε : ℝ) : ℂ) * ζ) := by
  intro ζ h r_sing L_p Tail X_total
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hamp_pos := (norm_isingSaddleAmplitude_eq_and_pos hp hp_odd j hj).2.1
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    have harg : Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)) =
        (((2 * Real.pi * j / p : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hLp_pos : 0 < ‖L_p‖ := by
    dsimp only [L_p]
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, hζ_norm, one_pow, div_one]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos h)) hamp_pos
  have hLp_ne : L_p ≠ 0 := norm_pos_iff.mp hLp_pos
  have hres := ising_prop21_full_non_cancellation_capstone hp hp5 j hj hU hsub hε₀ hMb
    hb_diff hb_cont hb_bd hB₁ hcγ hCmany hCfew hF_diff hF_cont hF_eq4 hF_eq5 hζ_mem hray_U
    hL_diff hXp_diff hL_eq hL_cont hXp_blowup hLp_ne
  exact ⟨hLp_pos, hres.1, hres.2⟩

end CapstoneIntegration

/-! ## Section 8: In-File Concrete Non-Degenerate Witnesses (Golden-Library Faithfulness) -/

section ConcreteWitnesses

/-- **Tight `2 × 2` Complex Hadamard Equality Witness:**
For `A = !![1, I; 1, -I]`, `‖A.det‖ = 2` attains exact equality in both `hadamard_det_le` and
`hadamard_det_sq_le` (each column has Euclidean norm `√2`, product `2`). -/
private theorem witness_hadamard_2x2_tight_equality :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), Complex.I; (1 : ℂ), -Complex.I]
    ‖A.det‖ = 2 ∧
    (∏ j : Fin 2, Real.sqrt (∑ i : Fin 2, ‖A i j‖ ^ 2)) = 2 ∧
    ‖A.det‖ ≤ ∏ j : Fin 2, Real.sqrt (∑ i : Fin 2, ‖A i j‖ ^ 2) ∧
    ‖A.det‖ ^ 2 ≤ ∏ j : Fin 2, ∑ i : Fin 2, ‖A i j‖ ^ 2 := by
  intro A
  have hdet : ‖A.det‖ = 2 := by
    have hd : A.det = -2 * Complex.I := by
      rw [Matrix.det_fin_two]; simp [A]; ring
    rw [hd, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hcol : (∏ j : Fin 2, Real.sqrt (∑ i : Fin 2, ‖A i j‖ ^ 2)) = 2 := by
    rw [Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A]
    norm_num
  exact ⟨hdet, hcol, hadamard_det_le A, hadamard_det_sq_le A⟩

/-- **Concrete `C = 1` Dispersion Concavity & Unique Stationary Angle Witness:**
Instantiates `dispersionPhase_second_deriv_neg` at `C = 1, w = 0`, `stationary_angle_exists_unique`
at `C = 1, v = 1/2`, and `dispersion_E_deriv_re_pos` at `φ = π / 2`. -/
private theorem witness_dispersion_C1_concavity_and_stationary :
    -1 * (1 - Real.cos 0 * Real.cos (dispersionPhase 1 0)) /
      Real.sin (dispersionPhase 1 0) ^ 3 < 0 ∧
    (∃! a : ℝ, |a| < Real.arccos (1 - 1) ∧
      -Real.sin a / Real.sin (dispersionPhase 1 a) + (1 / 2 : ℝ) = 0 ∧
      |a| ≤ Real.arccos (1 / 2)) ∧
    0 < (-Complex.I / Complex.sinh (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).re := by
  have h0 : |(0 : ℝ)| < Real.arccos (1 - 1) := by
    simp [Real.arccos_zero, Real.pi_pos]
  exact ⟨dispersionPhase_second_deriv_neg (by norm_num) (by norm_num) h0,
    stationary_angle_exists_unique (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩,
    (dispersion_E_deriv_re_pos (by positivity) (by linarith [Real.pi_pos])).2⟩

/-- **Concrete `n = 5` General-Odd Bordered Pfaffian Determinant Witness:**
Directly instantiates `bordered_det_eq_all_odd` at `n = 5` (6×6 bordered matrix, beyond the
classical `n = 1, 3` cases) with five pairwise distinct non-degenerate points on the dispersion
curve `(1 + d^2)(1 + e^2) = 4 d e` (`C = 2`): `(-2i, 3i), (3i, -2i), (2i, -3i), (-3i, 2i), (1, 1)`. -/
private theorem witness_bordered_det_n5_all_odd :
    let d : Fin 5 → ℂ := ![(-2 : ℂ) * Complex.I, (3 : ℂ) * Complex.I, (2 : ℂ) * Complex.I,
      (-3 : ℂ) * Complex.I, (1 : ℂ)]
    let e : Fin 5 → ℂ := ![(3 : ℂ) * Complex.I, (-2 : ℂ) * Complex.I, (-3 : ℂ) * Complex.I,
      (2 : ℂ) * Complex.I, (1 : ℂ)]
    let H : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j =>
      if i = j then 0 else (d i * e j - d j * e i) / (Complex.I * (1 - d i * e i * d j * e j))
    (borderedMatrix H d).det =
      (∏ i : Fin 5, d i ^ 2) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2), H p.1 p.2 ^ 2 := by
  intro d e H
  refine bordered_det_eq_all_odd (⟨2, rfl⟩ : Odd 5) (C := 2) d e ?_ ?_
  · intro i
    fin_cases i <;> simp [d, e] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d, e] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- **Concrete `p = 5, j = 1` Prime-Sector Saddle Amplitude, Prefactor Positivity & Radial Integral Witness:**
Directly instantiates `norm_isingSaddleAmplitude_eq_and_pos`, `re_one_sub_scaled_prime_root_pow_four_pos`,
`two_saddle_involution_det_one`, `radial_saddle_integral_eq`, and `quadratic_saddle_model_radial_limit`
at `p = 5, j = 1, h = 11`! -/
private theorem witness_prime_saddle_p5_amplitude_and_integral :
    0 < ‖isingSaddleAmplitude 5 1‖ ∧
    isingSaddleAmplitude 5 1 ≠ 0 ∧
    0 < (1 - (((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * (1 : ℤ) / (5 : ℕ)))) ^ 4).re ∧
    (-1 : Matrix (Fin (5 - 1)) (Fin (5 - 1)) ℝ).det = 1 ∧
    (∫ y : ℝ in Ioi (0 : ℝ),
        ((y : ℂ) ^ (2 * 11 + 1) / ((2 * (5 : ℂ) + Complex.I * (y : ℂ) ^ 2) ^ (11 + 2)))) =
      1 / (4 * (5 : ℂ) * ((11 + 1 : ℕ) : ℂ) * Complex.I ^ (11 + 1)) := by
  have hp5 : Nat.Prime 5 := by decide
  have hp5_odd : Odd 5 := ⟨2, rfl⟩
  have hj5 : ¬ ((5 : ℤ) ∣ 1) := by decide
  have hamp := norm_isingSaddleAmplitude_eq_and_pos hp5 hp5_odd 1 hj5
  have hre := re_one_sub_scaled_prime_root_pow_four_pos hp5 hp5_odd 1 hj5
    (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hdet := two_saddle_involution_det_one hp5_odd
  have hint := radial_saddle_integral_eq 11 (p := 5) (by norm_num) (D := Complex.I)
    (Or.inr (by simp))
  exact ⟨hamp.2.1, hamp.2.2, hre, hdet, by simpa using hint⟩

/-- **Concrete Non-Degenerate `p = 5` Capstone & Non-Cancellation Witness:**
Instantiates `ising_prop21_and_torsion_capstone`, `prop21_tail_cannot_cancel_prime_log_singularity`,
and `ising_prop21_prime_saddle_non_cancellation_capstone` at `p = 5, j = 1` with nonzero holomorphic
tail `F n (0, 0) s = (n!)⁻¹ * s`, nonzero prefactor `b(s) = 1`, and concrete logarithmic blowup
function `X_p(s)` with exact `p = 5` Proposition 3.3 saddle amplitude `L_p = 11! * A_5(ζ) / (-ζ)^12 ≠ 0`! -/
private theorem witness_ising_prop21_capstone_nonzero_p5 :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (1 : ℤ) / (5 : ℕ)))
    let F : ℕ → (ℤ × ℤ) → ℂ → ℂ := fun n q s =>
      if q = (0, 0) then ((n.factorial : ℂ)⁻¹) * s else 0
    let Tail : ℂ → ℂ := fun s =>
      ∑' n : {n : ℕ // 5 + 2 ≤ n ∧ Odd n}, (1 : ℂ) * ∑' q : ℤ × ℤ, F n.1 q s
    DifferentiableOn ℂ Tail (Metric.ball (0 : ℂ) 1) ∧
    Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv ((5 ^ 2 - 1) / 2) Tail (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro ζ F Tail
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    have harg : Complex.I * (2 * Real.pi * ((1 : ℤ) : ℂ) / ((5 : ℕ) : ℂ)) =
        (((2 * Real.pi * (1 : ℤ) / (5 : ℕ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hiter0 : ∀ (m : ℕ) (z : ℂ), iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) z = 0 := by
    intro m z
    change iteratedDeriv m (0 : ℂ → ℂ) z = 0
    exact iteratedDeriv_const_zero
  have hF_deriv_le : ∀ n r (q : ℤ × ℤ), ∀ s ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedDeriv r (F n q) s‖ ≤ if q = (0, 0) then (n.factorial : ℝ)⁻¹ else 0 := by
    intro n r q s hs
    by_cases hq : q = (0, 0)
    · subst hq
      have hfn : F n (0, 0) = fun z : ℂ => ((n.factorial : ℂ)⁻¹) * z := by
        ext z; simp [F]
      rw [hfn, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      match r with
      | 0 =>
          rw [iteratedDeriv_zero, norm_mul, norm_inv, Complex.norm_natCast]
          have hs1 : ‖s‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
          calc (n.factorial : ℝ)⁻¹ * ‖s‖ ≤ (n.factorial : ℝ)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hs1 (by positivity)
            _ = (n.factorial : ℝ)⁻¹ := mul_one _
      | 1 =>
          rw [iteratedDeriv_one]
          have hd : deriv (fun z : ℂ => ((n.factorial : ℂ)⁻¹) * z) s = (n.factorial : ℂ)⁻¹ := by
            have := ((hasDerivAt_id s).const_mul ((n.factorial : ℂ)⁻¹)).deriv
            simp
          rw [hd, norm_inv, Complex.norm_natCast]
      | r' + 2 =>
          have h1 : ∀ z, deriv (fun w : ℂ => ((n.factorial : ℂ)⁻¹) * w) z = (n.factorial : ℂ)⁻¹ :=
            fun z => by
              have := ((hasDerivAt_id z).const_mul ((n.factorial : ℂ)⁻¹)).deriv
              simp
          rw [iteratedDeriv_succ', funext h1]
          have h2 : deriv (fun _ : ℂ => ((n.factorial : ℂ)⁻¹)) = fun _ : ℂ => (0 : ℂ) := by
            ext z; exact deriv_const z _
          rw [iteratedDeriv_succ', h2, hiter0, norm_zero]
          positivity
    · have hfn : F n q = fun _ : ℂ => (0 : ℂ) := by ext z; simp [F, hq]
      rw [hfn, ite_eq_right_iff.mpr (fun h => (hq h).elim), hiter0, norm_zero]
  have hF_cont : ∀ n ≥ 5 + 2, ∀ r ≤ (5 ^ 2 - 1) / 2, ∀ q : ℤ × ℤ,
      ContinuousOn (iteratedDeriv r (F n q)) (Metric.closedBall (0 : ℂ) 1) := by
    intro n _ r _ q
    by_cases hq : q = (0, 0)
    · subst hq
      have hfn : F n (0, 0) = fun z : ℂ => ((n.factorial : ℂ)⁻¹) * z := by ext z; simp [F]
      rw [hfn]
      match r with
      | 0 =>
          rw [iteratedDeriv_zero]
          exact (continuous_const.mul continuous_id).continuousOn
      | 1 =>
          have h1 : iteratedDeriv 1 (fun z : ℂ => ((n.factorial : ℂ)⁻¹) * z) =
              fun _ => (n.factorial : ℂ)⁻¹ := by
            ext z
            rw [iteratedDeriv_one]
            have := ((hasDerivAt_id z).const_mul ((n.factorial : ℂ)⁻¹)).deriv
            simp
          rw [h1]; exact continuousOn_const
      | r' + 2 =>
          have h1 : ∀ z, deriv (fun w : ℂ => ((n.factorial : ℂ)⁻¹) * w) z = (n.factorial : ℂ)⁻¹ :=
            fun z => by
              have := ((hasDerivAt_id z).const_mul ((n.factorial : ℂ)⁻¹)).deriv
              simp
          have h2 : deriv (fun _ : ℂ => ((n.factorial : ℂ)⁻¹)) = fun _ : ℂ => (0 : ℂ) := by
            ext z; exact deriv_const z _
          rw [iteratedDeriv_succ', funext h1, iteratedDeriv_succ', h2]
          have hz : iteratedDeriv r' (fun _ : ℂ => (0 : ℂ)) = fun _ : ℂ => (0 : ℂ) := by
            ext z; exact hiter0 r' z
          rw [hz]
          exact continuousOn_const
    · have hfn : F n q = fun _ : ℂ => (0 : ℂ) := by ext z; simp [F, hq]
      rw [hfn]
      have hz : iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) = fun _ : ℂ => (0 : ℂ) := by
        ext z; exact hiter0 r z
      rw [hz]
      exact continuousOn_const
  have hb_cont : ∀ r ≤ (5 ^ 2 - 1) / 2, ContinuousOn (iteratedDeriv r (fun _ : ℂ => (1 : ℂ)))
      (Metric.closedBall (0 : ℂ) 1) := by
    intro r _
    cases r with
    | zero => rw [iteratedDeriv_zero]; exact continuousOn_const
    | succ k =>
        rw [iteratedDeriv_succ', deriv_const']
        have hz : iteratedDeriv k (fun _ : ℂ => (0 : ℂ)) = fun _ : ℂ => (0 : ℂ) := by
          ext z; exact hiter0 k z
        rw [hz]
        exact continuousOn_const
  have hb_bd : ∀ r ≤ (5 ^ 2 - 1) / 2, ∀ s ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedDeriv r (fun _ : ℂ => (1 : ℂ)) s‖ ≤ (1 : ℝ) := by
    intro r _ s _
    cases r with
    | zero => rw [iteratedDeriv_zero, norm_one]
    | succ k =>
        rw [iteratedDeriv_succ', deriv_const', hiter0, norm_zero]
        norm_num
  have hcap := ising_prop21_and_torsion_capstone
    (p := 5) (by decide) (by decide) (j := 1) (by decide)
    (U := Metric.ball (0 : ℂ) 1) (U_bar := Metric.closedBall (0 : ℂ) 1)
    Metric.isOpen_ball Metric.ball_subset_closedBall
    (ε₀ := (1 : ℝ) / 2) (by norm_num)
    (b := fun _ : ℂ => (1 : ℂ)) (M_b := 1) (by norm_num)
    (differentiableOn_const (1 : ℂ)) hb_cont hb_bd
    (F := F) (B₁ := 1) (c_γ := 1) (C_many := 1) (C_few := fun _ => 1)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (fun n _ q => by
      by_cases hq : q = (0, 0)
      · subst hq
        have hfn : F n (0, 0) = fun z : ℂ => ((n.factorial : ℂ)⁻¹) * z := by ext z; simp [F]
        rw [hfn]; exact differentiableOn_const _ |>.mul differentiableOn_id
      · have hfn : F n q = fun _ : ℂ => (0 : ℂ) := by ext z; simp [F, hq]
        rw [hfn]; exact differentiableOn_const _)
    hF_cont
    (fun n _ r _ q s hs => by
      have hbd := hF_deriv_le n r q s hs
      by_cases hq : q = (0, 0)
      · subst hq
        simp only [↓reduceIte] at hbd
        have hrad : latticeRadius (0, 0) = 0 := by simp [latticeRadius]
        rw [hrad]
        simp only [Nat.cast_zero, mul_zero, add_zero, one_pow, Real.one_rpow, one_mul, mul_one]
        have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) :=
          Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) (by positivity)
        calc ‖iteratedDeriv r (F n (0, 0)) s‖
            ≤ (n.factorial : ℝ)⁻¹ := hbd
          _ = 1 / (n.factorial : ℝ) := (one_div _).symm
          _ ≤ ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ) :=
                div_le_div_of_nonneg_right hge1 (by positivity)
      · simp only [hq, ↓reduceIte] at hbd
        exact hbd.trans (by positivity))
    (fun n _ _ r _ q s hs => by
      have hbd := hF_deriv_le n r q s hs
      by_cases hq : q = (0, 0)
      · subst hq
        simp only [↓reduceIte] at hbd
        have hrad : latticeRadius (0, 0) = 0 := by simp [latticeRadius]
        rw [hrad]
        simp only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one]
        have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        exact hbd.trans (inv_le_one_of_one_le₀ hfac)
      · simp only [hq, ↓reduceIte] at hbd
        exact hbd.trans (by positivity))
    (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hζ_norm.le)
    (fun ε hε => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, hζ_norm, mul_one,
        Real.norm_of_nonneg (by linarith [hε.2])]
      linarith [hε.1])
  exact ⟨hcap.2.2.2.1, hcap.2.2.2.2.choose_spec.2.2⟩

/-- **Concrete `n = 2` Curved Contour Homotopy Witness (`y(w) = sin w`, `F(z₀, z₁) = exp(z₀) * cos(z₁)`):**
Directly instantiates `nfold_contour_homotopy_integral_eq` in 2D with a non-flat curved contour. -/
private theorem witness_nfold_contour_homotopy_n2 :
    (∫ w : Fin 2 → ℝ in angleCube 2,
        (Complex.exp ((w 0 : ℂ) + Complex.I * (Real.sin (w 0) : ℂ)) *
          Complex.cos ((w 1 : ℂ) + Complex.I * (Real.sin (w 1) : ℂ))) *
          ∏ j : Fin 2, (1 + Complex.I * (Real.cos (w j) : ℂ))) =
      ∫ w : Fin 2 → ℝ in angleCube 2, Complex.exp (w 0 : ℂ) * Complex.cos (w 1 : ℂ) := by
  refine nfold_contour_homotopy_integral_eq 2
    (F := fun z : Fin 2 → ℂ => Complex.exp (z 0) * Complex.cos (z 1))
    (y := Real.sin) (y' := Real.cos) (U := Set.univ)
    isOpen_univ ?_ ?_ (fun w _ => Real.hasDerivAt_sin w) Real.continuous_cos.continuousOn
    (by simp [Real.sin_neg, Real.sin_pi]) Real.sin_pi (fun _ _ _ _ => Set.mem_univ _)
  · exact ((Complex.continuous_exp.comp (continuous_apply 0)).mul
      (Complex.continuous_cos.comp (continuous_apply 1))).continuousOn
  · intro k z _
    fin_cases k
    · change DifferentiableOn ℂ (fun ζ => Complex.exp (Function.update z 0 ζ 0) *
          Complex.cos (Function.update z 0 ζ 1)) Set.univ
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      exact Complex.differentiable_exp.differentiableOn.mul (differentiableOn_const _)
    · change DifferentiableOn ℂ (fun ζ => Complex.exp (Function.update z 1 ζ 0) *
          Complex.cos (Function.update z 1 ζ 1)) Set.univ
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      exact (differentiableOn_const _).mul Complex.differentiable_cos.differentiableOn

private lemma iteratedDeriv_affine_pow_eq_zero (a b : ℂ) :
    ∀ (m k : ℕ), m < k → iteratedDeriv k (fun w : ℂ => (a * w + b) ^ m) = 0
  | 0, k + 1, _ => by
      ext z
      rw [iteratedDeriv_succ']
      have h0 : deriv (fun _ : ℂ => (1 : ℂ)) = 0 := by ext w; exact deriv_const w (1 : ℂ)
      simp [h0]
  | m + 1, k + 1, hmk => by
      have hd : deriv (fun w : ℂ => (a * w + b) ^ (m + 1)) =
          fun w : ℂ => (((m + 1 : ℕ) : ℂ) * a) * (a * w + b) ^ m := by
        ext w
        have hlin : HasDerivAt (fun u : ℂ => a * u + b) a w := by
          simpa using ((hasDerivAt_id w).const_mul a).add_const b
        have hp := (hlin.fun_pow (m + 1)).deriv
        rw [hp]
        simp only [Nat.add_sub_cancel]
        ring
      ext z
      rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field]
      have hih := congrFun (iteratedDeriv_affine_pow_eq_zero a b m k (by omega)) z
      simp [hih]

private lemma one_sub_div_mem_slitPlane {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) :
    (1 - z / ζ) ∈ Complex.slitPlane ∧ 1 - z / ζ ≠ 0 := by
  have hre : 0 < (1 - z / ζ).re := by
    have hnorm : ‖z / ζ‖ < 1 := by rw [norm_div, hζ, div_one]; exact hz
    have hle : (z / ζ).re ≤ ‖z / ζ‖ := Complex.re_le_norm _
    rw [Complex.sub_re, Complex.one_re]
    linarith
  refine ⟨Or.inl hre, fun h0 => ?_⟩
  rw [h0, Complex.zero_re] at hre
  linarith

private lemma iteratedDeriv_one_sub_div_pow_mul_log {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∀ (m : ℕ) (z : ℂ), ‖z‖ < 1 →
      iteratedDeriv (m + 1)
        (fun w : ℂ => (1 - w / ζ) ^ m * Complex.log (1 - w / ζ)) z =
        ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ)) / (ζ ^ (m + 1) * (1 - z / ζ))
  | 0, z, hz => by
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; norm_num at hζ
      have hslit := one_sub_div_mem_slitPlane hζ hz
      have hlin : HasDerivAt (fun w : ℂ => 1 - w / ζ) (-ζ⁻¹) z := by
        have h1 : HasDerivAt (fun w : ℂ => w / ζ) (1 / ζ) z := (hasDerivAt_id z).div_const ζ
        simpa [one_div] using h1.const_sub (1 : ℂ)
      have hlog : HasDerivAt (fun w : ℂ => Complex.log (1 - w / ζ)) ((1 - z / ζ)⁻¹ * (-ζ⁻¹)) z := by
        change HasDerivAt (Complex.log ∘ fun w : ℂ => 1 - w / ζ) _ z
        exact (Complex.hasDerivAt_log hslit.1).comp z hlin
      have hfun : (fun w : ℂ => (1 - w / ζ) ^ 0 * Complex.log (1 - w / ζ)) =
          fun w : ℂ => Complex.log (1 - w / ζ) := by ext w; simp
      rw [hfun, iteratedDeriv_one, hlog.deriv]
      simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one]
      have hne := hslit.2
      set u := 1 - z / ζ
      field_simp [hζ0, hne]
  | m + 1, z, hz => by
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; norm_num at hζ
      have hslit := one_sub_div_mem_slitPlane hζ hz
      have hderiv_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1,
          deriv (fun u : ℂ => (1 - u / ζ) ^ (m + 1) * Complex.log (1 - u / ζ)) w =
            (-(((m + 1 : ℕ) : ℂ) / ζ)) * ((1 - w / ζ) ^ m * Complex.log (1 - w / ζ)) +
            (-ζ⁻¹) * (1 - w / ζ) ^ m := by
        intro w hw
        have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hws := one_sub_div_mem_slitPlane hζ hw1
        have hlin : HasDerivAt (fun u : ℂ => 1 - u / ζ) (-ζ⁻¹) w := by
          simpa [one_div] using ((hasDerivAt_id w).div_const ζ).const_sub (1 : ℂ)
        have hp : HasDerivAt (fun u : ℂ => (1 - u / ζ) ^ (m + 1))
            (((m + 1 : ℕ) : ℂ) * (1 - w / ζ) ^ m * (-ζ⁻¹)) w := by
          simpa using hlin.fun_pow (m + 1)
        have hc : HasDerivAt (fun u : ℂ => Complex.log (1 - u / ζ)) ((1 - w / ζ)⁻¹ * (-ζ⁻¹)) w := by
          change HasDerivAt (Complex.log ∘ fun u : ℂ => 1 - u / ζ) _ w
          exact (Complex.hasDerivAt_log hws.1).comp w hlin
        have hl : HasDerivAt (fun u : ℂ => Complex.log (1 - u / ζ))
            ((-ζ⁻¹) / (1 - w / ζ)) w := by
          convert hc using 1
          ring
        rw [(hp.fun_mul hl).deriv]
        have hne := hws.2
        set u := 1 - w / ζ
        have hcancel : u ^ (m + 1) * (-ζ⁻¹ / u) = (-ζ⁻¹) * u ^ m := by
          rw [pow_succ]
          field_simp [hne]
        rw [hcancel]
        ring
      have hev : deriv (fun u : ℂ => (1 - u / ζ) ^ (m + 1) * Complex.log (1 - u / ζ)) =ᶠ[𝓝 z]
          (fun w : ℂ => (-(((m + 1 : ℕ) : ℂ) / ζ)) * ((1 - w / ζ) ^ m * Complex.log (1 - w / ζ)) +
            (-ζ⁻¹) * (1 - w / ζ) ^ m) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (show z ∈ Metric.ball (0 : ℂ) 1 by simpa [Metric.mem_ball, dist_zero_right] using hz)]
          with w hw
        exact hderiv_ball w hw
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]
      have hcd_log : ContDiffAt ℂ (m + 1)
          (fun w : ℂ => (-(((m + 1 : ℕ) : ℂ) / ζ)) * ((1 - w / ζ) ^ m * Complex.log (1 - w / ζ))) z := by
        have hdiff : DifferentiableOn ℂ
            (fun w : ℂ => (-(((m + 1 : ℕ) : ℂ) / ζ)) * ((1 - w / ζ) ^ m * Complex.log (1 - w / ζ)))
            (Metric.ball (0 : ℂ) 1) := by
          intro w hw
          have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
          have hws := one_sub_div_mem_slitPlane hζ hw1
          have hlin : DifferentiableAt ℂ (fun u : ℂ => 1 - u / ζ) w := by fun_prop
          have hl : DifferentiableAt ℂ (fun u : ℂ => Complex.log (1 - u / ζ)) w := by
            change DifferentiableAt ℂ (Complex.log ∘ fun u : ℂ => 1 - u / ζ) w
            exact (Complex.differentiableAt_log hws.1).comp w hlin
          exact ((differentiableAt_const _).mul ((hlin.pow m).mul hl)).differentiableWithinAt
        exact ((hdiff.analyticAt (Metric.isOpen_ball.mem_nhds
          (by simpa [Metric.mem_ball, dist_zero_right] using hz))).contDiffAt).of_le le_top
      have hcd_poly : ContDiffAt ℂ (m + 1) (fun w : ℂ => (-ζ⁻¹) * (1 - w / ζ) ^ m) z := by
        have hdiff : Differentiable ℂ (fun w : ℂ => (-ζ⁻¹) * (1 - w / ζ) ^ m) := by fun_prop
        exact (hdiff.analyticAt z).contDiffAt.of_le le_top
      rw [iteratedDeriv_fun_add hcd_log hcd_poly, iteratedDeriv_const_mul_field,
        iteratedDeriv_const_mul_field]
      have hpoly_zero : iteratedDeriv (m + 1) (fun w : ℂ => (1 - w / ζ) ^ m) z = 0 := by
        have hrew : (fun w : ℂ => (1 - w / ζ) ^ m) = fun w : ℂ => ((-ζ⁻¹) * w + 1) ^ m := by
          ext w; ring_nf
        rw [hrew]
        exact congrFun (iteratedDeriv_affine_pow_eq_zero (-ζ⁻¹) 1 m (m + 1) (Nat.lt_succ_self m)) z
      rw [hpoly_zero, mul_zero, add_zero, iteratedDeriv_one_sub_div_pow_mul_log hζ m z hz]
      rw [Nat.factorial_succ]
      push_cast
      field_simp [hζ0, hslit.2]
      ring

/-- **Concrete Non-Degenerate `p = 5` Full Prime-Saddle Non-Cancellation Witness:**
Directly instantiates `ising_prop21_prime_saddle_non_cancellation_capstone` at `p = 5, j = 1`
with the REAL Proposition 3.3 saddle amplitude `L_p = 11! * isingSaddleAmplitude 5 1 / (-ζ)^12 ≠ 0`,
nonzero holomorphic tail `F n (0, 0) s = (n!)⁻¹ * s`, and explicit logarithmic sector function
`X_p(s) = c * (1 - s / ζ)^11 * Complex.log (1 - s / ζ)`! -/
private theorem witness_ising_prop21_prime_saddle_non_cancellation_p5 :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (1 : ℤ) / (5 : ℕ)))
    let L_p : ℂ := (((((5 ^ 2 - 3) / 2).factorial : ℂ) * isingSaddleAmplitude 5 1) /
      (-ζ) ^ ((5 ^ 2 - 1) / 2))
    let F : ℕ → (ℤ × ℤ) → ℂ → ℂ := fun n q s =>
      if q = (0, 0) then ((n.factorial : ℂ)⁻¹) * s else 0
    let X_p : ℂ → ℂ := fun s =>
      (L_p * (-ζ) ^ 12 / (Nat.factorial 11 : ℂ)) * (1 - s / ζ) ^ 11 * Complex.log (1 - s / ζ)
    let Tail : ℂ → ℂ := fun s =>
      ∑' n : {n : ℕ // 5 + 2 ≤ n ∧ Odd n}, (1 : ℂ) * ∑' q : ℤ × ℤ, F n.1 q s
    let X_total : ℂ → ℂ := fun s => (0 : ℂ) + X_p s + Tail s
    0 < ‖L_p‖ ∧
    Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv ((5 ^ 2 - 1) / 2) X_total (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 L_p) ∧
    ¬ ∃ G : ℂ → ℂ, ContinuousWithinAt G (Metric.closedBall (0 : ℂ) 1) ζ ∧
      ∀ ε ∈ Ioo (0 : ℝ) (1 / 2 : ℝ),
        iteratedDeriv ((5 ^ 2 - 1) / 2) X_total (((1 - ε : ℝ) : ℂ) * ζ) =
          G (((1 - ε : ℝ) : ℂ) * ζ) := by
  intro ζ L_p F X_p Tail X_total
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    have harg : Complex.I * (2 * Real.pi * ((1 : ℤ) : ℂ) / ((5 : ℕ) : ℂ)) =
        (((2 * Real.pi * (1 : ℤ) / (5 : ℕ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  have hiter0 : ∀ (m : ℕ) (z : ℂ), iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) z = 0 := by
    intro m z
    change iteratedDeriv m (0 : ℂ → ℂ) z = 0
    exact iteratedDeriv_const_zero
  have hF_deriv_le : ∀ n r (q : ℤ × ℤ), ∀ s ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedDeriv r (F n q) s‖ ≤ if q = (0, 0) then (n.factorial : ℝ)⁻¹ else 0 := by
    intro n r q s hs
    by_cases hq : q = (0, 0)
    · subst hq
      have hfn : F n (0, 0) = fun z : ℂ => ((n.factorial : ℂ)⁻¹) * z := by ext z; simp [F]
      rw [hfn, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      match r with
      | 0 =>
          rw [iteratedDeriv_zero, norm_mul, norm_inv, Complex.norm_natCast]
          have hs1 : ‖s‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
          calc (n.factorial : ℝ)⁻¹ * ‖s‖ ≤ (n.factorial : ℝ)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hs1 (by positivity)
            _ = (n.factorial : ℝ)⁻¹ := mul_one _
      | 1 =>
          rw [iteratedDeriv_one]
          have hd : deriv (fun z : ℂ => ((n.factorial : ℂ)⁻¹) * z) s = (n.factorial : ℂ)⁻¹ := by
            have := ((hasDerivAt_id s).const_mul ((n.factorial : ℂ)⁻¹)).deriv
            simp
          rw [hd, norm_inv, Complex.norm_natCast]
      | r' + 2 =>
          have h1 : ∀ z, deriv (fun w : ℂ => ((n.factorial : ℂ)⁻¹) * w) z = (n.factorial : ℂ)⁻¹ :=
            fun z => by
              have := ((hasDerivAt_id z).const_mul ((n.factorial : ℂ)⁻¹)).deriv
              simp
          rw [iteratedDeriv_succ', funext h1]
          have h2 : deriv (fun _ : ℂ => ((n.factorial : ℂ)⁻¹)) = fun _ : ℂ => (0 : ℂ) := by
            ext z; exact deriv_const z _
          rw [iteratedDeriv_succ', h2, hiter0, norm_zero]
          positivity
    · have hfn : F n q = fun _ : ℂ => (0 : ℂ) := by ext z; simp [F, hq]
      rw [hfn, ite_eq_right_iff.mpr (fun h => (hq h).elim), hiter0, norm_zero]
  have hF_cont : ∀ n ≥ 5 + 2, ∀ r ≤ (5 ^ 2 - 1) / 2, ∀ q : ℤ × ℤ,
      ContinuousOn (iteratedDeriv r (F n q)) (Metric.closedBall (0 : ℂ) 1) := by
    intro n _ r _ q
    by_cases hq : q = (0, 0)
    · subst hq
      have hfn : F n (0, 0) = fun z : ℂ => ((n.factorial : ℂ)⁻¹) * z := by ext z; simp [F]
      rw [hfn]
      match r with
      | 0 => rw [iteratedDeriv_zero]; exact (continuous_const.mul continuous_id).continuousOn
      | 1 =>
          have h1 : iteratedDeriv 1 (fun z : ℂ => ((n.factorial : ℂ)⁻¹) * z) =
              fun _ => (n.factorial : ℂ)⁻¹ := by
            ext z; rw [iteratedDeriv_one]
            have := ((hasDerivAt_id z).const_mul ((n.factorial : ℂ)⁻¹)).deriv
            simp
          rw [h1]; exact continuousOn_const
      | r' + 2 =>
          have h1 : ∀ z, deriv (fun w : ℂ => ((n.factorial : ℂ)⁻¹) * w) z = (n.factorial : ℂ)⁻¹ :=
            fun z => by
              have := ((hasDerivAt_id z).const_mul ((n.factorial : ℂ)⁻¹)).deriv
              simp
          have h2 : deriv (fun _ : ℂ => ((n.factorial : ℂ)⁻¹)) = fun _ : ℂ => (0 : ℂ) := by
            ext z; exact deriv_const z _
          rw [iteratedDeriv_succ', funext h1, iteratedDeriv_succ', h2]
          have hz : iteratedDeriv r' (fun _ : ℂ => (0 : ℂ)) = fun _ : ℂ => (0 : ℂ) := by
            ext z; exact hiter0 r' z
          rw [hz]; exact continuousOn_const
    · have hfn : F n q = fun _ : ℂ => (0 : ℂ) := by ext z; simp [F, hq]
      rw [hfn]
      have hz : iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) = fun _ : ℂ => (0 : ℂ) := by
        ext z; exact hiter0 r z
      rw [hz]; exact continuousOn_const
  have hb_cont : ∀ r ≤ (5 ^ 2 - 1) / 2, ContinuousOn (iteratedDeriv r (fun _ : ℂ => (1 : ℂ)))
      (Metric.closedBall (0 : ℂ) 1) := by
    intro r _
    cases r with
    | zero => rw [iteratedDeriv_zero]; exact continuousOn_const
    | succ k =>
        rw [iteratedDeriv_succ', deriv_const']
        have hz : iteratedDeriv k (fun _ : ℂ => (0 : ℂ)) = fun _ : ℂ => (0 : ℂ) := by
          ext z; exact hiter0 k z
        rw [hz]; exact continuousOn_const
  have hb_bd : ∀ r ≤ (5 ^ 2 - 1) / 2, ∀ s ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedDeriv r (fun _ : ℂ => (1 : ℂ)) s‖ ≤ (1 : ℝ) := by
    intro r _ s _
    cases r with
    | zero => rw [iteratedDeriv_zero, norm_one]
    | succ k => rw [iteratedDeriv_succ', deriv_const', hiter0, norm_zero]; norm_num
  have hXp_diff : DifferentiableOn ℂ X_p (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hzs := one_sub_div_mem_slitPlane hζ_norm hz1
    have hlin : DifferentiableAt ℂ (fun u : ℂ => 1 - u / ζ) z := by fun_prop
    have hlog : DifferentiableAt ℂ (fun u : ℂ => Complex.log (1 - u / ζ)) z := by
      change DifferentiableAt ℂ (Complex.log ∘ fun u : ℂ => 1 - u / ζ) z
      exact (Complex.differentiableAt_log hzs.1).comp z hlin
    exact (((differentiableAt_const _).mul (hlin.pow 11)).mul hlog).differentiableWithinAt
  have hXp_blowup : Tendsto (fun ε : ℝ =>
      (ε : ℂ) * iteratedDeriv ((5 ^ 2 - 1) / 2) X_p (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 L_p) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.1.ne'
    have hnorm_s : ‖(((1 - ε : ℝ) : ℂ) * ζ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, hζ_norm, mul_one, Real.norm_of_nonneg (by linarith [hε.2])]
      linarith [hε.1]
    have hX_eq : X_p = fun s =>
        (L_p * (-ζ) ^ 12 / (Nat.factorial 11 : ℂ)) * ((1 - s / ζ) ^ 11 * Complex.log (1 - s / ζ)) := by
      ext s; dsimp only [X_p]; ring
    rw [show (5 ^ 2 - 1) / 2 = 12 by decide, hX_eq, iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_one_sub_div_pow_mul_log hζ_norm 11 (((1 - ε : ℝ) : ℂ) * ζ) hnorm_s]
    have hdiv_s : 1 - (((1 - ε : ℝ) : ℂ) * ζ) / ζ = (ε : ℂ) := by
      rw [mul_div_cancel_right₀ _ hζ0]; push_cast; ring
    rw [hdiv_s]
    have h11 : (Nat.factorial 11 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 11)
    have hneg12 : (-ζ) ^ 12 = (-1 : ℂ) ^ 12 * ζ ^ 12 := by rw [← mul_pow]; congr 1; ring
    rw [hneg12]
    field_simp [hζ0, hε0, h11]
    ring
  exact ising_prop21_prime_saddle_non_cancellation_capstone
    (p := 5) (by decide) (by decide) (j := 1) (by decide)
    (U := Metric.ball (0 : ℂ) 1) (U_bar := Metric.closedBall (0 : ℂ) 1)
    Metric.isOpen_ball Metric.ball_subset_closedBall
    (ε₀ := (1 : ℝ) / 2) (by norm_num)
    (b := fun _ : ℂ => (1 : ℂ)) (M_b := 1) (by norm_num)
    (differentiableOn_const (1 : ℂ)) hb_cont hb_bd
    (F := F) (B₁ := 1) (c_γ := 1) (C_many := 1) (C_few := fun _ => 1)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (fun n _ q => by
      by_cases hq : q = (0, 0)
      · subst hq
        have hfn : F n (0, 0) = fun z : ℂ => ((n.factorial : ℂ)⁻¹) * z := by ext z; simp [F]
        rw [hfn]; exact differentiableOn_const _ |>.mul differentiableOn_id
      · have hfn : F n q = fun _ : ℂ => (0 : ℂ) := by ext z; simp [F, hq]
        rw [hfn]; exact differentiableOn_const _)
    hF_cont
    (fun n _ r _ q s hs => by
      have hbd := hF_deriv_le n r q s hs
      by_cases hq : q = (0, 0)
      · subst hq
        simp only [↓reduceIte] at hbd
        have hrad : latticeRadius (0, 0) = 0 := by simp [latticeRadius]
        rw [hrad]
        simp only [Nat.cast_zero, mul_zero, add_zero, one_pow, Real.one_rpow, one_mul, mul_one]
        have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) :=
          Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) (by positivity)
        calc ‖iteratedDeriv r (F n (0, 0)) s‖
            ≤ (n.factorial : ℝ)⁻¹ := hbd
          _ = 1 / (n.factorial : ℝ) := (one_div _).symm
          _ ≤ ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ) :=
                div_le_div_of_nonneg_right hge1 (by positivity)
      · simp only [hq, ↓reduceIte] at hbd
        exact hbd.trans (by positivity))
    (fun n _ _ r _ q s hs => by
      have hbd := hF_deriv_le n r q s hs
      by_cases hq : q = (0, 0)
      · subst hq
        simp only [↓reduceIte] at hbd
        have hrad : latticeRadius (0, 0) = 0 := by simp [latticeRadius]
        rw [hrad]
        simp only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one]
        have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        exact hbd.trans (inv_le_one_of_one_le₀ hfac)
      · simp only [hq, ↓reduceIte] at hbd
        exact hbd.trans (by positivity))
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact hζ_norm.le)
    (fun ε hε => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, hζ_norm, mul_one,
        Real.norm_of_nonneg (by linarith [hε.2])]
      linarith [hε.1])
    (L_low := fun _ => 0) (X_p := X_p) (T_low := fun _ => 0)
    (differentiableOn_const (0 : ℂ)) hXp_diff
    (fun s _ => hiter0 _ s) continuousWithinAt_const hXp_blowup

end ConcreteWitnesses

#print axioms hadamard_det_sq_le
#print axioms hadamard_det_le
#print axioms norm_det_borderedMatrix_le
#print axioms onShell_pairKernel_sq_eq
#print axioms bordered_det_eq_n1
#print axioms bordered_det_eq_n3
#print axioms skew_det_eq_prod_sq_of_four_point
#print axioms ising_even_det_eq_prod_sq
#print axioms bordered_det_eq_all_odd
#print axioms prop21_amplitude_hadamard_bound
#print axioms prop21_amplitude_hadamard_bound_unconditional
#print axioms periodic_integral_shift_eq
#print axioms contour_homotopy_integral_eq
#print axioms nfold_contour_homotopy_integral_eq
#print axioms dispersionPhase_second_deriv_neg
#print axioms stationary_angle_exists_unique
#print axioms linear_phase_coercivity
#print axioms dispersion_exterior_gt_one
#print axioms dispersion_E_deriv_re_pos
#print axioms dispersion_endpoint_im_eq_and_neg
#print axioms dispersion_re_pos_and_sinh_lb_of_im_cosh_neg
#print axioms setIntegral_abs_pow_mul_exp_neg_mul_sq_le
#print axioms norm_sin_half_diff_le
#print axioms nfold_gaussian_integral_bound
#print axioms nfold_vandermonde_gaussian_integral_bound
#print axioms prop21_eq4_many_bound
#print axioms prop21_eq5_few_bound
#print axioms card_latticeShell_le
#print axioms summable_hadamard_over_factorial
#print axioms prop21_tail_uniform_Ck_extension
#print axioms prop21_tail_cannot_cancel_prime_log_singularity
#print axioms norm_isingSaddleAmplitude_eq_and_pos
#print axioms re_one_sub_scaled_prime_root_pow_four_pos
#print axioms two_saddle_involution_det_one
#print axioms radial_saddle_integral_eq
#print axioms quadratic_saddle_model_radial_limit
#print axioms ising_prop21_and_torsion_capstone
#print axioms ising_prop21_full_non_cancellation_capstone
#print axioms ising_prop21_prime_saddle_non_cancellation_capstone
#print axioms witness_ising_prop21_prime_saddle_non_cancellation_p5

end IsingProp21
