module

public import PakPrimes.IsingTorsion
public import PakPrimes.IsingProp21
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-! # End-to-End Analytic Glue Interfaces for the 2D Square-Lattice Ising Susceptibility

Closes the three remaining analytic glue interfaces connecting `PakPrimes.IsingTorsion` and
`PakPrimes.IsingProp21` into a single end-to-end Lean 4.36.0 theorem suite (zero `sorry`,
zero custom axioms, zero `native_decide`, zero `@[extern]`):

1. **Glue Interface 1 (Section 1) — Slit-Plane Dispersion Branch, Smooth Even Cutoff Contour,
   Reflected Pair-Pole Avoidance, Uniform Collar Compactness & Derivation of `hF_eq4`, `hF_eq5`:**
   Constructs the explicit global holomorphic physical dispersion branch `isingGamma` on the
   slit plane `isingSlitDomain = ℂ \ ((-∞, -1] ∪ (1 + i [0, ∞)))`, verifies its exact exterior
   and interior band values, quantitative endpoint square-root coercivity, and unconditional
   pair-denominator non-vanishing; builds the smooth even contour `z_t(w) = w + i t η (a - w) ψ(w)`
   via Mathlib's `ContDiffBump (0 : ℝ)`; proves the reflected pair-pole avoidance identity
   `y_t(-w) + y_t(w) = 2 t η a ψ(w)`; proves uniform collar compactness, common-contour decay
   `Re(γ(z_1(w); s) - i v z_1(w)) ≥ c (w - a)^2`, and Cauchy-disk holomorphicity of the concrete
   physical `n`-particle lattice-sum integral; and derives BOTH `hF_eq4` and `hF_eq5` directly from
   `IsingProp21.prop21_amplitude_hadamard_bound_unconditional`, `nfold_contour_homotopy_integral_eq`,
   `prop21_eq4_many_bound`, and `prop21_eq5_few_bound`.

2. **Glue Interface 2 (Section 2) — Exact Mehta–Hermite Amplitude Assembly & Nonlinear Morse-Lemma
   Remainder Domination (`hXp_blowup`):**
   Proves the exact radial-ray chain rule, the exact Mehta–Hermite amplitude assembly identity
   matching `IsingProp21.isingSaddleAmplitude p j`, elementary FTC vanishing of all radial
   perturbation integrals `O(√ε + ε log(1/ε)) → 0`, and the multidimensional local Morse
   perturbation theorem on a saddle ball `B(0, r₁)` with non-radial remainder
   `‖R(ε, r, ω)‖ ≤ C_R (ε^2 + ε r + r^3)`, directly deriving `hXp_blowup` via
   `IsingProp21.quadratic_saddle_model_radial_limit` and `norm_isingSaddleAmplitude_eq_and_pos`.

3. **Glue Interface 3 (Section 3) — Lower-Sector Holomorphicity (`n < p`), Schwarz Boundary
   Uniqueness, Graded-Regularity Natural Boundary & Differential Transcendence Bridge:**
   Formalizes the closed-torus displacement field `g(w)` and velocity covariance positivity,
   compact-torus holomorphicity under the integral sign powered by
   `IsingTorsion.no_odd_nickel_cosine_collision_lt_prime` (deriving `hL_diff`, `hL_eq`, `hL_cont`),
   unconditional density of primitive odd-prime roots on every open arc, Schwarz boundary
   uniqueness on open unit-circle arcs via Mathlib's Morera theorem, exact FTC radial jet growth
   from `O(1/ε)` blowup, formal differential-polynomial total derivations and separants over
   `MvPolynomial (Option ℕ) ℂ`, the unit-circle natural boundary theorem, full nonlinear
   differential transcendence over `ℂ[s]`, and the unified **End-to-End Capstone Theorem**.

4. **Concrete Non-Degenerate In-File Witnesses (Section 4):**
   Exercises every flagship theorem on concrete non-degenerate inputs.
-/

set_option maxHeartbeats 1600000

public section

namespace IsingEndToEnd

open scoped BigOperators Matrix ComplexOrder Interval Topology
open Complex Real Matrix Filter MeasureTheory Set IsingProp21

/-! ## Section 1: Glue Interface 1 — Explicit Slit-Plane Dispersion Branch, Smooth Even Bump
    Contour, Reflected Pair-Pole Avoidance, Collar Compactness & `hF_eq4`, `hF_eq5` -/

section SlitPlaneDispersion

/-- The explicit slit domain `Ω_slit = ℂ \ ((-∞, -1] ∪ {1 + i y : y ≥ 0})` on which the
physical Ising dispersion branch `isingGamma` is globally single-valued and holomorphic. -/
@[expose] def isingSlitDomain : Set ℂ :=
  {ζ : ℂ | ζ + 1 ∈ Complex.slitPlane ∧ Complex.I * (ζ - 1) ∈ Complex.slitPlane}

lemma isingSlitDomain_isOpen : IsOpen isingSlitDomain :=
  (Complex.isOpen_slitPlane.preimage (by fun_prop)).inter
    (Complex.isOpen_slitPlane.preimage (by fun_prop))

/-- Explicit characterization of `isingSlitDomain` in terms of real and imaginary parts:
`ζ ∈ isingSlitDomain` whenever `ζ.re > -1` and either `ζ.im < 0` or `ζ.re ≠ 1`. -/
theorem mem_isingSlitDomain_of_re_gt_neg_one {ζ : ℂ} (hre : -1 < ζ.re)
    (hcut : ζ.im < 0 ∨ ζ.re ≠ 1) : ζ ∈ isingSlitDomain := by
  refine ⟨Or.inl (by simp; linarith), ?_⟩
  rw [Complex.mem_slitPlane_iff]
  rcases hcut with him | hne
  · left; simp; linarith
  · right; simp [sub_ne_zero.mpr hne]

lemma isingSlitDomain_ne_one {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain) : ζ ≠ 1 := by
  intro h
  have h0 : Complex.I * (ζ - 1) ≠ 0 := Complex.slitPlane_ne_zero hζ.2
  rw [h, sub_self, mul_zero] at h0
  exact h0 rfl

lemma isingSlitDomain_ne_neg_one {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain) : ζ ≠ -1 := by
  intro h
  have h0 : ζ + 1 ≠ 0 := Complex.slitPlane_ne_zero hζ.1
  rw [h, neg_add_cancel] at h0
  exact h0 rfl

/-- Square-root branch of `ζ - 1` cut along the upward vertical ray `{1 + i y : y ≥ 0}`:
equals `+√(x - 1)` for real `x > 1` and `-i √(1 - x)` for real `x ∈ (-1, 1)`. -/
@[expose] noncomputable def isingSqrtMinusOne (ζ : ℂ) : ℂ :=
  Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
    Complex.exp (Complex.log (Complex.I * (ζ - 1)) / 2)

/-- Principal square root of `ζ + 1` cut along `(-∞, -1]`. -/
@[expose] noncomputable def isingSqrtPlusOne (ζ : ℂ) : ℂ :=
  Complex.exp (Complex.log (ζ + 1) / 2)

/-- Holomorphic discriminant branch `S(ζ) = √(ζ - 1) √(ζ + 1)` on `isingSlitDomain`,
matching `sinh γ` on the physical sheet (`+√(x^2 - 1)` for `x > 1`, `-i √(1 - x^2)` for `x ∈ (-1, 1)`). -/
@[expose] noncomputable def isingSqrtDisc (ζ : ℂ) : ℂ :=
  isingSqrtMinusOne ζ * isingSqrtPlusOne ζ

/-- **Explicit Global Physical Ising Dispersion Branch `γ(ζ)` on `isingSlitDomain`:**
`isingGamma ζ = log (ζ + S(ζ))`, single-valued and holomorphic across BOTH the exterior ray
`(1, +∞)` and the propagating band `(-1, 1)` (approached from the lower half-plane `Im ζ < 0`). -/
@[expose] noncomputable def isingGamma (ζ : ℂ) : ℂ :=
  Complex.log (ζ + isingSqrtDisc ζ)

lemma isingSqrtMinusOne_sq {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain) :
    isingSqrtMinusOne ζ ^ 2 = ζ - 1 := by
  have hne : Complex.I * (ζ - 1) ≠ 0 := Complex.slitPlane_ne_zero hζ.2
  unfold isingSqrtMinusOne
  rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : (2 : ℕ) * (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have h2 : (2 : ℕ) * (Complex.log (Complex.I * (ζ - 1)) / 2) =
      Complex.log (Complex.I * (ζ - 1)) := by push_cast; ring
  rw [h1, h2, Complex.exp_log hne, Complex.exp_neg, Complex.exp_ofReal_mul_I]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
    zero_add, one_mul, Complex.inv_I]
  linear_combination -(ζ - 1) * Complex.I_sq

lemma isingSqrtPlusOne_sq {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain) :
    isingSqrtPlusOne ζ ^ 2 = ζ + 1 := by
  have hne : ζ + 1 ≠ 0 := Complex.slitPlane_ne_zero hζ.1
  unfold isingSqrtPlusOne
  rw [← Complex.exp_nat_mul]
  have h2 : (2 : ℕ) * (Complex.log (ζ + 1) / 2) = Complex.log (ζ + 1) := by push_cast; ring
  rw [h2, Complex.exp_log hne]

lemma isingSqrtDisc_sq {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain) :
    isingSqrtDisc ζ ^ 2 = ζ ^ 2 - 1 := by
  unfold isingSqrtDisc
  rw [mul_pow, isingSqrtMinusOne_sq hζ, isingSqrtPlusOne_sq hζ]
  ring

lemma isingSqrtDisc_ne_zero {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain) :
    isingSqrtDisc ζ ≠ 0 := by
  intro h0
  have hsq := isingSqrtDisc_sq hζ
  rw [h0, zero_pow two_ne_zero] at hsq
  have hfac : (ζ - 1) * (ζ + 1) = 0 := by linear_combination -hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact isingSlitDomain_ne_one hζ (sub_eq_zero.mp h1)
  · exact isingSlitDomain_ne_neg_one hζ (eq_neg_of_add_eq_zero_left h2)

/-- On `isingSlitDomain`, `ζ + S(ζ)` never hits the negative real axis `(-∞, 0]`, so
`Complex.log (ζ + S(ζ))` is holomorphic throughout `isingSlitDomain`. -/
theorem isingGamma_arg_mem_slitPlane {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain) :
    ζ + isingSqrtDisc ζ ∈ Complex.slitPlane := by
  set u := ζ + isingSqrtDisc ζ
  have hu_mul : u * (ζ - isingSqrtDisc ζ) = 1 := by
    dsimp only [u]
    linear_combination -isingSqrtDisc_sq hζ
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hu_mul; exact zero_ne_one hu_mul
  have hu_inv : u⁻¹ = ζ - isingSqrtDisc ζ := by
    apply mul_left_cancel₀ hu_ne
    rw [mul_inv_cancel₀ hu_ne, hu_mul]
  have hζ_eq : ζ = (u + u⁻¹) / 2 := by
    rw [hu_inv]; dsimp only [u]; ring
  by_contra hnot
  rw [Complex.mem_slitPlane_iff] at hnot
  push Not at hnot
  obtain ⟨hre_le, him_eq⟩ := hnot
  have hre_lt : u.re < 0 := by
    refine lt_of_le_of_ne hre_le fun h0 => hu_ne ?_
    exact Complex.ext (by simp [h0]) (by simp [him_eq])
  set t := -u.re
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have hu_real : u = ((-t : ℝ) : ℂ) := Complex.ext (by simp [t]) (by simp [him_eq])
  have hζ_real : ζ = ((-(t + t⁻¹) / 2 : ℝ) : ℂ) := by
    rw [hζ_eq, hu_real]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht_pos.ne']
    ring
  have hamgm : 2 ≤ t + t⁻¹ := by
    have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg (t - 1)
    have hmul : 2 * t ≤ t ^ 2 + 1 := by linarith
    have : 2 ≤ (t ^ 2 + 1) / t := (le_div_iff₀ ht_pos).mpr hmul
    convert this using 1
    field_simp [ht_pos.ne']
  have hre1 : (ζ + 1).re ≤ 0 := by
    rw [hζ_real]; simp; linarith
  have him1 : (ζ + 1).im = 0 := by
    rw [hζ_real]; simp
  rcases hζ.1 with h1 | h2
  · linarith
  · exact h2 him1

theorem differentiableOn_isingGamma : DifferentiableOn ℂ isingGamma isingSlitDomain := by
  intro ζ hζ
  have h1 : DifferentiableAt ℂ isingSqrtMinusOne ζ := by
    unfold isingSqrtMinusOne
    have hlin : DifferentiableAt ℂ (fun z : ℂ => Complex.I * (z - 1)) ζ := by fun_prop
    have hlog : DifferentiableAt ℂ (fun z : ℂ => Complex.log (Complex.I * (z - 1))) ζ := by
      change DifferentiableAt ℂ (Complex.log ∘ fun z : ℂ => Complex.I * (z - 1)) ζ
      exact (Complex.differentiableAt_log hζ.2).comp ζ hlin
    have hexp : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (Complex.log (Complex.I * (z - 1)) / 2)) ζ :=
      (hlog.div_const 2).cexp
    exact (differentiableAt_const _).mul hexp
  have h2 : DifferentiableAt ℂ isingSqrtPlusOne ζ := by
    unfold isingSqrtPlusOne
    have hlin : DifferentiableAt ℂ (fun z : ℂ => z + 1) ζ := by fun_prop
    have hlog : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z + 1)) ζ := by
      change DifferentiableAt ℂ (Complex.log ∘ fun z : ℂ => z + 1) ζ
      exact (Complex.differentiableAt_log hζ.1).comp ζ hlin
    exact (hlog.div_const 2).cexp
  have hS : DifferentiableAt ℂ isingSqrtDisc ζ := h1.mul h2
  have harg : DifferentiableAt ℂ (fun z : ℂ => z + isingSqrtDisc z) ζ :=
    differentiableAt_id.add hS
  have hlog : DifferentiableAt ℂ isingGamma ζ := by
    change DifferentiableAt ℂ (Complex.log ∘ fun z : ℂ => z + isingSqrtDisc z) ζ
    exact (Complex.differentiableAt_log (isingGamma_arg_mem_slitPlane hζ)).comp ζ harg
  exact hlog.differentiableWithinAt

/-- Exact dispersion relation `cosh (isingGamma ζ) = ζ` throughout `isingSlitDomain`. -/
theorem cosh_isingGamma {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain) :
    Complex.cosh (isingGamma ζ) = ζ := by
  set u := ζ + isingSqrtDisc ζ
  have hu_ne : u ≠ 0 := Complex.slitPlane_ne_zero (isingGamma_arg_mem_slitPlane hζ)
  have hu_inv : u⁻¹ = ζ - isingSqrtDisc ζ := by
    apply mul_left_cancel₀ hu_ne
    rw [mul_inv_cancel₀ hu_ne]
    dsimp only [u]
    linear_combination isingSqrtDisc_sq hζ
  rw [Complex.cosh]
  have h1 : Complex.exp (isingGamma ζ) = u := Complex.exp_log hu_ne
  have h2 : Complex.exp (-isingGamma ζ) = u⁻¹ := by rw [Complex.exp_neg, h1]
  rw [h1, h2, hu_inv]
  dsimp only [u]; ring

/-- Exact identity `sinh (isingGamma ζ) = isingSqrtDisc ζ` throughout `isingSlitDomain`. -/
theorem sinh_isingGamma {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain) :
    Complex.sinh (isingGamma ζ) = isingSqrtDisc ζ := by
  set u := ζ + isingSqrtDisc ζ
  have hu_ne : u ≠ 0 := Complex.slitPlane_ne_zero (isingGamma_arg_mem_slitPlane hζ)
  have hu_inv : u⁻¹ = ζ - isingSqrtDisc ζ := by
    apply mul_left_cancel₀ hu_ne
    rw [mul_inv_cancel₀ hu_ne]
    dsimp only [u]
    linear_combination isingSqrtDisc_sq hζ
  rw [Complex.sinh]
  have h1 : Complex.exp (isingGamma ζ) = u := Complex.exp_log hu_ne
  have h2 : Complex.exp (-isingGamma ζ) = u⁻¹ := by rw [Complex.exp_neg, h1]
  rw [h1, h2, hu_inv]
  dsimp only [u]; ring

/-- Exact one-body denominator non-vanishing on `isingSlitDomain`. -/
theorem sinh_isingGamma_ne_zero {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain) :
    Complex.sinh (isingGamma ζ) ≠ 0 := by
  rw [sinh_isingGamma hζ]
  exact isingSqrtDisc_ne_zero hζ

/-- Exact derivative `γ'(ζ) = 1 / sinh (γ(ζ))` on `isingSlitDomain`. -/
theorem hasDerivAt_isingGamma {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain) :
    HasDerivAt isingGamma (1 / Complex.sinh (isingGamma ζ)) ζ := by
  have hdiff : DifferentiableAt ℂ isingGamma ζ :=
    differentiableOn_isingGamma.differentiableAt (isingSlitDomain_isOpen.mem_nhds hζ)
  have hcomp : HasDerivAt (fun z => Complex.cosh (isingGamma z))
      (Complex.sinh (isingGamma ζ) * deriv isingGamma ζ) ζ :=
    (Complex.hasDerivAt_cosh (isingGamma ζ)).comp ζ hdiff.hasDerivAt
  have heq : (fun z => Complex.cosh (isingGamma z)) =ᶠ[𝓝 ζ] id := by
    filter_upwards [isingSlitDomain_isOpen.mem_nhds hζ] with z hz
    exact cosh_isingGamma hz
  have h1 : HasDerivAt (fun z => Complex.cosh (isingGamma z)) 1 ζ :=
    (hasDerivAt_id ζ).congr_of_eventuallyEq heq
  have hmul : Complex.sinh (isingGamma ζ) * deriv isingGamma ζ = 1 := hcomp.unique h1
  have hder : deriv isingGamma ζ = 1 / Complex.sinh (isingGamma ζ) := by
    apply mul_left_cancel₀ (sinh_isingGamma_ne_zero hζ)
    rw [hmul, mul_one_div_cancel (sinh_isingGamma_ne_zero hζ)]
  rw [← hder]
  exact hdiff.hasDerivAt

/-- **Unconditional Pair-Denominator Non-Vanishing on `isingSlitDomain`:**
Because `isingGamma` is single-valued on `isingSlitDomain` with `cosh (isingGamma ζ) = ζ` and
`sinh (isingGamma ζ) ≠ 0`, any pair `ζ₁, ζ₂ ∈ isingSlitDomain` satisfies
`sinh ((isingGamma ζ₁ + isingGamma ζ₂) / 2) ≠ 0` unconditionally! -/
theorem ising_pair_sinh_ne_zero_on_slitDomain {ζ₁ ζ₂ : ℂ}
    (h₁ : ζ₁ ∈ isingSlitDomain) (h₂ : ζ₂ ∈ isingSlitDomain) :
    Complex.sinh ((isingGamma ζ₁ + isingGamma ζ₂) / 2) ≠ 0 := by
  intro h0
  rw [Complex.sinh, div_eq_zero_iff] at h0
  rcases h0 with hsub | htwo
  · have hexp : Complex.exp ((isingGamma ζ₁ + isingGamma ζ₂) / 2) =
        Complex.exp (-((isingGamma ζ₁ + isingGamma ζ₂) / 2)) := sub_eq_zero.mp hsub
    have hmul : Complex.exp (isingGamma ζ₁ + isingGamma ζ₂) = 1 := by
      have h1 := congrArg (fun w => w * Complex.exp ((isingGamma ζ₁ + isingGamma ζ₂) / 2)) hexp
      simp only [← Complex.exp_add] at h1
      have hl : (isingGamma ζ₁ + isingGamma ζ₂) / 2 + (isingGamma ζ₁ + isingGamma ζ₂) / 2 =
          isingGamma ζ₁ + isingGamma ζ₂ := by ring
      have hr : -((isingGamma ζ₁ + isingGamma ζ₂) / 2) + (isingGamma ζ₁ + isingGamma ζ₂) / 2 = 0 := by
        ring
      rw [hl, hr, Complex.exp_zero] at h1
      exact h1
    rw [Complex.exp_eq_one_iff] at hmul
    obtain ⟨k, hk⟩ := hmul
    have hg2 : isingGamma ζ₂ = (k : ℂ) * (2 * Real.pi * Complex.I) - isingGamma ζ₁ := by
      linear_combination hk
    have hζ_eq : ζ₂ = ζ₁ := by
      rw [← cosh_isingGamma h₁, ← cosh_isingGamma h₂, hg2, Complex.cosh, Complex.cosh]
      have ha : Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I) - isingGamma ζ₁) =
          Complex.exp (-isingGamma ζ₁) := by
        rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      have hb : Complex.exp (-((k : ℂ) * (2 * Real.pi * Complex.I) - isingGamma ζ₁)) =
          Complex.exp (isingGamma ζ₁) := by
        rw [show -((k : ℂ) * (2 * Real.pi * Complex.I) - isingGamma ζ₁) =
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + isingGamma ζ₁ by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      rw [ha, hb, add_comm]
    rw [hζ_eq] at hsub
    have hsinh1 : Complex.sinh (isingGamma ζ₁) = 0 := by
      rw [Complex.sinh]
      have : (isingGamma ζ₁ + isingGamma ζ₁) / 2 = isingGamma ζ₁ := by ring
      rw [this] at hsub
      rw [hsub, zero_div]
    exact sinh_isingGamma_ne_zero h₁ hsinh1
  · exact two_ne_zero htwo

private lemma exp_half_log_ofReal_pos {x : ℝ} (hx : 0 < x) :
    Complex.exp (Complex.log (x : ℂ) / 2) = (Real.sqrt x : ℂ) := by
  rw [← Complex.ofReal_log hx.le, show ((Real.log x : ℝ) : ℂ) / 2 = ((Real.log x / 2 : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  congr 1; ring

/-- Exact exterior real-axis value of `isingGamma`: for real `x > 1`,
`isingGamma x = log (x + √(x^2 - 1))` (strictly positive real). -/
theorem isingGamma_of_real_gt_one {x : ℝ} (hx : 1 < x) :
    isingGamma (x : ℂ) = (Real.log (x + Real.sqrt (x ^ 2 - 1)) : ℂ) ∧
    0 < (isingGamma (x : ℂ)).re := by
  have hx1 : 0 < x - 1 := by linarith
  have hx2 : 0 < x + 1 := by linarith
  have hr1 : isingSqrtMinusOne (x : ℂ) = (Real.sqrt (x - 1) : ℂ) := by
    unfold isingSqrtMinusOne
    have hmul : Complex.I * ((x : ℂ) - 1) = ((x - 1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.log]
    have hnorm : ‖((x - 1 : ℝ) : ℂ) * Complex.I‖ = x - 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hx1.le]
    have harg : Complex.arg (((x - 1 : ℝ) : ℂ) * Complex.I) = Real.pi / 2 := by
      rw [Complex.arg_real_mul _ hx1, Complex.arg_I]
    rw [hnorm, harg, ← Complex.exp_add]
    have hexp_arg : -((Real.pi / 4 : ℝ) : ℂ) * Complex.I +
        ((Real.log (x - 1) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) / 2 =
        ((Real.log (x - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp_arg, ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx1]; congr 1; ring
  have hr2 : isingSqrtPlusOne (x : ℂ) = (Real.sqrt (x + 1) : ℂ) := by
    unfold isingSqrtPlusOne
    have hcast : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact exp_half_log_ofReal_pos hx2
  have hS : isingSqrtDisc (x : ℂ) = (Real.sqrt (x ^ 2 - 1) : ℂ) := by
    unfold isingSqrtDisc
    rw [hr1, hr2, ← Complex.ofReal_mul, ← Real.sqrt_mul hx1.le]
    congr 2; ring
  have hsum_gt1 : 1 < x + Real.sqrt (x ^ 2 - 1) := by
    have : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have heq : isingGamma (x : ℂ) = (Real.log (x + Real.sqrt (x ^ 2 - 1)) : ℂ) := by
    unfold isingGamma
    rw [hS, ← Complex.ofReal_add, ← Complex.ofReal_log (by linarith)]
  refine ⟨heq, ?_⟩
  rw [heq, Complex.ofReal_re]
  exact Real.log_pos hsum_gt1

/-- Exact interior propagating-band value of `isingGamma`: for real `x ∈ (-1, 1)`,
`isingGamma x = -i * arccos x` (matching `γ = -i φ` of Proposition 2.1). -/
theorem isingGamma_of_real_Ioo {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    isingGamma (x : ℂ) = -Complex.I * (Real.arccos x : ℂ) := by
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < x + 1 := by linarith
  have hr1 : isingSqrtMinusOne (x : ℂ) = -Complex.I * (Real.sqrt (1 - x) : ℂ) := by
    unfold isingSqrtMinusOne
    have hmul : Complex.I * ((x : ℂ) - 1) = ((-(1 - x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.log]
    have hnorm : ‖((-(1 - x) : ℝ) : ℂ) * Complex.I‖ = 1 - x := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg h1mx.le]
    have harg : Complex.arg (((-(1 - x) : ℝ) : ℂ) * Complex.I) = -(Real.pi / 2) := by
      have hrew : ((-(1 - x) : ℝ) : ℂ) * Complex.I = ((1 - x : ℝ) : ℂ) * (-Complex.I) := by
        push_cast; ring
      rw [hrew, Complex.arg_real_mul _ h1mx, Complex.arg_neg_I]
    rw [hnorm, harg, ← Complex.exp_add]
    have hexp_arg : -((Real.pi / 4 : ℝ) : ℂ) * Complex.I +
        ((Real.log (1 - x) : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) / 2 =
        -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) + ((Real.log (1 - x) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp_arg, Complex.exp_add, Complex.exp_neg, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
      zero_add, one_mul, Complex.inv_I]
    congr 1
    rw [← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1mx]; congr 1; ring
  have hr2 : isingSqrtPlusOne (x : ℂ) = (Real.sqrt (x + 1) : ℂ) := by
    unfold isingSqrtPlusOne
    have hcast : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact exp_half_log_ofReal_pos h1px
  have hS : isingSqrtDisc (x : ℂ) = -Complex.I * (Real.sin (Real.arccos x) : ℂ) := by
    unfold isingSqrtDisc
    rw [hr1, hr2, mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul h1mx.le, Real.sin_arccos]
    congr 3; ring
  have harg_eq : (x : ℂ) + isingSqrtDisc (x : ℂ) =
      Complex.exp (((-Real.arccos x : ℝ) : ℂ) * Complex.I) := by
    rw [hS, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Real.cos_arccos hx1.le hx2.le]
    push_cast; ring
  unfold isingGamma
  rw [harg_eq]
  have hlt_pi : Real.arccos x < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (by norm_num) hx1 (by linarith)
  have hpos : 0 < Real.arccos x := Real.arccos_pos.mpr hx2
  rw [Complex.log_exp (by simp; linarith) (by simp; linarith)]
  push_cast; ring

/-- **Lower-Half-Plane Physical-Sheet Positivity & Sinh Lower Bound:**
Whenever `ζ ∈ isingSlitDomain` has `ζ.im < 0`, `isingGamma ζ` lies in the physical strip
`0 < Re γ` and `-π < Im γ < 0`, and directly invokes
`IsingProp21.dispersion_re_pos_and_sinh_lb_of_im_cosh_neg` to yield
`|ζ.im| / |(isingGamma ζ).im| ≤ sinh ((isingGamma ζ).re)`. -/
theorem isingGamma_re_pos_and_sinh_lb_of_im_neg {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain)
    (him : ζ.im < 0) :
    0 < (isingGamma ζ).re ∧ -Real.pi < (isingGamma ζ).im ∧ (isingGamma ζ).im < 0 ∧
    |ζ.im| / |(isingGamma ζ).im| ≤ Real.sinh (isingGamma ζ).re := by
  -- Step 1: `r₁ = isingSqrtMinusOne ζ` has `re > 0` and `im < 0`
  have hw1_re : 0 < (Complex.I * (ζ - 1)).re := by simp; linarith
  have hw1_abs_arg : |Complex.arg (Complex.I * (ζ - 1))| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw1_re)
  have hw1_arg_gt : -(Real.pi / 2) < Complex.arg (Complex.I * (ζ - 1)) := (abs_lt.mp hw1_abs_arg).1
  have hw1_arg_lt : Complex.arg (Complex.I * (ζ - 1)) < Real.pi / 2 := (abs_lt.mp hw1_abs_arg).2
  set θ₁ := Complex.arg (Complex.I * (ζ - 1)) / 2 - Real.pi / 4
  have hθ1_gt : -(Real.pi / 2) < θ₁ := by dsimp only [θ₁]; linarith
  have hθ1_lt : θ₁ < 0 := by dsimp only [θ₁]; linarith
  have hr1_eq : isingSqrtMinusOne ζ =
      (Real.exp (Real.log ‖Complex.I * (ζ - 1)‖ / 2) : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) := by
    unfold isingSqrtMinusOne
    rw [Complex.log, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; dsimp only [θ₁]; push_cast; ring
  have hr1_re : 0 < (isingSqrtMinusOne ζ).re := by
    rw [hr1_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨hθ1_gt, by linarith [Real.pi_pos]⟩)
  have hr1_im : (isingSqrtMinusOne ζ).im < 0 := by
    rw [hr1_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    have hsin : Real.sin θ₁ < 0 := by
      have : 0 < Real.sin (-θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at this; linarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin
  -- Step 2: `r₂ = isingSqrtPlusOne ζ` has `re > 0` and `im < 0`
  have hw2_im : (ζ + 1).im < 0 := by simp; linarith
  have hw2_arg_lt : Complex.arg (ζ + 1) < 0 := Complex.arg_neg_iff.mpr hw2_im
  have hw2_arg_gt : -Real.pi < Complex.arg (ζ + 1) := Complex.neg_pi_lt_arg (ζ + 1)
  set θ₂ := Complex.arg (ζ + 1) / 2
  have hθ2_gt : -(Real.pi / 2) < θ₂ := by dsimp only [θ₂]; linarith
  have hθ2_lt : θ₂ < 0 := by dsimp only [θ₂]; linarith
  have hr2_eq : isingSqrtPlusOne ζ =
      (Real.exp (Real.log ‖ζ + 1‖ / 2) : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    unfold isingSqrtPlusOne
    rw [Complex.log, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; dsimp only [θ₂]; push_cast; ring
  have hr2_re : 0 < (isingSqrtPlusOne ζ).re := by
    rw [hr2_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨hθ2_gt, by linarith [Real.pi_pos]⟩)
  have hr2_im : (isingSqrtPlusOne ζ).im < 0 := by
    rw [hr2_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    have hsin : Real.sin θ₂ < 0 := by
      have : 0 < Real.sin (-θ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at this; linarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin
  -- Step 3: `Im(ζ + S(ζ)) < 0`, so `(isingGamma ζ).im ∈ (-π, 0)`, then invoke `IsingProp21`
  have hS_im : (isingSqrtDisc ζ).im < 0 := by
    unfold isingSqrtDisc
    rw [Complex.mul_im]
    nlinarith
  have hu_im : (ζ + isingSqrtDisc ζ).im < 0 := by simp; linarith
  have hg_im_lt : (isingGamma ζ).im < 0 := by
    rw [isingGamma, Complex.log_im]
    exact Complex.arg_neg_iff.mpr hu_im
  have hg_im_gt : -Real.pi < (isingGamma ζ).im := by
    rw [isingGamma, Complex.log_im]
    exact Complex.neg_pi_lt_arg _
  have hcosh_im : (Complex.cosh (isingGamma ζ)).im < 0 := by
    rw [cosh_isingGamma hζ]; exact him
  have hres := IsingProp21.dispersion_re_pos_and_sinh_lb_of_im_cosh_neg hg_im_gt hg_im_lt hcosh_im
  rw [cosh_isingGamma hζ] at hres
  exact ⟨hres.1, hg_im_gt, hg_im_lt, hres.2⟩

private lemma norm_complex_log_le_two_mul_norm_sub_one {u : ℂ} (hu : ‖u - 1‖ ≤ 1 / 2) :
    ‖Complex.log u‖ ≤ 2 * ‖u - 1‖ := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖1 + (t : ℂ) * (u - 1)‖ ∧
      1 + (t : ℂ) * (u - 1) ∈ Complex.slitPlane := by
    intro t ht
    have hnorm_t : ‖(t : ℂ) * (u - 1)‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu
    have hre : 1 / 2 ≤ (1 + (t : ℂ) * (u - 1)).re := by
      have h1 : -((t : ℂ) * (u - 1)).re ≤ ‖(t : ℂ) * (u - 1)‖ := by
        simpa using Complex.abs_re_le_norm ((t : ℂ) * (u - 1)) |>.trans' (neg_le_abs _)
      rw [Complex.add_re, Complex.one_re]
      linarith
    exact ⟨hre.trans (Complex.re_le_norm _), Or.inl (by linarith)⟩
  have hftc : Complex.log u =
      ∫ t : ℝ in (0 : ℝ)..1, (u - 1) / (1 + (t : ℂ) * (u - 1)) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.log (1 + (s : ℂ) * (u - 1)))
          ((u - 1) / (1 + (t : ℂ) * (u - 1))) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hlin : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * (u - 1)) (u - 1) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
        simpa using (h1.mul_const (u - 1)).const_add (1 : ℂ)
      have hlog := (Complex.hasDerivAt_log (hseg t ht).2).comp t hlin
      refine hlog.congr_deriv ?_
      ring
    have hint : IntervalIntegrable (fun t : ℝ => (u - 1) / (1 + (t : ℂ) * (u - 1))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      refine continuousOn_const.div (by fun_prop) fun t ht => ?_
      exact Complex.slitPlane_ne_zero (hseg t ht).2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul,
      add_zero, Complex.log_one, sub_zero] at h
    exact h.symm
  rw [hftc]
  calc
    ‖∫ t : ℝ in (0 : ℝ)..1, (u - 1) / (1 + (t : ℂ) * (u - 1))‖
        ≤ ∫ t : ℝ in (0 : ℝ)..1, ‖(u - 1) / (1 + (t : ℂ) * (u - 1))‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t : ℝ in (0 : ℝ)..1, (2 * ‖u - 1‖) := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const ?_
          · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
            exact (continuousOn_const.div (by fun_prop)
              fun t ht => Complex.slitPlane_ne_zero (hseg t ht).2).norm
          · intro t ht
            rw [norm_div]
            have hlb := (hseg t ht).1
            calc
              ‖u - 1‖ / ‖1 + (t : ℂ) * (u - 1)‖ ≤ ‖u - 1‖ / (1 / 2) :=
                div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hlb
              _ = 2 * ‖u - 1‖ := by ring
    _ = 2 * ‖u - 1‖ := by simp

private lemma sinh_le_two_mul_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sinh x ≤ 2 * x := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt Real.sinh (Real.cosh t) t :=
    fun t _ => Real.hasDerivAt_sinh t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_cosh.intervalIntegrable 0 x)
  rw [Real.sinh_zero, sub_zero] at hftc
  rw [← hftc]
  have hcosh_le : ∀ t ∈ Icc (0 : ℝ) x, Real.cosh t ≤ 2 := by
    intro t ht
    rw [Real.cosh_eq]
    have h1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr (ht.2.trans hx1)
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    linarith
  calc
    ∫ t : ℝ in (0 : ℝ)..x, Real.cosh t
        ≤ ∫ _t : ℝ in (0 : ℝ)..x, (2 : ℝ) :=
          intervalIntegral.integral_mono_on hx0 (Real.continuous_cosh.intervalIntegrable 0 x)
            intervalIntegrable_const hcosh_le
    _ = 2 * x := by simp [mul_comm]

/-- **Quantitative Square-Root Endpoint Coercivity for `isingGamma`:**
For every `ζ ∈ isingSlitDomain` with `ζ.im < 0` and `‖ζ - 1‖ ≤ 1 / 16`:
`‖isingGamma ζ‖ ≤ 4 * √‖ζ - 1‖ ≤ 1` AND `|ζ.im| / (8 * √‖ζ - 1‖) ≤ (isingGamma ζ).re`. -/
theorem isingGamma_endpoint_re_lb {ζ : ℂ} (hζ : ζ ∈ isingSlitDomain)
    (him : ζ.im < 0) (hclose : ‖ζ - 1‖ ≤ 1 / 16) :
    ‖isingGamma ζ‖ ≤ 4 * Real.sqrt ‖ζ - 1‖ ∧
    |ζ.im| / (8 * Real.sqrt ‖ζ - 1‖) ≤ (isingGamma ζ).re := by
  have hne1 : ζ ≠ 1 := isingSlitDomain_ne_one hζ
  have hdist_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
  have hsqrt_pos : 0 < Real.sqrt ‖ζ - 1‖ := Real.sqrt_pos.mpr hdist_pos
  have hsqrt_le : Real.sqrt ‖ζ - 1‖ ≤ 1 / 4 := by
    calc Real.sqrt ‖ζ - 1‖ ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hclose
      _ = 1 / 4 := by rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hS_norm : ‖isingSqrtDisc ζ‖ = Real.sqrt ‖ζ - 1‖ * Real.sqrt ‖ζ + 1‖ := by
    have hsq : ‖isingSqrtDisc ζ‖ ^ 2 = ‖ζ - 1‖ * ‖ζ + 1‖ := by
      rw [← norm_pow, isingSqrtDisc_sq hζ, show ζ ^ 2 - 1 = (ζ - 1) * (ζ + 1) by ring, norm_mul]
    have h1 : (Real.sqrt ‖ζ - 1‖ * Real.sqrt ‖ζ + 1‖) ^ 2 = ‖ζ - 1‖ * ‖ζ + 1‖ := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
    have hnn : 0 ≤ Real.sqrt ‖ζ - 1‖ * Real.sqrt ‖ζ + 1‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg (isingSqrtDisc ζ)]
  have hplus_le : Real.sqrt ‖ζ + 1‖ ≤ 3 / 2 := by
    have h1 : ‖ζ + 1‖ ≤ 9 / 4 := by
      have : ζ + 1 = (ζ - 1) + 2 := by ring
      rw [this]
      calc ‖(ζ - 1) + 2‖ ≤ ‖ζ - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = ‖ζ - 1‖ + 2 := by simp
        _ ≤ 9 / 4 := by linarith
    calc Real.sqrt ‖ζ + 1‖ ≤ Real.sqrt (9 / 4) := Real.sqrt_le_sqrt h1
      _ = 3 / 2 := by rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu_sub : ‖(ζ + isingSqrtDisc ζ) - 1‖ ≤ 2 * Real.sqrt ‖ζ - 1‖ := by
    have hrew : (ζ + isingSqrtDisc ζ) - 1 = (ζ - 1) + isingSqrtDisc ζ := by ring
    rw [hrew]
    have h1 : ‖ζ - 1‖ ≤ (1 / 4) * Real.sqrt ‖ζ - 1‖ := by
      calc ‖ζ - 1‖ = Real.sqrt ‖ζ - 1‖ * Real.sqrt ‖ζ - 1‖ := (Real.mul_self_sqrt (norm_nonneg _)).symm
        _ ≤ (1 / 4) * Real.sqrt ‖ζ - 1‖ := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
    have h2 : ‖isingSqrtDisc ζ‖ ≤ (3 / 2) * Real.sqrt ‖ζ - 1‖ := by
      rw [hS_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right hplus_le (Real.sqrt_nonneg _)
    calc ‖(ζ - 1) + isingSqrtDisc ζ‖ ≤ ‖ζ - 1‖ + ‖isingSqrtDisc ζ‖ := norm_add_le _ _
      _ ≤ (1 / 4) * Real.sqrt ‖ζ - 1‖ + (3 / 2) * Real.sqrt ‖ζ - 1‖ := add_le_add h1 h2
      _ ≤ 2 * Real.sqrt ‖ζ - 1‖ := by linarith [Real.sqrt_nonneg ‖ζ - 1‖]
  have hgam_norm : ‖isingGamma ζ‖ ≤ 4 * Real.sqrt ‖ζ - 1‖ := by
    have hu_half : ‖(ζ + isingSqrtDisc ζ) - 1‖ ≤ 1 / 2 := by linarith
    calc ‖isingGamma ζ‖ ≤ 2 * ‖(ζ + isingSqrtDisc ζ) - 1‖ :=
          norm_complex_log_le_two_mul_norm_sub_one hu_half
      _ ≤ 2 * (2 * Real.sqrt ‖ζ - 1‖) := by linarith
      _ = 4 * Real.sqrt ‖ζ - 1‖ := by ring
  have hphys := isingGamma_re_pos_and_sinh_lb_of_im_neg hζ him
  have hre_le1 : (isingGamma ζ).re ≤ 1 := by
    calc (isingGamma ζ).re ≤ ‖isingGamma ζ‖ := Complex.re_le_norm _
      _ ≤ 4 * Real.sqrt ‖ζ - 1‖ := hgam_norm
      _ ≤ 1 := by linarith
  have him_abs_pos : 0 < |(isingGamma ζ).im| := abs_pos.mpr hphys.2.2.1.ne
  have him_abs_le : |(isingGamma ζ).im| ≤ 4 * Real.sqrt ‖ζ - 1‖ :=
    (Complex.abs_im_le_norm _).trans hgam_norm
  have hsinh_le : Real.sinh (isingGamma ζ).re ≤ 2 * (isingGamma ζ).re :=
    sinh_le_two_mul_of_mem_Icc hphys.1.le hre_le1
  have hdiv : |ζ.im| / (4 * Real.sqrt ‖ζ - 1‖) ≤ |ζ.im| / |(isingGamma ζ).im| :=
    div_le_div_of_nonneg_left (abs_nonneg _) him_abs_pos him_abs_le
  refine ⟨hgam_norm, ?_⟩
  have h2 : |ζ.im| / (4 * Real.sqrt ‖ζ - 1‖) ≤ 2 * (isingGamma ζ).re :=
    hdiv.trans (hphys.2.2.2.trans hsinh_le)
  have h8 : |ζ.im| / (8 * Real.sqrt ‖ζ - 1‖) = (|ζ.im| / (4 * Real.sqrt ‖ζ - 1‖)) / 2 := by ring
  rw [h8]
  linarith

end SlitPlaneDispersion

/-! ### Section 1.2: Smooth Even Cutoff via `ContDiffBump` & Reflected Pair-Pole Avoidance -/

section SmoothCutoffAndReflectedPole

/-- The smooth even cutoff `ψ ∈ C^∞(ℝ, [0, 1])` of Proposition 2.1 constructed via Mathlib's
`ContDiffBump (0 : ℝ)`: equals `1` on `|w| ≤ (d_max + π)/2` and `0` on `|w| ≥ (d_max + 3π)/4`. -/
@[expose] noncomputable def isingCutoffBump (d_max : ℝ) (hd0 : 0 < d_max) (hd_pi : d_max < Real.pi) :
    ContDiffBump (0 : ℝ) where
  rIn := (d_max + Real.pi) / 2
  rOut := (d_max + 3 * Real.pi) / 4
  rIn_pos := by linarith [Real.pi_pos]
  rIn_lt_rOut := by linarith

lemma isingCutoffBump_even {d_max : ℝ} (hd0 : 0 < d_max) (hd_pi : d_max < Real.pi) (w : ℝ) :
    isingCutoffBump d_max hd0 hd_pi (-w) = isingCutoffBump d_max hd0 hd_pi w :=
  (isingCutoffBump d_max hd0 hd_pi).neg w

lemma isingCutoffBump_eq_one {d_max : ℝ} (hd0 : 0 < d_max) (hd_pi : d_max < Real.pi)
    {w : ℝ} (hw : |w| ≤ (d_max + Real.pi) / 2) :
    isingCutoffBump d_max hd0 hd_pi w = 1 :=
  (isingCutoffBump d_max hd0 hd_pi).one_of_mem_closedBall
    (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, isingCutoffBump] using hw)

lemma isingCutoffBump_eq_zero_endpoints {d_max : ℝ} (hd0 : 0 < d_max) (hd_pi : d_max < Real.pi) :
    isingCutoffBump d_max hd0 hd_pi (-Real.pi) = 0 ∧
    isingCutoffBump d_max hd0 hd_pi Real.pi = 0 := by
  have hpi : isingCutoffBump d_max hd0 hd_pi Real.pi = 0 :=
    (isingCutoffBump d_max hd0 hd_pi).zero_of_le_dist
      (by simp only [isingCutoffBump, dist_zero_right, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; linarith)
  exact ⟨by rw [isingCutoffBump_even, hpi], hpi⟩

/-- Real imaginary displacement `y(w) = η * (a - w) * ψ(w)` of Proposition 2.1. -/
@[expose] def isingDispY (a η : ℝ) (ψ : ℝ → ℝ) (w : ℝ) : ℝ :=
  η * (a - w) * ψ w

/-- Deformed contour `z(w) = w + i * η * (a - w) * ψ(w)` of Proposition 2.1. -/
@[expose] def isingContourZ (a η : ℝ) (ψ : ℝ → ℝ) (w : ℝ) : ℂ :=
  (w : ℂ) + Complex.I * (isingDispY a η ψ w : ℂ)

/-- **Reflected Pair-Pole Avoidance Lemma (Proposition 2.1):**
For any even cutoff `ψ` (`∀ w, ψ (-w) = ψ w`) with `ψ (-π) = ψ π = 0`,
1. `y_t(-w) + y_t(w) = 2 * t * η * a * ψ(w)` identically;
2. Whenever `w, w' ∈ [-π, π]` satisfy `cos(z_t(w)) = cos(z_t(w'))`:
   - either `w' = w`, or `{w, w'} = {-π, π}` (with `y_t = 0`), or `w' = -w` AND
     `2 * t * η * a * ψ(w) = 0` (forcing `t = 0 ∨ η = 0 ∨ a = 0 ∨ ψ w = 0`, in every case
     making `cos(z_τ(w')) = cos(z_τ(w))` along the ENTIRE homotopy `τ ∈ [0, t]` so the lifts
     coincide and any pair pole reduces to a one-body branch point `sinh γ = 0`). -/
theorem prop21_reflected_pair_pole_avoidance {ψ : ℝ → ℝ}
    (hψ_even : ∀ w, ψ (-w) = ψ w) (hψ_neg_pi : ψ (-Real.pi) = 0) (hψ_pi : ψ Real.pi = 0)
    (a η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ w : ℝ, isingDispY a (t * η) ψ (-w) + isingDispY a (t * η) ψ w =
      2 * t * η * a * ψ w) ∧
    (∀ w ∈ Icc (-Real.pi) Real.pi, ∀ w' ∈ Icc (-Real.pi) Real.pi,
      Complex.cos (isingContourZ a (t * η) ψ w) = Complex.cos (isingContourZ a (t * η) ψ w') →
      (w' = w ∨ (w = -Real.pi ∧ w' = Real.pi) ∨ (w = Real.pi ∧ w' = -Real.pi) ∨
        (w' = -w ∧ (t = 0 ∨ η = 0 ∨ a = 0 ∨ ψ w = 0))) ∧
      ∀ τ ∈ Icc (0 : ℝ) t, Complex.cos (isingContourZ a (τ * η) ψ w) =
        Complex.cos (isingContourZ a (τ * η) ψ w')) := by
  have hsum_id : ∀ w : ℝ, isingDispY a (t * η) ψ (-w) + isingDispY a (t * η) ψ w =
      2 * t * η * a * ψ w := by
    intro w
    simp only [isingDispY, hψ_even w]
    ring
  refine ⟨hsum_id, fun w hw w' hw' hcos => ?_⟩
  rw [Complex.cos_eq_cos_iff] at hcos
  obtain ⟨k, hcase | hcase⟩ := hcos
  · -- Shift branch: `z' = 2 k π + z`
    have hre := congrArg Complex.re hcase
    simp only [isingContourZ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.intCast_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_im] at hre
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hk_bound : -1 ≤ k ∧ k ≤ 1 := by
      have h1 : ((k : ℝ) * (2 * Real.pi)) ≤ 2 * Real.pi := by linarith [hw.1, hw'.2]
      have h2 : -(2 * Real.pi) ≤ ((k : ℝ) * (2 * Real.pi)) := by linarith [hw.2, hw'.1]
      have h1' : (k : ℝ) ≤ 1 := by nlinarith
      have h2' : (-1 : ℝ) ≤ (k : ℝ) := by nlinarith
      exact ⟨by exact_mod_cast h2', by exact_mod_cast h1'⟩
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have hww' : w = Real.pi ∧ w' = -Real.pi := by push_cast at hre; constructor <;> linarith [hw.1, hw.2, hw'.1, hw'.2]
      refine ⟨Or.inr (Or.inr (Or.inl hww')), fun τ _ => ?_⟩
      rw [hww'.1, hww'.2]
      simp [isingContourZ, isingDispY, hψ_pi, hψ_neg_pi]
    · have heq : w' = w := by simp at hre; linarith
      exact ⟨Or.inl heq, fun _ _ => by rw [heq]⟩
    · have hww' : w = -Real.pi ∧ w' = Real.pi := by push_cast at hre; constructor <;> linarith [hw.1, hw.2, hw'.1, hw'.2]
      refine ⟨Or.inr (Or.inl hww'), fun τ _ => ?_⟩
      rw [hww'.1, hww'.2]
      simp [isingContourZ, isingDispY, hψ_pi, hψ_neg_pi]
  · -- Reflected branch: `z' = 2 k π - z`
    have hre := congrArg Complex.re hcase
    have him := congrArg Complex.im hcase
    simp only [isingContourZ, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero,
      Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_im] at hre
    simp only [isingContourZ, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero, one_mul,
      zero_add, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_im,
      zero_sub] at him
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hk_bound : -1 ≤ k ∧ k ≤ 1 := by
      have h1 : ((k : ℝ) * (2 * Real.pi)) ≤ 2 * Real.pi := by linarith [hw.2, hw'.2]
      have h2 : -(2 * Real.pi) ≤ ((k : ℝ) * (2 * Real.pi)) := by linarith [hw.1, hw'.1]
      have h1' : (k : ℝ) ≤ 1 := by nlinarith
      have h2' : (-1 : ℝ) ≤ (k : ℝ) := by nlinarith
      exact ⟨by exact_mod_cast h2', by exact_mod_cast h1'⟩
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have hww' : w = -Real.pi ∧ w' = -Real.pi := by push_cast at hre; constructor <;> linarith [hw.1, hw.2, hw'.1, hw'.2]
      have heq : w' = w := by linarith [hww'.1, hww'.2]
      exact ⟨Or.inl heq, fun _ _ => by rw [heq]⟩
    · have hneg : w' = -w := by simp at hre; linarith
      have hprod0 : 2 * t * η * a * ψ w = 0 := by
        rw [← hsum_id w, ← hneg]
        linarith
      have hor : t = 0 ∨ η = 0 ∨ a = 0 ∨ ψ w = 0 := by
        rcases mul_eq_zero.mp hprod0 with h1 | hψ0
        · rcases mul_eq_zero.mp h1 with h2 | ha0
          · rcases mul_eq_zero.mp h2 with h3 | hη0
            · rcases mul_eq_zero.mp h3 with h20 | ht0
              · norm_num at h20
              · exact Or.inl ht0
            · exact Or.inr (Or.inl hη0)
          · exact Or.inr (Or.inr (Or.inl ha0))
        · exact Or.inr (Or.inr (Or.inr hψ0))
      refine ⟨Or.inr (Or.inr (Or.inr ⟨hneg, hor⟩)), fun τ hτ => ?_⟩
      rw [hneg]
      have hneg_z : isingContourZ a (τ * η) ψ (-w) = -isingContourZ a (τ * η) ψ w := by
        unfold isingContourZ isingDispY
        rw [hψ_even w]
        rcases hor with rfl | rfl | rfl | hψ0
        · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
          subst hτ0; simp
        · simp
        · push_cast; ring
        · simp [hψ0]
      rw [hneg_z, Complex.cos_neg]
    · have hww' : w = Real.pi ∧ w' = Real.pi := by push_cast at hre; constructor <;> linarith [hw.1, hw.2, hw'.1, hw'.2]
      have heq : w' = w := by linarith [hww'.1, hww'.2]
      exact ⟨Or.inl heq, fun _ _ => by rw [heq]⟩

end SmoothCutoffAndReflectedPole


/-! ### Section 1.3: Holomorphicity Under Compact Integrals, Physical `n`-Particle Site Integral,
    Uniform Collar Compactness & Unconditional Derivation of `hF_eq4` and `hF_eq5` -/

section PhysicalSiteIntegralAndCollar

/-- **Reusable Morera + Fubini Holomorphicity Under Compact Integrals:**
If `K` is compact and measurable with finite measure `μ K ≠ ⊤` (`SFinite μ`), `V ⊆ ℂ` is open,
and `G : α → ℂ → ℂ` is jointly continuous on `K ×ˢ V` and holomorphic in `s ∈ V` for each `w ∈ K`,
then `s ↦ ∫ w in K, G w s ∂μ` is holomorphic on `V`. -/
theorem differentiableOn_setIntegral_of_compact_holomorphic
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [SFinite μ] {K : Set α} (hK : IsCompact K) (hKm : MeasurableSet K)
    (hKfin : μ K ≠ ⊤) {V : Set ℂ} (hV : IsOpen V) {G : α → ℂ → ℂ}
    (hG_cont : ContinuousOn (fun p : α × ℂ => G p.1 p.2) (K ×ˢ V))
    (hG_diff : ∀ w ∈ K, DifferentiableOn ℂ (G w) V) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ w in K, G w s ∂μ) V := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKfin.lt_top⟩
  have hcont : ContinuousOn (fun s : ℂ => ∫ w in K, G w s ∂μ) V := by
    intro s₀ hs₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV s₀ hs₀
    have hcl_sub : Metric.closedBall s₀ (r / 2) ⊆ V :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hcomp_prod : IsCompact (K ×ˢ Metric.closedBall s₀ (r / 2)) :=
      hK.prod (isCompact_closedBall s₀ (r / 2))
    obtain ⟨M, hM⟩ := hcomp_prod.exists_bound_of_continuousOn
      (hG_cont.mono (Set.prod_mono Subset.rfl hcl_sub))
    have hcat : ContinuousAt (fun s : ℂ => ∫ w, G w s ∂(μ.restrict K)) s₀ := by
      refine MeasureTheory.continuousAt_of_dominated
        (bound := fun _ : α => max M 0) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Metric.closedBall_mem_nhds s₀ (half_pos hr_pos)] with s hs
        have hcs : ContinuousOn (fun w => G w s) K :=
          hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun w hw => ⟨hw, hcl_sub hs⟩)
        exact hcs.aestronglyMeasurable hKm
      · filter_upwards [Metric.closedBall_mem_nhds s₀ (half_pos hr_pos)] with s hs
        filter_upwards [ae_restrict_mem hKm] with w hw
        exact (hM (w, s) ⟨hw, hs⟩).trans (le_max_left M 0)
      · filter_upwards [ae_restrict_mem hKm] with w hw
        exact (hG_diff w hw).continuousOn.continuousAt (hV.mem_nhds hs₀)
    exact hcat.continuousWithinAt
  have hprod_int_le : ∀ {a' b' : ℝ} {γ : ℝ → ℂ}, a' ≤ b' → ContinuousOn γ (Icc a' b') →
      (∀ t ∈ Icc a' b', γ t ∈ V) →
      Integrable (Function.uncurry fun (t : ℝ) (w : α) => G w (γ t))
        (((volume : Measure ℝ).restrict (Ioc a' b')).prod (μ.restrict K)) := by
    intro a' b' γ hab hgc hgm
    have hIoc_sub : Ioc a' b' ⊆ Icc a' b' := Ioc_subset_Icc_self
    have hcomp : IsCompact (Icc a' b' ×ˢ K) := isCompact_Icc.prod hK
    have hcont_f : ContinuousOn (fun p : ℝ × α => G p.2 (γ p.1)) (Icc a' b' ×ˢ K) :=
      hG_cont.comp ((continuous_snd.continuousOn).prodMk
        (hgc.comp continuous_fst.continuousOn (fun p (hp : p ∈ Icc a' b' ×ˢ K) => hp.1)))
        (fun p hp => ⟨hp.2, hgm p.1 hp.1⟩)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont_f
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a' b')) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    rw [Measure.prod_restrict]
    have : IsFiniteMeasure (((volume : Measure ℝ).prod μ).restrict (Ioc a' b' ×ˢ K)) := by
      rw [← Measure.prod_restrict]; infer_instance
    refine Integrable.mono' (integrable_const (max C 0)) ?_ ?_
    · exact (hcont_f.mono (Set.prod_mono hIoc_sub Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod hKm)
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hKm)] with p hp
      exact (hC p ⟨hIoc_sub hp.1, hp.2⟩).trans (le_max_left C 0)
  have hswap_and_int : ∀ {a b : ℝ} {γ : ℝ → ℂ},
      ContinuousOn γ (uIcc a b) → (∀ t ∈ uIcc a b, γ t ∈ V) →
      (∫ t in a..b, ∫ w in K, G w (γ t) ∂μ) = (∫ w in K, (∫ t in a..b, G w (γ t)) ∂μ) ∧
      Integrable (fun w : α => ∫ t in a..b, G w (γ t)) (μ.restrict K) := by
    intro a b γ hγ_cont hγ_mem
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le hab] at hγ_cont hγ_mem
      have hp := hprod_int_le hab hγ_cont hγ_mem
      simp only [intervalIntegral.integral_of_le hab]
      exact ⟨MeasureTheory.integral_integral_swap hp, hp.integral_prod_right⟩
    · rw [uIcc_of_ge hba] at hγ_cont hγ_mem
      have hp := hprod_int_le hba hγ_cont hγ_mem
      have hsw : (∫ t in b..a, ∫ w in K, G w (γ t) ∂μ) =
          ∫ w in K, (∫ t in b..a, G w (γ t)) ∂μ := by
        simp only [intervalIntegral.integral_of_le hba]
        exact MeasureTheory.integral_integral_swap hp
      have hint_ba : Integrable (fun w : α => ∫ t in b..a, G w (γ t)) (μ.restrict K) := by
        simp only [intervalIntegral.integral_of_le hba]
        exact hp.integral_prod_right
      refine ⟨?_, ?_⟩
      · rw [intervalIntegral.integral_symm b a]
        simp_rw [intervalIntegral.integral_symm b a]
        rw [integral_neg, hsw]
      · simp_rw [intervalIntegral.integral_symm b a]
        exact hint_ba.neg
  have hcons : Complex.IsConservativeOn (fun s : ℂ => ∫ w in K, G w s ∂μ) V := by
    intro z₁ z₂ hrect
    rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
    have hmem_h1 : ∀ x ∈ uIcc z₁.re z₂.re, (x : ℂ) + (z₁.im : ℂ) * Complex.I ∈ V := fun x hx =>
      hrect ⟨by simpa using hx, by simp [left_mem_uIcc]⟩
    have hmem_h2 : ∀ x ∈ uIcc z₁.re z₂.re, (x : ℂ) + (z₂.im : ℂ) * Complex.I ∈ V := fun x hx =>
      hrect ⟨by simpa using hx, by simp [right_mem_uIcc]⟩
    have hmem_v1 : ∀ y ∈ uIcc z₁.im z₂.im, (z₂.re : ℂ) + (y : ℂ) * Complex.I ∈ V := fun y hy =>
      hrect ⟨by simp [right_mem_uIcc], by simpa using hy⟩
    have hmem_v2 : ∀ y ∈ uIcc z₁.im z₂.im, (z₁.re : ℂ) + (y : ℂ) * Complex.I ∈ V := fun y hy =>
      hrect ⟨by simp [left_mem_uIcc], by simpa using hy⟩
    have hh1 := hswap_and_int (by fun_prop) hmem_h1
    have hh2 := hswap_and_int (by fun_prop) hmem_h2
    have hv1 := hswap_and_int (by fun_prop) hmem_v1
    have hv2 := hswap_and_int (by fun_prop) hmem_v2
    rw [hh1.1, hh2.1, hv1.1, hv2.1]
    have hh12 : Integrable (fun w : α =>
        (∫ x in z₁.re..z₂.re, G w ((x : ℂ) + (z₁.im : ℂ) * Complex.I)) -
          (∫ x in z₁.re..z₂.re, G w ((x : ℂ) + (z₂.im : ℂ) * Complex.I))) (μ.restrict K) :=
      hh1.2.sub hh2.2
    have hv1s : Integrable (fun w : α =>
        Complex.I • ∫ y in z₁.im..z₂.im, G w ((z₂.re : ℂ) + (y : ℂ) * Complex.I)) (μ.restrict K) :=
      hv1.2.smul Complex.I
    have hv2s : Integrable (fun w : α =>
        Complex.I • ∫ y in z₁.im..z₂.im, G w ((z₁.re : ℂ) + (y : ℂ) * Complex.I)) (μ.restrict K) :=
      hv2.2.smul Complex.I
    have hh12v1 : Integrable (fun w : α =>
        ((∫ x in z₁.re..z₂.re, G w ((x : ℂ) + (z₁.im : ℂ) * Complex.I)) -
          (∫ x in z₁.re..z₂.re, G w ((x : ℂ) + (z₂.im : ℂ) * Complex.I))) +
          Complex.I • (∫ y in z₁.im..z₂.im, G w ((z₂.re : ℂ) + (y : ℂ) * Complex.I))) (μ.restrict K) :=
      hh12.add hv1s
    rw [← integral_sub hh1.2 hh2.2, ← integral_smul, ← integral_smul,
      ← integral_add hh12 hv1s, ← integral_sub hh12v1 hv2s]
    have hzero : ∀ w ∈ K,
        ((∫ x in z₁.re..z₂.re, G w ((x : ℂ) + (z₁.im : ℂ) * Complex.I)) -
          (∫ x in z₁.re..z₂.re, G w ((x : ℂ) + (z₂.im : ℂ) * Complex.I)) +
          Complex.I • (∫ y in z₁.im..z₂.im, G w ((z₂.re : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y in z₁.im..z₂.im, G w ((z₁.re : ℂ) + (y : ℂ) * Complex.I))) = 0 := by
      intro w hw
      rw [← Complex.wedgeIntegral_add_wedgeIntegral_eq, add_eq_zero_iff_eq_neg]
      exact (hG_diff w hw).isConservativeOn z₁ z₂ hrect
    rw [setIntegral_congr_fun hKm hzero]
    simp
  exact (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hV).mp ⟨hcons, hcont⟩

/-- Continuity of a compact parameter integral on a compact parameter set `S`. -/
theorem continuousOn_setIntegral_of_compact
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {K : Set α} (hK : IsCompact K) (hKm : MeasurableSet K) (hKfin : μ K ≠ ⊤)
    {S : Set ℂ} (hS : IsCompact S) {G : α → ℂ → ℂ}
    (hG_cont : ContinuousOn (fun p : α × ℂ => G p.1 p.2) (K ×ˢ S)) :
    ContinuousOn (fun s : ℂ => ∫ w in K, G w s ∂μ) S := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKfin.lt_top⟩
  obtain ⟨M, hM⟩ := (hK.prod hS).exists_bound_of_continuousOn hG_cont
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ : α => max M 0) ?_ ?_
    (integrable_const _) ?_
  · intro s hs
    exact (hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun w hw => ⟨hw, hs⟩)).aestronglyMeasurable hKm
  · intro s hs
    filter_upwards [ae_restrict_mem hKm] with w hw
    exact (hM (w, s) ⟨hw, hs⟩).trans (le_max_left M 0)
  · filter_upwards [ae_restrict_mem hKm] with w hw
    exact hG_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hw, hs⟩)

/-- Explicit physical dispersion function `γ(s, z) = isingGamma (s + s⁻¹ - cos z)`. -/
@[expose] noncomputable def isingDisp (s z : ℂ) : ℂ :=
  isingGamma (s + s⁻¹ - Complex.cos z)

/-- Concrete `n`-particle amplitude on a contour `(z, z')`. -/
@[expose] noncomputable def isingSiteAmp (n : ℕ) (z z' : ℝ → ℂ) (w : Fin n → ℝ) (s : ℂ) : ℂ :=
  (∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp s (z (w j))))⁻¹ * z' (w j)) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      isingPairKernel (z (w p.1)) (z (w p.2))
        (isingDisp s (z (w p.1))) (isingDisp s (z (w p.2))) ^ 2

/-- Concrete physical `n`-particle site integral on contour `(z, z')` at separation `(M, N)`. -/
@[expose] noncomputable def isingSiteIntegralOnContour (n : ℕ) (M : ℤ) (N : ℕ)
    (z z' : ℝ → ℂ) (s : ℂ) : ℂ :=
  ((n.factorial : ℂ)⁻¹) *
    ∫ w : Fin n → ℝ in angleCube n,
      isingSiteAmp n z z' w s *
        ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp s (z (w j)) + Complex.I * (M : ℂ) * z (w j))

/-- Concrete physical `n`-particle site integral on the undeformed real `n`-torus `[-π, π]^n`. -/
@[expose] noncomputable def isingPhysicalSiteIntegral (n : ℕ) (M : ℤ) (N : ℕ) (s : ℂ) : ℂ :=
  isingSiteIntegralOnContour n M N (fun w : ℝ => (w : ℂ)) (fun _ : ℝ => (1 : ℂ)) s

/-- Canonical lattice-symmetrized coordinates `(M_canon, N_canon)` for `q = (M, N) ∈ ℤ²` with
`N_canon = latticeRadius q = max(|M|, |N|)` and `|M_canon| ≤ N_canon`. -/
@[expose] def canonicalLatM (q : ℤ × ℤ) : ℤ :=
  if q.1.natAbs ≤ q.2.natAbs then q.1 else q.2

@[expose] def canonicalLatN (q : ℤ × ℤ) : ℕ :=
  latticeRadius q

lemma abs_canonicalLatM_le (q : ℤ × ℤ) :
    |(canonicalLatM q : ℝ)| ≤ (canonicalLatN q : ℝ) := by
  unfold canonicalLatM canonicalLatN latticeRadius
  split_ifs with h
  · rw [max_eq_right h, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast h
  · push Not at h
    rw [max_eq_left h.le, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast h.le

/-- Physical lattice-symmetrized `n`-particle site integral indexed by `q : ℤ × ℤ`. -/
@[expose] noncomputable def isingLatticeSiteIntegral (n : ℕ) (q : ℤ × ℤ) (s : ℂ) : ℂ :=
  isingPhysicalSiteIntegral n (canonicalLatM q) (canonicalLatN q) s

private lemma differentiableOn_finsetProd {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z : ℂ => ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
      have hrew : (fun z : ℂ => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
        ext z; exact Finset.prod_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Exact `n`-Fold Contour Deformation Identity for the Physical Ising Site Integral:**
Directly invokes `IsingProp21.nfold_contour_homotopy_integral_eq` together with
`ising_pair_sinh_ne_zero_on_slitDomain`. -/
theorem isingPhysicalSiteIntegral_eq_deformed (n : ℕ) (M : ℤ) (N : ℕ) {s : ℂ}
    {y y' : ℝ → ℝ}
    (hy_deriv : ∀ w ∈ Icc (-Real.pi) Real.pi, HasDerivAt y (y' w) w)
    (hy'_cont : ContinuousOn y' (Icc (-Real.pi) Real.pi))
    (hy_left : y (-Real.pi) = 0) (hy_right : y Real.pi = 0)
    (himg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (-Real.pi) Real.pi,
      s + s⁻¹ - Complex.cos ((w : ℂ) + Complex.I * ((t * y w : ℝ) : ℂ)) ∈ isingSlitDomain) :
    isingSiteIntegralOnContour n M N
        (fun w : ℝ => (w : ℂ) + Complex.I * (y w : ℂ))
        (fun w : ℝ => (1 : ℂ) + Complex.I * (y' w : ℂ)) s =
      isingPhysicalSiteIntegral n M N s := by
  let U : Set ℂ := {z : ℂ | s + s⁻¹ - Complex.cos z ∈ isingSlitDomain}
  have hU : IsOpen U := isingSlitDomain_isOpen.preimage (by fun_prop)
  have hdisp_diff : DifferentiableOn ℂ (isingDisp s) U := fun z hz =>
    (differentiableOn_isingGamma.differentiableAt (isingSlitDomain_isOpen.mem_nhds hz)).comp z
      (by fun_prop) |>.differentiableWithinAt
  have hdisp_cont : ContinuousOn (isingDisp s) U := hdisp_diff.continuousOn
  have hsinh_ne : ∀ z ∈ U, Complex.sinh (isingDisp s z) ≠ 0 := fun z hz =>
    sinh_isingGamma_ne_zero hz
  have hpair_ne : ∀ z₁ ∈ U, ∀ z₂ ∈ U,
      Complex.sinh ((isingDisp s z₁ + isingDisp s z₂) / 2) ≠ 0 := fun z₁ hz₁ z₂ hz₂ =>
    ising_pair_sinh_ne_zero_on_slitDomain hz₁ hz₂
  let F : (Fin n → ℂ) → ℂ := fun z =>
    ((∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp s (z j)))⁻¹) *
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        isingPairKernel (z p.1) (z p.2) (isingDisp s (z p.1)) (isingDisp s (z p.2)) ^ 2) *
      ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp s (z j) + Complex.I * (M : ℂ) * z j)
  have hF_cont : ContinuousOn F (Set.univ.pi fun _ : Fin n => U) := by
    have hcoord : ∀ j : Fin n, ContinuousOn (fun z : Fin n → ℂ => z j) (Set.univ.pi fun _ => U) :=
      fun j => (continuous_apply j).continuousOn
    have hmaps : ∀ j : Fin n, MapsTo (fun z : Fin n → ℂ => z j) (Set.univ.pi fun _ => U) U :=
      fun j _ hz => hz j trivial
    have h1 : ContinuousOn (fun z : Fin n → ℂ =>
        ∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp s (z j)))⁻¹)
        (Set.univ.pi fun _ => U) := by
      refine continuousOn_finsetProd _ fun j _ => ContinuousOn.inv₀ ?_ fun z hz => ?_
      · exact continuousOn_const.mul (Complex.continuous_sinh.comp_continuousOn
          (hdisp_cont.comp (hcoord j) (hmaps j)))
      · exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          (hsinh_ne _ (hz j trivial))
    have h2 : ContinuousOn (fun z : Fin n → ℂ =>
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          isingPairKernel (z p.1) (z p.2) (isingDisp s (z p.1)) (isingDisp s (z p.2)) ^ 2)
        (Set.univ.pi fun _ => U) := by
      refine continuousOn_finsetProd _ fun p _ => ContinuousOn.pow ?_ 2
      unfold isingPairKernel
      refine ContinuousOn.div ?_ ?_ fun z hz => hpair_ne _ (hz p.1 trivial) _ (hz p.2 trivial)
      · exact Complex.continuous_sin.comp_continuousOn
          (((hcoord p.1).sub (hcoord p.2)).div_const 2)
      · exact Complex.continuous_sinh.comp_continuousOn
          (((hdisp_cont.comp (hcoord p.1) (hmaps p.1)).add
            (hdisp_cont.comp (hcoord p.2) (hmaps p.2))).div_const 2)
    have h3 : ContinuousOn (fun z : Fin n → ℂ =>
        ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp s (z j) + Complex.I * (M : ℂ) * z j))
        (Set.univ.pi fun _ => U) :=
      continuousOn_finsetProd _ fun j _ => Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (hdisp_cont.comp (hcoord j) (hmaps j))).add
          (continuousOn_const.mul (hcoord j)))
    exact (h1.mul h2).mul h3
  have hF_sep : ∀ (k : Fin n) (z : Fin n → ℂ), (∀ j, j ≠ k → z j ∈ U) →
      DifferentiableOn ℂ (fun ζ : ℂ => F (Function.update z k ζ)) U := by
    intro k z hz
    have hupd_mem : ∀ (j : Fin n) {ζ : ℂ}, ζ ∈ U → Function.update z k ζ j ∈ U := by
      intro j ζ hζ
      by_cases hjk : j = k
      · subst hjk; simpa using hζ
      · simpa [hjk] using hz j hjk
    have hupd_diff : ∀ j : Fin n, DifferentiableOn ℂ (fun ζ : ℂ => Function.update z k ζ j) U := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        have hrew : (fun ζ : ℂ => Function.update z j ζ j) = fun ζ => ζ := by ext ζ; simp
        rw [hrew]; exact differentiableOn_id
      · have hrew : (fun ζ : ℂ => Function.update z k ζ j) = fun _ => z j := by ext ζ; simp [hjk]
        rw [hrew]; exact differentiableOn_const (z j)
    have hdisp_j : ∀ j : Fin n,
        DifferentiableOn ℂ (fun ζ : ℂ => isingDisp s (Function.update z k ζ j)) U := fun j =>
      hdisp_diff.comp (hupd_diff j) (fun _ hζ => hupd_mem j hζ)
    have h1 : DifferentiableOn ℂ (fun ζ : ℂ =>
        ∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp s (Function.update z k ζ j)))⁻¹) U := by
      refine differentiableOn_finsetProd Finset.univ fun j _ => DifferentiableOn.inv ?_ fun ζ hζ => ?_
      · exact (differentiableOn_const _).mul ((hdisp_j j).csinh)
      · exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          (hsinh_ne _ (hupd_mem j hζ))
    have h2 : DifferentiableOn ℂ (fun ζ : ℂ =>
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          isingPairKernel (Function.update z k ζ p.1) (Function.update z k ζ p.2)
            (isingDisp s (Function.update z k ζ p.1)) (isingDisp s (Function.update z k ζ p.2)) ^ 2) U := by
      refine differentiableOn_finsetProd _ fun p _ => DifferentiableOn.pow ?_ 2
      unfold isingPairKernel
      refine DifferentiableOn.div ?_ ?_ fun ζ hζ =>
        hpair_ne _ (hupd_mem p.1 hζ) _ (hupd_mem p.2 hζ)
      · exact (((hupd_diff p.1).sub (hupd_diff p.2)).div_const 2).csin
      · exact (((hdisp_j p.1).add (hdisp_j p.2)).div_const 2).csinh
    have h3 : DifferentiableOn ℂ (fun ζ : ℂ =>
        ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp s (Function.update z k ζ j) +
          Complex.I * (M : ℂ) * Function.update z k ζ j)) U :=
      differentiableOn_finsetProd Finset.univ fun j _ =>
        (((differentiableOn_const _).mul (hdisp_j j)).add
          ((differentiableOn_const _).mul (hupd_diff j))).cexp
    exact (h1.mul h2).mul h3
  have hhom := IsingProp21.nfold_contour_homotopy_integral_eq n hU hF_cont hF_sep
    hy_deriv hy'_cont hy_left hy_right himg
  unfold isingPhysicalSiteIntegral isingSiteIntegralOnContour
  congr 1
  have hlhs :
      (∫ w : Fin n → ℝ in angleCube n,
          isingSiteAmp n (fun t => (t : ℂ) + Complex.I * (y t : ℂ))
            (fun t => (1 : ℂ) + Complex.I * (y' t : ℂ)) w s *
          ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp s ((w j : ℂ) + Complex.I * (y (w j) : ℂ)) +
            Complex.I * (M : ℂ) * ((w j : ℂ) + Complex.I * (y (w j) : ℂ)))) =
      ∫ w : Fin n → ℝ in angleCube n,
        F (fun j => (w j : ℂ) + Complex.I * (y (w j) : ℂ)) *
          ∏ j : Fin n, (1 + Complex.I * (y' (w j) : ℂ)) := by
    refine setIntegral_congr_fun (measurableSet_angleCube n) fun w _ => ?_
    simp only [isingSiteAmp, F, Finset.prod_mul_distrib]
    ring
  have hrhs :
      (∫ w : Fin n → ℝ in angleCube n,
          isingSiteAmp n (fun t => (t : ℂ)) (fun _ => (1 : ℂ)) w s *
          ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp s (w j : ℂ) +
            Complex.I * (M : ℂ) * (w j : ℂ))) =
      ∫ w : Fin n → ℝ in angleCube n, F (fun j => (w j : ℂ)) := by
    refine setIntegral_congr_fun (measurableSet_angleCube n) fun w _ => ?_
    simp only [isingSiteAmp, F, mul_one]
  rw [hlhs, hrhs, hhom]

/-- **Holomorphicity on `ball s_base r₀` and Continuity on `closedBall s_base r₀` of the
Deformed Physical `n`-Particle Site Integral (`DiffContOnCl`).** -/
theorem isingSiteIntegralOnContour_diffContOnCl (n : ℕ) (M : ℤ) (N : ℕ)
    {z z' : ℝ → ℂ} {s_base : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hz_cont : ContinuousOn z (Icc (-Real.pi) Real.pi))
    (hz'_cont : ContinuousOn z' (Icc (-Real.pi) Real.pi))
    (hzero : ∀ s ∈ Metric.closedBall s_base r₀, s ≠ 0)
    (hslit : ∀ s ∈ Metric.closedBall s_base r₀, ∀ w ∈ Icc (-Real.pi) Real.pi,
      s + s⁻¹ - Complex.cos (z w) ∈ isingSlitDomain) :
    DiffContOnCl ℂ (isingSiteIntegralOnContour n M N z z') (Metric.ball s_base r₀) := by
  let K := angleCube n
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_meas : MeasurableSet K := measurableSet_angleCube n
  have hK_fin : (volume : Measure (Fin n → ℝ)) K ≠ ⊤ := by
    have : IsFiniteMeasure ((volume : Measure (Fin n → ℝ)).restrict K) := by
      rw [volume_restrict_angleCube n]
      have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      infer_instance
    have hlt := measure_lt_top ((volume : Measure (Fin n → ℝ)).restrict K) Set.univ
    rw [Measure.restrict_apply_univ] at hlt
    exact hlt.ne
  let G : (Fin n → ℝ) → ℂ → ℂ := fun w s =>
    isingSiteAmp n z z' w s *
      ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp s (z (w j)) + Complex.I * (M : ℂ) * z (w j))
  have hG_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℂ => G p.1 p.2)
      (K ×ˢ Metric.closedBall s_base r₀) := by
    have hdisp_j : ∀ j : Fin n, ContinuousOn (fun p : (Fin n → ℝ) × ℂ => isingDisp p.2 (z (p.1 j)))
        (K ×ˢ Metric.closedBall s_base r₀) := by
      intro j
      refine differentiableOn_isingGamma.continuousOn.comp ?_ fun p hp => hslit p.2 hp.2 (p.1 j) (hp.1 j trivial)
      have h1 : ContinuousOn (fun p : (Fin n → ℝ) × ℂ => p.2 + p.2⁻¹) (K ×ˢ Metric.closedBall s_base r₀) :=
        continuous_snd.continuousOn.add
          (continuous_snd.continuousOn.inv₀ fun p hp => hzero p.2 hp.2)
      have h2 : ContinuousOn (fun p : (Fin n → ℝ) × ℂ => Complex.cos (z (p.1 j)))
          (K ×ˢ Metric.closedBall s_base r₀) :=
        Complex.continuous_cos.comp_continuousOn
          (hz_cont.comp ((continuous_apply j).comp continuous_fst).continuousOn
            (fun p hp => hp.1 j trivial))
      exact h1.sub h2
    have h1 : ContinuousOn (fun p : (Fin n → ℝ) × ℂ =>
        ∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp p.2 (z (p.1 j))))⁻¹ * z' (p.1 j))
        (K ×ˢ Metric.closedBall s_base r₀) := by
      refine continuousOn_finsetProd _ fun j _ => ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.inv₀ (continuousOn_const.mul (Complex.continuous_sinh.comp_continuousOn (hdisp_j j))) ?_
        intro p hp
        exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          (sinh_isingGamma_ne_zero (hslit p.2 hp.2 (p.1 j) (hp.1 j trivial)))
      · exact hz'_cont.comp ((continuous_apply j).comp continuous_fst).continuousOn
          (fun p hp => hp.1 j trivial)
    have h2 : ContinuousOn (fun p : (Fin n → ℝ) × ℂ =>
        ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
          isingPairKernel (z (p.1 q.1)) (z (p.1 q.2))
            (isingDisp p.2 (z (p.1 q.1))) (isingDisp p.2 (z (p.1 q.2))) ^ 2)
        (K ×ˢ Metric.closedBall s_base r₀) := by
      refine continuousOn_finsetProd _ fun q _ => ContinuousOn.pow ?_ 2
      unfold isingPairKernel
      refine ContinuousOn.div ?_ ?_ fun p hp =>
        ising_pair_sinh_ne_zero_on_slitDomain
          (hslit p.2 hp.2 (p.1 q.1) (hp.1 q.1 trivial))
          (hslit p.2 hp.2 (p.1 q.2) (hp.1 q.2 trivial))
      · have hq1 : ContinuousOn (fun p : (Fin n → ℝ) × ℂ => z (p.1 q.1))
            (K ×ˢ Metric.closedBall s_base r₀) :=
          hz_cont.comp ((continuous_apply q.1).comp continuous_fst).continuousOn
            (fun p hp => hp.1 q.1 trivial)
        have hq2 : ContinuousOn (fun p : (Fin n → ℝ) × ℂ => z (p.1 q.2))
            (K ×ˢ Metric.closedBall s_base r₀) :=
          hz_cont.comp ((continuous_apply q.2).comp continuous_fst).continuousOn
            (fun p hp => hp.1 q.2 trivial)
        exact Complex.continuous_sin.comp_continuousOn ((hq1.sub hq2).div_const 2)
      · exact Complex.continuous_sinh.comp_continuousOn
          (((hdisp_j q.1).add (hdisp_j q.2)).div_const 2)
    have h3 : ContinuousOn (fun p : (Fin n → ℝ) × ℂ =>
        ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp p.2 (z (p.1 j)) + Complex.I * (M : ℂ) * z (p.1 j)))
        (K ×ˢ Metric.closedBall s_base r₀) :=
      continuousOn_finsetProd _ fun j _ => Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (hdisp_j j)).add
          (continuousOn_const.mul (hz_cont.comp ((continuous_apply j).comp continuous_fst).continuousOn
            (fun p hp => hp.1 j trivial))))
    exact (h1.mul h2).mul h3
  have hG_diff : ∀ w ∈ K, DifferentiableOn ℂ (G w) (Metric.ball s_base r₀) := by
    intro w hw
    have hdisp_j : ∀ j : Fin n,
        DifferentiableOn ℂ (fun s => isingDisp s (z (w j))) (Metric.ball s_base r₀) := by
      intro j
      refine differentiableOn_isingGamma.comp ?_
        (fun s hs => hslit s (Metric.ball_subset_closedBall hs) (w j) (hw j trivial))
      exact (differentiableOn_id.add (differentiableOn_id.inv fun s hs =>
        hzero s (Metric.ball_subset_closedBall hs))).sub (differentiableOn_const _)
    have h1 : DifferentiableOn ℂ (fun s =>
        ∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp s (z (w j))))⁻¹ * z' (w j))
        (Metric.ball s_base r₀) := by
      refine differentiableOn_finsetProd Finset.univ fun j _ => DifferentiableOn.mul ?_ (differentiableOn_const _)
      refine DifferentiableOn.inv ((differentiableOn_const _).mul (hdisp_j j).csinh) fun s hs => ?_
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (sinh_isingGamma_ne_zero (hslit s (Metric.ball_subset_closedBall hs) (w j) (hw j trivial)))
    have h2 : DifferentiableOn ℂ (fun s =>
        ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
          isingPairKernel (z (w q.1)) (z (w q.2))
            (isingDisp s (z (w q.1))) (isingDisp s (z (w q.2))) ^ 2)
        (Metric.ball s_base r₀) := by
      refine differentiableOn_finsetProd _ fun q _ => DifferentiableOn.pow ?_ 2
      unfold isingPairKernel
      refine DifferentiableOn.div (differentiableOn_const _)
        (((hdisp_j q.1).add (hdisp_j q.2)).div_const 2).csinh fun s hs =>
          ising_pair_sinh_ne_zero_on_slitDomain
            (hslit s (Metric.ball_subset_closedBall hs) (w q.1) (hw q.1 trivial))
            (hslit s (Metric.ball_subset_closedBall hs) (w q.2) (hw q.2 trivial))
    have h3 : DifferentiableOn ℂ (fun s =>
        ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp s (z (w j)) + Complex.I * (M : ℂ) * z (w j)))
        (Metric.ball s_base r₀) :=
      differentiableOn_finsetProd Finset.univ fun j _ =>
        (((differentiableOn_const _).mul (hdisp_j j)).add (differentiableOn_const _)).cexp
    exact (h1.mul h2).mul h3
  have hdiff_int := differentiableOn_setIntegral_of_compact_holomorphic
    hK_comp hK_meas hK_fin Metric.isOpen_ball
    (hG_cont.mono (Set.prod_mono Subset.rfl Metric.ball_subset_closedBall)) hG_diff
  have hcont_int := continuousOn_setIntegral_of_compact
    hK_comp hK_meas hK_fin (isCompact_closedBall s_base r₀) hG_cont
  refine ⟨(differentiableOn_const _).mul hdiff_int, ?_⟩
  rw [closure_ball s_base hr₀.ne']
  exact continuousOn_const.mul hcont_int

/-- Closed disk-side collar `U_bar` around the first-quadrant compact arc `C ∈ [C_min, C_max]`. -/
@[expose] def isingCollarBar (C_min C_max E₀ : ℝ) : Set ℂ :=
  {s : ℂ | 0 < s.re ∧ 0 < s.im ∧ ‖s‖ ≤ 1 ∧
    (s + s⁻¹).re ∈ Icc C_min C_max ∧ -(s + s⁻¹).im ∈ Icc 0 E₀}

/-- Open disk-side collar `U ⊆ U_bar` strictly inside the unit disk (`‖s‖ < 1`, `E > 0`). -/
@[expose] def isingCollarOpen (C_min C_max E₀ : ℝ) : Set ℂ :=
  {s : ℂ | 0 < s.re ∧ 0 < s.im ∧ ‖s‖ < 1 ∧
    (s + s⁻¹).re ∈ Ioo C_min C_max ∧ -(s + s⁻¹).im ∈ Ioo 0 E₀}

lemma isingCollarOpen_subset_bar (C_min C_max E₀ : ℝ) :
    isingCollarOpen C_min C_max E₀ ⊆ isingCollarBar C_min C_max E₀ := by
  intro s hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1.le, Ioo_subset_Icc_self hs.2.2.2.1, Ioo_subset_Icc_self hs.2.2.2.2⟩

lemma isingCollarBar_ne_zero {C_min C_max E₀ : ℝ} {s : ℂ}
    (hs : s ∈ isingCollarBar C_min C_max E₀) : s ≠ 0 := by
  intro h0; subst h0
  have h : (0 : ℝ) < (0 : ℂ).re := hs.1
  simp at h

lemma isingCollarOpen_isOpen (C_min C_max E₀ : ℝ) : IsOpen (isingCollarOpen C_min C_max E₀) := by
  have h1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
  have h3 : IsOpen {s : ℂ | ‖s‖ < 1} := isOpen_lt continuous_norm continuous_const
  have hne : ∀ s ∈ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}), s ≠ 0 := by
    intro s hs h0; subst h0
    have h : (0 : ℝ) < (0 : ℂ).re := hs.1
    simp at h
  have hcont_σ : ContinuousOn (fun s : ℂ => s + s⁻¹) ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    continuousOn_id.add (continuousOn_id.inv₀ hne)
  have h4 : IsOpen (({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∩
      (fun s : ℂ => (s + s⁻¹).re) ⁻¹' Ioo C_min C_max) :=
    (Complex.continuous_re.comp_continuousOn hcont_σ).isOpen_inter_preimage (h1.inter h2) isOpen_Ioo
  have h5 : IsOpen (({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∩
      (fun s : ℂ => -(s + s⁻¹).im) ⁻¹' Ioo 0 E₀) :=
    ((Complex.continuous_im.comp_continuousOn hcont_σ).neg).isOpen_inter_preimage
      (h1.inter h2) isOpen_Ioo
  convert (h4.inter h5).inter h3 using 1
  ext s
  simp [isingCollarOpen]
  tauto

lemma isingCollarBar_isCompact {C_min C_max E₀ : ℝ} (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max)
    (hC2 : C_max < 2) (hE0 : 0 ≤ E₀) : IsCompact (isingCollarBar C_min C_max E₀) := by
  have hden_pos : 0 < C_max + E₀ + 1 := by linarith
  set r_lb : ℝ := (C_max + E₀ + 1)⁻¹
  have hr_lb_pos : 0 < r_lb := inv_pos.mpr hden_pos
  have hsub_eq : isingCollarBar C_min C_max E₀ =
      {s : ℂ | s ∈ Metric.closedBall (0 : ℂ) 1 ∧ r_lb ≤ ‖s‖ ∧ 0 ≤ s.re ∧ 0 ≤ s.im ∧
        (s + s⁻¹).re ∈ Icc C_min C_max ∧ -(s + s⁻¹).im ∈ Icc 0 E₀} := by
    ext s
    simp only [isingCollarBar, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hre, him, hnorm, hC, hE⟩
      refine ⟨hnorm, ?_, hre.le, him.le, hC, hE⟩
      have hs0 : s ≠ 0 := by intro h0; subst h0; exact lt_irrefl 0 hre
      have hσ_norm : ‖s + s⁻¹‖ ≤ C_max + E₀ := by
        have h1 : |(s + s⁻¹).re| ≤ C_max := by
          rw [abs_of_nonneg (by linarith [hC.1])]; exact hC.2
        have h2 : |(s + s⁻¹).im| ≤ E₀ := by
          rw [abs_of_nonpos (by linarith [hE.1])]; exact hE.2
        calc ‖s + s⁻¹‖ ≤ |(s + s⁻¹).re| + |(s + s⁻¹).im| := Complex.norm_le_abs_re_add_abs_im _
          _ ≤ C_max + E₀ := add_le_add h1 h2
      have hinv_le : ‖s‖⁻¹ ≤ C_max + E₀ + 1 := by
        calc ‖s‖⁻¹ = ‖s⁻¹‖ := (norm_inv s).symm
          _ = ‖(s + s⁻¹) - s‖ := by ring_nf
          _ ≤ ‖s + s⁻¹‖ + ‖s‖ := norm_sub_le _ _
          _ ≤ C_max + E₀ + 1 := by linarith
      have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
      rw [inv_le_comm₀ hs_pos hden_pos] at hinv_le
      exact hinv_le
    · rintro ⟨hnorm, hrlb, hre0, him0, hC, hE⟩
      have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le hr_lb_pos hrlb
      have hs0 : s ≠ 0 := norm_pos_iff.mp hs_pos
      have hre_pos : 0 < s.re := by
        have hinv_re : (s⁻¹).re = s.re / Complex.normSq s := Complex.inv_re s
        have hnsq : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs0
        have hsum_re : (s + s⁻¹).re = s.re * (1 + (Complex.normSq s)⁻¹) := by
          rw [Complex.add_re, hinv_re, div_eq_mul_inv]; ring
        have hfac_pos : 0 < 1 + (Complex.normSq s)⁻¹ := by positivity
        have hmul_pos : 0 < s.re * (1 + (Complex.normSq s)⁻¹) := by
          rw [← hsum_re]; linarith [hC.1]
        exact pos_of_mul_pos_left hmul_pos hfac_pos.le
      have him_pos : 0 < s.im := by
        refine lt_of_le_of_ne him0 fun h0 => ?_
        have hs_real : s = (s.re : ℂ) := Complex.ext rfl (by simp [h0.symm])
        have hsum : (s + s⁻¹).re = s.re + s.re⁻¹ := by
          rw [hs_real]; simp [Complex.inv_re, Complex.normSq_ofReal]
        have hamgm : 2 ≤ s.re + s.re⁻¹ := by
          have hsq : 0 ≤ (s.re - 1) ^ 2 := sq_nonneg _
          have : 2 * s.re ≤ s.re ^ 2 + 1 := by linarith
          have hdiv : 2 ≤ (s.re ^ 2 + 1) / s.re := (le_div_iff₀ hre_pos).mpr this
          convert hdiv using 1; field_simp [hre_pos.ne']
        linarith [hC.2]
      exact ⟨hre_pos, him_pos, hnorm, hC, hE⟩
  rw [hsub_eq]
  let S0 : Set ℂ := {s : ℂ | s ∈ Metric.closedBall (0 : ℂ) 1 ∧ r_lb ≤ ‖s‖ ∧ 0 ≤ s.re ∧ 0 ≤ s.im}
  have hS0 : IsCompact S0 := by
    have hcl : IsClosed ({s : ℂ | r_lb ≤ ‖s‖} ∩ ({s : ℂ | 0 ≤ s.re} ∩ {s : ℂ | 0 ≤ s.im})) :=
      (isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_le continuous_const Complex.continuous_im))
    convert (isCompact_closedBall (0 : ℂ) 1).inter_right hcl using 1
    ext s; simp only [S0, Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hcont_σ : ContinuousOn (fun s : ℂ => s + s⁻¹) S0 :=
    continuousOn_id.add (continuousOn_id.inv₀ fun s hs =>
      norm_pos_iff.mp (lt_of_lt_of_le hr_lb_pos hs.2.1))
  have hcl_C : IsClosed (S0 ∩ (fun s : ℂ => (s + s⁻¹).re) ⁻¹' Icc C_min C_max) :=
    (Complex.continuous_re.comp_continuousOn hcont_σ).preimage_isClosed_of_isClosed hS0.isClosed isClosed_Icc
  have hcl_E : IsClosed (S0 ∩ (fun s : ℂ => -(s + s⁻¹).im) ⁻¹' Icc 0 E₀) :=
    ((Complex.continuous_im.comp_continuousOn hcont_σ).neg).preimage_isClosed_of_isClosed
      hS0.isClosed isClosed_Icc
  have hcompact_inter : IsCompact (S0 ∩ (S0 ∩ (fun s : ℂ => (s + s⁻¹).re) ⁻¹' Icc C_min C_max) ∩
      (S0 ∩ (fun s : ℂ => -(s + s⁻¹).im) ⁻¹' Icc 0 E₀)) :=
    (hS0.inter_right hcl_C).inter_right hcl_E
  convert hcompact_inter using 1
  ext s; simp [S0]; tauto

/-- First-quadrant unit-circle points `ζ = exp(i α)` (`0 < α < π/2`, `2 cos α ∈ (C_min, C_max)`)
lie in `isingCollarBar`, and their inward radius `(1 - ε) * ζ` lies in `isingCollarOpen` for
all small `ε > 0`. -/
lemma unitCircle_firstQuadrant_mem_collar {C_min C_max E₀ α : ℝ} (hE0 : 0 < E₀)
    (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (hC1 : C_min < 2 * Real.cos α) (hC2 : 2 * Real.cos α < C_max) :
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    ζ ∈ isingCollarBar C_min C_max E₀ ∧
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, (((1 - ε : ℝ) : ℂ) * ζ) ∈ isingCollarOpen C_min C_max E₀ := by
  intro ζ
  have hζ_eq : ζ = Complex.exp ((α : ℂ) * Complex.I) := by dsimp only [ζ]; ring_nf
  have hζ_re : ζ.re = Real.cos α := by rw [hζ_eq, Complex.exp_ofReal_mul_I_re]
  have hζ_im : ζ.im = Real.sin α := by rw [hζ_eq, Complex.exp_ofReal_mul_I_im]
  have hζ_norm : ‖ζ‖ = 1 := by rw [hζ_eq]; exact Complex.norm_exp_ofReal_mul_I α
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hζ_inv : ζ⁻¹ = Complex.exp (-((α : ℂ) * Complex.I)) := by
    rw [hζ_eq, ← Complex.exp_neg]
  have hζ_sum : ζ + ζ⁻¹ = (2 * Real.cos α : ℝ) := by
    rw [hζ_inv, hζ_eq, Complex.exp_ofReal_mul_I,
      show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hmem_bar : ζ ∈ isingCollarBar C_min C_max E₀ := by
    refine ⟨by linarith, by linarith, hζ_norm.le, ?_, ?_⟩
    · rw [hζ_sum, Complex.ofReal_re]; exact ⟨hC1.le, hC2.le⟩
    · rw [hζ_sum, Complex.ofReal_im, neg_zero]; exact ⟨le_refl 0, hE0.le⟩
  have hray_sum : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ((((1 - ε : ℝ) : ℂ) * ζ) + (((1 - ε : ℝ) : ℂ) * ζ)⁻¹).re =
        ((1 - ε) + (1 - ε)⁻¹) * Real.cos α ∧
      -((((1 - ε : ℝ) : ℂ) * ζ) + (((1 - ε : ℝ) : ℂ) * ζ)⁻¹).im =
        ((1 - ε)⁻¹ - (1 - ε)) * Real.sin α := by
    intro ε hε0 hε1
    have hinv : (((1 - ε : ℝ) : ℂ) * ζ)⁻¹ = (((1 - ε)⁻¹ : ℝ) : ℂ) * ζ⁻¹ := by
      rw [_root_.mul_inv_rev, mul_comm, Complex.ofReal_inv]
    rw [hinv, hζ_inv, hζ_eq, Complex.exp_ofReal_mul_I,
      show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    constructor
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one]
      ring
  have hcont_re : ContinuousAt (fun ε : ℝ => ((1 - ε) + (1 - ε)⁻¹) * Real.cos α) 0 := by
    refine ContinuousAt.mul ?_ continuousAt_const
    exact (continuousAt_const.sub continuousAt_id).add
      ((continuousAt_const.sub continuousAt_id).inv₀ (by norm_num))
  have hcont_im : ContinuousAt (fun ε : ℝ => ((1 - ε)⁻¹ - (1 - ε)) * Real.sin α) 0 := by
    refine ContinuousAt.mul ?_ continuousAt_const
    exact ((continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)).sub
      (continuousAt_const.sub continuousAt_id)
  have hev_re : ∀ᶠ ε in 𝓝 (0 : ℝ), ((1 - ε) + (1 - ε)⁻¹) * Real.cos α ∈ Ioo C_min C_max :=
    hcont_re.eventually (by
      change Ioo C_min C_max ∈ 𝓝 (((1 - (0 : ℝ)) + (1 - (0 : ℝ))⁻¹) * Real.cos α)
      have hval : ((1 - (0 : ℝ)) + (1 - (0 : ℝ))⁻¹) * Real.cos α = 2 * Real.cos α := by norm_num
      rw [hval]; exact Ioo_mem_nhds hC1 hC2)
  have hev_im : ∀ᶠ ε in 𝓝 (0 : ℝ), ((1 - ε)⁻¹ - (1 - ε)) * Real.sin α < E₀ :=
    hcont_im.eventually (by
      change Iio E₀ ∈ 𝓝 (((1 - (0 : ℝ))⁻¹ - (1 - (0 : ℝ))) * Real.sin α)
      have hval : ((1 - (0 : ℝ))⁻¹ - (1 - (0 : ℝ))) * Real.sin α = 0 := by norm_num
      rw [hval]; exact Iio_mem_nhds hE0)
  have hev_all := (hev_re.and hev_im).and (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_all
  refine ⟨hmem_bar, δ, hδ_pos, fun ε hε => ?_⟩
  have hdist : dist ε 0 < δ := by simpa [Real.dist_eq, abs_of_pos hε.1] using hε.2
  obtain ⟨⟨hre_mem, him_lt⟩, hε_lt1⟩ := hδ hdist
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hσ := hray_sum ε hε.1 hε_lt1
  have him_pos : 0 < ((1 - ε)⁻¹ - (1 - ε)) * Real.sin α := by
    have h1 : 1 < (1 - ε)⁻¹ := one_lt_inv_iff₀.mpr ⟨h1ε_pos, by linarith [hε.1]⟩
    exact mul_pos (by linarith [hε.1]) hsin_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hζ_re]
    exact mul_pos h1ε_pos hcos_pos
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hζ_im]
    exact mul_pos h1ε_pos hsin_pos
  · rw [norm_mul, Complex.norm_real, hζ_norm, mul_one, Real.norm_of_nonneg h1ε_pos.le]
    linarith [hε.1]
  · rw [hσ.1]; exact hre_mem
  · rw [hσ.2]; exact ⟨him_pos, him_lt⟩

private lemma real_le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt Real.sinh (Real.cosh t) t :=
    fun t _ => Real.hasDerivAt_sinh t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_cosh.intervalIntegrable 0 x)
  rw [Real.sinh_zero, sub_zero] at hftc
  rw [← hftc]
  calc x = ∫ _t : ℝ in (0 : ℝ)..x, (1 : ℝ) := by simp
    _ ≤ ∫ t : ℝ in (0 : ℝ)..x, Real.cosh t :=
      intervalIntegral.integral_mono_on hx intervalIntegrable_const
        (Real.continuous_cosh.intervalIntegrable 0 x) fun t _ => Real.one_le_cosh t

private lemma cosh_sub_one_le_two_mul_abs {y : ℝ} (hy : |y| ≤ 1) :
    Real.cosh y - 1 ≤ 2 * |y| := by
  rw [← Real.cosh_abs y]
  have hd : ∀ t ∈ uIcc (0 : ℝ) |y|, HasDerivAt Real.cosh (Real.sinh t) t :=
    fun t _ => Real.hasDerivAt_cosh t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_sinh.intervalIntegrable 0 |y|)
  rw [Real.cosh_zero] at hftc
  rw [← hftc]
  calc ∫ t in (0 : ℝ)..|y|, Real.sinh t
      ≤ ∫ _t in (0 : ℝ)..|y|, (2 : ℝ) :=
        intervalIntegral.integral_mono_on (abs_nonneg y)
          (Real.continuous_sinh.intervalIntegrable 0 |y|) intervalIntegrable_const fun t ht =>
          (sinh_le_two_mul_of_mem_Icc ht.1 (ht.2.trans hy)).trans (by linarith [ht.2])
    _ = 2 * |y| := by simp [mul_comm]

private lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h1 : ∀ t : ℝ, HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos
  have hbd : ∀ t : ℝ, ‖-Real.sin t‖ ≤ (1 : ℝ) := fun t => by
    rw [norm_neg, Real.norm_eq_abs]; exact Real.abs_sin_le_one t
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (h1 t).hasDerivWithinAt) (fun t _ => hbd t) convex_univ (mem_univ y) (mem_univ x)

private lemma complex_sub_cos_re_im (C E w y : ℝ) :
    ((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ))).re =
      C - Real.cos w * Real.cosh y ∧
    ((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ))).im =
      -E + Real.sin w * Real.sinh y := by
  have hcos : Complex.cos ((w : ℂ) + Complex.I * (y : ℂ)) =
      ((Real.cos w * Real.cosh y : ℝ) : ℂ) - ((Real.sin w * Real.sinh y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_add, mul_comm Complex.I (y : ℂ), Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  rw [hcos]
  constructor
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, one_mul, zero_add, add_zero, zero_sub, sub_neg_eq_add]
    ring

private lemma hasDerivAt_comp_real {f : ℂ → ℂ} {g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) (hf : HasDerivAt f f' (g t)) :
    HasDerivAt (fun x : ℝ => f (g x)) (f' * g') t :=
  ((hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hg).congr_deriv (by simp [mul_comm])

private lemma abs_sinh_eq (y : ℝ) : |Real.sinh y| = Real.sinh |y| := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hy)]
  · rw [abs_of_nonpos hy, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hy)]

/-- Modular Helper A: Interior propagating-band compactness bounds on
`K_int = {(C, w) : C ∈ [C_min, C_max], |w| ≤ arccos(C - 1) - δ}`. -/
private lemma collar_interior_regime {C_min C_max δ : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2)
    (hδ_pos : 0 < δ) (hδ_small : δ ≤ Real.arccos (C_max - 1) / 2) :
    ∃ κ > 0, ∃ ρ_int > 0, ∃ M₂ > 0,
      (∀ C ∈ Icc C_min C_max, ∀ w : ℝ, |w| ≤ Real.arccos (C - 1) - δ →
        ∀ (y : ℝ), y ∈ Icc (-ρ_int) ρ_int → ∀ E : ℝ,
          ((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ))) ∈
            isingSlitDomain) ∧
      (∀ C ∈ Icc C_min C_max, ∀ w : ℝ, |w| ≤ Real.arccos (C - 1) - δ →
        ∀ (y : ℝ), y ∈ Icc (-ρ_int) ρ_int → ∀ (E : ℝ), E ∈ Icc (0 : ℝ) ρ_int →
          (isingGamma ((C : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ)))).re ≤
            (isingGamma ((C : ℂ) - Complex.I * (E : ℂ) -
              Complex.cos ((w : ℂ) + Complex.I * (y : ℂ)))).re) ∧
      (∀ C ∈ Icc C_min C_max, ∀ w : ℝ, |w| ≤ Real.arccos (C - 1) - δ →
        ∀ (y : ℝ), y ∈ Icc (-ρ_int) ρ_int →
          y * (-Real.sin w / Real.sin (dispersionPhase C w)) - M₂ * y ^ 2 ≤
            (isingGamma ((C : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ)))).re) ∧
      (∀ C ∈ Icc C_min C_max, ∀ w : ℝ, |w| ≤ Real.arccos (C - 1) - δ →
        -C * (1 - Real.cos w * Real.cos (dispersionPhase C w)) /
          Real.sin (dispersionPhase C w) ^ 3 ≤ -κ) := by
  let K_int : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc C_min C_max ∧ |p.2| ≤ Real.arccos (p.1 - 1) - δ}
  have hK_int_comp : IsCompact K_int := by
    have hsub : K_int ⊆ Icc C_min C_max ×ˢ Icc (-Real.pi) Real.pi := by
      rintro ⟨C, w⟩ ⟨hC, hw⟩
      exact ⟨hC, abs_le.mp (by linarith [Real.arccos_le_pi (C - 1)])⟩
    have hcl : IsClosed K_int :=
      (isClosed_Icc.preimage continuous_fst).inter
        (isClosed_le (continuous_abs.comp continuous_snd)
          ((Real.continuous_arccos.comp (continuous_fst.sub continuous_const)).sub continuous_const))
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub
  have hd_min_pos : 0 < Real.arccos (C_max - 1) := Real.arccos_pos.mpr (by linarith)
  have hK_int_ne : K_int.Nonempty := by
    refine ⟨(C_max, 0), right_mem_Icc.mpr hC_le, ?_⟩
    simp only [abs_zero]; linarith
  have hK_int_arg : ∀ p ∈ K_int, p.1 - Real.cos p.2 ∈ Ioo (-1 : ℝ) 1 := by
    rintro ⟨C, w⟩ ⟨hC, hw⟩
    exact dispersionPhase_arg_mem_Ioo (by linarith [hC.1]) (by linarith [hC.2]) (by linarith)
  -- Strict concavity bound `κ > 0`
  let phi'' : ℝ × ℝ → ℝ := fun p =>
    -p.1 * (1 - Real.cos p.2 * Real.cos (dispersionPhase p.1 p.2)) /
      Real.sin (dispersionPhase p.1 p.2) ^ 3
  have hphi''_cont : ContinuousOn phi'' K_int := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuous_fst.neg.continuousOn).mul
        (continuousOn_const.sub ((Real.continuous_cos.comp continuous_snd).continuousOn.mul
          (Real.continuous_cos.comp (Real.continuous_arccos.comp
            (continuous_fst.sub (Real.continuous_cos.comp continuous_snd)))).continuousOn))
    · exact ((Real.continuous_sin.comp (Real.continuous_arccos.comp
        (continuous_fst.sub (Real.continuous_cos.comp continuous_snd)))).pow 3).continuousOn
    · rintro ⟨C, w⟩ ⟨hC, hw⟩
      exact (pow_pos (dispersionPhase_sin_pos (by linarith [hC.1]) (by linarith [hC.2])
        (by linarith)) 3).ne'
  obtain ⟨p_k, hp_k_mem, hp_k_max⟩ := hK_int_comp.exists_isMaxOn hK_int_ne hphi''_cont
  set κ : ℝ := -phi'' p_k
  have hκ_pos : 0 < κ := by
    have hneg : phi'' p_k < 0 := dispersionPhase_second_deriv_neg
      (by linarith [hp_k_mem.1.1]) (by linarith [hp_k_mem.1.2]) (by linarith [hp_k_mem.2])
    dsimp only [κ]; linarith
  -- Separation `κ_int > 0` from `1`
  obtain ⟨p₀, hp₀, hp₀_max⟩ := hK_int_comp.exists_isMaxOn hK_int_ne
    (continuous_fst.sub (Real.continuous_cos.comp continuous_snd)).continuousOn
  set κ_int : ℝ := 1 - (p₀.1 - Real.cos p₀.2)
  have hκ_int_pos : 0 < κ_int := sub_pos.mpr (hK_int_arg p₀ hp₀).2
  set ρ₀ : ℝ := min (1 / 4) (min (C_min / 8) (κ_int / 8))
  have hρ₀_pos : 0 < ρ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hslit0 : ∀ p ∈ K_int, ∀ (y : ℝ), y ∈ Icc (-ρ₀) ρ₀ → ∀ E : ℝ,
      ((p.1 : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((p.2 : ℂ) + Complex.I * (y : ℂ))) ∈
        isingSlitDomain := by
    intro p hp y hy E
    have hy_abs : |y| ≤ ρ₀ := abs_le.mpr hy
    have hy1 : |y| ≤ 1 := hy_abs.trans ((min_le_left _ _).trans (by norm_num))
    have hch : Real.cosh y - 1 ≤ 2 * ρ₀ :=
      (cosh_sub_one_le_two_mul_abs hy1).trans (by linarith)
    have hch_nn : 0 ≤ Real.cosh y - 1 := by linarith [Real.one_le_cosh y]
    have hdiff : |Real.cos p.2 * (Real.cosh y - 1)| ≤ 2 * ρ₀ := by
      rw [abs_mul, abs_of_nonneg hch_nn]
      exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one p.2) hch_nn).trans (by linarith)
    have hre_eq := (complex_sub_cos_re_im p.1 E p.2 y).1
    have h1 : 2 * ρ₀ ≤ C_min / 4 := by
      have : ρ₀ ≤ C_min / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith
    have h2 : 2 * ρ₀ ≤ κ_int / 4 := by
      have : ρ₀ ≤ κ_int / 8 := (min_le_right _ _).trans (min_le_right _ _); linarith
    have hsub_ge : -1 + C_min ≤ p.1 - Real.cos p.2 := by
      linarith [(abs_le.mp (Real.abs_cos_le_one p.2)).2, hp.1.1]
    have hsub_le : p.1 - Real.cos p.2 ≤ 1 - κ_int := by
      have hmax : p.1 - Real.cos p.2 ≤ p₀.1 - Real.cos p₀.2 := hp₀_max hp
      dsimp only [κ_int]; linarith
    have hrew : p.1 - Real.cos p.2 * Real.cosh y =
        (p.1 - Real.cos p.2) - Real.cos p.2 * (Real.cosh y - 1) := by ring
    have hre_gt : -1 < ((p.1 : ℂ) - Complex.I * (E : ℂ) -
        Complex.cos ((p.2 : ℂ) + Complex.I * (y : ℂ))).re := by
      rw [hre_eq, hrew]; linarith [(abs_le.mp hdiff).2]
    have hre_lt : ((p.1 : ℂ) - Complex.I * (E : ℂ) -
        Complex.cos ((p.2 : ℂ) + Complex.I * (y : ℂ))).re < 1 := by
      rw [hre_eq, hrew]; linarith [(abs_le.mp hdiff).1]
    exact mem_isingSlitDomain_of_re_gt_neg_one hre_gt (Or.inr hre_lt.ne)
  -- `∂_E Re γ ≥ 1 / 2` on `K_int × [-ρ_int, ρ_int] × [0, ρ_int]`
  let gE : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q =>
    (-Complex.I / Complex.sinh (isingGamma
      ((q.1.1 : ℂ) - Complex.I * (q.2.2 : ℂ) - Complex.cos ((q.1.2 : ℂ) + Complex.I * (q.2.1 : ℂ))))).re
  have hgE_cont : ContinuousOn gE (K_int ×ˢ (Icc (-ρ₀) ρ₀ ×ˢ Icc (-ρ₀) ρ₀)) := by
    have hgam := differentiableOn_isingGamma.continuousOn.comp
      (show Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        (q.1.1 : ℂ) - Complex.I * (q.2.2 : ℂ) - Complex.cos ((q.1.2 : ℂ) + Complex.I * (q.2.1 : ℂ))) by fun_prop).continuousOn
      (fun q (hq : q ∈ K_int ×ˢ (Icc (-ρ₀) ρ₀ ×ˢ Icc (-ρ₀) ρ₀)) => hslit0 q.1 hq.1 q.2.1 hq.2.1 q.2.2)
    refine Complex.continuous_re.comp_continuousOn
      (continuousOn_const.div (Complex.continuous_sinh.comp_continuousOn hgam)
        fun q hq => sinh_isingGamma_ne_zero (hslit0 q.1 hq.1 q.2.1 hq.2.1 q.2.2))
  have hgE_ge1 : ∀ p ∈ K_int, 1 ≤ gE (p, (0, 0)) := by
    intro p hp
    have harg := hK_int_arg p hp
    have hgam0 : isingGamma ((p.1 : ℂ) - Complex.I * ((0 : ℝ) : ℂ) -
        Complex.cos ((p.2 : ℂ) + Complex.I * ((0 : ℝ) : ℂ))) =
        -Complex.I * (dispersionPhase p.1 p.2 : ℂ) := by
      have hrew : (p.1 : ℂ) - Complex.I * ((0 : ℝ) : ℂ) -
          Complex.cos ((p.2 : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) =
          ((p.1 - Real.cos p.2 : ℝ) : ℂ) := by simp [Complex.ofReal_cos]
      rw [hrew, isingGamma_of_real_Ioo harg.1 harg.2, dispersionPhase]
    have hφ0 : 0 < dispersionPhase p.1 p.2 := Real.arccos_pos.mpr harg.2
    have hφpi : dispersionPhase p.1 p.2 < Real.pi := by
      rw [dispersionPhase, ← Real.arccos_neg_one]
      exact Real.arccos_lt_arccos (by norm_num) harg.1 harg.2.le
    dsimp only [gE]
    rw [hgam0, (dispersion_E_deriv_re_pos hφ0 hφpi).1]
    exact (one_le_div (Real.sin_pos_of_pos_of_lt_pi hφ0 hφpi)).mpr (Real.sin_le_one _)
  have hρ_int_ex : ∃ ρ_int > 0, ρ_int ≤ ρ₀ ∧
      ∀ p ∈ K_int, ∀ (y : ℝ), y ∈ Icc (-ρ_int) ρ_int → ∀ (E : ℝ), E ∈ Icc (0 : ℝ) ρ_int →
        1 / 2 ≤ gE (p, (y, E)) := by
    have hloc : ∀ p : ℝ × ℝ, ∃ r > 0, r ≤ ρ₀ ∧ (p ∈ K_int →
        ∀ p' ∈ Metric.ball p r, p' ∈ K_int →
        ∀ (y : ℝ), y ∈ Icc (-r) r → ∀ (E : ℝ), E ∈ Icc (0 : ℝ) r → 1 / 2 ≤ gE (p', (y, E))) := by
      intro p
      by_cases hp : p ∈ K_int
      · have hmem : (p, ((0 : ℝ), (0 : ℝ))) ∈ K_int ×ˢ (Icc (-ρ₀) ρ₀ ×ˢ Icc (-ρ₀) ρ₀) :=
          ⟨hp, ⟨by linarith, hρ₀_pos.le⟩, ⟨by linarith, hρ₀_pos.le⟩⟩
        have hc := Metric.continuousWithinAt_iff.mp (hgE_cont _ hmem) (1 / 2) (by norm_num)
        obtain ⟨r₁, hr₁_pos, hr₁⟩ := hc
        refine ⟨min (r₁ / 2) ρ₀, lt_min (half_pos hr₁_pos) hρ₀_pos, min_le_right _ _,
          fun _ p' hp' hp'K y hy E hE => ?_⟩
        have hr_le : min (r₁ / 2) ρ₀ ≤ ρ₀ := min_le_right _ _
        have hmem' : (p', (y, E)) ∈ K_int ×ˢ (Icc (-ρ₀) ρ₀ ×ˢ Icc (-ρ₀) ρ₀) :=
          ⟨hp'K, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hE.1], by linarith [hE.2]⟩⟩
        have hdist : dist (p', (y, E)) (p, ((0 : ℝ), (0 : ℝ))) < r₁ := by
          have hmin_lt : min (r₁ / 2) ρ₀ < r₁ :=
            lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨lt_trans hp' hmin_lt, ?_⟩
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, ?_⟩
          · rw [Real.dist_eq, sub_zero]
            exact (abs_le.mpr hy).trans_lt hmin_lt
          · rw [Real.dist_eq, sub_zero, abs_of_nonneg hE.1]
            exact hE.2.trans_lt hmin_lt
        have hclose := hr₁ hmem' hdist
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).1, hgE_ge1 p hp]
      · exact ⟨ρ₀, hρ₀_pos, le_refl _, fun h => (hp h).elim⟩
    choose r hr_pos hr_le hr_prop using hloc
    obtain ⟨sf, hsf_sub, hsf_cov⟩ := hK_int_comp.elim_nhds_subcover (fun p => Metric.ball p (r p))
      (fun p _ => Metric.ball_mem_nhds p (hr_pos p))
    have hsf_ne : sf.Nonempty := by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      obtain ⟨p₁, hp₁⟩ := hK_int_ne; have := hsf_cov hp₁; simp [hne] at this
    let ρ₁ := sf.inf' hsf_ne r
    have hρ₁_pos : 0 < ρ₁ := (Finset.lt_inf'_iff hsf_ne).mpr fun p _ => hr_pos p
    have hρ₁_le : ρ₁ ≤ ρ₀ := by obtain ⟨p₁, hp₁⟩ := hsf_ne; exact (Finset.inf'_le r hp₁).trans (hr_le p₁)
    refine ⟨ρ₁, hρ₁_pos, hρ₁_le, fun p' hp'K y hy E hE => ?_⟩
    have hmem := hsf_cov hp'K; rw [Set.mem_iUnion₂] at hmem
    obtain ⟨p, hp_s, hp'_ball⟩ := hmem
    have hle : ρ₁ ≤ r p := Finset.inf'_le r hp_s
    exact hr_prop p (hsf_sub p hp_s) p' hp'_ball hp'K y ⟨by linarith [hy.1], by linarith [hy.2]⟩
      E ⟨hE.1, by linarith [hE.2]⟩
  obtain ⟨ρ_int, hρ_int_pos, hρ_int_le, hgE_lb⟩ := hρ_int_ex
  -- 2nd `y`-derivative bound `M₂` on `K_int × [-ρ_int, ρ_int]`
  let h1y : (ℝ × ℝ) × ℝ → ℂ := fun q =>
    Complex.I * Complex.sin ((q.1.2 : ℂ) + Complex.I * (q.2 : ℂ)) /
      Complex.sinh (isingGamma ((q.1.1 : ℂ) - Complex.cos ((q.1.2 : ℂ) + Complex.I * (q.2 : ℂ))))
  let h2y : (ℝ × ℝ) × ℝ → ℂ := fun q =>
    let z : ℂ := (q.1.2 : ℂ) + Complex.I * (q.2 : ℂ)
    let g : ℂ := isingGamma ((q.1.1 : ℂ) - Complex.cos z)
    (-Complex.cos z * Complex.sinh g - Complex.I * Complex.sin z * Complex.cosh g * h1y q) /
      Complex.sinh g ^ 2
  have hh2y_cont : ContinuousOn h2y (K_int ×ˢ Icc (-ρ_int) ρ_int) := by
    have hmaps : MapsTo (fun q : (ℝ × ℝ) × ℝ =>
        (q.1.1 : ℂ) - Complex.cos ((q.1.2 : ℂ) + Complex.I * (q.2 : ℂ)))
        (K_int ×ˢ Icc (-ρ_int) ρ_int) isingSlitDomain := fun q hq => by
      simpa using hslit0 q.1 hq.1 q.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩ 0
    have hgam := differentiableOn_isingGamma.continuousOn.comp (by fun_prop) hmaps
    have hsinh_ne : ∀ q ∈ K_int ×ˢ Icc (-ρ_int) ρ_int,
        Complex.sinh (isingGamma ((q.1.1 : ℂ) - Complex.cos ((q.1.2 : ℂ) + Complex.I * (q.2 : ℂ)))) ≠ 0 :=
      fun q hq => sinh_isingGamma_ne_zero (hmaps hq)
    have hh1 : ContinuousOn h1y (K_int ×ˢ Icc (-ρ_int) ρ_int) :=
      (continuousOn_const.mul (Complex.continuous_sin.comp_continuousOn (by fun_prop))).div
        (Complex.continuous_sinh.comp_continuousOn hgam) hsinh_ne
    refine ContinuousOn.div ?_ ((Complex.continuous_sinh.comp_continuousOn hgam).pow 2)
      (fun q hq => pow_ne_zero 2 (hsinh_ne q hq))
    exact (((Complex.continuous_cos.comp_continuousOn (by fun_prop)).neg).mul
      (Complex.continuous_sinh.comp_continuousOn hgam)).sub
      (((continuousOn_const.mul (Complex.continuous_sin.comp_continuousOn (by fun_prop))).mul
        (Complex.continuous_cosh.comp_continuousOn hgam)).mul hh1)
  obtain ⟨M₂_raw, hM₂_raw⟩ := (hK_int_comp.prod isCompact_Icc).exists_bound_of_continuousOn hh2y_cont
  set M₂ : ℝ := max 1 M₂_raw
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨κ, hκ_pos, ρ_int, hρ_int_pos, M₂, hM₂_pos, ?_, ?_, ?_, ?_⟩
  · intro C hC w hw y hy E
    exact hslit0 (C, w) ⟨hC, hw⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩ E
  · intro C hC w hw y hy E hE
    let fE : ℝ → ℝ := fun τ =>
      (isingGamma ((C : ℂ) - Complex.I * (τ : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ)))).re
    have hfE_deriv : ∀ τ ∈ Icc (0 : ℝ) E, HasDerivAt fE (gE ((C, w), (y, τ))) τ := by
      intro τ hτ
      have hsl := hslit0 (C, w) ⟨hC, hw⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩ τ
      have hlin : HasDerivAt (fun t : ℝ => (C : ℂ) - Complex.I * (t : ℂ) -
          Complex.cos ((w : ℂ) + Complex.I * (y : ℂ))) (-Complex.I) τ := by
        simpa using (((hasDerivAt_id τ).ofReal_comp.const_mul Complex.I).const_sub (C : ℂ)).sub_const
          (Complex.cos ((w : ℂ) + Complex.I * (y : ℂ)))
      have hcomp := hasDerivAt_comp_real hlin (hasDerivAt_isingGamma hsl)
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hcomp).congr_deriv ?_
      change ((1 / Complex.sinh (isingGamma _) * (-Complex.I))).re = gE ((C, w), (y, τ))
      dsimp only [gE]; congr 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ => hfE_deriv τ (by rwa [uIcc_of_le hE.1] at hτ))
      (ContinuousOn.intervalIntegrable_of_Icc hE.1 (hgE_cont.comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun τ hτ => ⟨⟨hC, hw⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
          ⟨by linarith [hτ.1], by linarith [hτ.2, hE.2]⟩⟩))
    have hnn : 0 ≤ ∫ τ in (0 : ℝ)..E, gE ((C, w), (y, τ)) :=
      intervalIntegral.integral_nonneg hE.1 fun τ hτ =>
        (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
          (hgE_lb (C, w) ⟨hC, hw⟩ y hy τ ⟨hτ.1, hτ.2.trans hE.2⟩)
    have h0eq : fE 0 = (isingGamma ((C : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ)))).re := by
      simp [fE]
    linarith
  · intro C hC w hw y hy
    let fy : ℝ → ℂ := fun u => isingGamma ((C : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (u : ℂ)))
    have h0m : (0 : ℝ) ∈ Icc (-ρ_int) ρ_int := ⟨by linarith, hρ_int_pos.le⟩
    have hfy_d1 : ∀ u ∈ Icc (-ρ_int) ρ_int, HasDerivAt fy (h1y ((C, w), u)) u := by
      intro u hu
      have hsl : (C : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (u : ℂ)) ∈ isingSlitDomain := by
        simpa using hslit0 (C, w) ⟨hC, hw⟩ u ⟨by linarith [hu.1], by linarith [hu.2]⟩ 0
      have hz : HasDerivAt (fun t : ℝ => (w : ℂ) + Complex.I * (t : ℂ)) Complex.I u := by
        simpa using ((hasDerivAt_id u).ofReal_comp.const_mul Complex.I).const_add (w : ℂ)
      have hcos : HasDerivAt (fun t : ℝ => (C : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (t : ℂ)))
          (Complex.I * Complex.sin ((w : ℂ) + Complex.I * (u : ℂ))) u := by
        refine ((hasDerivAt_comp_real hz (Complex.hasDerivAt_cos _)).const_sub (C : ℂ)).congr_deriv ?_; ring
      refine (hasDerivAt_comp_real hcos (hasDerivAt_isingGamma hsl)).congr_deriv ?_
      dsimp only [h1y]; ring
    have hfy_d2 : ∀ u ∈ Icc (-ρ_int) ρ_int,
        HasDerivAt (fun t : ℝ => h1y ((C, w), t)) (h2y ((C, w), u)) u := by
      intro u hu
      have hsl : (C : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (u : ℂ)) ∈ isingSlitDomain := by
        simpa using hslit0 (C, w) ⟨hC, hw⟩ u ⟨by linarith [hu.1], by linarith [hu.2]⟩ 0
      have hz : HasDerivAt (fun t : ℝ => (w : ℂ) + Complex.I * (t : ℂ)) Complex.I u := by
        simpa using ((hasDerivAt_id u).ofReal_comp.const_mul Complex.I).const_add (w : ℂ)
      have hnum : HasDerivAt (fun t : ℝ => Complex.I * Complex.sin ((w : ℂ) + Complex.I * (t : ℂ)))
          (-Complex.cos ((w : ℂ) + Complex.I * (u : ℂ))) u := by
        refine ((hasDerivAt_comp_real hz (Complex.hasDerivAt_sin _)).const_mul Complex.I).congr_deriv ?_
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination Complex.cos ((w : ℂ) + Complex.I * (u : ℂ)) * hI2
      have hden : HasDerivAt (fun t : ℝ => Complex.sinh (fy t))
          (Complex.cosh (fy u) * h1y ((C, w), u)) u :=
        hasDerivAt_comp_real (hfy_d1 u hu) (Complex.hasDerivAt_sinh _)
      refine (hnum.div hden (sinh_isingGamma_ne_zero hsl)).congr_deriv ?_
      change (-Complex.cos ((w : ℂ) + Complex.I * (u : ℂ)) * Complex.sinh (fy u) -
          Complex.I * Complex.sin ((w : ℂ) + Complex.I * (u : ℂ)) *
            (Complex.cosh (fy u) * h1y ((C, w), u))) / Complex.sinh (fy u) ^ 2 = h2y ((C, w), u)
      dsimp only [h2y, fy]; ring
    have h1y_lip : ∀ u ∈ uIcc (0 : ℝ) y, ‖h1y ((C, w), u) - h1y ((C, w), 0)‖ ≤ M₂ * |u| := by
      intro u hu
      have hbd : ∀ t ∈ Icc (-ρ_int) ρ_int, ‖h2y ((C, w), t)‖ ≤ M₂ := fun t ht =>
        (hM₂_raw ((C, w), t) ⟨⟨hC, hw⟩, ht⟩).trans (le_max_right _ _)
      simpa [Real.norm_eq_abs] using (convex_Icc (-ρ_int) ρ_int).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hfy_d2 t ht).hasDerivWithinAt) hbd h0m (uIcc_subset_Icc h0m hy hu)
    have hftc_y : fy y - fy 0 - (y : ℂ) * h1y ((C, w), 0) =
        ∫ u in (0 : ℝ)..y, (h1y ((C, w), u) - h1y ((C, w), 0)) := by
      have hsub_int : IntervalIntegrable (fun u : ℝ => h1y ((C, w), u)) volume 0 y :=
        ContinuousOn.intervalIntegrable fun u hu =>
          (hfy_d2 u (uIcc_subset_Icc h0m hy hu)).continuousAt.continuousWithinAt
      have h1f := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hfy_d1 u (uIcc_subset_Icc h0m hy hu)) hsub_int
      rw [intervalIntegral.integral_sub hsub_int intervalIntegrable_const, h1f]
      simp
    have htaylor_err : ‖fy y - fy 0 - (y : ℂ) * h1y ((C, w), 0)‖ ≤ M₂ * y ^ 2 := by
      rw [hftc_y]
      calc ‖∫ u in (0 : ℝ)..y, (h1y ((C, w), u) - h1y ((C, w), 0))‖
          ≤ (M₂ * |y|) * |y - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
            have hu' : u ∈ uIcc (0 : ℝ) y := Set.uIoc_subset_uIcc hu
            have habs : |u| ≤ |y| := by
              rcases le_total 0 y with hy0 | hy0
              · rw [uIcc_of_le hy0] at hu'; rw [abs_of_nonneg hu'.1, abs_of_nonneg hy0]; exact hu'.2
              · rw [uIcc_of_ge hy0] at hu'; rw [abs_of_nonpos hu'.2, abs_of_nonpos hy0]; linarith [hu'.1]
            exact (h1y_lip u hu').trans (mul_le_mul_of_nonneg_left habs hM₂_pos.le)
        _ = M₂ * y ^ 2 := by rw [sub_zero, mul_assoc, ← sq, sq_abs]
    have harg := hK_int_arg (C, w) ⟨hC, hw⟩
    have hfy0 : fy 0 = -Complex.I * (dispersionPhase C w : ℂ) := by
      dsimp only [fy]
      have hrew : (C : ℂ) - Complex.cos ((w : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) =
          ((C - Real.cos w : ℝ) : ℂ) := by simp [Complex.ofReal_cos]
      rw [hrew, isingGamma_of_real_Ioo harg.1 harg.2, dispersionPhase]
    have hh1y0 : h1y ((C, w), 0) = ((-Real.sin w / Real.sin (dispersionPhase C w) : ℝ) : ℂ) := by
      dsimp only [h1y]
      change Complex.I * Complex.sin ((w : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) / Complex.sinh (fy 0) = _
      rw [hfy0]
      have hsinh0 : Complex.sinh (-Complex.I * (dispersionPhase C w : ℂ)) =
          -Complex.I * (Real.sin (dispersionPhase C w) : ℂ) := by
        rw [show -Complex.I * (dispersionPhase C w : ℂ) = -((dispersionPhase C w : ℂ) * Complex.I) by ring,
          Complex.sinh_neg, Complex.sinh_mul_I, Complex.ofReal_sin]; ring
      rw [hsinh0]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_sin]
      have hsin_ne : (Real.sin (dispersionPhase C w) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (dispersionPhase_sin_pos (by linarith [hC.1]) (by linarith [hC.2])
          (by linarith)).ne'
      push_cast; field_simp [Complex.I_ne_zero, hsin_ne]
    have hre_err := (Complex.abs_re_le_norm (fy y - fy 0 - (y : ℂ) * h1y ((C, w), 0))).trans htaylor_err
    have h0re : (fy 0).re = 0 := by rw [hfy0]; simp
    have h1re : ((y : ℂ) * h1y ((C, w), 0)).re = y * (-Real.sin w / Real.sin (dispersionPhase C w)) := by
      rw [hh1y0, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Complex.sub_re, Complex.sub_re, h0re, sub_zero, h1re] at hre_err
    linarith [(abs_le.mp hre_err).1]
  · intro C hC w hw
    have hle : phi'' (C, w) ≤ phi'' p_k := hp_k_max (show (C, w) ∈ K_int from ⟨hC, hw⟩)
    dsimp only [κ, phi''] at hle ⊢
    linarith

/-- Modular Helper B: Exterior compactness bounds on
`K_ext = {(C, w) : C ∈ [C_min, C_max], arccos(C - 1) + δ ≤ |w| ≤ π}`. -/
private lemma collar_exterior_regime {C_min C_max δ : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2)
    (hδ_pos : 0 < δ) (hδ_small : δ ≤ (Real.pi - Real.arccos (C_min - 1)) / 4) :
    ∃ c_ext > 0, ∃ ρ_ext > 0,
      (∀ C ∈ Icc C_min C_max, ∀ w : ℝ, Real.arccos (C - 1) + δ ≤ |w| → |w| ≤ Real.pi →
        ∀ (y : ℝ), y ∈ Icc (-ρ_ext) ρ_ext → ∀ E : ℝ,
          ((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ))) ∈
            isingSlitDomain) ∧
      (∀ C ∈ Icc C_min C_max, ∀ w : ℝ, Real.arccos (C - 1) + δ ≤ |w| → |w| ≤ Real.pi →
        ∀ (y : ℝ), y ∈ Icc (-ρ_ext) ρ_ext → ∀ (E : ℝ), E ∈ Icc (0 : ℝ) ρ_ext →
          c_ext / 2 ≤ (isingGamma ((C : ℂ) - Complex.I * (E : ℂ) -
            Complex.cos ((w : ℂ) + Complex.I * (y : ℂ)))).re) := by
  let K_ext : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Icc C_min C_max ∧ Real.arccos (p.1 - 1) + δ ≤ |p.2| ∧ |p.2| ≤ Real.pi}
  have hK_ext_comp : IsCompact K_ext := by
    have hsub : K_ext ⊆ Icc C_min C_max ×ˢ Icc (-Real.pi) Real.pi := fun p hp =>
      ⟨hp.1, abs_le.mp hp.2.2⟩
    have hcl : IsClosed K_ext :=
      (isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_le ((Real.continuous_arccos.comp (continuous_fst.sub continuous_const)).add continuous_const)
          (continuous_abs.comp continuous_snd)).inter
          (isClosed_le (continuous_abs.comp continuous_snd) continuous_const))
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub
  have hd_pi : Real.arccos (C_min - 1) < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith)
  have hK_ext_ne : K_ext.Nonempty := by
    refine ⟨(C_min, Real.pi), left_mem_Icc.mpr hC_le, ?_, by rw [abs_of_pos Real.pi_pos]⟩
    rw [abs_of_pos Real.pi_pos]; linarith
  have hK_ext_gt1 : ∀ p ∈ K_ext, 1 < p.1 - Real.cos p.2 := fun p hp =>
    dispersion_exterior_gt_one (by linarith [hp.1.1]) (by linarith [hp.1.2])
      (by linarith [hp.2.1]) hp.2.2
  obtain ⟨p_e1, hp_e1, hp_e1_min⟩ := hK_ext_comp.exists_isMinOn hK_ext_ne
    (continuous_fst.sub (Real.continuous_cos.comp continuous_snd)).continuousOn
  set κ_ext : ℝ := (p_e1.1 - Real.cos p_e1.2) - 1
  have hκ_ext_pos : 0 < κ_ext := sub_pos.mpr (hK_ext_gt1 p_e1 hp_e1)
  set ρ₀ : ℝ := min (1 / 4) (κ_ext / 8)
  have hρ₀_pos : 0 < ρ₀ := lt_min (by norm_num) (by positivity)
  have hslit0 : ∀ p ∈ K_ext, ∀ (y : ℝ), y ∈ Icc (-ρ₀) ρ₀ → ∀ E : ℝ,
      ((p.1 : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((p.2 : ℂ) + Complex.I * (y : ℂ))) ∈
        isingSlitDomain := by
    intro p hp y hy E
    have hy_abs : |y| ≤ ρ₀ := abs_le.mpr hy
    have hy1 : |y| ≤ 1 := hy_abs.trans ((min_le_left _ _).trans (by norm_num))
    have hch : Real.cosh y - 1 ≤ 2 * ρ₀ :=
      (cosh_sub_one_le_two_mul_abs hy1).trans (by linarith)
    have hch_nn : 0 ≤ Real.cosh y - 1 := by linarith [Real.one_le_cosh y]
    have hdiff : |Real.cos p.2 * (Real.cosh y - 1)| ≤ κ_ext / 4 := by
      rw [abs_mul, abs_of_nonneg hch_nn]
      have h1 : ρ₀ ≤ κ_ext / 8 := min_le_right _ _
      exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one p.2) hch_nn).trans (by linarith)
    have hre_eq := (complex_sub_cos_re_im p.1 E p.2 y).1
    have hrew : p.1 - Real.cos p.2 * Real.cosh y =
        (p.1 - Real.cos p.2) - Real.cos p.2 * (Real.cosh y - 1) := by ring
    have hre_gt1 : 1 < ((p.1 : ℂ) - Complex.I * (E : ℂ) -
        Complex.cos ((p.2 : ℂ) + Complex.I * (y : ℂ))).re := by
      rw [hre_eq, hrew]
      have hmin : p_e1.1 - Real.cos p_e1.2 ≤ p.1 - Real.cos p.2 := hp_e1_min hp
      dsimp only [κ_ext] at hdiff
      linarith [(abs_le.mp hdiff).2]
    exact mem_isingSlitDomain_of_re_gt_neg_one (by linarith) (Or.inr hre_gt1.ne')
  obtain ⟨p_e2, hp_e2, hp_e2_min⟩ := hK_ext_comp.exists_isMinOn hK_ext_ne
    (Complex.continuous_re.comp_continuousOn (differentiableOn_isingGamma.continuousOn.comp
      (Complex.continuous_ofReal.comp_continuousOn
        (continuous_fst.sub (Real.continuous_cos.comp continuous_snd)).continuousOn)
      (fun p hp => mem_isingSlitDomain_of_re_gt_neg_one
        (by dsimp only [Function.comp_apply, Pi.sub_apply]; rw [Complex.ofReal_re]; exact lt_trans (by norm_num : (-1 : ℝ) < 1) (hK_ext_gt1 p hp))
        (Or.inr (by dsimp only [Function.comp_apply, Pi.sub_apply]; rw [Complex.ofReal_re]; exact (hK_ext_gt1 p hp).ne')))))
  set c_ext : ℝ := (isingGamma ((p_e2.1 - Real.cos p_e2.2 : ℝ) : ℂ)).re
  have hc_ext_pos : 0 < c_ext := (isingGamma_of_real_gt_one (hK_ext_gt1 p_e2 hp_e2)).2
  let fExt : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q =>
    (isingGamma ((q.1.1 : ℂ) - Complex.I * (q.2.2 : ℂ) -
      Complex.cos ((q.1.2 : ℂ) + Complex.I * (q.2.1 : ℂ)))).re
  have hfExt_cont : ContinuousOn fExt (K_ext ×ˢ (Icc (-ρ₀) ρ₀ ×ˢ Icc (-ρ₀) ρ₀)) :=
    Complex.continuous_re.comp_continuousOn
      (differentiableOn_isingGamma.continuousOn.comp (by fun_prop)
        (fun q hq => hslit0 q.1 hq.1 q.2.1 hq.2.1 q.2.2))
  have hloc : ∀ p : ℝ × ℝ, ∃ r > 0, r ≤ ρ₀ ∧ (p ∈ K_ext →
      ∀ p' ∈ Metric.ball p r, p' ∈ K_ext →
      ∀ (y : ℝ), y ∈ Icc (-r) r → ∀ (E : ℝ), E ∈ Icc (0 : ℝ) r → c_ext / 2 ≤ fExt (p', (y, E))) := by
    intro p
    by_cases hp : p ∈ K_ext
    · have hmem : (p, ((0 : ℝ), (0 : ℝ))) ∈ K_ext ×ˢ (Icc (-ρ₀) ρ₀ ×ˢ Icc (-ρ₀) ρ₀) :=
        ⟨hp, ⟨by linarith, hρ₀_pos.le⟩, ⟨by linarith, hρ₀_pos.le⟩⟩
      obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
        Metric.continuousWithinAt_iff.mp (hfExt_cont _ hmem) (c_ext / 2) (half_pos hc_ext_pos)
      refine ⟨min (r₁ / 2) ρ₀, lt_min (half_pos hr₁_pos) hρ₀_pos, min_le_right _ _,
        fun _ p' hp' hp'K y hy E hE => ?_⟩
      have hr_le : min (r₁ / 2) ρ₀ ≤ ρ₀ := min_le_right _ _
      have hmem' : (p', (y, E)) ∈ K_ext ×ˢ (Icc (-ρ₀) ρ₀ ×ˢ Icc (-ρ₀) ρ₀) :=
        ⟨hp'K, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hE.1], by linarith [hE.2]⟩⟩
      have hdist : dist (p', (y, E)) (p, ((0 : ℝ), (0 : ℝ))) < r₁ := by
        have hmin_lt : min (r₁ / 2) ρ₀ < r₁ :=
          lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨lt_trans hp' hmin_lt, ?_⟩
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [Real.dist_eq, sub_zero]
          exact (abs_le.mpr hy).trans_lt hmin_lt
        · rw [Real.dist_eq, sub_zero, abs_of_nonneg hE.1]
          exact hE.2.trans_lt hmin_lt
      have hclose := hr₁ hmem' hdist
      rw [Real.dist_eq] at hclose
      have h0val : fExt (p, ((0 : ℝ), (0 : ℝ))) = (isingGamma ((p.1 - Real.cos p.2 : ℝ) : ℂ)).re := by
        dsimp only [fExt]; congr 2; simp [Complex.ofReal_cos]
      have hge : c_ext ≤ fExt (p, ((0 : ℝ), (0 : ℝ))) := by rw [h0val]; exact hp_e2_min hp
      linarith [(abs_lt.mp hclose).1]
    · exact ⟨ρ₀, hρ₀_pos, le_refl _, fun h => (hp h).elim⟩
  choose r hr_pos hr_le hr_prop using hloc
  obtain ⟨sf, hsf_sub, hsf_cov⟩ := hK_ext_comp.elim_nhds_subcover (fun p => Metric.ball p (r p))
    (fun p _ => Metric.ball_mem_nhds p (hr_pos p))
  have hsf_ne : sf.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨p₁, hp₁⟩ := hK_ext_ne; have := hsf_cov hp₁; simp [hne] at this
  let ρ₁ := sf.inf' hsf_ne r
  have hρ₁_pos : 0 < ρ₁ := (Finset.lt_inf'_iff hsf_ne).mpr fun p _ => hr_pos p
  have hρ₁_le : ρ₁ ≤ ρ₀ := by obtain ⟨p₁, hp₁⟩ := hsf_ne; exact (Finset.inf'_le r hp₁).trans (hr_le p₁)
  refine ⟨c_ext, hc_ext_pos, ρ₁, hρ₁_pos, ?_, ?_⟩
  · intro C hC w hw1 hw2 y hy E
    exact hslit0 (C, w) ⟨hC, hw1, hw2⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩ E
  · intro C hC w hw1 hw2 y hy E hE
    have hmem := hsf_cov (show (C, w) ∈ K_ext from ⟨hC, hw1, hw2⟩)
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨p, hp_s, hp'_ball⟩ := hmem
    have hle : ρ₁ ≤ r p := Finset.inf'_le r hp_s
    exact hr_prop p (hsf_sub p hp_s) (C, w) hp'_ball ⟨hC, hw1, hw2⟩
      y ⟨by linarith [hy.1], by linarith [hy.2]⟩ E ⟨hE.1, by linarith [hE.2]⟩

/-- **Uniform Collar Compactness, Slit-Domain Containment & Common-Contour Decay Eq. (3):**
For any compact subinterval `[C_min, C_max] ⊂ (0, 2)` and its smooth even cutoff
`ψ = isingCutoffBump (arccos(C_min - 1))`, constructs uniform constants `η, E₀, c, r₀ > 0`
satisfying collar-ball slit containment, open-collar homotopy containment, and Eq. (3) decay! -/
theorem prop21_uniform_collar_decay_and_slit {C_min C_max : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2) :
    let d_max : ℝ := Real.arccos (C_min - 1)
    have hd_pos : 0 < d_max := Real.arccos_pos.mpr (by linarith)
    have hd_pi : d_max < Real.pi := by
      rw [← Real.arccos_neg_one]
      exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith)
    let ψ : ℝ → ℝ := isingCutoffBump d_max hd_pos hd_pi
    ∃ η > 0, ∃ E₀ > 0, ∃ c > 0, ∃ r₀ > 0, ∃ δ_a > 0,
      (∀ s_base ∈ isingCollarBar C_min C_max E₀, ∀ s ∈ Metric.closedBall s_base r₀,
        s ≠ 0 ∧ ∀ a : ℝ, |a| ≤ Real.arccos ((s_base + s_base⁻¹).re / 2) →
          ∀ w ∈ Icc (-Real.pi) Real.pi,
            s + s⁻¹ - Complex.cos (isingContourZ a η ψ w) ∈ isingSlitDomain) ∧
      (∀ s ∈ isingCollarOpen C_min C_max E₀,
        ∀ a : ℝ, |a| ≤ Real.arccos ((s + s⁻¹).re / 2) + δ_a →
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (-Real.pi) Real.pi,
            s + s⁻¹ - Complex.cos (isingContourZ a (t * η) ψ w) ∈ isingSlitDomain) ∧
      (∀ s_base ∈ isingCollarBar C_min C_max E₀, ∀ v ∈ Icc (-1 : ℝ) 1,
        ∀ a : ℝ, |a| < Real.arccos ((s_base + s_base⁻¹).re - 1) →
          -Real.sin a / Real.sin (dispersionPhase (s_base + s_base⁻¹).re a) + v = 0 →
          |a| ≤ Real.arccos ((s_base + s_base⁻¹).re / 2) →
          ∀ w ∈ Icc (-Real.pi) Real.pi,
            c * (w - a) ^ 2 ≤
              (isingDisp s_base (isingContourZ a η ψ w) -
                Complex.I * (v : ℂ) * isingContourZ a η ψ w).re) := by
  intro d_max hd_pos hd_pi ψ
  let d : ℝ → ℝ := fun C => Real.arccos (C - 1)
  let a_max : ℝ → ℝ := fun C => Real.arccos (C / 2)
  let fgap : ℝ → ℝ := fun C => d C - a_max C
  have hKC_ne : (Icc C_min C_max).Nonempty := ⟨C_min, left_mem_Icc.mpr hC_le⟩
  obtain ⟨C_gap, hC_gap_mem, hC_gap_min⟩ := isCompact_Icc.exists_isMinOn hKC_ne
    (show ContinuousOn fgap (Icc C_min C_max) by unfold fgap d a_max; fun_prop)
  set Δ₀ : ℝ := d C_gap - a_max C_gap
  have hΔ₀_pos : 0 < Δ₀ := sub_pos.mpr
    (stationary_angle_endpoint_lt (by linarith [hC_gap_mem.1]) (by linarith [hC_gap_mem.2]))
  have hΔ₀_le : ∀ C ∈ Icc C_min C_max, a_max C + Δ₀ ≤ d C := fun C hC => by
    have hmin : fgap C_gap ≤ fgap C := hC_gap_min hC
    dsimp only [Δ₀, fgap] at *; linarith
  set d_min : ℝ := d C_max
  have hd_min_pos : 0 < d_min := Real.arccos_pos.mpr (by linarith)
  have hd_range : ∀ C ∈ Icc C_min C_max, d_min ≤ d C ∧ d C ≤ d_max := fun C hC =>
    ⟨Real.arccos_le_arccos (by linarith [hC.2]), Real.arccos_le_arccos (by linarith [hC.1])⟩
  have hd_min_le_max : d_min ≤ d_max := (hd_range C_max (right_mem_Icc.mpr hC_le)).2
  set δ_max : ℝ := min (Δ₀ / 4) (min ((Real.pi - d_max) / 4) (d_min / 2))
  have hδ_max_pos : 0 < δ_max := lt_min (by positivity) (lt_min (by linarith) (by positivity))
  obtain ⟨w_s, hw_s_mem, hw_s_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨d_min / 2, left_mem_Icc.mpr (by linarith)⟩ : (Icc (d_min / 2) ((d_max + Real.pi) / 2)).Nonempty)
    Real.continuous_sin.continuousOn
  set s_d : ℝ := Real.sin w_s
  have hs_d_pos : 0 < s_d :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hw_s_mem.1]) (by linarith [hw_s_mem.2])
  set c₁ : ℝ := s_d * (Δ₀ / 2)
  have hc₁_pos : 0 < c₁ := mul_pos hs_d_pos (by positivity)
  set δ : ℝ := min δ_max (min (1 / 32) ((c₁ / (64 * Real.pi)) ^ 2 / 2))
  have hδ_pos : 0 < δ := lt_min hδ_max_pos (lt_min (by norm_num) (by positivity))
  have hδ_le_max : δ ≤ δ_max := min_le_left _ _
  have hδ_le_32 : δ ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_sqrt : 64 * Real.pi * Real.sqrt (2 * δ) ≤ c₁ := by
    have h1 : 2 * δ ≤ (c₁ / (64 * Real.pi)) ^ 2 := by
      have h : δ ≤ (c₁ / (64 * Real.pi)) ^ 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have h2 : Real.sqrt (2 * δ) ≤ c₁ / (64 * Real.pi) :=
      (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * Real.pi)).mp h2
    linarith
  -- Invoke modular interior & exterior regime helpers
  obtain ⟨κ, hκ_pos, ρ_int, hρ_int_pos, M₂, hM₂_pos, hint_slit, hint_E, hint_tay, hint_conc⟩ :=
    collar_interior_regime hC0 hC_le hC2 hδ_pos
      (hδ_le_max.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨c_ext, hc_ext_pos, ρ_ext, hρ_ext_pos, hext_slit, hext_re⟩ :=
    collar_exterior_regime hC0 hC_le hC2 hδ_pos
      (hδ_le_max.trans ((min_le_right _ _).trans (min_le_left _ _)))
  -- Fix global `η, E₀, c`
  set η : ℝ := min (min (ρ_int / (2 * Real.pi)) (ρ_ext / (2 * Real.pi)))
    (min (min (κ / (2 * M₂)) (c_ext / (8 * Real.pi))) (min (δ / (32 * Real.pi)) (1 / (4 * Real.pi))))
  have hη_pos : 0 < η := lt_min (lt_min (div_pos hρ_int_pos (by positivity)) (div_pos hρ_ext_pos (by positivity)))
    (lt_min (lt_min (div_pos hκ_pos (by positivity)) (div_pos hc_ext_pos (by positivity)))
      (lt_min (div_pos hδ_pos (by positivity)) (by positivity)))
  set E₀ : ℝ := min (δ / 4) (min ρ_int ρ_ext)
  have hE₀_pos : 0 < E₀ := lt_min (by positivity) (lt_min hρ_int_pos hρ_ext_pos)
  set c : ℝ := min (η / Real.pi) (min (κ * η / 2) (c_ext / (16 * Real.pi ^ 2)))
  have hc_pos : 0 < c := lt_min (div_pos hη_pos Real.pi_pos)
    (lt_min (by positivity) (div_pos hc_ext_pos (by positivity)))
  have h2πη_int : 2 * Real.pi * η ≤ ρ_int := by
    have h0 : η ≤ ρ_int / (2 * Real.pi) := (min_le_left _ _).trans (min_le_left _ _)
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp h0
    linarith
  have h2πη_ext : 2 * Real.pi * η ≤ ρ_ext := by
    have h0 : η ≤ ρ_ext / (2 * Real.pi) := (min_le_left _ _).trans (min_le_right _ _)
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp h0
    linarith
  have hη_M2 : η ≤ κ / (2 * M₂) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2πη_cext : 2 * Real.pi * η ≤ c_ext / 4 := by
    have h0 : η ≤ c_ext / (8 * Real.pi) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)).mp h0
    linarith
  have h2πη_δ : 2 * Real.pi * η ≤ δ / 16 := by
    have h0 : η ≤ δ / (32 * Real.pi) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * Real.pi)).mp h0
    linarith
  have h2πη_half : 2 * Real.pi * η ≤ 1 / 2 := by
    have h0 : η ≤ 1 / (4 * Real.pi) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp h0
    linarith
  have hy_bound : ∀ C ∈ Icc C_min C_max, ∀ a : ℝ, |a| ≤ a_max C + Δ₀ / 4 →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (-Real.pi) Real.pi,
        |isingDispY a (t * η) ψ w| ≤ 2 * Real.pi * η := by
    intro C hC a ha t ht w hw
    have ha_le : |a| ≤ Real.pi := by linarith [hΔ₀_le C hC, (hd_range C hC).2, hd_pi]
    have hw_le : |w| ≤ Real.pi := abs_le.mpr hw
    have hψ_nn : 0 ≤ ψ w := (isingCutoffBump d_max hd_pos hd_pi).nonneg
    have hψ_le1 : ψ w ≤ 1 := (isingCutoffBump d_max hd_pos hd_pi).le_one
    unfold isingDispY
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg ht.1 hη_pos.le), abs_of_nonneg hψ_nn]
    have haw : |a - w| ≤ 2 * Real.pi := (abs_sub a w).trans (by linarith)
    calc t * η * |a - w| * ψ w ≤ t * η * |a - w| * 1 :=
          mul_le_mul_of_nonneg_left hψ_le1 (mul_nonneg (mul_nonneg ht.1 hη_pos.le) (abs_nonneg _))
      _ = t * η * |a - w| := mul_one _
      _ ≤ 1 * η * (2 * Real.pi) :=
          mul_le_mul (mul_le_mul_of_nonneg_right ht.2 hη_pos.le) haw (abs_nonneg _) (by positivity)
      _ = 2 * Real.pi * η := by ring
  -- Endpoint regime check
  have hendpoint : ∀ C ∈ Icc C_min C_max, ∀ E ∈ Icc (0 : ℝ) E₀, ∀ a : ℝ, |a| ≤ a_max C + Δ₀ / 4 →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (-Real.pi) Real.pi, abs (|w| - d C) ≤ δ →
        E + t * η > 0 →
        ((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos (isingContourZ a (t * η) ψ w)) ∈ isingSlitDomain ∧
        (t = 1 → ∀ v ∈ Icc (-1 : ℝ) 1,
          c * (w - a) ^ 2 ≤
            (isingGamma ((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos (isingContourZ a (t * η) ψ w)) -
              Complex.I * (v : ℂ) * isingContourZ a (t * η) ψ w).re) := by
    intro C hC E hE a ha t ht w hw hwin hpos
    set y := isingDispY a (t * η) ψ w
    set ζ := (C : ℂ) - Complex.I * (E : ℂ) - Complex.cos (isingContourZ a (t * η) ψ w)
    have hdC := hd_range C hC
    have hw_abs_le : |w| ≤ (d_max + Real.pi) / 2 := by
      have h1 : δ ≤ (Real.pi - d_max) / 4 := hδ_le_max.trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [(abs_le.mp hwin).2]
    have hw_abs_ge : d_min / 2 ≤ |w| := by
      have h1 : δ ≤ d_min / 2 := hδ_le_max.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith [(abs_le.mp hwin).1]
    have hψ1 : ψ w = 1 := isingCutoffBump_eq_one hd_pos hd_pi hw_abs_le
    have hy_eq : y = t * η * (a - w) := by simp [y, isingDispY, hψ1]
    have hy_le : |y| ≤ 2 * Real.pi * η := hy_bound C hC a ha t ht w hw
    have hy_le1 : |y| ≤ 1 := hy_le.trans (h2πη_half.trans (by norm_num))
    have hζ_ri := complex_sub_cos_re_im C E w y
    have hch_le : Real.cosh y - 1 ≤ 2 * |y| := cosh_sub_one_le_two_mul_abs hy_le1
    have hsh_le : |Real.sinh y| ≤ 2 * |y| := by
      rw [abs_sinh_eq y]; exact sinh_le_two_mul_of_mem_Icc (abs_nonneg y) hy_le1
    have hre_dist : |ζ.re - 1| ≤ δ + δ / 8 := by
      change |((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ))).re - 1| ≤ _
      rw [hζ_ri.1]
      have hcos_d : Real.cos (d C) = C - 1 := Real.cos_arccos (by linarith [hC.1]) (by linarith [hC.2])
      have hrew : C - Real.cos w * Real.cosh y - 1 =
          (Real.cos (d C) - Real.cos |w|) - Real.cos w * (Real.cosh y - 1) := by
        rw [hcos_d, Real.cos_abs]; ring
      rw [hrew]
      have h1 : abs (Real.cos (d C) - Real.cos |w|) ≤ δ :=
        (abs_cos_sub_cos_le _ _).trans ((abs_sub_comm _ _).trans_le hwin)
      have h2 : |Real.cos w * (Real.cosh y - 1)| ≤ δ / 8 := by
        have hch0 : 0 ≤ Real.cosh y - 1 := by linarith [Real.one_le_cosh y]
        rw [abs_mul, abs_of_nonneg hch0]
        exact (mul_le_mul (Real.abs_cos_le_one w) hch_le hch0 zero_le_one).trans
          (by linarith [hy_le, h2πη_δ])
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have him_ub : |ζ.im| ≤ δ / 4 + δ / 8 := by
      change |((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ))).im| ≤ _
      rw [hζ_ri.2]
      have hE_le : E ≤ δ / 4 := hE.2.trans (min_le_left _ _)
      have h2 : |Real.sin w * Real.sinh y| ≤ δ / 8 := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one w) hsh_le (abs_nonneg _) zero_le_one).trans
          (by linarith [hy_le, h2πη_δ])
      calc |-E + Real.sin w * Real.sinh y| ≤ |-E| + |Real.sin w * Real.sinh y| := abs_add_le _ _
        _ = E + |Real.sin w * Real.sinh y| := by rw [abs_neg, abs_of_nonneg hE.1]
        _ ≤ δ / 4 + δ / 8 := add_le_add hE_le h2
    have hnorm_sub1 : ‖ζ - 1‖ ≤ 2 * δ := by
      calc ‖ζ - 1‖ ≤ |(ζ - 1).re| + |(ζ - 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |ζ.re - 1| + |ζ.im| := by simp
        _ ≤ (δ + δ / 8) + (δ / 4 + δ / 8) := add_le_add hre_dist him_ub
        _ ≤ 2 * δ := by linarith
    have haw_gap : Δ₀ / 2 ≤ |w| - |a| := by
      have h1 : δ ≤ Δ₀ / 4 := hδ_le_max.trans (min_le_left _ _)
      linarith [hΔ₀_le C hC, (abs_le.mp hwin).1]
    have hsin_lb : s_d ≤ |Real.sin w| := by
      have hsin_abs : |Real.sin w| = Real.sin |w| := by
        rcases le_total 0 w with hw0 | hw0
        · rw [abs_of_nonneg hw0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hw0 hw.2)]
        · rw [abs_of_nonpos hw0, ← abs_neg (Real.sin w), ← Real.sin_neg w,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hw.1]))]
      rw [hsin_abs]; exact hw_s_min ⟨hw_abs_ge, hw_abs_le⟩
    have him_le_neg : ζ.im ≤ -(E + c₁ * t * η) := by
      change ((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ))).im ≤ _
      rw [hζ_ri.2]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [y, hy_eq]
      · have hneg_prod := (IsingProp21.dispersion_endpoint_im_eq_and_neg (C := C) (E := E) (a := a) (w := w)
          ht_pos hη_pos (by linarith) (by linarith)).2.1
        rw [← hy_eq] at hneg_prod
        have habs_prod : c₁ * t * η ≤ |Real.sin w * Real.sinh y| := by
          rw [abs_mul, abs_sinh_eq y]
          have h2 : t * η * (Δ₀ / 2) ≤ |y| := by
            rw [hy_eq, abs_mul, abs_of_nonneg (mul_pos ht_pos hη_pos).le]
            exact mul_le_mul_of_nonneg_left
              (haw_gap.trans ((abs_sub_comm w a).symm ▸ abs_sub_abs_le_abs_sub w a))
              (mul_pos ht_pos hη_pos).le
          calc c₁ * t * η = s_d * (t * η * (Δ₀ / 2)) := by dsimp only [c₁]; ring
            _ ≤ |Real.sin w| * Real.sinh |y| :=
                mul_le_mul hsin_lb (h2.trans (real_le_sinh_of_nonneg (abs_nonneg y)))
                  (by positivity) (abs_nonneg _)
        rw [abs_of_neg hneg_prod] at habs_prod
        linarith
    have hζ_im_neg : ζ.im < 0 := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [zero_mul, add_zero] at him_le_neg hpos; linarith
      · have : 0 < c₁ * t * η := mul_pos (mul_pos hc₁_pos ht_pos) hη_pos
        linarith [hE.1]
    have hζ_slit : ζ ∈ isingSlitDomain :=
      mem_isingSlitDomain_of_re_gt_neg_one (by linarith [(abs_le.mp hre_dist).1]) (Or.inl hζ_im_neg)
    refine ⟨hζ_slit, fun ht1 v hv => ?_⟩
    subst ht1
    have hre_lb := (isingGamma_endpoint_re_lb hζ_slit hζ_im_neg (by linarith)).2
    have h8pi : 8 * Real.pi * η ≤ (isingGamma ζ).re := by
      have hsqrt_le : Real.sqrt ‖ζ - 1‖ ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt hnorm_sub1
      have hsqrt_pos : 0 < Real.sqrt ‖ζ - 1‖ :=
        Real.sqrt_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (isingSlitDomain_ne_one hζ_slit)))
      have hnum : c₁ * η ≤ |ζ.im| := by rw [abs_of_neg hζ_im_neg]; linarith [hE.1]
      have h1 : (c₁ * η) / (8 * Real.sqrt (2 * δ)) ≤ |ζ.im| / (8 * Real.sqrt ‖ζ - 1‖) :=
        div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
      have h2 : 8 * Real.pi * η ≤ (c₁ * η) / (8 * Real.sqrt (2 * δ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hrew : 8 * Real.pi * η * (8 * Real.sqrt (2 * δ)) =
            (64 * Real.pi * Real.sqrt (2 * δ)) * η := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hδ_sqrt hη_pos.le
      exact h2.trans (h1.trans hre_lb)
    have hsub_re : (isingGamma ζ - Complex.I * (v : ℂ) * isingContourZ a (1 * η) ψ w).re =
        (isingGamma ζ).re + v * y := by
      dsimp only [isingContourZ, y]
      simp [Complex.mul_re, Complex.mul_im]
    have hvy_ge : -(2 * Real.pi * η) ≤ v * y := by
      have hprod : |v * y| ≤ 2 * Real.pi * η := by
        rw [abs_mul]; exact (mul_le_mul (abs_le.mpr hv) hy_le (abs_nonneg y) zero_le_one).trans (by simp)
      linarith [(abs_le.mp hprod).1]
    have hwa_sq : (w - a) ^ 2 ≤ 4 * Real.pi ^ 2 := by
      have ha_pi : |a| ≤ Real.pi := by linarith [hΔ₀_le C hC, hdC.2, hd_pi]
      have h1 : |w - a| ≤ 2 * Real.pi := (abs_sub w a).trans
        (by linarith [abs_le.mpr hw, ha_pi])
      have h2 : (w - a) ^ 2 ≤ (2 * Real.pi) ^ 2 := by
        rw [← sq_abs (w - a)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith
    have h1c : c * (w - a) ^ 2 ≤ 4 * Real.pi * η := by
      calc c * (w - a) ^ 2 ≤ (η / Real.pi) * (4 * Real.pi ^ 2) :=
            mul_le_mul (min_le_left _ _) hwa_sq (sq_nonneg _) (by positivity)
        _ = 4 * Real.pi * η := by field_simp [Real.pi_ne_zero]
    have hpiη : 0 < Real.pi * η := mul_pos Real.pi_pos hη_pos
    rw [hsub_re]; linarith
  -- Global slit containment for all `E + t * η > 0`
  have hall_slit : ∀ C ∈ Icc C_min C_max, ∀ E ∈ Icc (0 : ℝ) E₀, ∀ a : ℝ, |a| ≤ a_max C + Δ₀ / 4 →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (-Real.pi) Real.pi, E + t * η > 0 →
        (C : ℂ) - Complex.I * (E : ℂ) - Complex.cos (isingContourZ a (t * η) ψ w) ∈ isingSlitDomain := by
    intro C hC E hE a ha t ht w hw hpos
    have hy_le := hy_bound C hC a ha t ht w hw
    by_cases h1 : |w| ≤ d C - δ
    · exact hint_slit C hC w h1 _ (abs_le.mp (hy_le.trans h2πη_int)) E
    · by_cases h2 : d C + δ ≤ |w|
      · exact hext_slit C hC w h2 (abs_le.mpr hw) _ (abs_le.mp (hy_le.trans h2πη_ext)) E
      · exact (hendpoint C hC E hE a ha t ht w hw (abs_le.mpr ⟨by linarith, by linarith⟩) hpos).1
  -- Uniform collar disk radius `r₀ > 0`
  let U_bar := isingCollarBar C_min C_max E₀
  have hU_bar_comp : IsCompact U_bar := isingCollarBar_isCompact hC0 hC_le hC2 hE₀_pos.le
  let S4 : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | q.1.1 ∈ Icc C_min C_max ∧ q.1.2 ∈ Icc 0 E₀ ∧ |q.2.1| ≤ a_max q.1.1 ∧ q.2.2 ∈ Icc (-Real.pi) Real.pi}
  have hS4_comp : IsCompact S4 := by
    have hsub : S4 ⊆ (Icc C_min C_max ×ˢ Icc 0 E₀) ×ˢ (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi) := by
      rintro ⟨⟨C, E⟩, ⟨a, w⟩⟩ ⟨hC, hE, ha, hw⟩
      exact ⟨⟨hC, hE⟩, ⟨abs_le.mp (ha.trans (Real.arccos_le_pi _)), hw⟩⟩
    have hcl : IsClosed S4 :=
      (isClosed_Icc.preimage (continuous_fst.comp continuous_fst)).inter
        ((isClosed_Icc.preimage (continuous_snd.comp continuous_fst)).inter
          ((isClosed_le (continuous_abs.comp (continuous_fst.comp continuous_snd))
            (Real.continuous_arccos.comp ((continuous_fst.comp continuous_fst).div_const 2))).inter
            (isClosed_Icc.preimage (continuous_snd.comp continuous_snd))))
    exact ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hcl hsub
  let ζMap : ((ℝ × ℝ) × (ℝ × ℝ)) → ℂ := fun q =>
    (q.1.1 : ℂ) - Complex.I * (q.1.2 : ℂ) - Complex.cos (isingContourZ q.2.1 η ψ q.2.2)
  have hζMap_cont : Continuous ζMap := by
    have hψc : Continuous ψ := (isingCutoffBump d_max hd_pos hd_pi).continuous
    unfold ζMap isingContourZ isingDispY; fun_prop
  have himg_sub : ζMap '' S4 ⊆ isingSlitDomain := by
    rintro _ ⟨⟨⟨C, E⟩, ⟨a, w⟩⟩, ⟨hC, hE, ha, hw⟩, rfl⟩
    simpa [ζMap, one_mul] using hall_slit C hC E hE a (by linarith) 1 (right_mem_Icc.mpr zero_le_one) w hw
      (by linarith [hE.1])
  obtain ⟨ρ_slit, hρ_slit_pos, hthick⟩ :=
    (hS4_comp.image hζMap_cont).exists_thickening_subset_open isingSlitDomain_isOpen himg_sub
  have hr₀_ex : ∃ r₀ > 0, ∀ s_base ∈ U_bar, ∀ s ∈ Metric.closedBall s_base r₀,
      s ≠ 0 ∧ ‖(s + s⁻¹) - (s_base + s_base⁻¹)‖ < ρ_slit := by
    have hloc : ∀ s₀ : ℂ, ∃ r > 0, s₀ ∈ U_bar →
        ∀ s ∈ Metric.closedBall s₀ (2 * r), s ≠ 0 ∧ ‖(s + s⁻¹) - (s₀ + s₀⁻¹)‖ < ρ_slit / 2 := by
      intro s₀
      by_cases hs₀ : s₀ ∈ U_bar
      · have hs₀_ne : s₀ ≠ 0 := isingCollarBar_ne_zero hs₀
        obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp
          (continuousAt_id.add (continuousAt_inv₀ hs₀_ne)) (ρ_slit / 2) (half_pos hρ_slit_pos)
        refine ⟨min (‖s₀‖ / 4) (r₁ / 4), lt_min (by positivity) (by positivity), fun _ s hs => ?_⟩
        have hdist : dist s s₀ < r₁ :=
          (Metric.mem_closedBall.mp hs).trans_lt (by linarith [min_le_right (‖s₀‖ / 4) (r₁ / 4)])
        have hs_ne : s ≠ 0 := by
          intro h0; subst h0
          have h1 := Metric.mem_closedBall.mp hs; rw [dist_zero_left] at h1
          have : 0 < ‖s₀‖ := norm_pos_iff.mpr hs₀_ne
          linarith [min_le_left (‖s₀‖ / 4) (r₁ / 4)]
        exact ⟨hs_ne, by simpa [dist_eq_norm] using hr₁ hdist⟩
      · exact ⟨1, one_pos, fun h => (hs₀ h).elim⟩
    choose r hr_pos hr_prop using hloc
    obtain ⟨sf, hsf_sub, hsf_cov⟩ := hU_bar_comp.elim_nhds_subcover (fun s₀ => Metric.ball s₀ (r s₀))
      (fun s₀ _ => Metric.ball_mem_nhds s₀ (hr_pos s₀))
    by_cases hsf_ne : sf.Nonempty
    · let r₀ := sf.inf' hsf_ne r
      refine ⟨r₀, (Finset.lt_inf'_iff hsf_ne).mpr fun s₀ _ => hr_pos s₀, fun s_base hs_base s hs => ?_⟩
      have hmem := hsf_cov hs_base; rw [Set.mem_iUnion₂] at hmem
      obtain ⟨s₀, hs₀_sf, hs_base_ball⟩ := hmem
      have hr₀_le : r₀ ≤ r s₀ := Finset.inf'_le r hs₀_sf
      have hs_base_cl : s_base ∈ Metric.closedBall s₀ (2 * r s₀) :=
        Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hs_base_ball).le.trans (by linarith [hr_pos s₀]))
      have hs_cl : s ∈ Metric.closedBall s₀ (2 * r s₀) := Metric.mem_closedBall.mpr
        ((dist_triangle s s_base s₀).trans (by
          linarith [Metric.mem_closedBall.mp hs, Metric.mem_ball.mp hs_base_ball]))
      have h1 := hr_prop s₀ (hsf_sub s₀ hs₀_sf) s_base hs_base_cl
      have h2 := hr_prop s₀ (hsf_sub s₀ hs₀_sf) s hs_cl
      refine ⟨h2.1, ?_⟩
      calc ‖(s + s⁻¹) - (s_base + s_base⁻¹)‖
          = ‖((s + s⁻¹) - (s₀ + s₀⁻¹)) - ((s_base + s_base⁻¹) - (s₀ + s₀⁻¹))‖ := by ring_nf
        _ ≤ ‖(s + s⁻¹) - (s₀ + s₀⁻¹)‖ + ‖(s_base + s_base⁻¹) - (s₀ + s₀⁻¹)‖ := norm_sub_le _ _
        _ < ρ_slit / 2 + ρ_slit / 2 := add_lt_add h2.2 h1.2
        _ = ρ_slit := add_halves _
    · refine ⟨1, one_pos, fun s_base hs_base => ?_⟩
      exfalso; rw [Finset.not_nonempty_iff_eq_empty] at hsf_ne
      have := hsf_cov hs_base; simp [hsf_ne] at this
  obtain ⟨r₀, hr₀_pos, hr₀_prop⟩ := hr₀_ex
  refine ⟨η, hη_pos, E₀, hE₀_pos, c, hc_pos, r₀, hr₀_pos, Δ₀ / 4, by positivity, ?_, ?_, ?_⟩
  · intro s_base hs_base s hs
    obtain ⟨hs_ne, hσ_close⟩ := hr₀_prop s_base hs_base s hs
    refine ⟨hs_ne, fun a ha w hw => ?_⟩
    set C := (s_base + s_base⁻¹).re
    set E := -(s_base + s_base⁻¹).im
    have hσ_eq : s_base + s_base⁻¹ = (C : ℂ) - Complex.I * (E : ℂ) := by apply Complex.ext <;> simp [C, E]
    refine hthick (Metric.mem_thickening_iff.mpr ⟨ζMap ((C, E), (a, w)),
      ⟨((C, E), (a, w)), ⟨hs_base.2.2.2.1, hs_base.2.2.2.2, ha, hw⟩, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hdiff : (s + s⁻¹ - Complex.cos (isingContourZ a η ψ w)) - ζMap ((C, E), (a, w)) =
        (s + s⁻¹) - (s_base + s_base⁻¹) := by dsimp only [ζMap]; rw [← hσ_eq]; ring
    rw [hdiff]; exact hσ_close
  · intro s hs a ha t ht w hw
    set C := (s + s⁻¹).re
    set E := -(s + s⁻¹).im
    have hσ_eq : s + s⁻¹ = (C : ℂ) - Complex.I * (E : ℂ) := by apply Complex.ext <;> simp [C, E]
    rw [hσ_eq]
    exact hall_slit C (Ioo_subset_Icc_self hs.2.2.2.1) E (Ioo_subset_Icc_self hs.2.2.2.2) a ha t ht w hw
      (by linarith [hs.2.2.2.2.1, mul_nonneg ht.1 hη_pos.le])
  · intro s_base hs_base v hv a _ hstat ha_max w hw
    set C := (s_base + s_base⁻¹).re
    set E := -(s_base + s_base⁻¹).im
    have hC : C ∈ Icc C_min C_max := hs_base.2.2.2.1
    have hE : E ∈ Icc 0 E₀ := hs_base.2.2.2.2
    have hσ_eq : s_base + s_base⁻¹ = (C : ℂ) - Complex.I * (E : ℂ) := by apply Complex.ext <;> simp [C, E]
    have hy_le : |isingDispY a η ψ w| ≤ 2 * Real.pi * η := by
      simpa [one_mul] using hy_bound C hC a (by linarith) 1 (right_mem_Icc.mpr zero_le_one) w hw
    by_cases h1 : |w| ≤ d C - δ
    · have hψ1 : ψ w = 1 := isingCutoffBump_eq_one hd_pos hd_pi (by linarith [(hd_range C hC).2])
      set y := isingDispY a η ψ w
      have hy_eq : y = η * (a - w) := by simp [y, isingDispY, hψ1]
      have hy_mem : y ∈ Icc (-ρ_int) ρ_int := abs_le.mp (hy_le.trans h2πη_int)
      have hE_mem : E ∈ Icc (0 : ℝ) ρ_int := ⟨hE.1, hE.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
      have hE_mono := hint_E C hC w h1 y hy_mem E hE_mem
      have htay := hint_tay C hC w h1 y hy_mem
      have hcoerc : κ * η * (w - a) ^ 2 ≤ y * (-Real.sin w / Real.sin (dispersionPhase C w) + v) := by
        rw [hy_eq]
        have hsub_int : uIcc a w ⊆ Icc (-(d C - δ)) (d C - δ) := by
          have ha_in : a ∈ Icc (-(d C - δ)) (d C - δ) := abs_le.mp (by
            have h3 : δ ≤ Δ₀ / 4 := hδ_le_max.trans (min_le_left _ _); linarith [hΔ₀_le C hC])
          exact uIcc_subset_Icc ha_in (abs_le.mp h1)
        refine IsingProp21.linear_phase_coercivity
          (φ' := fun x : ℝ => -Real.sin x / Real.sin (dispersionPhase C x)) hη_pos hstat ?_ ?_ ?_
        · intro x hx
          exact (dispersionPhase_second_hasDerivAt (by linarith [hC.1]) (by linarith [hC.2])
            (by linarith [abs_le.mpr (hsub_int hx)])).continuousAt.continuousWithinAt
        · intro x hx
          have hx_m : x ∈ uIcc a w := Ioo_subset_Icc_self hx
          exact (dispersionPhase_second_hasDerivAt (by linarith [hC.1]) (by linarith [hC.2])
            (by linarith [abs_le.mpr (hsub_int hx_m)])).differentiableAt
        · intro x hx
          have hx_m : x ∈ uIcc a w := Ioo_subset_Icc_self hx
          have hx_in : |x| ≤ d C - δ := abs_le.mpr (hsub_int hx_m)
          rw [(dispersionPhase_second_hasDerivAt (by linarith [hC.1]) (by linarith [hC.2])
            (by linarith)).deriv]
          exact hint_conc C hC x hx_in
      have hM2_y : M₂ * y ^ 2 ≤ (κ * η / 2) * (w - a) ^ 2 := by
        rw [hy_eq, mul_pow, show (a - w) ^ 2 = (w - a) ^ 2 by ring]
        have h1m : M₂ * η ≤ κ / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M₂)).mp hη_M2; linarith
        have hfac : 0 ≤ η * (w - a) ^ 2 := mul_nonneg hη_pos.le (sq_nonneg _)
        nlinarith
      have hfull_re : (isingDisp s_base (isingContourZ a η ψ w) -
          Complex.I * (v : ℂ) * isingContourZ a η ψ w).re =
          (isingGamma ((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ)))).re +
            v * y := by
        unfold isingDisp isingContourZ; rw [hσ_eq]; simp [y, Complex.mul_re, Complex.mul_im]
      have hc_le2 : c ≤ κ * η / 2 := (min_le_right _ _).trans (min_le_left _ _)
      rw [hfull_re]; nlinarith [sq_nonneg (w - a)]
    · by_cases h2 : d C + δ ≤ |w|
      · set y := isingDispY a η ψ w
        have hgam_lb := hext_re C hC w h2 (abs_le.mpr hw) y (abs_le.mp (hy_le.trans h2πη_ext))
          E ⟨hE.1, hE.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
        have hvy_ge : -(c_ext / 4) ≤ v * y := by
          have hprod : |v * y| ≤ 2 * Real.pi * η := by
            rw [abs_mul]; exact (mul_le_mul (abs_le.mpr hv) hy_le (abs_nonneg y) zero_le_one).trans (by simp)
          linarith [(abs_le.mp hprod).1, h2πη_cext]
        have hfull_re : (isingDisp s_base (isingContourZ a η ψ w) -
            Complex.I * (v : ℂ) * isingContourZ a η ψ w).re =
            (isingGamma ((C : ℂ) - Complex.I * (E : ℂ) - Complex.cos ((w : ℂ) + Complex.I * (y : ℂ)))).re +
              v * y := by
          unfold isingDisp isingContourZ; rw [hσ_eq]; simp [y, Complex.mul_re, Complex.mul_im]
        have hwa_sq : (w - a) ^ 2 ≤ 4 * Real.pi ^ 2 := by
          have h1s : |w - a| ≤ 2 * Real.pi := (abs_sub w a).trans
            (by linarith [abs_le.mpr hw, ha_max.trans (Real.arccos_le_pi _)])
          have h2s : (w - a) ^ 2 ≤ (2 * Real.pi) ^ 2 := by
            rw [← sq_abs (w - a)]
            exact pow_le_pow_left₀ (abs_nonneg _) h1s 2
          nlinarith
        have h1c : c * (w - a) ^ 2 ≤ c_ext / 4 := by
          calc c * (w - a) ^ 2 ≤ (c_ext / (16 * Real.pi ^ 2)) * (4 * Real.pi ^ 2) :=
                mul_le_mul ((min_le_right _ _).trans (min_le_right _ _)) hwa_sq (sq_nonneg _) (by positivity)
            _ = c_ext / 4 := by field_simp [Real.pi_ne_zero]; ring
        rw [hfull_re]; linarith
      · have hres := (hendpoint C hC E hE a (by linarith) 1 (right_mem_Icc.mpr zero_le_one) w hw
          (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith [hE.1])).2 rfl v hv
        simpa [isingDisp, hσ_eq, one_mul] using hres

/-- Derivative `z'(w) = 1 + i η ((a - w) ψ'(w) - ψ(w))` of the deformed contour `isingContourZ`. -/
@[expose] noncomputable def isingContourZDeriv (a η : ℝ) (ψ : ℝ → ℝ) (w : ℝ) : ℂ :=
  (1 : ℂ) + Complex.I * ((η * ((a - w) * deriv ψ w - ψ w) : ℝ) : ℂ)

private lemma isingDispY_hasDerivAt {d_max : ℝ} (hd_pos : 0 < d_max) (hd_pi : d_max < Real.pi)
    (a η w : ℝ) :
    HasDerivAt (isingDispY a η (isingCutoffBump d_max hd_pos hd_pi))
      (η * ((a - w) * deriv (isingCutoffBump d_max hd_pos hd_pi) w -
        isingCutoffBump d_max hd_pos hd_pi w)) w := by
  let ψ := isingCutoffBump d_max hd_pos hd_pi
  have hψd : Differentiable ℝ ψ := (ψ.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
  have h1 : HasDerivAt (fun x : ℝ => η * (a - x)) (-η) w := by
    simpa using ((hasDerivAt_const w a).sub (hasDerivAt_id w)).const_mul η
  have h2 := h1.mul (hψd w).hasDerivAt
  refine h2.congr_deriv ?_; ring

private lemma isingContourZ_hasDerivAt {d_max : ℝ} (hd_pos : 0 < d_max) (hd_pi : d_max < Real.pi)
    (a η w : ℝ) :
    HasDerivAt (isingContourZ a η (isingCutoffBump d_max hd_pos hd_pi))
      (isingContourZDeriv a η (isingCutoffBump d_max hd_pos hd_pi) w) w := by
  unfold isingContourZ isingContourZDeriv
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) w := by simpa using (hasDerivAt_id w).ofReal_comp
  have h2 := ((isingDispY_hasDerivAt hd_pos hd_pi a η w).ofReal_comp).const_mul Complex.I
  exact h1.add h2

private lemma isingDispYDeriv_continuous {d_max : ℝ} (hd_pos : 0 < d_max) (hd_pi : d_max < Real.pi)
    (a η : ℝ) :
    Continuous (fun w : ℝ =>
      η * ((a - w) * deriv (isingCutoffBump d_max hd_pos hd_pi) w -
        isingCutoffBump d_max hd_pos hd_pi w)) := by
  have h1 : Continuous (isingCutoffBump d_max hd_pos hd_pi) :=
    (isingCutoffBump d_max hd_pos hd_pi).continuous
  have h2 : Continuous (deriv (isingCutoffBump d_max hd_pos hd_pi)) :=
    ((isingCutoffBump d_max hd_pos hd_pi).contDiff (n := (1 : ℕ∞))).continuous_deriv (by simp)
  exact continuous_const.mul (((continuous_const.sub continuous_id).mul h2).sub h1)

private lemma isingContourZDeriv_continuous {d_max : ℝ} (hd_pos : 0 < d_max) (hd_pi : d_max < Real.pi)
    (a η : ℝ) :
    Continuous (isingContourZDeriv a η (isingCutoffBump d_max hd_pos hd_pi)) := by
  unfold isingContourZDeriv
  exact continuous_const.add
    (continuous_const.mul (Complex.continuous_ofReal.comp (isingDispYDeriv_continuous hd_pos hd_pi a η)))

private def collarTotSet (C_min C_max E₀ r₀ : ℝ) : Set ((ℂ × ℂ) × (ℝ × ℝ)) :=
  {q | q.1.1 ∈ isingCollarBar C_min C_max E₀ ∧ q.1.2 ∈ Metric.closedBall q.1.1 r₀ ∧
    |q.2.1| ≤ Real.arccos ((q.1.1 + q.1.1⁻¹).re / 2) ∧ q.2.2 ∈ Icc (-Real.pi) Real.pi}

private lemma collar_compact_P_tot {C_min C_max E₀ r₀ : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2)
    (hE₀_pos : 0 < E₀) :
    IsCompact (collarTotSet C_min C_max E₀ r₀) := by
  let U_bar := isingCollarBar C_min C_max E₀
  have hU_bar_comp : IsCompact U_bar := isingCollarBar_isCompact hC0 hC_le hC2 hE₀_pos.le
  let Box := (U_bar ×ˢ Metric.closedBall (0 : ℂ) (1 + r₀)) ×ˢ
    (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi)
  have hBox_comp : IsCompact Box :=
    (hU_bar_comp.prod (isCompact_closedBall 0 (1 + r₀))).prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : collarTotSet C_min C_max E₀ r₀ ⊆ Box := by
    rintro ⟨⟨sb, s⟩, ⟨a, w⟩⟩ ⟨hsb, hs, ha, hw⟩
    refine ⟨⟨hsb, ?_⟩, ⟨abs_le.mp (ha.trans (Real.arccos_le_pi _)), hw⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖s‖ = ‖(s - sb) + sb‖ := by ring_nf
      _ ≤ ‖s - sb‖ + ‖sb‖ := norm_add_le _ _
      _ ≤ r₀ + 1 := add_le_add (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hs) hsb.2.2.1
      _ = 1 + r₀ := add_comm _ _
  have hcl1 : IsClosed {q : (ℂ × ℂ) × (ℝ × ℝ) | q.1.1 ∈ U_bar} :=
    hU_bar_comp.isClosed.preimage (continuous_fst.comp continuous_fst)
  have hcl2 : IsClosed {q : (ℂ × ℂ) × (ℝ × ℝ) | dist q.1.2 q.1.1 ≤ r₀} :=
    isClosed_le (continuous_dist.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_fst))) continuous_const
  have hcont_amax : ContinuousOn (fun q : (ℂ × ℂ) × (ℝ × ℝ) =>
      Real.arccos ((q.1.1 + q.1.1⁻¹).re / 2)) {q | q.1.1 ∈ U_bar} :=
    Real.continuous_arccos.comp_continuousOn
      ((Complex.continuous_re.comp_continuousOn
        ((continuous_fst.comp continuous_fst).continuousOn.add
          ((continuous_fst.comp continuous_fst).continuousOn.inv₀
            fun q hq => isingCollarBar_ne_zero hq))).div_const 2)
  have hcl3 : IsClosed ({q : (ℂ × ℂ) × (ℝ × ℝ) | q.1.1 ∈ U_bar} ∩
      {q | |q.2.1| ≤ Real.arccos ((q.1.1 + q.1.1⁻¹).re / 2)}) := by
    have hdiff : ContinuousOn (fun q : (ℂ × ℂ) × (ℝ × ℝ) =>
        Real.arccos ((q.1.1 + q.1.1⁻¹).re / 2) - |q.2.1|) {q | q.1.1 ∈ U_bar} :=
      hcont_amax.sub (continuous_abs.comp (continuous_fst.comp continuous_snd)).continuousOn
    convert hdiff.preimage_isClosed_of_isClosed hcl1 (isClosed_Ici (a := (0 : ℝ))) using 1
    ext q; simp
  have hcl4 : IsClosed {q : (ℂ × ℂ) × (ℝ × ℝ) | q.2.2 ∈ Icc (-Real.pi) Real.pi} :=
    isClosed_Icc.preimage (continuous_snd.comp continuous_snd)
  have hP_eq : collarTotSet C_min C_max E₀ r₀ =
      ({q | q.1.1 ∈ U_bar} ∩ {q | |q.2.1| ≤ Real.arccos ((q.1.1 + q.1.1⁻¹).re / 2)}) ∩
      ({q | dist q.1.2 q.1.1 ≤ r₀} ∩ {q | q.2.2 ∈ Icc (-Real.pi) Real.pi}) := by
    ext q; simp only [collarTotSet, U_bar, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall]; tauto
  rw [hP_eq] at hsub ⊢
  exact hBox_comp.of_isClosed_subset (hcl3.inter (hcl2.inter hcl4)) hsub

/-- Modular Helper C1: Uniform compactness bounds `(C_1, C_J, C_d, c_d, L_γ)` on `collarTotSet`. -/
private lemma collar_compact_tot_bounds {C_min C_max E₀ η r₀ : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2)
    (hE₀_pos : 0 < E₀) (hr₀_pos : 0 < r₀)
    {d_max : ℝ} (hd_pos : 0 < d_max) (hd_pi : d_max < Real.pi)
    (hslit_ball : ∀ s_base ∈ isingCollarBar C_min C_max E₀, ∀ s ∈ Metric.closedBall s_base r₀,
      s ≠ 0 ∧ ∀ a : ℝ, |a| ≤ Real.arccos ((s_base + s_base⁻¹).re / 2) →
        ∀ w ∈ Icc (-Real.pi) Real.pi,
          s + s⁻¹ - Complex.cos (isingContourZ a η (isingCutoffBump d_max hd_pos hd_pi) w) ∈
            isingSlitDomain) :
    let ψ : ℝ → ℝ := isingCutoffBump d_max hd_pos hd_pi
    ∃ C_1 ≥ 0, ∃ C_J ≥ 0, ∃ C_d ≥ 0, ∃ c_d > 0, ∃ L_γ ≥ 0,
      (∀ a ∈ Icc (-Real.pi) Real.pi, ∀ w ∈ Icc (-Real.pi) Real.pi,
        ‖isingContourZDeriv a η ψ w‖ ≤ C_J) ∧
      (∀ s_base ∈ isingCollarBar C_min C_max E₀, ∀ s ∈ Metric.closedBall s_base r₀,
        ∀ a : ℝ, |a| ≤ Real.arccos ((s_base + s_base⁻¹).re / 2) →
          ∀ w ∈ Icc (-Real.pi) Real.pi,
            ‖(2 * Real.pi * Complex.sinh (isingDisp s (isingContourZ a η ψ w)))⁻¹‖ ≤ C_1 ∧
            ‖isingBorderEntry (isingContourZ a η ψ w) (isingDisp s (isingContourZ a η ψ w))‖ ≤ C_d ∧
            c_d ≤ ‖isingBorderEntry (isingContourZ a η ψ w) (isingDisp s (isingContourZ a η ψ w))‖ ∧
            ‖isingDisp s (isingContourZ a η ψ w) - isingDisp s_base (isingContourZ a η ψ w)‖ ≤
              L_γ * ‖s - s_base‖) := by
  intro ψ
  have hψ_cont : Continuous ψ := (isingCutoffBump d_max hd_pos hd_pi).continuous
  have hψ'_cont : Continuous (deriv ψ) :=
    ((isingCutoffBump d_max hd_pos hd_pi).contDiff (n := (1 : ℕ∞))).continuous_deriv (by simp)
  have hz_cont : Continuous (fun p : ℝ × ℝ => isingContourZ p.1 η ψ p.2) := by
    unfold isingContourZ isingDispY
    exact (Complex.continuous_ofReal.comp continuous_snd).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_fst.sub continuous_snd)).mul (hψ_cont.comp continuous_snd))))
  have hz'_cont : Continuous (fun p : ℝ × ℝ => isingContourZDeriv p.1 η ψ p.2) := by
    unfold isingContourZDeriv
    exact continuous_const.add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (((continuous_fst.sub continuous_snd).mul
          (hψ'_cont.comp continuous_snd)).sub (hψ_cont.comp continuous_snd)))))
  obtain ⟨CJ_raw, hCJ_raw⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi)).exists_bound_of_continuousOn
      hz'_cont.continuousOn
  set C_J : ℝ := max 0 CJ_raw
  let P_tot := collarTotSet C_min C_max E₀ r₀
  have hP_tot_comp : IsCompact P_tot := collar_compact_P_tot (r₀ := r₀) hC0 hC_le hC2 hE₀_pos
  have hdisp_cont_tot : ContinuousOn (fun q : (ℂ × ℂ) × (ℝ × ℝ) =>
      isingDisp q.1.2 (isingContourZ q.2.1 η ψ q.2.2)) P_tot := by
    refine differentiableOn_isingGamma.continuousOn.comp ?_ fun q hq =>
      (hslit_ball q.1.1 hq.1 q.1.2 hq.2.1).2 q.2.1 hq.2.2.1 q.2.2 hq.2.2.2
    have h1 : ContinuousOn (fun q : (ℂ × ℂ) × (ℝ × ℝ) => q.1.2 + q.1.2⁻¹) P_tot :=
      (continuous_snd.comp continuous_fst).continuousOn.add
        ((continuous_snd.comp continuous_fst).continuousOn.inv₀ fun q hq =>
          (hslit_ball q.1.1 hq.1 q.1.2 hq.2.1).1)
    exact h1.sub (Complex.continuous_cos.comp (hz_cont.comp continuous_snd)).continuousOn
  have hf1_cont : ContinuousOn (fun q : (ℂ × ℂ) × (ℝ × ℝ) =>
      (2 * Real.pi * Complex.sinh (isingDisp q.1.2 (isingContourZ q.2.1 η ψ q.2.2)))⁻¹) P_tot :=
    (continuousOn_const.mul (Complex.continuous_sinh.comp_continuousOn hdisp_cont_tot)).inv₀ fun q hq =>
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (sinh_isingGamma_ne_zero ((hslit_ball q.1.1 hq.1 q.1.2 hq.2.1).2 q.2.1 hq.2.2.1 q.2.2 hq.2.2.2))
  obtain ⟨C1_raw, hC1_raw⟩ := hP_tot_comp.exists_bound_of_continuousOn hf1_cont
  set C_1 : ℝ := max 0 C1_raw
  have hbord_cont : ContinuousOn (fun q : (ℂ × ℂ) × (ℝ × ℝ) =>
      isingBorderEntry (isingContourZ q.2.1 η ψ q.2.2)
        (isingDisp q.1.2 (isingContourZ q.2.1 η ψ q.2.2))) P_tot := by
    unfold isingBorderEntry
    exact Complex.continuous_exp.comp_continuousOn
      (((continuousOn_const.mul (hz_cont.comp continuous_snd).continuousOn).sub hdisp_cont_tot).div_const 2)
  obtain ⟨Cd_raw, hCd_raw⟩ := hP_tot_comp.exists_bound_of_continuousOn hbord_cont
  set C_d : ℝ := max 0 Cd_raw
  have hcd_ex : ∃ c_d > 0, ∀ q ∈ P_tot,
      c_d ≤ ‖isingBorderEntry (isingContourZ q.2.1 η ψ q.2.2)
        (isingDisp q.1.2 (isingContourZ q.2.1 η ψ q.2.2))‖ := by
    by_cases hne : P_tot.Nonempty
    · obtain ⟨q₀, hq₀, hq₀_min⟩ := hP_tot_comp.exists_isMinOn hne (continuous_norm.comp_continuousOn hbord_cont)
      exact ⟨_, norm_pos_iff.mpr (Complex.exp_ne_zero _), fun q hq => hq₀_min hq⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun q hq => by simp [hne] at hq⟩
  obtain ⟨c_d, hcd_pos, hcd_lb⟩ := hcd_ex
  have hγ'_cont : ContinuousOn (fun q : (ℂ × ℂ) × (ℝ × ℝ) =>
      (1 - (q.1.2 ^ 2)⁻¹) / Complex.sinh (isingDisp q.1.2 (isingContourZ q.2.1 η ψ q.2.2))) P_tot := by
    have hnum : ContinuousOn (fun q : (ℂ × ℂ) × (ℝ × ℝ) => 1 - (q.1.2 ^ 2)⁻¹) P_tot :=
      continuousOn_const.sub (((continuous_snd.comp continuous_fst).pow 2).continuousOn.inv₀
        fun q hq => pow_ne_zero 2 (hslit_ball q.1.1 hq.1 q.1.2 hq.2.1).1)
    exact hnum.div (Complex.continuous_sinh.comp_continuousOn hdisp_cont_tot) fun q hq =>
      sinh_isingGamma_ne_zero ((hslit_ball q.1.1 hq.1 q.1.2 hq.2.1).2 q.2.1 hq.2.2.1 q.2.2 hq.2.2.2)
  obtain ⟨Lγ_raw, hLγ_raw⟩ := hP_tot_comp.exists_bound_of_continuousOn hγ'_cont
  set L_γ : ℝ := max 0 Lγ_raw
  refine ⟨C_1, le_max_left _ _, C_J, le_max_left _ _, C_d, le_max_left _ _,
    c_d, hcd_pos, L_γ, le_max_left _ _, ?_, ?_⟩
  · intro a ha w hw
    exact (hCJ_raw (a, w) ⟨ha, hw⟩).trans (le_max_right _ _)
  · intro sb hsb s hs a ha w hw
    have hq : ((sb, s), (a, w)) ∈ P_tot := ⟨hsb, hs, ha, hw⟩
    refine ⟨(hC1_raw _ hq).trans (le_max_right _ _),
      (hCd_raw _ hq).trans (le_max_right _ _), hcd_lb _ hq, ?_⟩
    have hderiv : ∀ u ∈ Metric.closedBall sb r₀,
        HasDerivAt (fun t : ℂ => isingDisp t (isingContourZ a η ψ w))
          ((1 - (u ^ 2)⁻¹) / Complex.sinh (isingDisp u (isingContourZ a η ψ w))) u := by
      intro u hu
      have hu_slit := hslit_ball sb hsb u hu
      have h1 : HasDerivAt (fun t : ℂ => t + t⁻¹ - Complex.cos (isingContourZ a η ψ w))
          (1 - (u ^ 2)⁻¹) u := by
        simpa [sub_eq_add_neg] using
          ((hasDerivAt_id u).add (hasDerivAt_inv hu_slit.1)).sub_const (Complex.cos (isingContourZ a η ψ w))
      refine ((hasDerivAt_isingGamma (hu_slit.2 a ha w hw)).comp u h1).congr_deriv ?_
      unfold isingDisp; ring
    have hbd : ∀ u ∈ Metric.closedBall sb r₀,
        ‖(1 - (u ^ 2)⁻¹) / Complex.sinh (isingDisp u (isingContourZ a η ψ w))‖ ≤ L_γ := fun u hu =>
      (hLγ_raw ((sb, u), (a, w)) ⟨hsb, hu, ha, hw⟩).trans (le_max_right _ _)
    exact (convex_closedBall sb r₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hderiv u hu).hasDerivWithinAt) hbd (Metric.mem_closedBall_self hr₀_pos.le) hs

/-- Modular Helper C2: Uniform pair compactness bounds `(C_H, c_den)` via compact images
`K_slit ⊆ isingSlitDomain` and `K_z ⊆ ℂ` (reduces 5D nested tuples to plain `ℂ × ℂ`). -/
private lemma collar_compact_pair_bounds {C_min C_max E₀ η r₀ : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2)
    (hE₀_pos : 0 < E₀)
    (ψ : ℝ → ℝ) (hψ_cont : Continuous ψ)
    (hslit_ball : ∀ s_base ∈ isingCollarBar C_min C_max E₀, ∀ s ∈ Metric.closedBall s_base r₀,
      s ≠ 0 ∧ ∀ a : ℝ, |a| ≤ Real.arccos ((s_base + s_base⁻¹).re / 2) →
        ∀ w ∈ Icc (-Real.pi) Real.pi,
          s + s⁻¹ - Complex.cos (isingContourZ a η ψ w) ∈ isingSlitDomain) :
    ∃ C_H ≥ 0, ∃ c_den > 0,
      ∀ s_base ∈ isingCollarBar C_min C_max E₀, ∀ s ∈ Metric.closedBall s_base r₀,
        ∀ a : ℝ, |a| ≤ Real.arccos ((s_base + s_base⁻¹).re / 2) →
          ∀ w₁ ∈ Icc (-Real.pi) Real.pi, ∀ w₂ ∈ Icc (-Real.pi) Real.pi,
            ‖isingPairKernel (isingContourZ a η ψ w₁) (isingContourZ a η ψ w₂)
              (isingDisp s (isingContourZ a η ψ w₁)) (isingDisp s (isingContourZ a η ψ w₂))‖ ≤ C_H ∧
            c_den ≤ ‖Complex.sinh ((isingDisp s (isingContourZ a η ψ w₁) +
              isingDisp s (isingContourZ a η ψ w₂)) / 2)‖ := by
  have hz_cont : Continuous (fun p : ℝ × ℝ => isingContourZ p.1 η ψ p.2) := by
    unfold isingContourZ isingDispY
    exact (Complex.continuous_ofReal.comp continuous_snd).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_fst.sub continuous_snd)).mul (hψ_cont.comp continuous_snd))))
  -- Step 1: Compact image `K_z ⊆ ℂ` of contour points `isingContourZ a η ψ w`.
  let K_z : Set ℂ := (fun p : ℝ × ℝ => isingContourZ p.1 η ψ p.2) ''
    (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi)
  have hKz_comp : IsCompact K_z := (isCompact_Icc.prod isCompact_Icc).image hz_cont
  have hsin_cont : Continuous (fun p : ℂ × ℂ => Complex.sin ((p.1 - p.2) / 2)) :=
    Complex.continuous_sin.comp ((continuous_fst.sub continuous_snd).div_const 2)
  obtain ⟨Csin_raw, hCsin_raw⟩ := (hKz_comp.prod hKz_comp).exists_bound_of_continuousOn hsin_cont.continuousOn
  set C_sin : ℝ := max 0 Csin_raw
  -- Step 2: Compact image `K_slit ⊆ isingSlitDomain` of dispersion arguments `s + s⁻¹ - cos(z)`.
  let S_tot := collarTotSet C_min C_max E₀ r₀
  have hS_tot_comp : IsCompact S_tot := collar_compact_P_tot (r₀ := r₀) hC0 hC_le hC2 hE₀_pos
  let f_arg : (ℂ × ℂ) × (ℝ × ℝ) → ℂ := fun p =>
    p.1.2 + p.1.2⁻¹ - Complex.cos (isingContourZ p.2.1 η ψ p.2.2)
  have hf_arg_cont : ContinuousOn f_arg S_tot := by
    have h1 : ContinuousOn (fun p : (ℂ × ℂ) × (ℝ × ℝ) => p.1.2 + p.1.2⁻¹) S_tot :=
      (continuous_snd.comp continuous_fst).continuousOn.add
        ((continuous_snd.comp continuous_fst).continuousOn.inv₀ fun p hp =>
          (hslit_ball p.1.1 hp.1 p.1.2 hp.2.1).1)
    exact h1.sub (Complex.continuous_cos.comp (hz_cont.comp continuous_snd)).continuousOn
  let K_slit : Set ℂ := f_arg '' S_tot
  have hKslit_comp : IsCompact K_slit := hS_tot_comp.image_of_continuousOn hf_arg_cont
  have hKslit_sub : K_slit ⊆ isingSlitDomain := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hslit_ball p.1.1 hp.1 p.1.2 hp.2.1).2 p.2.1 hp.2.2.1 p.2.2 hp.2.2.2
  have hden_cont : ContinuousOn (fun u : ℂ × ℂ => Complex.sinh ((isingGamma u.1 + isingGamma u.2) / 2))
      (K_slit ×ˢ K_slit) := by
    have hg1 : ContinuousOn (fun u : ℂ × ℂ => isingGamma u.1) (K_slit ×ˢ K_slit) :=
      differentiableOn_isingGamma.continuousOn.comp continuous_fst.continuousOn (fun u hu => hKslit_sub hu.1)
    have hg2 : ContinuousOn (fun u : ℂ × ℂ => isingGamma u.2) (K_slit ×ˢ K_slit) :=
      differentiableOn_isingGamma.continuousOn.comp continuous_snd.continuousOn (fun u hu => hKslit_sub hu.2)
    exact Complex.continuous_sinh.comp_continuousOn ((hg1.add hg2).div_const 2)
  have hden_ne : ∀ u ∈ K_slit ×ˢ K_slit,
      Complex.sinh ((isingGamma u.1 + isingGamma u.2) / 2) ≠ 0 := fun u hu =>
    ising_pair_sinh_ne_zero_on_slitDomain (hKslit_sub hu.1) (hKslit_sub hu.2)
  have hcden_ex : ∃ c_den > 0, ∀ u ∈ K_slit ×ˢ K_slit,
      c_den ≤ ‖Complex.sinh ((isingGamma u.1 + isingGamma u.2) / 2)‖ := by
    by_cases hne : (K_slit ×ˢ K_slit).Nonempty
    · obtain ⟨u₀, hu₀, hu₀_min⟩ :=
        (hKslit_comp.prod hKslit_comp).exists_isMinOn hne (continuous_norm.comp_continuousOn hden_cont)
      exact ⟨_, norm_pos_iff.mpr (hden_ne u₀ hu₀), fun u hu => hu₀_min hu⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun u hu => by simp [hne] at hu⟩
  obtain ⟨c_den, hcden_pos, hcden_lb⟩ := hcden_ex
  refine ⟨C_sin / c_den, div_nonneg (le_max_left _ _) hcden_pos.le, c_den, hcden_pos,
    fun sb hsb s hs a ha w₁ hw₁ w₂ hw₂ => ?_⟩
  have ha_pi : a ∈ Icc (-Real.pi) Real.pi := abs_le.mp (ha.trans (Real.arccos_le_pi _))
  have hz1_mem : isingContourZ a η ψ w₁ ∈ K_z := ⟨(a, w₁), ⟨ha_pi, hw₁⟩, rfl⟩
  have hz2_mem : isingContourZ a η ψ w₂ ∈ K_z := ⟨(a, w₂), ⟨ha_pi, hw₂⟩, rfl⟩
  have hu1_mem : s + s⁻¹ - Complex.cos (isingContourZ a η ψ w₁) ∈ K_slit :=
    ⟨((sb, s), (a, w₁)), ⟨hsb, hs, ha, hw₁⟩, rfl⟩
  have hu2_mem : s + s⁻¹ - Complex.cos (isingContourZ a η ψ w₂) ∈ K_slit :=
    ⟨((sb, s), (a, w₂)), ⟨hsb, hs, ha, hw₂⟩, rfl⟩
  have hden_ge : c_den ≤ ‖Complex.sinh ((isingDisp s (isingContourZ a η ψ w₁) +
      isingDisp s (isingContourZ a η ψ w₂)) / 2)‖ :=
    hcden_lb (_, _) ⟨hu1_mem, hu2_mem⟩
  have hsin_le : ‖Complex.sin ((isingContourZ a η ψ w₁ - isingContourZ a η ψ w₂) / 2)‖ ≤ C_sin :=
    (hCsin_raw (_, _) ⟨hz1_mem, hz2_mem⟩).trans (le_max_right _ _)
  refine ⟨?_, hden_ge⟩
  unfold isingPairKernel
  rw [norm_div]
  exact div_le_div₀ (le_max_left _ _) hsin_le hcden_pos hden_ge

/-- Modular Helper D: Analytic-continuation identity on `closedBall s_base r₀` showing the global
zero-centered contour integral `F_0` equals the stationary-angle contour integral `F_a` for every
`s_base ∈ isingCollarBar C_min C_max E₀` and every `|a| ≤ arccos((s_base + s_base⁻¹).re / 2)`. -/
private lemma collar_zeroContour_eq_stationary {C_min' C_max' C_min C_max E₀' η r₀ δ_a : ℝ}
    (hC1 : C_min' < C_min) (hC2 : C_max < C_max') (hE₀'_pos : 0 < E₀')
    (hr₀_pos : 0 < r₀) (hδa_pos : 0 < δ_a)
    {d_max : ℝ} (hd_pos : 0 < d_max) (hd_pi : d_max < Real.pi)
    (hslit_ball : ∀ s_base ∈ isingCollarBar C_min' C_max' E₀', ∀ s ∈ Metric.closedBall s_base r₀,
      s ≠ 0 ∧ ∀ a : ℝ, |a| ≤ Real.arccos ((s_base + s_base⁻¹).re / 2) →
        ∀ w ∈ Icc (-Real.pi) Real.pi,
          s + s⁻¹ - Complex.cos (isingContourZ a η (isingCutoffBump d_max hd_pos hd_pi) w) ∈
            isingSlitDomain)
    (hslit_open : ∀ s ∈ isingCollarOpen C_min' C_max' E₀',
      ∀ a : ℝ, |a| ≤ Real.arccos ((s + s⁻¹).re / 2) + δ_a →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (-Real.pi) Real.pi,
          s + s⁻¹ - Complex.cos (isingContourZ a (t * η) (isingCutoffBump d_max hd_pos hd_pi) w) ∈
            isingSlitDomain)
    (n : ℕ) (M : ℤ) (N : ℕ)
    {s_base : ℂ} (hsb : s_base ∈ isingCollarBar C_min C_max (E₀' / 2))
    {a : ℝ} (ha : |a| ≤ Real.arccos ((s_base + s_base⁻¹).re / 2)) :
    let ψ : ℝ → ℝ := isingCutoffBump d_max hd_pos hd_pi
    ∀ s ∈ Metric.closedBall s_base r₀,
      isingSiteIntegralOnContour n M N (isingContourZ 0 η ψ) (isingContourZDeriv 0 η ψ) s =
        isingSiteIntegralOnContour n M N (isingContourZ a η ψ) (isingContourZDeriv a η ψ) s := by
  intro ψ
  have hsb' : s_base ∈ isingCollarBar C_min' C_max' E₀' :=
    ⟨hsb.1, hsb.2.1, hsb.2.2.1, ⟨by linarith [hsb.2.2.2.1.1], by linarith [hsb.2.2.2.1.2]⟩,
      ⟨hsb.2.2.2.2.1, by linarith [hsb.2.2.2.2.2]⟩⟩
  have hF0_dc : DiffContOnCl ℂ (isingSiteIntegralOnContour n M N (isingContourZ 0 η ψ)
      (isingContourZDeriv 0 η ψ)) (Metric.ball s_base r₀) := by
    refine isingSiteIntegralOnContour_diffContOnCl n M N hr₀_pos
      (fun w _ => (isingContourZ_hasDerivAt hd_pos hd_pi 0 η w).continuousAt.continuousWithinAt)
      (isingContourZDeriv_continuous hd_pos hd_pi 0 η).continuousOn
      (fun s hs => (hslit_ball s_base hsb' s hs).1)
      (fun s hs w hw => (hslit_ball s_base hsb' s hs).2 0
        (by rw [abs_zero]; exact Real.arccos_nonneg _) w hw)
  have hFa_dc : DiffContOnCl ℂ (isingSiteIntegralOnContour n M N (isingContourZ a η ψ)
      (isingContourZDeriv a η ψ)) (Metric.ball s_base r₀) := by
    refine isingSiteIntegralOnContour_diffContOnCl n M N hr₀_pos
      (fun w _ => (isingContourZ_hasDerivAt hd_pos hd_pi a η w).continuousAt.continuousWithinAt)
      (isingContourZDeriv_continuous hd_pos hd_pi a η).continuousOn
      (fun s hs => (hslit_ball s_base hsb' s hs).1)
      (fun s hs w hw => (hslit_ball s_base hsb' s hs).2 a ha w hw)
  -- Find an inward ray point `s_λ = (1 - λ) * s_base ∈ ball s_base r₀ ∩ isingCollarOpen C_min' C_max' E₀'`
  -- where `|a| < arccos((s_λ + s_λ⁻¹).re / 2) + δ_a`
  have hsb_ne : s_base ≠ 0 := isingCollarBar_ne_zero hsb'
  let ray : ℝ → ℂ := fun lam => ((1 - lam : ℝ) : ℂ) * s_base
  have hray_cont : Continuous ray := by unfold ray; fun_prop
  have hray0 : ray 0 = s_base := by simp [ray]
  have hσ_cont : ContinuousAt (fun lam : ℝ => ray lam + (ray lam)⁻¹) 0 := by
    refine hray_cont.continuousAt.add (hray_cont.continuousAt.inv₀ ?_)
    rw [hray0]; exact hsb_ne
  have hev_ball : ∀ᶠ lam in 𝓝 (0 : ℝ), ray lam ∈ Metric.ball s_base r₀ :=
    hray_cont.continuousAt.eventually (by rw [hray0]; exact Metric.ball_mem_nhds s_base hr₀_pos)
  have hev_C : ∀ᶠ lam in 𝓝 (0 : ℝ), (ray lam + (ray lam)⁻¹).re ∈ Ioo C_min' C_max' :=
    (Complex.continuous_re.continuousAt.comp hσ_cont).eventually (by
      change Ioo C_min' C_max' ∈ 𝓝 ((ray 0 + (ray 0)⁻¹).re)
      rw [hray0]; exact Ioo_mem_nhds (by linarith [hsb.2.2.2.1.1]) (by linarith [hsb.2.2.2.1.2]))
  have hev_E : ∀ᶠ lam in 𝓝 (0 : ℝ), -(ray lam + (ray lam)⁻¹).im < E₀' :=
    ((Complex.continuous_im.continuousAt.comp hσ_cont).neg).eventually (by
      change Iio E₀' ∈ 𝓝 (-(ray 0 + (ray 0)⁻¹).im)
      rw [hray0]; exact Iio_mem_nhds (by linarith [hsb.2.2.2.2.2]))
  have hev_a : ∀ᶠ lam in 𝓝 (0 : ℝ),
      |a| < Real.arccos ((ray lam + (ray lam)⁻¹).re / 2) + δ_a :=
    (((Real.continuous_arccos.continuousAt.comp
      ((Complex.continuous_re.continuousAt.comp hσ_cont).div_const 2)).add continuousAt_const)).eventually
      (by
        change Ioi |a| ∈ 𝓝 (Real.arccos ((ray 0 + (ray 0)⁻¹).re / 2) + δ_a)
        rw [hray0]; exact Ioi_mem_nhds (by linarith))
  have hev_all := (((hev_ball.and hev_C).and hev_E).and hev_a).and (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨ρ_lam, hρ_lam_pos, hρ_lam⟩ := hev_all
  set lam : ℝ := ρ_lam / 2
  have hlam_pos : 0 < lam := half_pos hρ_lam_pos
  have hlam_dist : dist lam 0 < ρ_lam := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]; exact half_lt_self hρ_lam_pos
  obtain ⟨⟨⟨⟨hball_l, hC_l⟩, hE_lt⟩, ha_l⟩, hlam_lt1⟩ := hρ_lam hlam_dist
  set s_l : ℂ := ray lam
  have h1l_pos : 0 < 1 - lam := by linarith
  have h1l_lt1 : 1 - lam < 1 := by linarith
  have hs_l_open : s_l ∈ isingCollarOpen C_min' C_max' E₀' := by
    have hnsq_pos : 0 < Complex.normSq s_base := Complex.normSq_pos.mpr hsb_ne
    have hnsq_le1 : Complex.normSq s_base ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [hsb.2.2.1, norm_nonneg s_base]
    have hsl_im_pos : 0 < -(s_l + s_l⁻¹).im := by
      have hinv : s_l⁻¹ = (((1 - lam)⁻¹ : ℝ) : ℂ) * s_base⁻¹ := by
        dsimp only [s_l, ray]; rw [_root_.mul_inv_rev, mul_comm, Complex.ofReal_inv]
      have him_eq : (s_l + s_l⁻¹).im =
          (1 - lam) * s_base.im + (1 - lam)⁻¹ * (-s_base.im / Complex.normSq s_base) := by
        rw [Complex.add_im, hinv]
        dsimp only [s_l, ray]
        rw [Complex.mul_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.inv_im]
        ring
      have hlt : 1 - lam < ((1 - lam) * Complex.normSq s_base)⁻¹ := by
        have hprod_pos : 0 < (1 - lam) * Complex.normSq s_base := mul_pos h1l_pos hnsq_pos
        have hprod_lt1 : (1 - lam) * Complex.normSq s_base < 1 := by nlinarith
        have hgt1 : 1 < ((1 - lam) * Complex.normSq s_base)⁻¹ :=
          one_lt_inv_iff₀.mpr ⟨hprod_pos, hprod_lt1⟩
        linarith
      have hrew : -(s_l + s_l⁻¹).im = s_base.im * (((1 - lam) * Complex.normSq s_base)⁻¹ - (1 - lam)) := by
        rw [him_eq, _root_.mul_inv_rev, mul_comm (Complex.normSq s_base)⁻¹]; ring
      rw [hrew]; exact mul_pos hsb.2.1 (by linarith)
    refine ⟨?_, ?_, ?_, hC_l, ⟨hsl_im_pos, hE_lt⟩⟩
    · dsimp only [s_l, ray]; simp [Complex.mul_re]; exact mul_pos h1l_pos hsb.1
    · dsimp only [s_l, ray]; simp [Complex.mul_im]; exact mul_pos h1l_pos hsb.2.1
    · dsimp only [s_l, ray]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1l_pos.le]
      nlinarith [hsb.2.2.1, norm_nonneg s_base]
  -- Open set where both `F_0` and `F_a` equal `isingPhysicalSiteIntegral`
  let W_eq : Set ℂ := isingCollarOpen C_min' C_max' E₀' ∩
    {s : ℂ | |a| < Real.arccos ((s + s⁻¹).re / 2) + δ_a}
  have hW_open : IsOpen W_eq := by
    have hopenU := isingCollarOpen_isOpen C_min' C_max' E₀'
    have hcont_f : ContinuousOn (fun s : ℂ => Real.arccos ((s + s⁻¹).re / 2) + δ_a)
        (isingCollarOpen C_min' C_max' E₀') :=
      (Real.continuous_arccos.comp_continuousOn ((Complex.continuous_re.comp_continuousOn
        (continuousOn_id.add (continuousOn_id.inv₀ fun s hs =>
          isingCollarBar_ne_zero (isingCollarOpen_subset_bar _ _ _ hs)))).div_const 2)).add
        continuousOn_const
    exact hcont_f.isOpen_inter_preimage hopenU isOpen_Ioi
  have hW_mem : s_l ∈ W_eq := ⟨hs_l_open, ha_l⟩
  have hev_eq : (isingSiteIntegralOnContour n M N (isingContourZ 0 η ψ) (isingContourZDeriv 0 η ψ)) =ᶠ[𝓝 s_l]
      (isingSiteIntegralOnContour n M N (isingContourZ a η ψ) (isingContourZDeriv a η ψ)) := by
    filter_upwards [hW_open.mem_nhds hW_mem] with s hs
    have h0_eq : isingSiteIntegralOnContour n M N (isingContourZ 0 η ψ) (isingContourZDeriv 0 η ψ) s =
        isingPhysicalSiteIntegral n M N s := by
      refine isingPhysicalSiteIntegral_eq_deformed n M N
        (fun w _ => isingDispY_hasDerivAt hd_pos hd_pi 0 η w)
        (isingDispYDeriv_continuous hd_pos hd_pi 0 η).continuousOn
        (by simp [isingDispY, ψ, isingCutoffBump_eq_zero_endpoints hd_pos hd_pi])
        (by simp [isingDispY, ψ, isingCutoffBump_eq_zero_endpoints hd_pos hd_pi])
        (fun t ht w hw => by
          have := hslit_open s hs.1 0 (by rw [abs_zero]; linarith [Real.arccos_nonneg ((s + s⁻¹).re / 2)]) t ht w hw
          simpa [isingContourZ, isingDispY, mul_assoc] using this)
    have ha_eq : isingSiteIntegralOnContour n M N (isingContourZ a η ψ) (isingContourZDeriv a η ψ) s =
        isingPhysicalSiteIntegral n M N s := by
      refine isingPhysicalSiteIntegral_eq_deformed n M N
        (fun w _ => isingDispY_hasDerivAt hd_pos hd_pi a η w)
        (isingDispYDeriv_continuous hd_pos hd_pi a η).continuousOn
        (by simp [isingDispY, ψ, isingCutoffBump_eq_zero_endpoints hd_pos hd_pi])
        (by simp [isingDispY, ψ, isingCutoffBump_eq_zero_endpoints hd_pos hd_pi])
        (fun t ht w hw => by
          have := hslit_open s hs.1 a hs.2.le t ht w hw
          simpa [isingContourZ, isingDispY, mul_assoc] using this)
    rw [h0_eq, ha_eq]
  have heq_ball : Set.EqOn
      (isingSiteIntegralOnContour n M N (isingContourZ 0 η ψ) (isingContourZDeriv 0 η ψ))
      (isingSiteIntegralOnContour n M N (isingContourZ a η ψ) (isingContourZDeriv a η ψ))
      (Metric.ball s_base r₀) :=
    (hF0_dc.1.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hFa_dc.1.analyticOnNhd Metric.isOpen_ball)
      (convex_ball s_base r₀).isPreconnected hball_l hev_eq
  intro s hs
  have hs_cl : s ∈ closure (Metric.ball s_base r₀) := by rwa [closure_ball s_base hr₀_pos.ne']
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hs_cl
  have h1 : Tendsto (fun k => isingSiteIntegralOnContour n M N (isingContourZ 0 η ψ) (isingContourZDeriv 0 η ψ) (u k))
      atTop (𝓝 (isingSiteIntegralOnContour n M N (isingContourZ 0 η ψ) (isingContourZDeriv 0 η ψ) s)) :=
    (hF0_dc.2 s hs_cl).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
      (Eventually.of_forall fun k => subset_closure (hu_mem k)))
  have h2 : Tendsto (fun k => isingSiteIntegralOnContour n M N (isingContourZ a η ψ) (isingContourZDeriv a η ψ) (u k))
      atTop (𝓝 (isingSiteIntegralOnContour n M N (isingContourZ a η ψ) (isingContourZDeriv a η ψ) s)) :=
    (hFa_dc.2 s hs_cl).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
      (Eventually.of_forall fun k => subset_closure (hu_mem k)))
  exact tendsto_nhds_unique (h1.congr fun k => heq_ball (hu_mem k)) h2

/-- **GLUE INTERFACE 1 CLOSED — Physical `n`-Particle Site Integral Continuation & Unconditional
Derivation of Proposition 2.1 Eqs. (4) and (5) (`hF_diff`, `hF_cont`, `hF_eq4`, `hF_eq5`):**
For EVERY compact first-quadrant subarc `[C_min, C_max] ⊂ (0, 2)` and EVERY derivative order bound
`R_max : ℕ`, produces a uniform collar `U ⊆ U_bar` (`isingCollarOpen ⊆ isingCollarBar`), explicit
globally holomorphic continuations `F_ext n q` matching the concrete physical lattice-sum integral
`isingLatticeSiteIntegral n q` on all of `U`, and uniform constants `B₁, c_γ, C_many, C_few`
satisfying BOTH Eq. (4) (`prop21_eq4_many_bound`) and Eq. (5) (`prop21_eq5_few_bound`)
unconditionally on `U_bar` for all odd `n ≥ 1`, `r ≤ R_max`, and `q : ℤ × ℤ`! -/
theorem prop21_physical_derive_eq4_and_eq5 {C_min C_max : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2) (R_max : ℕ) :
    ∃ E₀ > 0, ∃ F_ext : ℕ → ℤ × ℤ → ℂ → ℂ,
      ∃ B₁ ≥ 0, ∃ c_γ ≥ 0, ∃ C_many ≥ 0, ∃ C_few : ℕ → ℝ,
        (∀ n, 0 ≤ C_few n) ∧
        (∀ n q, ∀ s ∈ isingCollarOpen C_min C_max E₀, F_ext n q s = isingLatticeSiteIntegral n q s) ∧
        (∀ n q, DifferentiableOn ℂ (F_ext n q) (isingCollarOpen C_min C_max E₀)) ∧
        (∀ n r q, ContinuousOn (iteratedDeriv r (F_ext n q)) (isingCollarBar C_min C_max E₀)) ∧
        (∀ n, Odd n → ∀ r ≤ R_max, ∀ q : ℤ × ℤ, ∀ s ∈ isingCollarBar C_min C_max E₀,
          ‖iteratedDeriv r (F_ext n q) s‖ ≤
            C_many * (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
              (1 + c_γ * (n : ℝ) * (latticeRadius q : ℝ)) ^ r *
              (1 + (latticeRadius q : ℝ)) ^ (-(n : ℝ) / 2)) ∧
        (∀ n, Odd n → ∀ r ≤ R_max, ∀ q : ℤ × ℤ, ∀ s ∈ isingCollarBar C_min C_max E₀,
          ‖iteratedDeriv r (F_ext n q) s‖ ≤
            C_few n * (1 + (latticeRadius q : ℝ)) ^ ((r : ℝ) - (n : ℝ) ^ 2 / 2)) := by
  set C_min' : ℝ := C_min / 2
  set C_max' : ℝ := (C_max + 2) / 2
  have hC0' : 0 < C_min' := half_pos hC0
  have hC_le' : C_min' ≤ C_max' := by dsimp only [C_min', C_max']; linarith
  have hC2' : C_max' < 2 := by dsimp only [C_max']; linarith
  set d_max : ℝ := Real.arccos (C_min' - 1)
  have hd_pos : 0 < d_max := Real.arccos_pos.mpr (by linarith)
  have hd_pi : d_max < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith)
  let ψ : ℝ → ℝ := isingCutoffBump d_max hd_pos hd_pi
  obtain ⟨η, hη_pos, E₀', hE₀'_pos, c, hc_pos, r₀, hr₀_pos, δ_a, hδa_pos,
      hslit_ball, hslit_open, hdecay_bar⟩ :=
    prop21_uniform_collar_decay_and_slit hC0' hC_le' hC2'
  obtain ⟨C_1, hC1_nn, C_J, hCJ_nn, C_d, hCd_nn, c_d, hcd_pos, L_γ, hLγ_nn, hCJ_bd, htot_bd⟩ :=
    collar_compact_tot_bounds hC0' hC_le' hC2' hE₀'_pos hr₀_pos hd_pos hd_pi hslit_ball
  obtain ⟨C_H, hCH_nn, c_den, hcden_pos, hpair_bd⟩ :=
    collar_compact_pair_bounds hC0' hC_le' hC2' hE₀'_pos ψ (isingCutoffBump d_max hd_pos hd_pi).continuous hslit_ball
  set E₀ : ℝ := E₀' / 2
  have hE₀_pos : 0 < E₀ := half_pos hE₀'_pos
  let F_ext : ℕ → ℤ × ℤ → ℂ → ℂ := fun n q =>
    isingSiteIntegralOnContour n (canonicalLatM q) (canonicalLatN q)
      (isingContourZ 0 η ψ) (isingContourZDeriv 0 η ψ)
  have hUbar_sub : isingCollarBar C_min C_max E₀ ⊆ isingCollarBar C_min' C_max' E₀' := fun s hs =>
    ⟨hs.1, hs.2.1, hs.2.2.1, ⟨by dsimp only [C_min']; linarith [hs.2.2.2.1.1],
      by dsimp only [C_max']; linarith [hs.2.2.2.1.2]⟩,
      ⟨hs.2.2.2.2.1, by dsimp only [E₀] at *; linarith [hs.2.2.2.2.2]⟩⟩
  have hUopen_sub : isingCollarOpen C_min C_max E₀ ⊆ isingCollarOpen C_min' C_max' E₀' := fun s hs =>
    ⟨hs.1, hs.2.1, hs.2.2.1, ⟨by dsimp only [C_min']; linarith [hs.2.2.2.1.1],
      by dsimp only [C_max']; linarith [hs.2.2.2.1.2]⟩,
      ⟨hs.2.2.2.2.1, by dsimp only [E₀] at *; linarith [hs.2.2.2.2.2]⟩⟩
  -- Uniform constants
  set B : ℝ := C_1 * C_J * (max 1 (max C_H C_d)) ^ 2 / c_d ^ 2
  have hB_nn : 0 ≤ B := by positivity
  set B₁ : ℝ := B * gaussianMomentConst 0 c
  have hB1_nn : 0 ≤ B₁ := mul_nonneg hB_nn (gaussianMomentConst_pos 0 c).le
  set c_γ : ℝ := r₀ * L_γ
  have hcγ_nn : 0 ≤ c_γ := mul_nonneg hr₀_pos.le hLγ_nn
  set C_many : ℝ := (R_max.factorial : ℝ) * Real.exp 1 * max 1 (r₀⁻¹ ^ R_max)
  have hCmany_nn : 0 ≤ C_many := by positivity
  set L_sin_eff : ℝ := (Real.cosh (2 * Real.pi * η) * C_J / 2) / c_den
  have hLsin_nn : 0 ≤ L_sin_eff := by positivity
  have hvg_nonneg : ∀ n : ℕ, 0 ≤ vandermondeGaussianConst n c L_sin_eff := fun n => by
    unfold vandermondeGaussianConst
    have h1 := (gaussianMomentConst_pos (n * (n - 1)) c).le
    have h2 := (gaussianMomentConst_pos 0 c).le
    positivity
  let C_few : ℕ → ℝ := fun n =>
    C_many * ((C_1 * C_J) ^ n * vandermondeGaussianConst n c L_sin_eff / (n.factorial : ℝ)) *
      (max 1 (r₀ * L_γ * (n : ℝ))) ^ R_max
  have hCfew_nn : ∀ n, 0 ≤ C_few n := fun n => by
    dsimp only [C_few]
    have hvg := hvg_nonneg n
    positivity
  have hfac_le : ∀ r ≤ R_max, ((r.factorial : ℝ) * Real.exp 1 / r₀ ^ r) ≤ C_many := by
    intro r hr
    have hrf : (r.factorial : ℝ) ≤ (R_max.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hr
    have hinv_le : r₀⁻¹ ^ r ≤ max 1 (r₀⁻¹ ^ R_max) := by
      rcases le_or_gt r₀⁻¹ 1 with hle | hgt
      · exact (pow_le_one₀ (inv_nonneg.mpr hr₀_pos.le) hle).trans (le_max_left _ _)
      · exact (pow_le_pow_right₀ hgt.le hr).trans (le_max_right _ _)
    rw [div_eq_mul_inv, ← inv_pow]
    calc (r.factorial : ℝ) * Real.exp 1 * r₀⁻¹ ^ r
        ≤ (R_max.factorial : ℝ) * Real.exp 1 * max 1 (r₀⁻¹ ^ R_max) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hrf (Real.exp_pos 1).le) hinv_le
            (pow_nonneg (inv_nonneg.mpr hr₀_pos.le) r) (by positivity)
      _ = C_many := rfl
  -- Helper: `F_ext n q` is `DiffContOnCl` on `ball s_base r₀` for every `s_base ∈ isingCollarBar C_min C_max E₀`
  have hFext_ball : ∀ n q, ∀ s_base ∈ isingCollarBar C_min C_max E₀,
      DiffContOnCl ℂ (F_ext n q) (Metric.ball s_base r₀) := fun n q s_base hsb =>
    isingSiteIntegralOnContour_diffContOnCl n (canonicalLatM q) (canonicalLatN q) hr₀_pos
      (fun w _ => (isingContourZ_hasDerivAt hd_pos hd_pi 0 η w).continuousAt.continuousWithinAt)
      (isingContourZDeriv_continuous hd_pos hd_pi 0 η).continuousOn
      (fun s hs => (hslit_ball s_base (hUbar_sub hsb) s hs).1)
      (fun s hs w hw => (hslit_ball s_base (hUbar_sub hsb) s hs).2 0
        (by rw [abs_zero]; exact Real.arccos_nonneg _) w hw)
  -- Helper: stationary angle + decay for any `s_base ∈ U_bar` and `q : ℤ × ℤ`
  have hstat_exists : ∀ s_base ∈ isingCollarBar C_min C_max E₀, ∀ q : ℤ × ℤ,
      ∃ a : ℝ, |a| ≤ Real.arccos ((s_base + s_base⁻¹).re / 2) ∧
        ∀ w ∈ Icc (-Real.pi) Real.pi,
          c * (canonicalLatN q : ℝ) * (w - a) ^ 2 ≤
            ((canonicalLatN q : ℂ) * isingDisp s_base (isingContourZ a η ψ w) -
              Complex.I * (canonicalLatM q : ℂ) * isingContourZ a η ψ w).re := by
    intro s_base hsb q
    set N := canonicalLatN q
    set M := canonicalLatM q
    set C := (s_base + s_base⁻¹).re
    have hC_in : C ∈ Icc C_min' C_max' := (hUbar_sub hsb).2.2.2.1
    by_cases hN0 : N = 0
    · have hM0 : M = 0 := by
        have h1 := abs_canonicalLatM_le q
        change |(M : ℝ)| ≤ (N : ℝ) at h1
        rw [hN0, Nat.cast_zero] at h1
        have h2 : (M : ℝ) = 0 := abs_nonpos_iff.mp h1
        exact_mod_cast h2
      refine ⟨0, by rw [abs_zero]; exact Real.arccos_nonneg _, fun w _ => ?_⟩
      simp [N, M, hN0, hM0]
    · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      set v : ℝ := (M : ℝ) / (N : ℝ)
      have hv : v ∈ Icc (-1 : ℝ) 1 := by
        have h1 : |v| ≤ 1 := by
          dsimp only [v]
          rw [abs_div, abs_of_pos hN_pos, div_le_one hN_pos]
          exact abs_canonicalLatM_le q
        exact abs_le.mp h1
      obtain ⟨a, ⟨ha_lt, hstat, ha_max⟩, _⟩ := IsingProp21.stationary_angle_exists_unique (C := C)
        (by linarith [hC_in.1]) (by linarith [hC_in.2]) hv
      refine ⟨a, ha_max, fun w hw => ?_⟩
      have hd1 := hdecay_bar s_base (hUbar_sub hsb) v hv a ha_lt hstat ha_max w hw
      have hrew : ((N : ℂ) * isingDisp s_base (isingContourZ a η ψ w) -
          Complex.I * (M : ℂ) * isingContourZ a η ψ w).re =
          (N : ℝ) * (isingDisp s_base (isingContourZ a η ψ w) -
            Complex.I * (v : ℂ) * isingContourZ a η ψ w).re := by
        have hM_eq : (M : ℂ) = (N : ℂ) * (v : ℂ) := by
          dsimp only [v]; push_cast
          have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
          field_simp [hN_ne]
        rw [hM_eq]
        have hfac : (N : ℂ) * isingDisp s_base (isingContourZ a η ψ w) -
            Complex.I * ((N : ℂ) * (v : ℂ)) * isingContourZ a η ψ w =
            ((N : ℝ) : ℂ) * (isingDisp s_base (isingContourZ a η ψ w) -
              Complex.I * (v : ℂ) * isingContourZ a η ψ w) := by push_cast; ring
        rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hrew]
      calc c * (N : ℝ) * (w - a) ^ 2 = (N : ℝ) * (c * (w - a) ^ 2) := by ring
        _ ≤ (N : ℝ) * (isingDisp s_base (isingContourZ a η ψ w) -
              Complex.I * (v : ℂ) * isingContourZ a η ψ w).re :=
            mul_le_mul_of_nonneg_left hd1 hN_pos.le
  refine ⟨E₀, hE₀_pos, F_ext, B₁, hB1_nn, c_γ, hcγ_nn, C_many, hCmany_nn, C_few, hCfew_nn,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Agreement with physical site integral on `isingCollarOpen C_min C_max E₀`
    intro n q s hs
    exact isingPhysicalSiteIntegral_eq_deformed n (canonicalLatM q) (canonicalLatN q)
      (fun w _ => isingDispY_hasDerivAt hd_pos hd_pi 0 η w)
      (isingDispYDeriv_continuous hd_pos hd_pi 0 η).continuousOn
      (by simp [isingDispY, ψ, isingCutoffBump_eq_zero_endpoints hd_pos hd_pi])
      (by simp [isingDispY, ψ, isingCutoffBump_eq_zero_endpoints hd_pos hd_pi])
      (fun t ht w hw => by
        have := hslit_open s (hUopen_sub hs) 0
          (by rw [abs_zero]; linarith [Real.arccos_nonneg ((s + s⁻¹).re / 2)]) t ht w hw
        simpa [isingContourZ, isingDispY, mul_assoc] using this)
  · -- (2) Holomorphicity on `isingCollarOpen C_min C_max E₀`
    intro n q s hs
    exact ((hFext_ball n q s (isingCollarOpen_subset_bar _ _ _ hs)).1.differentiableAt
      (Metric.ball_mem_nhds s hr₀_pos)).differentiableWithinAt
  · -- (3) Continuity of `iteratedDeriv r (F_ext n q)` on `isingCollarBar C_min C_max E₀`
    intro n r q s hs
    have hcd : ContDiffOn ℂ (⊤ : ℕ∞) (F_ext n q) (Metric.ball s r₀) :=
      (hFext_ball n q s hs).1.contDiffOn Metric.isOpen_ball
    have hcont_w : ContinuousOn (iteratedDerivWithin r (F_ext n q) (Metric.ball s r₀)) (Metric.ball s r₀) :=
      hcd.continuousOn_iteratedDerivWithin (m := r) (by simp) Metric.isOpen_ball.uniqueDiffOn
    have hcont_d : ContinuousOn (iteratedDeriv r (F_ext n q)) (Metric.ball s r₀) :=
      hcont_w.congr fun z hz => (iteratedDerivWithin_of_isOpen Metric.isOpen_ball hz).symm
    exact (hcont_d.continuousAt (Metric.ball_mem_nhds s hr₀_pos)).continuousWithinAt
  · -- (4) Eq. (4) many-particle bound
    intro n hn r hr q s_base hsb
    obtain ⟨a, ha_max, hdecay⟩ := hstat_exists s_base hsb q
    have ha_pi : |a| ≤ Real.pi := ha_max.trans (Real.arccos_le_pi _)
    have hsphere_sub : Metric.sphere s_base (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (canonicalLatN q : ℝ))) ⊆
        Metric.closedBall s_base r₀ := by
      intro s hs
      rw [Metric.mem_sphere] at hs
      rw [Metric.mem_closedBall, hs]
      have hden_ge1 : 1 ≤ 1 + r₀ * L_γ * (n : ℝ) * (canonicalLatN q : ℝ) := by
        have : 0 ≤ r₀ * L_γ * (n : ℝ) * (canonicalLatN q : ℝ) := by positivity
        linarith
      exact div_le_self hr₀_pos.le hden_ge1
    have hfeq_cl := collar_zeroContour_eq_stationary (C_min' := C_min') (C_max' := C_max')
      (by dsimp only [C_min']; linarith) (by dsimp only [C_max']; linarith)
      hE₀'_pos hr₀_pos hδa_pos hd_pos hd_pi hslit_ball hslit_open
      n (canonicalLatM q) (canonicalLatN q) hsb ha_max
    have heq4 := IsingProp21.prop21_eq4_many_bound (n := n) (N := canonicalLatN q) (k := r)
      (M_lat := canonicalLatM q) (s₀ := s_base) (r₀ := r₀) (L_γ := L_γ) (B := B) (c := c) (a := a)
      hr₀_pos hLγ_nn hB_nn hc_pos ha_pi
      (F := F_ext n q)
      (amp := isingSiteAmp n (isingContourZ a η ψ) (isingContourZDeriv a η ψ))
      (γ := fun z s => isingDisp s z)
      (z := isingContourZ a η ψ)
      (hFext_ball n q s_base hsb)
      (fun s hs => hfeq_cl s (hsphere_sub hs))
      (fun s hs w hw => by
        have hs_cl := hsphere_sub hs
        have hsl := hslit_ball s_base (hUbar_sub hsb) s hs_cl
        simpa [isingSiteAmp, B] using
          IsingProp21.prop21_amplitude_hadamard_bound_unconditional hn
            (fun j => isingContourZ a η ψ (w j))
            (fun j => isingDisp s (isingContourZ a η ψ (w j)))
            (fun j => (2 * Real.pi * Complex.sinh (isingDisp s (isingContourZ a η ψ (w j))))⁻¹)
            (fun j => isingContourZDeriv a η ψ (w j))
            (C := s + s⁻¹)
            (fun j => by
              unfold isingDisp
              rw [cosh_isingGamma (hsl.2 a ha_max (w j) (hw j trivial))]
              ring)
            (fun i j _ => ising_pair_sinh_ne_zero_on_slitDomain
              (hsl.2 a ha_max (w i) (hw i trivial)) (hsl.2 a ha_max (w j) (hw j trivial)))
            hCH_nn hcd_pos hC1_nn hCJ_nn
            (fun i j _ => (hpair_bd s_base (hUbar_sub hsb) s hs_cl a ha_max (w i) (hw i trivial) (w j) (hw j trivial)).1)
            (fun i => (htot_bd s_base (hUbar_sub hsb) s hs_cl a ha_max (w i) (hw i trivial)).2.1)
            (fun i => (htot_bd s_base (hUbar_sub hsb) s hs_cl a ha_max (w i) (hw i trivial)).2.2.1)
            (fun i => (htot_bd s_base (hUbar_sub hsb) s hs_cl a ha_max (w i) (hw i trivial)).1)
            (fun i => hCJ_bd a (abs_le.mp ha_pi) (w i) (hw i trivial)))
      (fun s hs => by
        have hs_cl := hsphere_sub hs
        have hsl := hslit_ball s_base (hUbar_sub hsb) s hs_cl
        refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc) ?_
        refine continuous_norm.comp_continuousOn ?_
        have hz_c : ContinuousOn (isingContourZ a η ψ) (Icc (-Real.pi) Real.pi) :=
          fun w _ => (isingContourZ_hasDerivAt hd_pos hd_pi a η w).continuousAt.continuousWithinAt
        have hz'_c : ContinuousOn (isingContourZDeriv a η ψ) (Icc (-Real.pi) Real.pi) :=
          (isingContourZDeriv_continuous hd_pos hd_pi a η).continuousOn
        have hdisp_j : ∀ j : Fin n, ContinuousOn (fun w : Fin n → ℝ =>
            isingDisp s (isingContourZ a η ψ (w j))) (angleCube n) := fun j =>
          differentiableOn_isingGamma.continuousOn.comp
            (continuousOn_const.sub (Complex.continuous_cos.comp_continuousOn
              (hz_c.comp (continuous_apply j).continuousOn fun w hw => hw j trivial)))
            (fun w hw => hsl.2 a ha_max (w j) (hw j trivial))
        have h1 : ContinuousOn (fun w : Fin n → ℝ =>
            ∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp s (isingContourZ a η ψ (w j))))⁻¹ *
              isingContourZDeriv a η ψ (w j)) (angleCube n) :=
          continuousOn_finsetProd _ fun j _ =>
            ((continuousOn_const.mul (Complex.continuous_sinh.comp_continuousOn (hdisp_j j))).inv₀
              fun w hw => mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
                (sinh_isingGamma_ne_zero (hsl.2 a ha_max (w j) (hw j trivial)))).mul
              (hz'_c.comp (continuous_apply j).continuousOn fun w hw => hw j trivial)
        have h2 : ContinuousOn (fun w : Fin n → ℝ =>
            ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
              isingPairKernel (isingContourZ a η ψ (w p.1)) (isingContourZ a η ψ (w p.2))
                (isingDisp s (isingContourZ a η ψ (w p.1)))
                (isingDisp s (isingContourZ a η ψ (w p.2))) ^ 2) (angleCube n) :=
          continuousOn_finsetProd _ fun p _ => ContinuousOn.pow (by
            unfold isingPairKernel
            exact (Complex.continuous_sin.comp_continuousOn
              (((hz_c.comp (continuous_apply p.1).continuousOn fun w (hw : w ∈ angleCube n) => hw p.1 trivial).sub
                (hz_c.comp (continuous_apply p.2).continuousOn fun w (hw : w ∈ angleCube n) => hw p.2 trivial)).div_const 2)).div
              (Complex.continuous_sinh.comp_continuousOn (((hdisp_j p.1).add (hdisp_j p.2)).div_const 2))
              (fun w hw => ising_pair_sinh_ne_zero_on_slitDomain
                (hsl.2 a ha_max (w p.1) (hw p.1 trivial)) (hsl.2 a ha_max (w p.2) (hw p.2 trivial)))) 2
        have h3 : ContinuousOn (fun w : Fin n → ℝ =>
            ∏ j : Fin n, Complex.exp (-(canonicalLatN q : ℂ) * isingDisp s (isingContourZ a η ψ (w j)) +
              Complex.I * (canonicalLatM q : ℂ) * isingContourZ a η ψ (w j))) (angleCube n) :=
          continuousOn_finsetProd _ fun j _ => Complex.continuous_exp.comp_continuousOn
            ((continuousOn_const.mul (hdisp_j j)).add
              (continuousOn_const.mul (hz_c.comp (continuous_apply j).continuousOn fun w hw => hw j trivial)))
        exact (h1.mul h2).mul h3)
      (fun s hs w hw j => (htot_bd s_base (hUbar_sub hsb) s (hsphere_sub hs) a ha_max (w j) (hw j trivial)).2.2.2)
      (fun w hw j => hdecay (w j) (hw j trivial))
    have hr_bd := hfac_le r hr
    have hnonneg_tail : 0 ≤ ((B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
        (1 + c_γ * (n : ℝ) * (latticeRadius q : ℝ)) ^ r *
        (1 + (latticeRadius q : ℝ)) ^ (-(n : ℝ) / 2)) := by positivity
    calc ‖iteratedDeriv r (F_ext n q) s_base‖
        ≤ ((r.factorial : ℝ) * Real.exp 1 / r₀ ^ r) *
            (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
            (1 + c_γ * (n : ℝ) * (latticeRadius q : ℝ)) ^ r *
            (1 + (latticeRadius q : ℝ)) ^ (-(n : ℝ) / 2) := by
          simpa only [canonicalLatN, B₁, c_γ, mul_assoc] using heq4
      _ ≤ C_many * (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
            (1 + c_γ * (n : ℝ) * (latticeRadius q : ℝ)) ^ r *
            (1 + (latticeRadius q : ℝ)) ^ (-(n : ℝ) / 2) := by
          have hmul := mul_le_mul_of_nonneg_right hr_bd hnonneg_tail
          simpa only [mul_assoc] using hmul
  · -- (5) Eq. (5) few-particle bound
    intro n hn r hr q s_base hsb
    have hn1 : 1 ≤ n := by obtain ⟨m, rfl⟩ := hn; omega
    obtain ⟨a, ha_max, hdecay⟩ := hstat_exists s_base hsb q
    have ha_pi : |a| ≤ Real.pi := ha_max.trans (Real.arccos_le_pi _)
    have hsphere_sub : Metric.sphere s_base (r₀ / (1 + r₀ * L_γ * (n : ℝ) * (canonicalLatN q : ℝ))) ⊆
        Metric.closedBall s_base r₀ := by
      intro s hs
      rw [Metric.mem_sphere] at hs
      rw [Metric.mem_closedBall, hs]
      have hden_ge1 : 1 ≤ 1 + r₀ * L_γ * (n : ℝ) * (canonicalLatN q : ℝ) := by
        have : 0 ≤ r₀ * L_γ * (n : ℝ) * (canonicalLatN q : ℝ) := by positivity
        linarith
      exact div_le_self hr₀_pos.le hden_ge1
    have hfeq_cl := collar_zeroContour_eq_stationary (C_min' := C_min') (C_max' := C_max')
      (by dsimp only [C_min']; linarith) (by dsimp only [C_max']; linarith)
      hE₀'_pos hr₀_pos hδa_pos hd_pos hd_pi hslit_ball hslit_open
      n (canonicalLatM q) (canonicalLatN q) hsb ha_max
    have hz_im : ∀ w ∈ Icc (-Real.pi) Real.pi, |(isingContourZ a η ψ w).im| ≤ 2 * Real.pi * η := by
      intro w hw
      have hψ_nn : 0 ≤ ψ w := (isingCutoffBump d_max hd_pos hd_pi).nonneg
      have hψ_le1 : ψ w ≤ 1 := (isingCutoffBump d_max hd_pos hd_pi).le_one
      have haw : |a - w| ≤ 2 * Real.pi := (abs_sub a w).trans (by linarith [abs_le.mpr hw])
      have him_eq : (isingContourZ a η ψ w).im = isingDispY a η ψ w := by simp [isingContourZ]
      rw [him_eq]
      unfold isingDispY
      rw [abs_mul, abs_mul, abs_of_nonneg hη_pos.le, abs_of_nonneg hψ_nn]
      calc η * |a - w| * ψ w ≤ η * |a - w| * 1 :=
            mul_le_mul_of_nonneg_left hψ_le1 (mul_nonneg hη_pos.le (abs_nonneg _))
        _ = η * |a - w| := mul_one _
        _ ≤ η * (2 * Real.pi) := mul_le_mul_of_nonneg_left haw hη_pos.le
        _ = 2 * Real.pi * η := mul_comm _ _
    have heq5 := IsingProp21.prop21_eq5_few_bound (n := n) (N := canonicalLatN q) (k := r) hn1
      (M_lat := canonicalLatM q) (s₀ := s_base) (r₀ := r₀) (L_γ := L_γ)
      (A_n := (C_1 * C_J) ^ n) (L_sin := L_sin_eff) (c := c) (a := a)
      hr₀_pos hLγ_nn (by positivity) hLsin_nn hc_pos ha_pi
      (F := F_ext n q)
      (amp := isingSiteAmp n (isingContourZ a η ψ) (isingContourZDeriv a η ψ))
      (γ := fun z s => isingDisp s z)
      (z := isingContourZ a η ψ)
      (hFext_ball n q s_base hsb)
      (fun s hs => hfeq_cl s (hsphere_sub hs))
      (fun s hs w hw => by
        have hs_cl := hsphere_sub hs
        unfold isingSiteAmp
        rw [norm_mul, norm_prod, norm_prod]
        refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        · calc ∏ j : Fin n, ‖(2 * Real.pi * Complex.sinh (isingDisp s (isingContourZ a η ψ (w j))))⁻¹ *
                  isingContourZDeriv a η ψ (w j)‖
              ≤ ∏ _j : Fin n, (C_1 * C_J) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by
                rw [norm_mul]
                exact mul_le_mul
                  (htot_bd s_base (hUbar_sub hsb) s hs_cl a ha_max (w j) (hw j trivial)).1
                  (hCJ_bd a (abs_le.mp ha_pi) (w j) (hw j trivial)) (norm_nonneg _) hC1_nn
            _ = (C_1 * C_J) ^ n := by simp
        · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
          rw [norm_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          unfold isingPairKernel
          rw [norm_div]
          have hsin := IsingProp21.norm_sin_half_diff_le (a := a) hCJ_nn (by positivity)
            (fun u _ => isingContourZ_hasDerivAt hd_pos hd_pi a η u)
            (fun u hu => hCJ_bd a (abs_le.mp ha_pi) u hu)
            hz_im (hw p.1 trivial) (hw p.2 trivial)
          have hden := (hpair_bd s_base (hUbar_sub hsb) s hs_cl a ha_max
            (w p.1) (hw p.1 trivial) (w p.2) (hw p.2 trivial)).2
          calc ‖Complex.sin ((isingContourZ a η ψ (w p.1) - isingContourZ a η ψ (w p.2)) / 2)‖ /
                ‖Complex.sinh ((isingDisp s (isingContourZ a η ψ (w p.1)) +
                  isingDisp s (isingContourZ a η ψ (w p.2))) / 2)‖
              ≤ ((Real.cosh (2 * Real.pi * η) * C_J / 2) * (|w p.1 - a| + |w p.2 - a|)) / c_den :=
                div_le_div₀ (by positivity) hsin hcden_pos hden
            _ = L_sin_eff * (|w p.1 - a| + |w p.2 - a|) := by dsimp only [L_sin_eff]; ring)
      (fun s hs => by
        have hs_cl := hsphere_sub hs
        have hsl := hslit_ball s_base (hUbar_sub hsb) s hs_cl
        refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc) ?_
        refine continuous_norm.comp_continuousOn ?_
        have hz_c : ContinuousOn (isingContourZ a η ψ) (Icc (-Real.pi) Real.pi) :=
          fun w _ => (isingContourZ_hasDerivAt hd_pos hd_pi a η w).continuousAt.continuousWithinAt
        have hz'_c : ContinuousOn (isingContourZDeriv a η ψ) (Icc (-Real.pi) Real.pi) :=
          (isingContourZDeriv_continuous hd_pos hd_pi a η).continuousOn
        have hdisp_j : ∀ j : Fin n, ContinuousOn (fun w : Fin n → ℝ =>
            isingDisp s (isingContourZ a η ψ (w j))) (angleCube n) := fun j =>
          differentiableOn_isingGamma.continuousOn.comp
            (continuousOn_const.sub (Complex.continuous_cos.comp_continuousOn
              (hz_c.comp (continuous_apply j).continuousOn fun w hw => hw j trivial)))
            (fun w hw => hsl.2 a ha_max (w j) (hw j trivial))
        have h1 : ContinuousOn (fun w : Fin n → ℝ =>
            ∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp s (isingContourZ a η ψ (w j))))⁻¹ *
              isingContourZDeriv a η ψ (w j)) (angleCube n) :=
          continuousOn_finsetProd _ fun j _ =>
            ((continuousOn_const.mul (Complex.continuous_sinh.comp_continuousOn (hdisp_j j))).inv₀
              fun w hw => mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
                (sinh_isingGamma_ne_zero (hsl.2 a ha_max (w j) (hw j trivial)))).mul
              (hz'_c.comp (continuous_apply j).continuousOn fun w hw => hw j trivial)
        have h2 : ContinuousOn (fun w : Fin n → ℝ =>
            ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
              isingPairKernel (isingContourZ a η ψ (w p.1)) (isingContourZ a η ψ (w p.2))
                (isingDisp s (isingContourZ a η ψ (w p.1)))
                (isingDisp s (isingContourZ a η ψ (w p.2))) ^ 2) (angleCube n) :=
          continuousOn_finsetProd _ fun p _ => ContinuousOn.pow (by
            unfold isingPairKernel
            exact (Complex.continuous_sin.comp_continuousOn
              (((hz_c.comp (continuous_apply p.1).continuousOn fun w (hw : w ∈ angleCube n) => hw p.1 trivial).sub
                (hz_c.comp (continuous_apply p.2).continuousOn fun w (hw : w ∈ angleCube n) => hw p.2 trivial)).div_const 2)).div
              (Complex.continuous_sinh.comp_continuousOn (((hdisp_j p.1).add (hdisp_j p.2)).div_const 2))
              (fun w hw => ising_pair_sinh_ne_zero_on_slitDomain
                (hsl.2 a ha_max (w p.1) (hw p.1 trivial)) (hsl.2 a ha_max (w p.2) (hw p.2 trivial)))) 2
        have h3 : ContinuousOn (fun w : Fin n → ℝ =>
            ∏ j : Fin n, Complex.exp (-(canonicalLatN q : ℂ) * isingDisp s (isingContourZ a η ψ (w j)) +
              Complex.I * (canonicalLatM q : ℂ) * isingContourZ a η ψ (w j))) (angleCube n) :=
          continuousOn_finsetProd _ fun j _ => Complex.continuous_exp.comp_continuousOn
            ((continuousOn_const.mul (hdisp_j j)).add
              (continuousOn_const.mul (hz_c.comp (continuous_apply j).continuousOn fun w hw => hw j trivial)))
        exact (h1.mul h2).mul h3)
      (fun s hs w hw j => (htot_bd s_base (hUbar_sub hsb) s (hsphere_sub hs) a ha_max (w j) (hw j trivial)).2.2.2)
      (fun w hw j => hdecay (w j) (hw j trivial))
    have hr_bd := hfac_le r hr
    have hpow_le : (max 1 (r₀ * L_γ * (n : ℝ))) ^ r ≤ (max 1 (r₀ * L_γ * (n : ℝ))) ^ R_max :=
      pow_le_pow_right₀ (le_max_left _ _) hr
    have hvg_nn : 0 ≤ vandermondeGaussianConst n c L_sin_eff := hvg_nonneg n
    have hmid_nn : 0 ≤ (C_1 * C_J) ^ n * vandermondeGaussianConst n c L_sin_eff / (n.factorial : ℝ) := by
      positivity
    have hcoeff_le :
        ((r.factorial : ℝ) * Real.exp 1 / r₀ ^ r) *
          ((C_1 * C_J) ^ n * vandermondeGaussianConst n c L_sin_eff / (n.factorial : ℝ)) *
          (max 1 (r₀ * L_γ * (n : ℝ))) ^ r ≤ C_few n := by
      dsimp only [C_few]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hr_bd hmid_nn) hpow_le
        (pow_nonneg (zero_le_one.trans (le_max_left _ _)) r) (mul_nonneg hCmany_nn hmid_nn)
    have hrad_nn : 0 ≤ (1 + (latticeRadius q : ℝ)) ^ ((r : ℝ) - (n : ℝ) ^ 2 / 2) :=
      Real.rpow_nonneg (by positivity) _
    exact heq5.trans (mul_le_mul_of_nonneg_right hcoeff_le hrad_nn)

end PhysicalSiteIntegralAndCollar

/-! ## Section 2: Glue Interface 2 — Nonlinear Morse-Lemma Remainder Domination (`hXp_blowup`)

Proves:
1. `iteratedDeriv_comp_radial_ray`: exact chain rule along `ε ↦ (1 - ε) * ζ`.
2. `mehta_hermite_saddle_amplitude_eq`: exact complex identity connecting the 7 physical
   Proposition 3.3 saddle factors (2 equal saddles, `coth` residue `2`, `b(ζ)/p!`, measure
   `(2π)^(1-p)/√p`, Mehta-Hermite spherical integral `V_p`, analytic unit `(-i u)^(-p)(-2i u)^(-p(p-1))`,
   and the quadratic radial limit `-(-2p)^h / (2 D^(h+1))` with `D = i c / u`) to
   `IsingProp21.isingSaddleAmplitude p j` for all odd primes `p` and `p ∤ j`.
3. Five elementary FTC radial remainder vanishing bounds with explicit `O(√ε)` / `O(ε)` rates.
4. `nonlinear_morse_saddle_blowup`: multidimensional `(r, ω) ∈ [0, r₁] × Ω` local Morse
   perturbation theorem with non-radial `‖R(ε, r, ω)‖ ≤ C_R (ε² + ε r + r³)`, numerator
   correction `O((ε + r) r^(2h+1))`, and lower-order Faà di Bruno pole terms (`k ≤ h`),
   deriving `hXp_blowup` unconditionally via `IsingProp21.quadratic_saddle_model_radial_limit`
   and `IsingProp21.norm_isingSaddleAmplitude_eq_and_pos`. -/

section NonlinearMorseBlowup

private lemma differentiableOn_iteratedDeriv_of_isOpen {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) U
  | 0 => by simpa using hf
  | m + 1 => by
      have ih := differentiableOn_iteratedDeriv_of_isOpen hU hf m
      simpa only [iteratedDeriv_succ] using ih.deriv hU

/-- **Radial-Ray Iterated Derivative Chain Rule:**
If `f : ℂ → ℂ` is holomorphic on an open set `U ⊆ ℂ` and `((1 - t : ℝ) : ℂ) * ζ ∈ U`, then
`iteratedDeriv m (fun ε : ℝ => f (((1 - ε : ℝ) : ℂ) * ζ)) t = (-ζ)^m * iteratedDeriv m f (((1 - t : ℝ) : ℂ) * ζ)`. -/
theorem iteratedDeriv_comp_radial_ray {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (ζ : ℂ) :
    ∀ (m : ℕ) {t : ℝ}, (((1 - t : ℝ) : ℂ) * ζ) ∈ U →
      iteratedDeriv m (fun ε : ℝ => f (((1 - ε : ℝ) : ℂ) * ζ)) t =
        (-ζ) ^ m * iteratedDeriv m f (((1 - t : ℝ) : ℂ) * ζ)
  | 0, _, _ => by simp
  | m + 1, t, ht => by
      have hray_cont : Continuous (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * ζ) := by fun_prop
      have hev : (fun ε : ℝ => iteratedDeriv m (fun x : ℝ => f (((1 - x : ℝ) : ℂ) * ζ)) ε) =ᶠ[𝓝 t]
          (fun ε : ℝ => (-ζ) ^ m * iteratedDeriv m f (((1 - ε : ℝ) : ℂ) * ζ)) := by
        filter_upwards [hray_cont.continuousAt.eventually (hU.mem_nhds ht)] with ε hε
        exact iteratedDeriv_comp_radial_ray hU hf ζ m hε
      rw [iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]
      have hdiff_m : DifferentiableAt ℂ (iteratedDeriv m f) (((1 - t : ℝ) : ℂ) * ζ) :=
        (differentiableOn_iteratedDeriv_of_isOpen hU hf m).differentiableAt (hU.mem_nhds ht)
      have hray_d : HasDerivAt (fun x : ℝ => ((1 - x : ℝ) : ℂ) * ζ) (-ζ) t := by
        have h1 : HasDerivAt (fun x : ℝ => (1 - x : ℝ)) (-1 : ℝ) t := (hasDerivAt_id t).const_sub (1 : ℝ)
        simpa using (h1.ofReal_comp).mul_const ζ
      have hcomp := (hasDerivAt_comp_real hray_d hdiff_m.hasDerivAt).const_mul ((-ζ) ^ m)
      rw [hcomp.deriv]; ring

/-- Mehta-Hermite spherical integral `V_p = (2π)^((p-1)/2) * (∏_{l=1}^p l!) / (2^h * h!)`. -/
@[expose] noncomputable def mehtaHermiteSphereIntegral (p : ℕ) : ℂ :=
  let h : ℕ := (p ^ 2 - 3) / 2
  ((2 * Real.pi : ℂ) ^ ((((p - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
    (∏ l ∈ Finset.Icc 1 p, (l.factorial : ℂ)) / ((2 : ℂ) ^ h * (h.factorial : ℂ))

private lemma sin_and_cos_prime_root_ne_zero {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j)) :
    Real.sin (2 * Real.pi * j / p) ≠ 0 ∧ Real.cos (2 * Real.pi * j / p) ≠ 0 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have hmul : (2 * (j : ℝ)) * Real.pi = ((k : ℝ) * (p : ℝ)) * Real.pi := by
      have h1 : (k : ℝ) * Real.pi * (p : ℝ) = 2 * Real.pi * (j : ℝ) := (eq_div_iff hp0).mp hk
      linarith
    have h2j_r : (2 * (j : ℝ)) = (k : ℝ) * (p : ℝ) := mul_right_cancel₀ hpi0 hmul
    have h2j : (2 * j : ℤ) = k * (p : ℤ) := by exact_mod_cast h2j_r
    have hdvd : (p : ℤ) ∣ 2 * j := ⟨k, by linarith⟩
    have hcop : IsCoprime (p : ℤ) 2 := by exact_mod_cast (Nat.coprime_two_right.mpr hp_odd)
    exact hj (hcop.dvd_of_dvd_mul_left hdvd)
  · intro h0
    rw [Real.cos_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have hmul : (4 * (j : ℝ)) * Real.pi = (((2 * (k : ℝ) + 1) * (p : ℝ))) * Real.pi := by
      have h1 : (2 * (k : ℝ) + 1) * Real.pi / 2 * (p : ℝ) = 2 * Real.pi * (j : ℝ) :=
        (eq_div_iff hp0).mp (by linarith)
      linarith
    have h4j_r : (4 * (j : ℝ)) = (2 * (k : ℝ) + 1) * (p : ℝ) := mul_right_cancel₀ hpi0 hmul
    have h4j : (4 * j : ℤ) = (2 * k + 1) * (p : ℤ) := by exact_mod_cast h4j_r
    have hdvd : (p : ℤ) ∣ 4 * j := ⟨2 * k + 1, by linarith⟩
    have hcop : IsCoprime (p : ℤ) 4 := by
      have h2c : Nat.Coprime p 2 := Nat.coprime_two_right.mpr hp_odd
      have h4c : Nat.Coprime p 4 := by
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2c.pow_right 2
      exact_mod_cast h4c
    exact hj (hcop.dvd_of_dvd_mul_left hdvd)

/-- **Exact Proposition 3.3 Mehta-Hermite Amplitude Identity:**
For every odd prime `p` (`3 ≤ p`) and every `j : ℤ` with `p ∤ j`, multiplying the 7 physical
saddle factors (two saddles `2`, `coth` residue `2`, `b(ζ)/p!`, measure `(2π)^(1-p)/√p`,
Mehta-Hermite integral `V_p`, analytic unit `(-i u)^(-p) * (-2 i u)^(-p(p-1))`, and the
quadratic radial limit `-(-2 p)^h / (2 D^(h+1))` with `D = i c / u`) yields
`IsingProp21.isingSaddleAmplitude p j` identically! -/
theorem mehta_hermite_saddle_amplitude_eq {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j)) :
    let α : ℝ := 2 * Real.pi * j / p
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let h : ℕ := (p ^ 2 - 3) / 2
    let u : ℂ := (Real.sin α : ℂ)
    let c : ℂ := (Real.cos α : ℂ)
    let D : ℂ := Complex.I * c / u
    (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ζ / (p.factorial : ℂ)) *
      (((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) / (Real.sqrt p : ℂ)) *
      mehtaHermiteSphereIntegral p *
      (((-Complex.I * u) ^ p)⁻¹ * ((-2 * Complex.I * u) ^ (p * (p - 1)))⁻¹) *
      (-((-2 * (p : ℂ)) ^ h / (2 * D ^ (h + 1)))) =
      isingSaddleAmplitude p j := by
  intro α ζ h u c D
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hp_odd with ⟨k, hk⟩; omega
  obtain ⟨q, hq⟩ := hp_odd
  have hq1 : 1 ≤ q := by omega
  have hp_sq_eq : p ^ 2 = 4 * q * (q + 1) + 1 := by rw [hq]; ring
  have hh_eq : h = 2 * q * (q + 1) - 1 := by
    dsimp only [h]; rw [hp_sq_eq]
    set M := q * (q + 1)
    have hM1 : 1 ≤ M := by dsimp only [M]; nlinarith
    have h4 : 4 * q * (q + 1) + 1 = 4 * M + 1 := by dsimp only [M]; ring
    have h2 : 2 * q * (q + 1) = 2 * M := by dsimp only [M]; ring
    rw [h4, h2]; omega
  have h4_dvd_h1 : 4 ∣ (h + 1) := by
    have heven : Even (q * (q + 1)) := Nat.even_mul_succ_self q
    obtain ⟨m, hm⟩ := heven
    have h2m : 2 * q * (q + 1) = 4 * m := by linarith [hm]
    have h1 : h + 1 = 4 * m := by
      rw [hh_eq, h2m]
      have hpos : 1 ≤ 4 * m := by nlinarith
      omega
    exact ⟨m, h1⟩
  have hI_h1 : Complex.I ^ (h + 1) = 1 := by
    obtain ⟨m, hm⟩ := h4_dvd_h1
    rw [hm, pow_mul, Complex.I_pow_four, one_pow]
  have hI_h : Complex.I ^ h = -Complex.I := by
    have h1 : Complex.I ^ h * Complex.I = 1 := by rw [← pow_succ, hI_h1]
    linear_combination -Complex.I * h1 + Complex.I ^ h * Complex.I_sq
  have hneg1_h : (-1 : ℂ) ^ h = -1 := by
    obtain ⟨m, hm⟩ := h4_dvd_h1
    have hodd_h : Odd h := ⟨2 * m - 1, by
      have hm1 : 1 ≤ m := by
        by_contra hm0; push Not at hm0; interval_cases m; simp at hm
      omega⟩
    exact hodd_h.neg_one_pow
  have hnegI_p2 : (-Complex.I) ^ (p ^ 2) = -Complex.I := by
    have hp2_4 : p ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hp_sq_eq]; ring
    rw [hp2_4, pow_succ, pow_mul]
    have h4 : (-Complex.I) ^ 4 = 1 := by
      have hsq : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
      calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by rw [hsq]
        _ = 1 := by norm_num
    rw [h4, one_pow, one_mul]
  -- Nonvanishing of `u`, `c`, `p!`, `√p`, `h!`, `π`
  obtain ⟨hu_ne_r, hc_ne_r⟩ := sin_and_cos_prime_root_ne_zero hp ⟨q, hq⟩ j hj
  have hu_ne : u ≠ 0 := Complex.ofReal_ne_zero.mpr hu_ne_r
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne_r
  have hpf_ne : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hhf_ne : (h.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
  have hsp_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_pos.ne'
  -- Split `∏_{l=1}^p l! = p! * ∏_{l=1}^{p-1} l!`
  have hprod_split : (∏ l ∈ Finset.Icc 1 p, (l.factorial : ℂ)) =
      (p.factorial : ℂ) * ∏ l ∈ Finset.Icc 1 (p - 1), (l.factorial : ℂ) := by
    have hsub : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.prod_insert (by simp; omega)]
  -- Sum of `1 .. p - 1` is `p * (p - 1) / 2`
  have hsum_Icc : ∑ l ∈ Finset.Icc 1 (p - 1), l = p * (p - 1) / 2 := by
    have h1 : Finset.Icc 1 (p - 1) = (Finset.range p).erase 0 := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
    have h2 := Finset.add_sum_erase (Finset.range p) (fun l : ℕ => l) (Finset.mem_range.mpr hp.pos)
    rw [zero_add] at h2
    rw [h1, h2, Finset.sum_range_id, mul_comm]
  have hprod_2pow : (∏ l ∈ Finset.Icc 1 (p - 1), ((l.factorial : ℂ) / (2 : ℂ) ^ l)) =
      (∏ l ∈ Finset.Icc 1 (p - 1), (l.factorial : ℂ)) / (2 : ℂ) ^ (p * (p - 1) / 2) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum_Icc]
  -- Simplify powers of `2 * π` using `p - 1 = 2 * q`
  have hp1_eq : p - 1 = 2 * q := by omega
  have h2pi_pow : (2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ) *
      ((2 * Real.pi : ℂ) ^ ((((p - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) =
      ((2 : ℂ) ^ q)⁻¹ * ((Real.pi : ℂ) ^ ((((p - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ))⁻¹ := by
    have hhalf_eq : ((((p - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) = (q : ℂ) := by
      rw [hp1_eq]; push_cast; ring
    have h2q : (2 : ℂ) ^ (2 * q) = (2 : ℂ) ^ q * (2 : ℂ) ^ q := by rw [two_mul, pow_add]
    have hpiq : (Real.pi : ℂ) ^ (2 * q) = (Real.pi : ℂ) ^ q * (Real.pi : ℂ) ^ q := by
      rw [two_mul, pow_add]
    rw [hhalf_eq, Complex.cpow_natCast, Complex.cpow_natCast, hp1_eq, _root_.zpow_neg, zpow_natCast,
      mul_pow, mul_pow, h2q, hpiq]
    field_simp [hpi_ne]
  -- Simplify analytic unit `((-I u)^p)⁻¹ * ((-2 I u)^(p(p-1)))⁻¹`
  have hunit : ((-Complex.I * u) ^ p)⁻¹ * ((-2 * Complex.I * u) ^ (p * (p - 1)))⁻¹ =
      Complex.I / ((2 : ℂ) ^ (p * (p - 1)) * u ^ (p ^ 2)) := by
    have hfac1 : (-Complex.I * u) ^ p = (-Complex.I) ^ p * u ^ p := mul_pow _ _ _
    have hfac2 : (-2 * Complex.I * u) ^ (p * (p - 1)) =
        (2 : ℂ) ^ (p * (p - 1)) * (-Complex.I) ^ (p * (p - 1)) * u ^ (p * (p - 1)) := by
      rw [show (-2 : ℂ) * Complex.I * u = 2 * (-Complex.I) * u by ring, mul_pow, mul_pow]
    have hexp_p2 : p + p * (p - 1) = p ^ 2 := by
      have : 1 ≤ p := hp.one_le
      calc p + p * (p - 1) = p * (1 + (p - 1)) := by ring
        _ = p * p := by rw [add_tsub_cancel_of_le this]
        _ = p ^ 2 := (sq p).symm
    rw [hfac1, hfac2, ← mul_inv]
    have hprod_den : (-Complex.I) ^ p * u ^ p *
        ((2 : ℂ) ^ (p * (p - 1)) * (-Complex.I) ^ (p * (p - 1)) * u ^ (p * (p - 1))) =
        (-Complex.I) * ((2 : ℂ) ^ (p * (p - 1)) * u ^ (p ^ 2)) := by
      calc (-Complex.I) ^ p * u ^ p *
            ((2 : ℂ) ^ (p * (p - 1)) * (-Complex.I) ^ (p * (p - 1)) * u ^ (p * (p - 1)))
          = ((-Complex.I) ^ p * (-Complex.I) ^ (p * (p - 1))) *
              ((2 : ℂ) ^ (p * (p - 1)) * (u ^ p * u ^ (p * (p - 1)))) := by ring
        _ = (-Complex.I) ^ (p ^ 2) * ((2 : ℂ) ^ (p * (p - 1)) * u ^ (p ^ 2)) := by
            rw [← pow_add, ← pow_add, hexp_p2]
        _ = (-Complex.I) * ((2 : ℂ) ^ (p * (p - 1)) * u ^ (p ^ 2)) := by rw [hnegI_p2]
    rw [hprod_den]
    have hIinv : (-Complex.I)⁻¹ = Complex.I :=
      inv_eq_of_mul_eq_one_right (by simp [Complex.I_mul_I])
    rw [mul_inv, hIinv, div_eq_mul_inv]
  -- Simplify `D^(h+1) = c^(h+1) / u^(h+1)` and `-((-2p)^h / (2 D^(h+1)))`
  have hD_pow : D ^ (h + 1) = c ^ (h + 1) / u ^ (h + 1) := by
    dsimp only [D]
    rw [div_pow, mul_pow, hI_h1, one_mul]
  have hrad_val : -((-2 * (p : ℂ)) ^ h / (2 * D ^ (h + 1))) =
      ((2 : ℂ) ^ h * (p : ℂ) ^ h * u ^ (h + 1)) / (2 * c ^ (h + 1)) := by
    rw [hD_pow, show (-2 : ℂ) * (p : ℂ) = (-1 : ℂ) * (2 * (p : ℂ)) by ring,
      mul_pow, hneg1_h, mul_pow]
    field_simp [hu_ne, hc_ne]
  -- Match exact exponent identities for `2` and `u`
  have hh1_eq : h + 1 = 2 * q * (q + 1) := by
    have hpos : 1 ≤ 2 * q * (q + 1) := by nlinarith
    rw [hh_eq]; exact Nat.sub_add_cancel hpos
  have hpp1_eq : p * (p - 1) = 2 * (q * (2 * q + 1)) := by
    rw [hp1_eq, hq]; ring
  have hpp1_half : p * (p - 1) / 2 = q * (2 * q + 1) := by
    rw [hpp1_eq, Nat.mul_div_cancel_left _ two_pos]
  have h2_exp : q + p * (p - 1) = (h + 1) + p * (p - 1) / 2 := by
    rw [hh1_eq, hpp1_half, hpp1_eq]; ring
  have hu_exp : p ^ 2 = (h + 1) + (h + 2) := by
    have h2 : h + 2 = 2 * q * (q + 1) + 1 := by omega
    rw [hp_sq_eq, hh1_eq, h2]; ring
  -- Assemble LHS = RHS
  unfold isingSaddleAmplitude mehtaHermiteSphereIntegral
  dsimp only [α, ζ, h, u, c] at hprod_split h2pi_pow hunit hrad_val hprod_2pow hI_h ⊢
  rw [hprod_split, hunit, hrad_val, hprod_2pow]
  have hpi_pow_ne : ((Real.pi : ℂ) ^ ((((p - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [show ((((p - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) = (q : ℂ) by rw [hp1_eq]; push_cast; ring,
      Complex.cpow_natCast]
    exact pow_ne_zero q hpi_ne
  -- Substitute `h2pi_pow` by grouping the `(2π)` powers first
  have hgroup :
      (2 : ℂ) * 2 * (isingPrefactorAt ζ / ↑p.factorial) *
        ((2 * ↑Real.pi) ^ (-(p - 1 : ℕ) : ℤ) / ↑√↑p) *
        ((2 * ↑Real.pi) ^ ((((p - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) *
          (↑p.factorial * ∏ l ∈ Finset.Icc 1 (p - 1), (l.factorial : ℂ)) /
          (2 ^ h * ↑h.factorial)) *
        (Complex.I / (2 ^ (p * (p - 1)) * u ^ p ^ 2)) *
        (2 ^ h * (p : ℂ) ^ h * u ^ (h + 1) / (2 * c ^ (h + 1))) =
      ((2 * ↑Real.pi) ^ (-(p - 1 : ℕ) : ℤ) * (2 * ↑Real.pi) ^ ((((p - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
        ((2 : ℂ) * 2 * (isingPrefactorAt ζ / ↑p.factorial) / ↑√↑p *
          (↑p.factorial * ∏ l ∈ Finset.Icc 1 (p - 1), (l.factorial : ℂ)) /
          (2 ^ h * ↑h.factorial) *
          (Complex.I / (2 ^ (p * (p - 1)) * u ^ p ^ 2)) *
          (2 ^ h * (p : ℂ) ^ h * u ^ (h + 1) / (2 * c ^ (h + 1)))) := by ring
  rw [hgroup, h2pi_pow]
  have hRHS_simp :
      (-2 : ℂ) * isingPrefactorAt ζ * (((p : ℂ) * Complex.I * u) ^ h / (2 * u ^ 2 * c) ^ (h + 1)) *
        ((∏ l ∈ Finset.Icc 1 (p - 1), (l.factorial : ℂ)) / 2 ^ (p * (p - 1) / 2) /
          (↑√↑p * (Real.pi : ℂ) ^ ((((p - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * ↑h.factorial)) =
      2 * Complex.I * isingPrefactorAt ζ * (p : ℂ) ^ h * u ^ h *
        (∏ l ∈ Finset.Icc 1 (p - 1), (l.factorial : ℂ)) /
        (2 ^ (h + 1) * u ^ (2 * (h + 1)) * c ^ (h + 1) * 2 ^ (p * (p - 1) / 2) *
          ↑√↑p * (Real.pi : ℂ) ^ ((((p - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * ↑h.factorial) := by
    rw [mul_pow, mul_pow, hI_h, mul_pow, mul_pow, ← pow_mul]
    ring
  rw [hRHS_simp]
  have h2pow_eq : (2 : ℂ) ^ q * (2 : ℂ) ^ (p * (p - 1)) =
      (2 : ℂ) ^ (h + 1) * (2 : ℂ) ^ (p * (p - 1) / 2) := by
    rw [← pow_add, ← pow_add, h2_exp]
  have hupow_eq : u ^ (p ^ 2) = u ^ (h + 1) * u ^ (h + 2) := by rw [← pow_add, hu_exp]
  have hu2_eq : u ^ (2 * (h + 1)) = u ^ h * u ^ (h + 2) := by
    rw [← pow_add]; congr 1; omega
  have h2h1_eq : (2 : ℂ) ^ (h + 1) = (2 : ℂ) ^ q * (2 : ℂ) ^ (p * (p - 1)) / (2 : ℂ) ^ (p * (p - 1) / 2) := by
    rw [eq_div_iff (pow_ne_zero _ two_ne_zero), ← pow_add, ← pow_add, h2_exp]
  rw [hu2_eq, hupow_eq, h2h1_eq]
  field_simp [hu_ne, hc_ne, hpf_ne, hhf_ne, hsp_ne, hpi_pow_ne]

/-! ### Elementary FTC Radial Integral Vanishing Lemmas (Explicit `O(√ε)` & `O(ε)` Rates) -/

private lemma log_one_add_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  have hpos : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hlog : Real.log (1 + x) = 2 * Real.log (Real.sqrt (1 + x)) := by
    conv_lhs => rw [← hsq, Real.log_pow]
    push_cast; ring
  rw [hlog]
  have h1 : Real.log (Real.sqrt (1 + x)) ≤ Real.sqrt (1 + x) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  have h2 : Real.sqrt (1 + x) ≤ 1 + Real.sqrt x := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by
      have : (1 + Real.sqrt x) ^ 2 = 1 + 2 * Real.sqrt x + x := by
        rw [add_sq, Real.sq_sqrt hx]; ring
      linarith [Real.sqrt_nonneg x]⟩
  linarith

private lemma ftc_int_r_div_eps_add_r2 {ε lam : ℝ} (hε : 0 < ε) :
    ∫ r : ℝ in (0 : ℝ)..lam, r / (ε + r ^ 2) = Real.log (1 + lam ^ 2 / ε) / 2 := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) lam,
      HasDerivAt (fun x : ℝ => Real.log (ε + x ^ 2) / 2) (r / (ε + r ^ 2)) r := by
    intro r _
    have hpos : 0 < ε + r ^ 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => ε + x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add ε
    refine ((h1.log hpos.ne').div_const 2).congr_deriv ?_; field_simp [hpos.ne']
  have hint : IntervalIntegrable (fun r : ℝ => r / (ε + r ^ 2)) volume 0 lam :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_id
      (continuousOn_const.add (continuousOn_id.pow 2)) fun r _ => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [zero_pow two_ne_zero, add_zero]
  rw [← sub_div, ← Real.log_div (by positivity) hε.ne', add_div, div_self hε.ne']

private lemma ftc_int_r_div_eps_add_r2_sq {ε lam : ℝ} (hε : 0 < ε) :
    ∫ r : ℝ in (0 : ℝ)..lam, r / (ε + r ^ 2) ^ 2 ≤ 1 / (2 * ε) := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) lam,
      HasDerivAt (fun x : ℝ => -(2 * (ε + x ^ 2))⁻¹) (r / (ε + r ^ 2) ^ 2) r := by
    intro r _
    have hpos : 0 < ε + r ^ 2 := by positivity
    have h0 : HasDerivAt (fun x : ℝ => ε + x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add ε
    have h1 : HasDerivAt (fun x : ℝ => 2 * (ε + x ^ 2)) (2 * (2 * r)) r := h0.const_mul 2
    have h2 := (h1.inv (by positivity : 2 * (ε + r ^ 2) ≠ 0)).neg
    refine h2.congr_deriv ?_; field_simp [hpos.ne']
  have hint : IntervalIntegrable (fun r : ℝ => r / (ε + r ^ 2) ^ 2) volume 0 lam :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_id
      ((continuousOn_const.add (continuousOn_id.pow 2)).pow 2) fun r _ => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hpos_lam : 0 ≤ (2 * (ε + lam ^ 2))⁻¹ := by positivity
  simp only [zero_pow two_ne_zero, add_zero, one_div, sub_neg_eq_add]; linarith

private lemma ftc_int_r_div_eps_add_r2_three_halves {ε lam : ℝ} (hε : 0 < ε) :
    ∫ r : ℝ in (0 : ℝ)..lam, r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2)) ≤ 1 / Real.sqrt ε := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) lam,
      HasDerivAt (fun x : ℝ => -(Real.sqrt (ε + x ^ 2))⁻¹)
        (r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2))) r := by
    intro r _
    have hpos : 0 < ε + r ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (ε + r ^ 2) := Real.sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun x : ℝ => ε + x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add ε
    have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (ε + x ^ 2)) (2 * r / (2 * Real.sqrt (ε + r ^ 2))) r :=
      h1.sqrt hpos.ne'
    have h3 := (h2.inv hsq_pos.ne').neg
    refine h3.congr_deriv ?_
    have hsq : Real.sqrt (ε + r ^ 2) ^ 2 = ε + r ^ 2 := Real.sq_sqrt hpos.le
    rw [neg_div, neg_neg, hsq]
    field_simp [hsq_pos.ne', hpos.ne']
  have hint : IntervalIntegrable (fun r : ℝ => r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2))) volume 0 lam :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_id
      ((continuousOn_const.add (continuousOn_id.pow 2)).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (continuousOn_id.pow 2))))
      fun r _ => mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [zero_pow two_ne_zero, add_zero, one_div]
  have hnn : 0 ≤ (Real.sqrt (ε + lam ^ 2))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hsub : -(Real.sqrt (ε + lam ^ 2))⁻¹ - -(Real.sqrt ε)⁻¹ =
      (Real.sqrt ε)⁻¹ - (Real.sqrt (ε + lam ^ 2))⁻¹ := by ring
  linarith

private lemma radial_eps_log_bound {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) :
    ε * (Real.log (1 + lam ^ 2 / ε) / 2) ≤ lam * Real.sqrt ε := by
  have h1 := log_one_add_le_two_sqrt (show 0 ≤ lam ^ 2 / ε by positivity)
  have hsq : Real.sqrt (lam ^ 2 / ε) = lam / Real.sqrt ε := by
    rw [Real.sqrt_div (sq_nonneg lam), Real.sqrt_sq hlam]
  rw [hsq] at h1
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  calc ε * (Real.log (1 + lam ^ 2 / ε) / 2)
      ≤ ε * ((2 * (lam / Real.sqrt ε)) / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 zero_le_two) hε.le
    _ = lam * Real.sqrt ε := by
        have hmul : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
        field_simp [hsq_pos.ne']
        nlinarith [hmul]

private lemma complex_inv_pow_diff_bound (m : ℕ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {M : ℝ} (hM : 0 < M) (haM : M ≤ ‖a‖) (hbM : M ≤ ‖b‖) :
    ‖a⁻¹ ^ m - b⁻¹ ^ m‖ ≤ (m : ℝ) * ‖a - b‖ / M ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
      have hrew : a⁻¹ ^ (k + 1) - b⁻¹ ^ (k + 1) =
          a⁻¹ * (a⁻¹ ^ k - b⁻¹ ^ k) + (a⁻¹ - b⁻¹) * b⁻¹ ^ k := by ring
      rw [hrew]
      have h1 : ‖a⁻¹‖ ≤ M⁻¹ := by rw [norm_inv]; exact inv_anti₀ hM haM
      have h2 : ‖b⁻¹‖ ≤ M⁻¹ := by rw [norm_inv]; exact inv_anti₀ hM hbM
      have hdiff : ‖a⁻¹ - b⁻¹‖ ≤ ‖a - b‖ / M ^ 2 := by
        have heq : a⁻¹ - b⁻¹ = -(a - b) / (a * b) := by field_simp [ha, hb]; ring
        rw [heq, norm_div, norm_neg, norm_mul]
        exact div_le_div₀ (norm_nonneg _) le_rfl (by positivity)
          (by rw [sq]; exact mul_le_mul haM hbM hM.le (norm_nonneg a))
      have hterm1 : ‖a⁻¹ * (a⁻¹ ^ k - b⁻¹ ^ k)‖ ≤ (k : ℝ) * ‖a - b‖ / M ^ (k + 2) := by
        rw [norm_mul]
        calc ‖a⁻¹‖ * ‖a⁻¹ ^ k - b⁻¹ ^ k‖
            ≤ M⁻¹ * ((k : ℝ) * ‖a - b‖ / M ^ (k + 1)) :=
              mul_le_mul h1 ih (norm_nonneg _) (inv_nonneg.mpr hM.le)
          _ = (k : ℝ) * ‖a - b‖ / M ^ (k + 2) := by
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
              ring
      have hterm2 : ‖(a⁻¹ - b⁻¹) * b⁻¹ ^ k‖ ≤ ‖a - b‖ / M ^ (k + 2) := by
        rw [norm_mul, norm_pow]
        calc ‖a⁻¹ - b⁻¹‖ * ‖b⁻¹‖ ^ k
            ≤ (‖a - b‖ / M ^ 2) * (M⁻¹) ^ k :=
              mul_le_mul hdiff (pow_le_pow_left₀ (norm_nonneg _) h2 k) (pow_nonneg (norm_nonneg _) k) (by positivity)
          _ = ‖a - b‖ / M ^ (k + 2) := by
              rw [inv_pow, pow_add]; field_simp [hM.ne']
      calc ‖a⁻¹ * (a⁻¹ ^ k - b⁻¹ ^ k) + (a⁻¹ - b⁻¹) * b⁻¹ ^ k‖
          ≤ ‖a⁻¹ * (a⁻¹ ^ k - b⁻¹ ^ k)‖ + ‖(a⁻¹ - b⁻¹) * b⁻¹ ^ k‖ := norm_add_le _ _
        _ ≤ (k : ℝ) * ‖a - b‖ / M ^ (k + 2) + ‖a - b‖ / M ^ (k + 2) := add_le_add hterm1 hterm2
        _ = ((k + 1 : ℕ) : ℝ) * ‖a - b‖ / M ^ (k + 2) := by push_cast; ring

/-- **Purely Imaginary Quadratic Denominator Lower Bound:**
For `p > 0`, `D = i * d_im`, `ε > 0`, `r : ℝ`:
`(min (2 * p) |d_im| / 2) * (ε + r^2) ≤ ‖2 * p * ε + D * r^2‖`. -/
private lemma norm_quad_denom_lb {p d_im ε r : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    (min (2 * p) |d_im| / 2) * (ε + r ^ 2) ≤
      ‖2 * (p : ℂ) * (ε : ℂ) + (Complex.I * (d_im : ℂ)) * (r : ℂ) ^ 2‖ := by
  set z : ℂ := 2 * (p : ℂ) * (ε : ℂ) + (Complex.I * (d_im : ℂ)) * (r : ℂ) ^ 2
  have hre : z.re = 2 * p * ε := by
    dsimp only [z]; simp [Complex.mul_re, Complex.mul_im, sq]
  have him : z.im = d_im * r ^ 2 := by
    dsimp only [z]; simp [Complex.mul_re, Complex.mul_im, sq]
  have h1 : 2 * p * ε ≤ ‖z‖ := by
    rw [← abs_of_pos (by positivity : 0 < 2 * p * ε), ← hre]; exact Complex.abs_re_le_norm z
  have h2 : |d_im| * r ^ 2 ≤ ‖z‖ := by
    rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul, ← him]; exact Complex.abs_im_le_norm z
  have hm : min (2 * p) |d_im| * (ε + r ^ 2) ≤ 2 * p * ε + |d_im| * r ^ 2 := by
    have h1m : min (2 * p) |d_im| ≤ 2 * p := min_le_left _ _
    have h2m : min (2 * p) |d_im| ≤ |d_im| := min_le_right _ _
    nlinarith [sq_nonneg r]
  linarith

/-- **GLUE INTERFACE 2 CLOSED — Nonlinear Morse-Lemma Remainder Domination & Derivation of `hXp_blowup`:**
Given a holomorphic `p`-particle sector `X_p` on an open disk-side collar `U` around a primitive
odd-prime root `ζ = exp(2π i j / p)` (`p ≥ 5` prime, `p ∤ j`), whose `(h + 1)`-th radial derivative
`d^(h+1)/dε^(h+1) [X_p((1 - ε) ζ)]` admits the local Morse spherical decomposition over
`(r, ω) ∈ [0, r₁] × Ω` (`Ω` finite measure space representing `S^{p-2} ⊂ {∑ t_i = 0}`):
- Non-radial Morse denominator `L(ε, r, ω) = 2 p ε + D r² + R(ε, r, ω)` with `D = i cos α / sin α`
  and `‖R(ε, r, ω)‖ ≤ C_R (ε² + ε r + r³)`,
- Leading pole numerator `c₀(ω) r^(2h+1) + N_rem(ε, r, ω)` with `‖N_rem‖ ≤ C_N (ε + r) r^(2h+1)` and
  angular integral `∫ ω in Ω, c₀ ω ∂μ_Ω` equal to the exact Proposition 3.3 Mehta-Hermite prefactor,
- Lower-pole Faà di Bruno terms `‖G_low(ε, r, ω)‖ ≤ C_low ∑_{k=0}^h r^(2h+1) / (ε + r²)^(k+1)`,
- Bounded away-from-saddle remainder `G_out(ε)` (`‖G_out ε‖ ≤ M_out`),
proves unconditionally that all nonlinear Morse, numerator, lower-pole, and exterior remainders
vanish at explicit `O(√ε)` rate and derives the exact blowup limit `hXp_blowup`:
`Tendsto (fun ε => ε * iteratedDeriv ((p^2 - 1) / 2) X_p ((1 - ε) * ζ)) (𝓝[>] 0) (𝓝 (h! * A_p(ζ) / (-ζ)^((p^2 - 1) / 2)))`
with strictly positive modulus! -/
theorem nonlinear_morse_saddle_blowup
    {Ω : Type*} [MeasurableSpace Ω] {μ_Ω : Measure Ω} [IsFiniteMeasure μ_Ω]
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    {U : Set ℂ} (hU : IsOpen U) {X_p : ℂ → ℂ} (hXp_diff : DifferentiableOn ℂ X_p U)
    {ε₀ r₁ : ℝ} (hε₀ : 0 < ε₀) (hr₁ : 0 < r₁)
    (hray_U : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * j / p : ℝ) : ℂ))) ∈ U)
    {L R N_rem G_low : ℝ → ℝ → Ω → ℂ} {c₀ : Ω → ℂ} {G_out : ℝ → ℂ}
    {C_R C_N C_low M_out : ℝ} (hCR : 0 ≤ C_R) (hCN : 0 ≤ C_N) (hClow : 0 ≤ C_low) (hMout : 0 ≤ M_out)
    (hc₀_int : Integrable c₀ μ_Ω)
    (hL_decomp : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω,
      L ε r ω = 2 * (p : ℂ) * (ε : ℂ) +
        (Complex.I * (Real.cos (2 * Real.pi * j / p) : ℂ) / (Real.sin (2 * Real.pi * j / p) : ℂ)) *
          (r : ℂ) ^ 2 + R ε r ω)
    (hR_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω,
      ‖R ε r ω‖ ≤ C_R * (ε ^ 2 + ε * r + r ^ 3))
    (hN_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω,
      ‖N_rem ε r ω‖ ≤ C_N * (ε + r) * r ^ (2 * ((p ^ 2 - 3) / 2) + 1))
    (hGlow_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω,
      ‖G_low ε r ω‖ ≤ C_low * ∑ k ∈ Finset.range ((p ^ 2 - 3) / 2 + 1),
        r ^ (2 * ((p ^ 2 - 3) / 2) + 1) / (ε + r ^ 2) ^ (k + 1))
    (hGout_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ‖G_out ε‖ ≤ M_out)
    (hL_ne : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω, L ε r ω ≠ 0)
    -- Uniform lower bound on `L` in the outer annulus `[r_*, r₁]` (compact away from the saddle)
    (hL_away : ∀ r_star ∈ Ioo (0 : ℝ) r₁, ∃ c_away > 0,
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc r_star r₁, ∀ ω : Ω, c_away ≤ ‖L ε r ω‖)
    -- Integrability of the radial slices for each `ε ∈ (0, ε₀)`
    (hslice_int : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) =>
        ((-2 * (p : ℂ)) ^ ((p ^ 2 - 3) / 2 + 1) * (((p ^ 2 - 3) / 2 + 1).factorial : ℂ)) *
          ((c₀ ω * (r : ℂ) ^ (2 * ((p ^ 2 - 3) / 2) + 1) + N_rem ε r ω) /
            L ε r ω ^ ((p ^ 2 - 3) / 2 + 2)) + G_low ε r ω)
        (μ_Ω.prod ((volume : Measure ℝ).restrict (Ioc 0 r₁))))
    (hL0_int : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) =>
        ((-2 * (p : ℂ)) ^ ((p ^ 2 - 3) / 2 + 1) * (((p ^ 2 - 3) / 2 + 1).factorial : ℂ)) *
          (c₀ ω * (r : ℂ) ^ (2 * ((p ^ 2 - 3) / 2) + 1) /
            (2 * (p : ℂ) * (ε : ℂ) +
              (Complex.I * (Real.cos (2 * Real.pi * j / p) : ℂ) /
                (Real.sin (2 * Real.pi * j / p) : ℂ)) * (r : ℂ) ^ 2) ^ ((p ^ 2 - 3) / 2 + 2)))
        (μ_Ω.prod ((volume : Measure ℝ).restrict (Ioc 0 r₁))))
    -- Exact angular Mehta-Hermite spherical integral normalization
    (hMehta_ang :
      let α : ℝ := 2 * Real.pi * j / p
      let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
      let u : ℂ := (Real.sin α : ℂ)
      (∫ ω : Ω, c₀ ω ∂μ_Ω) =
        (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ζ / (p.factorial : ℂ)) *
          (((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) / (Real.sqrt p : ℂ)) *
          mehtaHermiteSphereIntegral p *
          (((-Complex.I * u) ^ p)⁻¹ * ((-2 * Complex.I * u) ^ (p * (p - 1)))⁻¹))
    -- Exact radial derivative representation of `X_p((1 - ε) ζ)`
    (hXp_rep : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      iteratedDeriv ((p ^ 2 - 1) / 2)
          (fun t : ℝ => X_p (((1 - t : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * j / p : ℝ) : ℂ)))) ε =
        (∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁,
          (((-2 * (p : ℂ)) ^ ((p ^ 2 - 3) / 2 + 1) * (((p ^ 2 - 3) / 2 + 1).factorial : ℂ)) *
            ((c₀ ω * (r : ℂ) ^ (2 * ((p ^ 2 - 3) / 2) + 1) + N_rem ε r ω) /
              L ε r ω ^ ((p ^ 2 - 3) / 2 + 2)) + G_low ε r ω)) ∂μ_Ω) + G_out ε) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * j / p))
    let h : ℕ := (p ^ 2 - 3) / 2
    let r_sing : ℕ := (p ^ 2 - 1) / 2
    0 < ‖((h.factorial : ℂ) * isingSaddleAmplitude p j) / (-ζ) ^ r_sing‖ ∧
    Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing X_p (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((h.factorial : ℂ) * isingSaddleAmplitude p j) / (-ζ) ^ r_sing)) := by
  intro ζ h r_sing
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set α : ℝ := 2 * Real.pi * j / p
  have hζ_eq : ζ = Complex.exp (Complex.I * (α : ℂ)) := by
    dsimp only [ζ, α]; push_cast; ring_nf
  have hr_sing_eq : r_sing = h + 1 := by
    obtain ⟨q, hq⟩ := hp_odd
    have hsq : p ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hq]; ring
    set M := q * (q + 1)
    have hM1 : 1 ≤ M := by dsimp only [M]; nlinarith [hp5, hq]
    dsimp only [r_sing, h]; rw [hsq]; omega
  set u : ℂ := (Real.sin α : ℂ)
  set c : ℂ := (Real.cos α : ℂ)
  set d_im : ℝ := Real.cos α / Real.sin α
  set D : ℂ := Complex.I * c / u
  have hD_eq : D = Complex.I * (d_im : ℂ) := by
    dsimp only [D, d_im, c, u]; push_cast; ring
  have hamp_pos := (IsingProp21.norm_isingSaddleAmplitude_eq_and_pos hp hp_odd j hj).2.1
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [hζ_eq, show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I α
  have hζ_ne : (-ζ) ^ r_sing ≠ 0 :=
    pow_ne_zero r_sing (neg_ne_zero.mpr (norm_pos_iff.mp (by rw [hζ_norm]; exact zero_lt_one)))
  have hL_pos : 0 < ‖((h.factorial : ℂ) * isingSaddleAmplitude p j) / (-ζ) ^ r_sing‖ := by
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, hζ_norm, one_pow, div_one]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos h)) hamp_pos
  -- Nonvanishing of `sin α` and `cos α`
  obtain ⟨hu_ne_r, hc_ne_r⟩ := sin_and_cos_prime_root_ne_zero hp hp_odd j hj
  have hd_im_ne : d_im ≠ 0 := div_ne_zero hc_ne_r hu_ne_r
  have hD_im_ne : D.im ≠ 0 := by
    rw [hD_eq]; simp [Complex.mul_im, hd_im_ne]
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  -- Core quadratic denominator constant `c_L > 0`
  set c_L : ℝ := min (2 * (p : ℝ)) |d_im| / 2
  have hcL_pos : 0 < c_L := div_pos (lt_min (by positivity) (abs_pos.mpr hd_im_ne)) two_pos
  -- Inner cutoff `r_* ∈ (0, r₁)` and `ε_* ∈ (0, ε₀]` where `‖R‖ ≤ (c_L / 2) (ε + r^2)`
  set r_star : ℝ := min (r₁ / 2) (c_L / (8 * (C_R + 1)))
  have hr_star_pos : 0 < r_star := lt_min (half_pos hr₁) (by positivity)
  have hr_star_lt : r_star < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁)
  set ε_star : ℝ := min 1 (min ε₀ (min (c_L / (8 * (C_R + 1))) (r_star ^ 2)))
  have hε_star_pos : 0 < ε_star :=
    lt_min one_pos (lt_min hε₀ (lt_min (by positivity) (pow_pos hr_star_pos 2)))
  -- Lower bound on `‖L₀‖` and `‖L‖` on `[0, r_*]`
  have hL0_lb : ∀ ε : ℝ, 0 < ε → ∀ r : ℝ,
      c_L * (ε + r ^ 2) ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := fun ε hε r => by
    rw [hD_eq]
    have h := norm_quad_denom_lb (p := (p : ℝ)) (d_im := d_im) (ε := ε) (r := r) hp_pos_r hε
    simpa only [Complex.ofReal_natCast] using h
  have hL_inner_lb : ∀ ε ∈ Ioo (0 : ℝ) ε_star, ∀ r ∈ Icc (0 : ℝ) r_star, ∀ ω : Ω,
      (c_L / 2) * (ε + r ^ 2) ≤ ‖L ε r ω‖ := by
    intro ε hε r hr ω
    have hε0' : ε ∈ Ioo (0 : ℝ) ε₀ := ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hr1' : r ∈ Icc (0 : ℝ) r₁ := ⟨hr.1, hr.2.trans hr_star_lt.le⟩
    have hL_eq : L ε r ω = 2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 + R ε r ω :=
      hL_decomp ε hε0' r hr1' ω
    rw [hL_eq]
    have hL0 := hL0_lb ε hε.1 r
    have hR := hR_bd ε hε0' r hr1' ω
    have hε_le : ε ≤ c_L / (8 * (C_R + 1)) :=
      hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_le : r ≤ c_L / (8 * (C_R + 1)) := hr.2.trans (min_le_right _ _)
    have hCR_ε : C_R * ε ≤ c_L / 8 := by
      have h1 : (C_R + 1) * ε ≤ c_L / 8 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C_R + 1))).mp hε_le; linarith
      nlinarith [hε.1]
    have hCR_r : C_R * r ≤ c_L / 8 := by
      have h1 : (C_R + 1) * r ≤ c_L / 8 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C_R + 1))).mp hr_le; linarith
      nlinarith [hr.1]
    have hR_small : ‖R ε r ω‖ ≤ (c_L / 2) * (ε + r ^ 2) := by
      have h3 : C_R * (ε ^ 2 + ε * r + r ^ 3) ≤ (c_L / 2) * (ε + r ^ 2) := by
        have h_e2 : C_R * ε ^ 2 ≤ (c_L / 8) * ε := by nlinarith [hε.1]
        have h_er : C_R * (ε * r) ≤ (c_L / 8) * ε := by nlinarith [hε.1]
        have h_r3 : C_R * r ^ 3 ≤ (c_L / 8) * r ^ 2 := by nlinarith [sq_nonneg r]
        nlinarith [hε.1, sq_nonneg r]
      exact hR.trans h3
    have htri := norm_sub_le (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 + R ε r ω) (R ε r ω)
    rw [add_sub_cancel_right] at htri
    have hhalf : (c_L / 2) * (ε + r ^ 2) + (c_L / 2) * (ε + r ^ 2) = c_L * (ε + r ^ 2) := by ring
    linarith
  -- Away-from-saddle lower bound on `[r_*, r₁]`
  obtain ⟨c_away, hc_away_pos, hL_aw⟩ := hL_away r_star ⟨hr_star_pos, hr_star_lt⟩
  -- Step 1: Quadratic model radial limit (directly invoking `IsingProp21.quadratic_saddle_model_radial_limit`)
  set K_p : ℂ := (-2 * (p : ℂ)) ^ (h + 1) * ((h + 1).factorial : ℂ)
  set C_ang : ℂ := ∫ ω : Ω, c₀ ω ∂μ_Ω
  have hquad_raw := IsingProp21.quadratic_saddle_model_radial_limit h hp_pos_r hr₁ (D := D) (Or.inr hD_im_ne)
  have hquad_scaled :
      Tendsto
        (fun ε : ℝ =>
          (ε : ℂ) * (∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁,
            K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) /
              (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2))) ∂μ_Ω))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((h.factorial : ℂ) * isingSaddleAmplitude p j)) := by
    have hmul_lim := hquad_raw.const_mul (C_ang * (h.factorial : ℂ))
    simp only [Complex.ofReal_natCast] at hmul_lim
    have htarget : C_ang * (h.factorial : ℂ) * (-((-2 * (p : ℂ)) ^ h / (2 * D ^ (h + 1)))) =
        (h.factorial : ℂ) * isingSaddleAmplitude p j := by
      have hmh := mehta_hermite_saddle_amplitude_eq hp hp_odd j hj
      have hCang_eq : C_ang =
          (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ζ / (p.factorial : ℂ)) *
            (((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) / (Real.sqrt p : ℂ)) *
            mehtaHermiteSphereIntegral p *
            (((-Complex.I * u) ^ p)⁻¹ * ((-2 * Complex.I * u) ^ (p * (p - 1)))⁻¹) := by
        simpa only [C_ang, hζ_eq, α, u] using hMehta_ang
      rw [hCang_eq]
      have hmh' : (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ζ / (p.factorial : ℂ)) *
          (((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) / (Real.sqrt p : ℂ)) *
          mehtaHermiteSphereIntegral p *
          (((-Complex.I * u) ^ p)⁻¹ * ((-2 * Complex.I * u) ^ (p * (p - 1)))⁻¹) *
          (-((-2 * (p : ℂ)) ^ h / (2 * D ^ (h + 1)))) = isingSaddleAmplitude p j := by
        simpa only [hζ_eq, α, h, u, c, D] using hmh
      linear_combination (h.factorial : ℂ) * hmh'
    rw [htarget] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (_hε : 0 < ε)
    have hpull : (∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁,
        K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) /
          (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2))) ∂μ_Ω) =
        C_ang * (K_p * ∫ r : ℝ in (0 : ℝ)..r₁,
          (r : ℂ) ^ (2 * h + 1) / (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2)) := by
      have hrw : ∀ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁,
          K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) /
            (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2))) =
          c₀ ω * (K_p * ∫ r : ℝ in (0 : ℝ)..r₁,
            (r : ℂ) ^ (2 * h + 1) / (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2)) := by
        intro ω
        have h1 : (fun r : ℝ => K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) /
            (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2))) =
            fun r : ℝ => (c₀ ω * K_p) * ((r : ℂ) ^ (2 * h + 1) /
              (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2)) := by ext r; ring
        rw [h1, intervalIntegral.integral_const_mul]; ring
      simp_rw [hrw]
      rw [integral_mul_const]
    rw [hpull]
    have hhf_ne : (h.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
    dsimp only [K_p]; field_simp [hhf_ne]
  -- Step 2: Uniform `O(√ε)` bound on the entire perturbation remainder!
  set M_c0 : ℝ := ∫ ω : Ω, ‖c₀ ω‖ ∂μ_Ω
  have hM_c0_nn : 0 ≤ M_c0 := integral_nonneg fun _ => norm_nonneg _
  set M_Ω : ℝ := (μ_Ω Set.univ).toReal
  have hM_Ω_nn : 0 ≤ M_Ω := ENNReal.toReal_nonneg
  have hM_kp : 0 ≤ ‖K_p‖ := norm_nonneg K_p
  set C_tot : ℝ :=
    ‖K_p‖ * M_c0 * (((h + 2 : ℕ) : ℝ) * C_R / (c_L / 2) ^ (h + 3)) * (1 / 2 + 1 / 4 + 1) +
    ‖K_p‖ * M_Ω * (C_N / (c_L / 2) ^ (h + 2)) * (1 / 2 + 1) +
    M_Ω * C_low * ((h + 1 : ℕ) : ℝ) * max 1 (r_star ^ (2 * h)) * r_star +
    (‖K_p‖ * M_c0 * (r₁ ^ (2 * h + 1) * r₁) * (1 / c_away ^ (h + 2) + 1 / (c_L * r_star ^ 2) ^ (h + 2)) +
      ‖K_p‖ * M_Ω * (C_N * (ε₀ + r₁) * r₁ ^ (2 * h + 1) * r₁) / c_away ^ (h + 2) +
      M_Ω * C_low * ((h + 1 : ℕ) : ℝ) * (r₁ ^ (2 * h + 1) * r₁) * max 1 ((r_star ^ 2)⁻¹ ^ (h + 1)) +
      M_out) * Real.sqrt ε_star
  have hrem_bound : ∀ ε ∈ Ioo (0 : ℝ) ε_star,
      ‖(ε : ℂ) * (iteratedDeriv r_sing
            (fun t : ℝ => X_p (((1 - t : ℝ) : ℂ) * ζ)) ε -
          ∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁,
            K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) /
              (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2))) ∂μ_Ω)‖ ≤
        C_tot * Real.sqrt ε := by
    intro ε hε
    have hε_pos : 0 < ε := hε.1
    have hε0' : ε ∈ Ioo (0 : ℝ) ε₀ := ⟨hε_pos, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hε_le1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
    have hε_lt_1 : Real.sqrt ε ≤ Real.sqrt ε_star := Real.sqrt_le_sqrt hε.2.le
    have hε_le_sqrt : ε ≤ Real.sqrt ε_star * Real.sqrt ε := by
      have h1 : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.1.le
      nlinarith [Real.sqrt_nonneg ε]
    have hε_le_sq : ε ≤ Real.sqrt ε := by
      have h1 : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.1.le
      have h2 : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε_le1
      nlinarith [Real.sqrt_nonneg ε]
    have hrep : iteratedDeriv r_sing (fun t : ℝ => X_p (((1 - t : ℝ) : ℂ) * ζ)) ε =
        (∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁,
          (K_p * ((c₀ ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) / L ε r ω ^ (h + 2)) + G_low ε r ω)) ∂μ_Ω) +
          G_out ε := by
      simpa only [r_sing, h, K_p, hζ_eq, α] using hXp_rep ε hε0'
    -- Combine integrals on `Ω × (0, r₁]`
    have hdiff_int := (hslice_int ε hε0').sub (hL0_int ε hε0')
    have hsub_eq :
        (∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁,
            (K_p * ((c₀ ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) / L ε r ω ^ (h + 2)) + G_low ε r ω)) ∂μ_Ω) -
          (∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁,
            K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) /
              (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2))) ∂μ_Ω) =
        ∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁,
          (K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) *
              ((L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2)) +
            N_rem ε r ω / L ε r ω ^ (h + 2)) + G_low ε r ω)) ∂μ_Ω := by
      have h1_int : Integrable (fun ω : Ω => ∫ r : ℝ in (0 : ℝ)..r₁,
          (K_p * ((c₀ ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) / L ε r ω ^ (h + 2)) + G_low ε r ω)) μ_Ω := by
        simpa [intervalIntegral.integral_of_le hr₁.le, K_p] using (hslice_int ε hε0').integral_prod_left
      have h2_int : Integrable (fun ω : Ω => ∫ r : ℝ in (0 : ℝ)..r₁,
          K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) /
            (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2))) μ_Ω := by
        simpa [intervalIntegral.integral_of_le hr₁.le, K_p, D] using (hL0_int ε hε0').integral_prod_left
      rw [← integral_sub h1_int h2_int]
      refine integral_congr_ae ?_
      filter_upwards [(hslice_int ε hε0').prod_right_ae, (hL0_int ε hε0').prod_right_ae] with ω hω1 hω2
      simp only [Function.uncurry] at hω1 hω2
      simp only [intervalIntegral.integral_of_le hr₁.le]
      rw [← integral_sub hω1 hω2]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      simp only [div_eq_mul_inv, inv_pow]; ring
    rw [hrep, add_sub_right_comm, hsub_eq, mul_add]
    -- Bound the norm by triangle inequality + split `(0, r₁] = (0, r_*] ∪ (r_*, r₁]`
    set DiffFn : Ω → ℝ → ℂ := fun ω r =>
      K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) *
          ((L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2)) +
        N_rem ε r ω / L ε r ω ^ (h + 2)) + G_low ε r ω
    have hDiff_int_prod : Integrable (Function.uncurry DiffFn)
        (μ_Ω.prod ((volume : Measure ℝ).restrict (Ioc 0 r₁))) := by
      refine hdiff_int.congr (ae_of_all _ fun p => ?_)
      simp only [Pi.sub_apply, Function.uncurry, DiffFn, K_p, D, div_eq_mul_inv, inv_pow]; ring
    -- Pointwise norm domination on `(0, r_*]` and `(r_*, r₁]`
    set g_in : ℝ → ℝ := fun r =>
      (‖K_p‖ * (((h + 2 : ℕ) : ℝ) * C_R / (c_L / 2) ^ (h + 3)) *
        (ε * (r / (ε + r ^ 2) ^ 2) + (Real.sqrt ε / 2) * (r / (ε + r ^ 2) ^ 2) +
          r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2))))
    set g_N : ℝ → ℝ := fun r =>
      (‖K_p‖ * (C_N / (c_L / 2) ^ (h + 2)) *
        (ε * (r / (ε + r ^ 2) ^ 2) + r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2))))
    set g_low : ℝ → ℝ := fun r =>
      (C_low * ((h + 1 : ℕ) : ℝ) * max 1 (r_star ^ (2 * h)) * (r / (ε + r ^ 2)))
    have h_inner_pt : ∀ ω : Ω, ∀ r ∈ Ioc (0 : ℝ) r_star,
        ‖DiffFn ω r‖ ≤ ‖c₀ ω‖ * g_in r + g_N r + g_low r := by
      intro ω r hr
      have hr0 : 0 ≤ r := hr.1.le
      have hr_in : r ∈ Icc (0 : ℝ) r_star := ⟨hr0, hr.2⟩
      have hr1' : r ∈ Icc (0 : ℝ) r₁ := ⟨hr0, hr.2.trans hr_star_lt.le⟩
      have hM_pos : 0 < (c_L / 2) * (ε + r ^ 2) := by positivity
      have hL_bd := hL_inner_lb ε hε r hr_in ω
      have hL0_bd' : (c_L / 2) * (ε + r ^ 2) ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ :=
        le_trans (by nlinarith [hε.1, sq_nonneg r]) (hL0_lb ε hε.1 r)
      have hL0_ne : 2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hM_pos hL0_bd')
      have hpow_diff := complex_inv_pow_diff_bound (h + 2) (hL_ne ε hε0' r hr1' ω) hL0_ne
        hM_pos hL_bd hL0_bd'
      have hL_sub : L ε r ω - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) = R ε r ω := by
        rw [hL_decomp ε hε0' r hr1' ω]; ring
      rw [hL_sub] at hpow_diff
      have hr2h : r ^ (2 * h) ≤ (ε + r ^ 2) ^ h := by
        rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg r) (by linarith [hε.1]) h
      have hr2h1_eq : r ^ (2 * h + 1) = r ^ (2 * h) * r := by ring
      have hsq_r : r ≤ Real.sqrt (ε + r ^ 2) := by
        rw [Real.le_sqrt hr0 (by positivity)]; linarith [hε.1]
      have hamgm : 2 * Real.sqrt ε * r ≤ ε + r ^ 2 := by
        have := sq_nonneg (r - Real.sqrt ε)
        have hsqe : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.1.le
        nlinarith
      -- Term 1 (`R` perturbation)
      have ht1 : ‖K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) *
          ((L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2)))‖ ≤
          ‖c₀ ω‖ * g_in r := by
        rw [norm_mul K_p, norm_mul (c₀ ω * _), norm_mul (c₀ ω), norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr0]
        have hnum_le : r ^ (2 * h + 1) * (ε ^ 2 + ε * r + r ^ 3) / (ε + r ^ 2) ^ (h + 3) ≤
            ε * (r / (ε + r ^ 2) ^ 2) + (Real.sqrt ε / 2) * (r / (ε + r ^ 2) ^ 2) +
              r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2)) := by
          have hden_pos : 0 < ε + r ^ 2 := by positivity
          have hsq_pos : 0 < Real.sqrt (ε + r ^ 2) := Real.sqrt_pos.mpr hden_pos
          have ha1 : r ^ (2 * h + 1) * ε ^ 2 / (ε + r ^ 2) ^ (h + 3) ≤ ε * (r / (ε + r ^ 2) ^ 2) := by
            rw [hr2h1_eq, pow_add _ h 3, pow_succ _ 2]
            have h1 : r ^ (2 * h) * ε ≤ (ε + r ^ 2) ^ h * (ε + r ^ 2) :=
              mul_le_mul hr2h (by linarith [sq_nonneg r]) hε.1.le (by positivity)
            rw [div_le_iff₀ (by positivity)]
            have hrew : ε * (r / (ε + r ^ 2) ^ 2) * ((ε + r ^ 2) ^ h * ((ε + r ^ 2) ^ 2 * (ε + r ^ 2))) =
                ((ε + r ^ 2) ^ h * (ε + r ^ 2)) * (r * ε) := by field_simp [hden_pos.ne']
            rw [hrew]
            calc r ^ (2 * h) * r * ε ^ 2 = (r ^ (2 * h) * ε) * (r * ε) := by ring
              _ ≤ ((ε + r ^ 2) ^ h * (ε + r ^ 2)) * (r * ε) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
          have ha2 : r ^ (2 * h + 1) * (ε * r) / (ε + r ^ 2) ^ (h + 3) ≤
              (Real.sqrt ε / 2) * (r / (ε + r ^ 2) ^ 2) := by
            rw [hr2h1_eq, pow_add _ h 3, pow_succ _ 2]
            have h1 : r ^ (2 * h) * (ε * r) ≤ (ε + r ^ 2) ^ h * ((Real.sqrt ε / 2) * (ε + r ^ 2)) := by
              have h2 : ε * r ≤ (Real.sqrt ε / 2) * (ε + r ^ 2) := by
                have hsqe : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.1.le
                nlinarith [hamgm, Real.sqrt_nonneg ε]
              exact mul_le_mul hr2h h2 (by positivity) (by positivity)
            rw [div_le_iff₀ (by positivity)]
            have hrew : (Real.sqrt ε / 2) * (r / (ε + r ^ 2) ^ 2) *
                ((ε + r ^ 2) ^ h * ((ε + r ^ 2) ^ 2 * (ε + r ^ 2))) =
                ((ε + r ^ 2) ^ h * ((Real.sqrt ε / 2) * (ε + r ^ 2))) * r := by
              field_simp [hden_pos.ne']
            rw [hrew]
            calc r ^ (2 * h) * r * (ε * r) = (r ^ (2 * h) * (ε * r)) * r := by ring
              _ ≤ ((ε + r ^ 2) ^ h * ((Real.sqrt ε / 2) * (ε + r ^ 2))) * r :=
                  mul_le_mul_of_nonneg_right h1 hr0
          have ha3 : r ^ (2 * h + 1) * r ^ 3 / (ε + r ^ 2) ^ (h + 3) ≤
              r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2)) := by
            have hr2h2 : r ^ (2 * h) * r ^ 2 ≤ (ε + r ^ 2) ^ (h + 1) := by
              rw [pow_succ]; exact mul_le_mul hr2h (by linarith [hε.1]) (sq_nonneg r) (pow_nonneg hden_pos.le h)
            rw [div_le_iff₀ (by positivity)]
            have hrew : r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2)) * (ε + r ^ 2) ^ (h + 3) =
                r * ((ε + r ^ 2) ^ (h + 1) * ((ε + r ^ 2) / Real.sqrt (ε + r ^ 2))) := by
              rw [show h + 3 = (h + 1) + 2 by omega, pow_add, sq]; field_simp [hden_pos.ne', hsq_pos.ne']
            rw [hrew]
            have hdiv_sq : (ε + r ^ 2) / Real.sqrt (ε + r ^ 2) = Real.sqrt (ε + r ^ 2) := by
              rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hden_pos.le]
            rw [hdiv_sq]
            calc r ^ (2 * h + 1) * r ^ 3 = r * ((r ^ (2 * h) * r ^ 2) * r) := by ring
              _ ≤ r * ((ε + r ^ 2) ^ (h + 1) * Real.sqrt (ε + r ^ 2)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hr2h2 hsq_r hr0 (by positivity)) hr0
          have hsplit : r ^ (2 * h + 1) * (ε ^ 2 + ε * r + r ^ 3) / (ε + r ^ 2) ^ (h + 3) =
              r ^ (2 * h + 1) * ε ^ 2 / (ε + r ^ 2) ^ (h + 3) +
              r ^ (2 * h + 1) * (ε * r) / (ε + r ^ 2) ^ (h + 3) +
              r ^ (2 * h + 1) * r ^ 3 / (ε + r ^ 2) ^ (h + 3) := by ring
          rw [hsplit]; linarith
        have hstep1 : ‖K_p‖ * (‖c₀ ω‖ * r ^ (2 * h + 1) *
            ‖(L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2)‖) ≤
            ‖c₀ ω‖ * (‖K_p‖ * (((h + 2 : ℕ) : ℝ) * C_R / (c_L / 2) ^ (h + 3)) *
              (r ^ (2 * h + 1) * (ε ^ 2 + ε * r + r ^ 3) / (ε + r ^ 2) ^ (h + 3))) := by
          have h1 : ‖(L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2)‖ ≤
              ((h + 2 : ℕ) : ℝ) * (C_R * (ε ^ 2 + ε * r + r ^ 3)) /
                (c_L / 2 * (ε + r ^ 2)) ^ (h + 2 + 1) :=
            hpow_diff.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hR_bd ε hε0' r hr1' ω) (Nat.cast_nonneg (h + 2)))
              (pow_nonneg hM_pos.le (h + 2 + 1)))
          have h2 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg (c₀ ω)) (pow_nonneg hr0 (2 * h + 1)))) hM_kp
          calc ‖K_p‖ * (‖c₀ ω‖ * r ^ (2 * h + 1) *
                ‖(L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2)‖)
              ≤ ‖K_p‖ * (‖c₀ ω‖ * r ^ (2 * h + 1) *
                (((h + 2 : ℕ) : ℝ) * (C_R * (ε ^ 2 + ε * r + r ^ 3)) /
                  (c_L / 2 * (ε + r ^ 2)) ^ (h + 2 + 1))) := h2
            _ = ‖c₀ ω‖ * (‖K_p‖ * (((h + 2 : ℕ) : ℝ) * C_R / (c_L / 2) ^ (h + 3)) *
                (r ^ (2 * h + 1) * (ε ^ 2 + ε * r + r ^ 3) / (ε + r ^ 2) ^ (h + 3))) := by
                rw [show h + 2 + 1 = h + 3 by omega, mul_pow, div_mul_eq_div_div]; ring
        exact hstep1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnum_le (by positivity)) (norm_nonneg _))
      -- Term 2 (`N_rem`)
      have ht2 : ‖K_p * (N_rem ε r ω / L ε r ω ^ (h + 2))‖ ≤ g_N r := by
        rw [norm_mul, norm_div, norm_pow]
        have h1 : ‖N_rem ε r ω‖ / ‖L ε r ω‖ ^ (h + 2) ≤
            (C_N * (ε + r) * r ^ (2 * h + 1)) / ((c_L / 2) * (ε + r ^ 2)) ^ (h + 2) :=
          div_le_div₀ (by positivity) (hN_bd ε hε0' r hr1' ω) (by positivity)
            (pow_le_pow_left₀ hM_pos.le hL_bd _)
        have hnum_le : (ε + r) * r ^ (2 * h + 1) / (ε + r ^ 2) ^ (h + 2) ≤
            ε * (r / (ε + r ^ 2) ^ 2) + r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2)) := by
          have hden_pos : 0 < ε + r ^ 2 := by positivity
          have hsq_pos : 0 < Real.sqrt (ε + r ^ 2) := Real.sqrt_pos.mpr hden_pos
          have hb1 : ε * r ^ (2 * h + 1) / (ε + r ^ 2) ^ (h + 2) ≤ ε * (r / (ε + r ^ 2) ^ 2) := by
            rw [hr2h1_eq, pow_add _ h 2, div_le_iff₀ (by positivity)]
            have hrew : ε * (r / (ε + r ^ 2) ^ 2) * ((ε + r ^ 2) ^ h * (ε + r ^ 2) ^ 2) =
                (ε + r ^ 2) ^ h * (ε * r) := by field_simp [hden_pos.ne']
            rw [hrew]
            calc ε * (r ^ (2 * h) * r) = r ^ (2 * h) * (ε * r) := by ring
              _ ≤ (ε + r ^ 2) ^ h * (ε * r) := mul_le_mul_of_nonneg_right hr2h (by positivity)
          have hb2 : r * r ^ (2 * h + 1) / (ε + r ^ 2) ^ (h + 2) ≤
              r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2)) := by
            rw [hr2h1_eq, div_le_iff₀ (by positivity)]
            have hrew : r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2)) * (ε + r ^ 2) ^ (h + 2) =
                r * ((ε + r ^ 2) ^ h * ((ε + r ^ 2) / Real.sqrt (ε + r ^ 2))) := by
              rw [pow_add _ h 2, sq]; field_simp [hden_pos.ne', hsq_pos.ne']
            rw [hrew]
            have hdiv_sq : (ε + r ^ 2) / Real.sqrt (ε + r ^ 2) = Real.sqrt (ε + r ^ 2) := by
              rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hden_pos.le]
            rw [hdiv_sq]
            calc r * (r ^ (2 * h) * r) = r * (r ^ (2 * h) * r) := rfl
              _ ≤ r * ((ε + r ^ 2) ^ h * Real.sqrt (ε + r ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hr2h hsq_r hr0 (by positivity)) hr0
          have hsp : (ε + r) * r ^ (2 * h + 1) / (ε + r ^ 2) ^ (h + 2) =
              ε * r ^ (2 * h + 1) / (ε + r ^ 2) ^ (h + 2) +
              r * r ^ (2 * h + 1) / (ε + r ^ 2) ^ (h + 2) := by ring
          rw [hsp]; linarith
        have hstep := (mul_le_mul_of_nonneg_left h1 hM_kp)
        have hrew : ‖K_p‖ * (C_N * (ε + r) * r ^ (2 * h + 1) / ((c_L / 2) * (ε + r ^ 2)) ^ (h + 2)) =
            ‖K_p‖ * (C_N / (c_L / 2) ^ (h + 2)) * ((ε + r) * r ^ (2 * h + 1) / (ε + r ^ 2) ^ (h + 2)) := by
          rw [mul_pow, div_mul_eq_div_div]; ring
        rw [hrew] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_left hnum_le (by positivity))
      -- Term 3 (`G_low`)
      have ht3 : ‖G_low ε r ω‖ ≤ g_low r := by
        refine (hGlow_bd ε hε0' r hr1' ω).trans ?_
        have hsum_le : (∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1)) ≤
            ((h + 1 : ℕ) : ℝ) * max 1 (r_star ^ (2 * h)) * (r / (ε + r ^ 2)) := by
          calc ∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1)
              ≤ ∑ _k ∈ Finset.range (h + 1), (max 1 (r_star ^ (2 * h)) * (r / (ε + r ^ 2))) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                have hr2k : r ^ (2 * k) ≤ (ε + r ^ 2) ^ k := by
                  rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg r) (by linarith [hε.1]) k
                have hr_rem : r ^ (2 * (h - k)) ≤ max 1 (r_star ^ (2 * h)) := by
                  have h1 : r ^ (2 * (h - k)) ≤ r_star ^ (2 * (h - k)) :=
                    pow_le_pow_left₀ hr0 hr.2 _
                  rcases le_or_gt r_star 1 with hrs1 | hrs1
                  · exact (h1.trans (pow_le_one₀ hr_star_pos.le hrs1)).trans (le_max_left _ _)
                  · exact (h1.trans (pow_le_pow_right₀ hrs1.le (Nat.mul_le_mul_left 2 (Nat.sub_le h k)))).trans (le_max_right _ _)
                have hexp : 2 * h + 1 = 2 * k + 2 * (h - k) + 1 := by omega
                rw [hexp, pow_succ, pow_add, pow_succ]
                have hden_pos : 0 < ε + r ^ 2 := by positivity
                rw [div_le_iff₀ (by positivity)]
                have hrew : max 1 (r_star ^ (2 * h)) * (r / (ε + r ^ 2)) * ((ε + r ^ 2) ^ k * (ε + r ^ 2)) =
                    (ε + r ^ 2) ^ k * max 1 (r_star ^ (2 * h)) * r := by field_simp [hden_pos.ne']
                rw [hrew]
                exact mul_le_mul_of_nonneg_right (mul_le_mul hr2k hr_rem (pow_nonneg hr0 _) (by positivity)) hr0
            _ = ((h + 1 : ℕ) : ℝ) * max 1 (r_star ^ (2 * h)) * (r / (ε + r ^ 2)) := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        calc C_low * ∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1)
            ≤ C_low * (((h + 1 : ℕ) : ℝ) * max 1 (r_star ^ (2 * h)) * (r / (ε + r ^ 2))) :=
              mul_le_mul_of_nonneg_left hsum_le hClow
          _ = g_low r := by dsimp only [g_low]; ring
      -- Combine all 3 terms
      calc ‖DiffFn ω r‖
          = ‖K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) *
              ((L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2))) +
              K_p * (N_rem ε r ω / L ε r ω ^ (h + 2)) + G_low ε r ω‖ := by dsimp only [DiffFn]; ring_nf
        _ ≤ ‖K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) *
              ((L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2)))‖ +
              ‖K_p * (N_rem ε r ω / L ε r ω ^ (h + 2))‖ + ‖G_low ε r ω‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖c₀ ω‖ * g_in r + g_N r + g_low r := add_le_add (add_le_add ht1 ht2) ht3
    -- Outer annulus `(r_*, r₁]` constant bound
    set B_out_c0 : ℝ := ‖K_p‖ * r₁ ^ (2 * h + 1) * (1 / c_away ^ (h + 2) + 1 / (c_L * r_star ^ 2) ^ (h + 2))
    set B_out_c : ℝ :=
      ‖K_p‖ * (C_N * (ε₀ + r₁) * r₁ ^ (2 * h + 1)) / c_away ^ (h + 2) +
      C_low * ((h + 1 : ℕ) : ℝ) * r₁ ^ (2 * h + 1) * max 1 ((r_star ^ 2)⁻¹ ^ (h + 1))
    have h_outer_pt : ∀ ω : Ω, ∀ r ∈ Ioc r_star r₁,
        ‖DiffFn ω r‖ ≤ ‖c₀ ω‖ * B_out_c0 + B_out_c := by
      intro ω r hr
      have hr0 : 0 ≤ r := hr_star_pos.le.trans hr.1.le
      have hr_aw : r ∈ Icc r_star r₁ := ⟨hr.1.le, hr.2⟩
      have hr1' : r ∈ Icc (0 : ℝ) r₁ := ⟨hr0, hr.2⟩
      have hLaw := hL_aw ε hε0' r hr_aw ω
      have hL0_aw : c_L * r_star ^ 2 ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ :=
        le_trans (mul_le_mul_of_nonneg_left (by nlinarith [hε.1, hr.1, hr_star_pos]) hcL_pos.le)
          (hL0_lb ε hε.1 r)
      have hrpow : r ^ (2 * h + 1) ≤ r₁ ^ (2 * h + 1) := pow_le_pow_left₀ hr0 hr.2 _
      have ht1 : ‖K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) *
          ((L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2)))‖ ≤
          ‖c₀ ω‖ * B_out_c0 := by
        rw [norm_mul K_p, norm_mul (c₀ ω * _), norm_mul (c₀ ω), norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr0]
        have hdiff_le : ‖(L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2)‖ ≤
            1 / c_away ^ (h + 2) + 1 / (c_L * r_star ^ 2) ^ (h + 2) := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_pow, norm_inv, one_div, ← inv_pow]
            exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hc_away_pos hLaw) _
          · rw [norm_pow, norm_inv, one_div, ← inv_pow]
            exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ (by positivity) hL0_aw) _
        have h1 := mul_le_mul hrpow hdiff_le (norm_nonneg _) (pow_nonneg hr₁.le _)
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg (c₀ ω))) hM_kp
        calc ‖K_p‖ * (‖c₀ ω‖ * r ^ (2 * h + 1) *
              ‖(L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2)‖)
            = ‖K_p‖ * (‖c₀ ω‖ * (r ^ (2 * h + 1) *
              ‖(L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2)‖)) := by ring
          _ ≤ ‖K_p‖ * (‖c₀ ω‖ * (r₁ ^ (2 * h + 1) *
              (1 / c_away ^ (h + 2) + 1 / (c_L * r_star ^ 2) ^ (h + 2)))) := h2
          _ = ‖c₀ ω‖ * B_out_c0 := by dsimp only [B_out_c0]; ring
      have ht2 : ‖K_p * (N_rem ε r ω / L ε r ω ^ (h + 2))‖ ≤
          ‖K_p‖ * (C_N * (ε₀ + r₁) * r₁ ^ (2 * h + 1)) / c_away ^ (h + 2) := by
        rw [norm_mul, norm_div, norm_pow, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hM_kp
        have hnum : ‖N_rem ε r ω‖ ≤ C_N * (ε₀ + r₁) * r₁ ^ (2 * h + 1) :=
          (hN_bd ε hε0' r hr1' ω).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hε0'.2, hr.2]) hCN) hrpow
              (pow_nonneg hr0 _) (by positivity))
        exact div_le_div₀ (by positivity) hnum (by positivity) (pow_le_pow_left₀ hc_away_pos.le hLaw _)
      have ht3 : ‖G_low ε r ω‖ ≤
          C_low * ((h + 1 : ℕ) : ℝ) * r₁ ^ (2 * h + 1) * max 1 ((r_star ^ 2)⁻¹ ^ (h + 1)) := by
        refine (hGlow_bd ε hε0' r hr1' ω).trans ?_
        have hsum_le : (∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1)) ≤
            ((h + 1 : ℕ) : ℝ) * r₁ ^ (2 * h + 1) * max 1 ((r_star ^ 2)⁻¹ ^ (h + 1)) := by
          calc ∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1)
              ≤ ∑ _k ∈ Finset.range (h + 1), (r₁ ^ (2 * h + 1) * max 1 ((r_star ^ 2)⁻¹ ^ (h + 1))) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk1 : k + 1 ≤ h + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
                have hden : r_star ^ 2 ≤ ε + r ^ 2 := by nlinarith [hε.1, hr.1, hr_star_pos]
                rw [div_eq_mul_inv, ← inv_pow]
                have hinv : (ε + r ^ 2)⁻¹ ^ (k + 1) ≤ max 1 ((r_star ^ 2)⁻¹ ^ (h + 1)) := by
                  have h1 : (ε + r ^ 2)⁻¹ ^ (k + 1) ≤ (r_star ^ 2)⁻¹ ^ (k + 1) :=
                    pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) (inv_anti₀ (by positivity) hden) _
                  rcases le_or_gt (r_star ^ 2)⁻¹ 1 with hle | hgt
                  · exact (h1.trans (pow_le_one₀ (by positivity) hle)).trans (le_max_left _ _)
                  · exact (h1.trans (pow_le_pow_right₀ hgt.le hk1)).trans (le_max_right _ _)
                exact mul_le_mul hrpow hinv (by positivity) (pow_nonneg hr₁.le _)
            _ = ((h + 1 : ℕ) : ℝ) * r₁ ^ (2 * h + 1) * max 1 ((r_star ^ 2)⁻¹ ^ (h + 1)) := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        calc C_low * ∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1)
            ≤ C_low * (((h + 1 : ℕ) : ℝ) * r₁ ^ (2 * h + 1) * max 1 ((r_star ^ 2)⁻¹ ^ (h + 1))) :=
              mul_le_mul_of_nonneg_left hsum_le hClow
          _ = C_low * ((h + 1 : ℕ) : ℝ) * r₁ ^ (2 * h + 1) * max 1 ((r_star ^ 2)⁻¹ ^ (h + 1)) := by ring
      calc ‖DiffFn ω r‖
          = ‖K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) *
              ((L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2))) +
              K_p * (N_rem ε r ω / L ε r ω ^ (h + 2)) + G_low ε r ω‖ := by dsimp only [DiffFn]; ring_nf
        _ ≤ ‖K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) *
              ((L ε r ω)⁻¹ ^ (h + 2) - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)⁻¹ ^ (h + 2)))‖ +
              ‖K_p * (N_rem ε r ω / L ε r ω ^ (h + 2))‖ + ‖G_low ε r ω‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖c₀ ω‖ * B_out_c0 + B_out_c := by dsimp only [B_out_c]; linarith
    -- Integrate the radial upper bounds on `(0, r_*]` and `(r_*, r₁]`!
    have hi0 : IntervalIntegrable (fun r : ℝ => r / (ε + r ^ 2)) volume 0 r_star :=
      ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_id
        (continuousOn_const.add (continuousOn_id.pow 2)) fun r _ => by positivity)
    have hi1 : IntervalIntegrable (fun r : ℝ => r / (ε + r ^ 2) ^ 2) volume 0 r_star :=
      ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_id
        ((continuousOn_const.add (continuousOn_id.pow 2)).pow 2) fun r _ => by positivity)
    have hi2 : IntervalIntegrable (fun r : ℝ => r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2))) volume 0 r_star :=
      ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_id
        ((continuousOn_const.add (continuousOn_id.pow 2)).mul
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (continuousOn_id.pow 2))))
        fun r _ => mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne')
    have hgin_int : IntervalIntegrable g_in volume 0 r_star :=
      (((hi1.const_mul ε).add (hi1.const_mul (Real.sqrt ε / 2))).add hi2).const_mul _
    have hgN_int : IntervalIntegrable g_N volume 0 r_star :=
      ((hi1.const_mul ε).add hi2).const_mul _
    have hglow_int : IntervalIntegrable g_low volume 0 r_star := hi0.const_mul _
    have hftc1 := ftc_int_r_div_eps_add_r2_sq (lam := r_star) hε.1
    have hftc2 := ftc_int_r_div_eps_add_r2_three_halves (lam := r_star) hε.1
    have hftc0 := ftc_int_r_div_eps_add_r2 (lam := r_star) hε.1
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
    have hsq_eq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.1.le
    have hε_i1 : ε * (ε * ∫ r : ℝ in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2) ≤ (1 / 2) * Real.sqrt ε := by
      calc ε * (ε * ∫ r : ℝ in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2)
          ≤ ε * (ε * (1 / (2 * ε))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hftc1 hε.1.le) hε.1.le
        _ = ε / 2 := by field_simp [hε.1.ne']
        _ ≤ (1 / 2) * Real.sqrt ε := by linarith
    have hε_i1s : ε * ((Real.sqrt ε / 2) * ∫ r : ℝ in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2) ≤
        (1 / 4) * Real.sqrt ε := by
      calc ε * ((Real.sqrt ε / 2) * ∫ r : ℝ in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2)
          ≤ ε * ((Real.sqrt ε / 2) * (1 / (2 * ε))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hftc1 (by positivity)) hε.1.le
        _ = (1 / 4) * Real.sqrt ε := by field_simp [hε.1.ne']; ring
    have hε_i2 : ε * ∫ r : ℝ in (0 : ℝ)..r_star, r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2)) ≤ Real.sqrt ε := by
      calc ε * ∫ r : ℝ in (0 : ℝ)..r_star, r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2))
          ≤ ε * (1 / Real.sqrt ε) := mul_le_mul_of_nonneg_left hftc2 hε.1.le
        _ = Real.sqrt ε := by field_simp [hsq_pos.ne']; nlinarith [hsq_eq]
    have hint_gin : ε * ∫ r : ℝ in (0 : ℝ)..r_star, g_in r ≤
        ‖K_p‖ * (((h + 2 : ℕ) : ℝ) * C_R / (c_L / 2) ^ (h + 3)) * (1 / 2 + 1 / 4 + 1) * Real.sqrt ε := by
      dsimp only [g_in]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hi1.const_mul ε).add (hi1.const_mul (Real.sqrt ε / 2))) hi2,
        intervalIntegral.integral_add (hi1.const_mul ε) (hi1.const_mul (Real.sqrt ε / 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hfac_nn : 0 ≤ ‖K_p‖ * (((h + 2 : ℕ) : ℝ) * C_R / (c_L / 2) ^ (h + 3)) := by positivity
      have hrew : ε * (‖K_p‖ * (((h + 2 : ℕ) : ℝ) * C_R / (c_L / 2) ^ (h + 3)) *
          (ε * (∫ r in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2) +
            Real.sqrt ε / 2 * (∫ r in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2) +
            ∫ r in (0 : ℝ)..r_star, r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2)))) =
          (‖K_p‖ * (((h + 2 : ℕ) : ℝ) * C_R / (c_L / 2) ^ (h + 3))) *
            (ε * (ε * (∫ r in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2)) +
              ε * (Real.sqrt ε / 2 * (∫ r in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2)) +
              ε * ∫ r in (0 : ℝ)..r_star, r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2))) := by ring
      rw [hrew]
      calc (‖K_p‖ * (((h + 2 : ℕ) : ℝ) * C_R / (c_L / 2) ^ (h + 3))) *
            (ε * (ε * (∫ r in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2)) +
              ε * (Real.sqrt ε / 2 * (∫ r in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2)) +
              ε * ∫ r in (0 : ℝ)..r_star, r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2)))
          ≤ (‖K_p‖ * (((h + 2 : ℕ) : ℝ) * C_R / (c_L / 2) ^ (h + 3))) *
              ((1 / 2) * Real.sqrt ε + (1 / 4) * Real.sqrt ε + Real.sqrt ε) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add hε_i1 hε_i1s) hε_i2) hfac_nn
        _ = ‖K_p‖ * (((h + 2 : ℕ) : ℝ) * C_R / (c_L / 2) ^ (h + 3)) * (1 / 2 + 1 / 4 + 1) * Real.sqrt ε := by ring
    have hint_gN : ε * ∫ r : ℝ in (0 : ℝ)..r_star, g_N r ≤
        ‖K_p‖ * (C_N / (c_L / 2) ^ (h + 2)) * (1 / 2 + 1) * Real.sqrt ε := by
      dsimp only [g_N]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi1.const_mul ε) hi2,
        intervalIntegral.integral_const_mul]
      have hfac_nn : 0 ≤ ‖K_p‖ * (C_N / (c_L / 2) ^ (h + 2)) := by positivity
      have hrew : ε * (‖K_p‖ * (C_N / (c_L / 2) ^ (h + 2)) *
          (ε * (∫ r in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2) +
            ∫ r in (0 : ℝ)..r_star, r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2)))) =
          (‖K_p‖ * (C_N / (c_L / 2) ^ (h + 2))) *
            (ε * (ε * (∫ r in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2)) +
              ε * ∫ r in (0 : ℝ)..r_star, r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2))) := by ring
      rw [hrew]
      calc (‖K_p‖ * (C_N / (c_L / 2) ^ (h + 2))) *
            (ε * (ε * (∫ r in (0 : ℝ)..r_star, r / (ε + r ^ 2) ^ 2)) +
              ε * ∫ r in (0 : ℝ)..r_star, r / ((ε + r ^ 2) * Real.sqrt (ε + r ^ 2)))
          ≤ (‖K_p‖ * (C_N / (c_L / 2) ^ (h + 2))) * ((1 / 2) * Real.sqrt ε + Real.sqrt ε) :=
            mul_le_mul_of_nonneg_left (add_le_add hε_i1 hε_i2) hfac_nn
        _ = ‖K_p‖ * (C_N / (c_L / 2) ^ (h + 2)) * (1 / 2 + 1) * Real.sqrt ε := by ring
    have hint_glow : ε * ∫ r : ℝ in (0 : ℝ)..r_star, g_low r ≤
        C_low * ((h + 1 : ℕ) : ℝ) * max 1 (r_star ^ (2 * h)) * r_star * Real.sqrt ε := by
      dsimp only [g_low]
      rw [intervalIntegral.integral_const_mul, hftc0]
      have hfac_nn : 0 ≤ C_low * ((h + 1 : ℕ) : ℝ) * max 1 (r_star ^ (2 * h)) := by positivity
      calc ε * (C_low * ((h + 1 : ℕ) : ℝ) * max 1 (r_star ^ (2 * h)) * (Real.log (1 + r_star ^ 2 / ε) / 2))
          = (C_low * ((h + 1 : ℕ) : ℝ) * max 1 (r_star ^ (2 * h))) *
              (ε * (Real.log (1 + r_star ^ 2 / ε) / 2)) := by ring
        _ ≤ (C_low * ((h + 1 : ℕ) : ℝ) * max 1 (r_star ^ (2 * h))) * (r_star * Real.sqrt ε) :=
            mul_le_mul_of_nonneg_left (radial_eps_log_bound hε.1 hr_star_pos.le) hfac_nn
        _ = C_low * ((h + 1 : ℕ) : ℝ) * max 1 (r_star ^ (2 * h)) * r_star * Real.sqrt ε := by ring
    -- Combine inner + outer integrals for a.e. `ω`, then integrate over `Ω`
    set I_in : ℝ := ∫ r : ℝ in (0 : ℝ)..r_star, g_in r
    set I_N : ℝ := ∫ r : ℝ in (0 : ℝ)..r_star, g_N r
    set I_low : ℝ := ∫ r : ℝ in (0 : ℝ)..r_star, g_low r
    have hIin_nn : 0 ≤ I_in := intervalIntegral.integral_nonneg hr_star_pos.le fun r hr => by
      have hr0 : 0 ≤ r := hr.1
      dsimp only [g_in]; positivity
    have hIN_nn : 0 ≤ I_N := intervalIntegral.integral_nonneg hr_star_pos.le fun r hr => by
      have hr0 : 0 ≤ r := hr.1
      dsimp only [g_N]; positivity
    have hIlow_nn : 0 ≤ I_low := intervalIntegral.integral_nonneg hr_star_pos.le fun r hr => by
      have hr0 : 0 ≤ r := hr.1
      dsimp only [g_low]; positivity
    have hω_slice_bound : ∀ᵐ ω ∂μ_Ω,
        ‖∫ r : ℝ in (0 : ℝ)..r₁, DiffFn ω r‖ ≤
          ‖c₀ ω‖ * (I_in + r₁ * B_out_c0) + (I_N + I_low + r₁ * B_out_c) := by
      filter_upwards [hDiff_int_prod.prod_right_ae] with ω hω_int
      have hω_ii : IntervalIntegrable (DiffFn ω) volume 0 r₁ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁.le]
        exact hω_int
      have hω_in : IntervalIntegrable (DiffFn ω) volume 0 r_star :=
        hω_ii.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hr₁.le]; exact ⟨hr_star_pos.le, hr_star_lt.le⟩))
      have hω_out : IntervalIntegrable (DiffFn ω) volume r_star r₁ :=
        hω_ii.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hr₁.le]; exact ⟨hr_star_pos.le, hr_star_lt.le⟩))
      rw [← intervalIntegral.integral_add_adjacent_intervals hω_in hω_out]
      have h1 : ‖∫ r : ℝ in (0 : ℝ)..r_star, DiffFn ω r‖ ≤ ‖c₀ ω‖ * I_in + I_N + I_low := by
        calc ‖∫ r : ℝ in (0 : ℝ)..r_star, DiffFn ω r‖
            ≤ ∫ r : ℝ in (0 : ℝ)..r_star, ‖DiffFn ω r‖ :=
              intervalIntegral.norm_integral_le_integral_norm hr_star_pos.le
          _ ≤ ∫ r : ℝ in (0 : ℝ)..r_star, (‖c₀ ω‖ * g_in r + g_N r + g_low r) := by
              simp only [intervalIntegral.integral_of_le hr_star_pos.le]
              exact setIntegral_mono_on hω_in.norm.1
                ((((hgin_int.const_mul ‖c₀ ω‖).add hgN_int).add hglow_int).1)
                measurableSet_Ioc fun r hr => h_inner_pt ω r hr
          _ = ‖c₀ ω‖ * I_in + I_N + I_low := by
              rw [intervalIntegral.integral_add ((hgin_int.const_mul ‖c₀ ω‖).add hgN_int) hglow_int,
                intervalIntegral.integral_add (hgin_int.const_mul ‖c₀ ω‖) hgN_int,
                intervalIntegral.integral_const_mul]
      have h2 : ‖∫ r : ℝ in r_star..r₁, DiffFn ω r‖ ≤ r₁ * (‖c₀ ω‖ * B_out_c0 + B_out_c) := by
        calc ‖∫ r : ℝ in r_star..r₁, DiffFn ω r‖
            ≤ ∫ r : ℝ in r_star..r₁, ‖DiffFn ω r‖ :=
              intervalIntegral.norm_integral_le_integral_norm hr_star_lt.le
          _ ≤ ∫ _r : ℝ in r_star..r₁, (‖c₀ ω‖ * B_out_c0 + B_out_c) := by
              simp only [intervalIntegral.integral_of_le hr_star_lt.le]
              exact setIntegral_mono_on hω_out.norm.1 intervalIntegrable_const.1
                measurableSet_Ioc fun r hr => h_outer_pt ω r hr
          _ = (r₁ - r_star) * (‖c₀ ω‖ * B_out_c0 + B_out_c) := by simp [smul_eq_mul]; ring
          _ ≤ r₁ * (‖c₀ ω‖ * B_out_c0 + B_out_c) := by
              have hnn : 0 ≤ ‖c₀ ω‖ * B_out_c0 + B_out_c := by
                have hb1 : 0 ≤ B_out_c0 := by dsimp only [B_out_c0]; positivity
                have hb2 : 0 ≤ B_out_c := by dsimp only [B_out_c]; positivity
                positivity
              exact mul_le_mul_of_nonneg_right (by linarith) hnn
      calc ‖(∫ r : ℝ in (0 : ℝ)..r_star, DiffFn ω r) + ∫ r : ℝ in r_star..r₁, DiffFn ω r‖
          ≤ ‖∫ r : ℝ in (0 : ℝ)..r_star, DiffFn ω r‖ + ‖∫ r : ℝ in r_star..r₁, DiffFn ω r‖ :=
            norm_add_le _ _
        _ ≤ (‖c₀ ω‖ * I_in + I_N + I_low) + r₁ * (‖c₀ ω‖ * B_out_c0 + B_out_c) := add_le_add h1 h2
        _ = ‖c₀ ω‖ * (I_in + r₁ * B_out_c0) + (I_N + I_low + r₁ * B_out_c) := by ring
    have hDiff_int_left : Integrable (fun ω : Ω => ∫ r : ℝ in (0 : ℝ)..r₁, DiffFn ω r) μ_Ω := by
      simpa [intervalIntegral.integral_of_le hr₁.le] using hDiff_int_prod.integral_prod_left
    have hdom_Ω : Integrable (fun ω : Ω => ‖c₀ ω‖ * (I_in + r₁ * B_out_c0) + (I_N + I_low + r₁ * B_out_c)) μ_Ω :=
      (hc₀_int.norm.mul_const _).add (integrable_const _)
    have hΩ_bound : ‖∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁, DiffFn ω r) ∂μ_Ω‖ ≤
        M_c0 * (I_in + r₁ * B_out_c0) + M_Ω * (I_N + I_low + r₁ * B_out_c) := by
      calc ‖∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁, DiffFn ω r) ∂μ_Ω‖
          ≤ ∫ ω : Ω, ‖∫ r : ℝ in (0 : ℝ)..r₁, DiffFn ω r‖ ∂μ_Ω := norm_integral_le_integral_norm _
        _ ≤ ∫ ω : Ω, (‖c₀ ω‖ * (I_in + r₁ * B_out_c0) + (I_N + I_low + r₁ * B_out_c)) ∂μ_Ω :=
            integral_mono_ae hDiff_int_left.norm hdom_Ω hω_slice_bound
        _ = M_c0 * (I_in + r₁ * B_out_c0) + M_Ω * (I_N + I_low + r₁ * B_out_c) := by
            rw [integral_add (hc₀_int.norm.mul_const _) (integrable_const _), integral_mul_const,
              integral_const, smul_eq_mul, Measure.real]
    have hB_out_c0_nn : 0 ≤ B_out_c0 := by dsimp only [B_out_c0]; positivity
    have hB_out_c_nn : 0 ≤ B_out_c := by dsimp only [B_out_c]; positivity
    calc ‖(ε : ℂ) * (∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁, DiffFn ω r) ∂μ_Ω) + (ε : ℂ) * G_out ε‖
        ≤ ‖(ε : ℂ) * (∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁, DiffFn ω r) ∂μ_Ω)‖ + ‖(ε : ℂ) * G_out ε‖ :=
          norm_add_le _ _
      _ = ε * ‖∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁, DiffFn ω r) ∂μ_Ω‖ + ε * ‖G_out ε‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
      _ ≤ ε * (M_c0 * (I_in + r₁ * B_out_c0) + M_Ω * (I_N + I_low + r₁ * B_out_c)) + ε * M_out :=
          add_le_add (mul_le_mul_of_nonneg_left hΩ_bound hε.1.le)
            (mul_le_mul_of_nonneg_left (hGout_bd ε hε0') hε.1.le)
      _ = M_c0 * (ε * I_in) + M_Ω * (ε * I_N) + M_Ω * (ε * I_low) +
            (M_c0 * (r₁ * B_out_c0) + M_Ω * (r₁ * B_out_c) + M_out) * ε := by ring
      _ ≤ M_c0 * (‖K_p‖ * (((h + 2 : ℕ) : ℝ) * C_R / (c_L / 2) ^ (h + 3)) * (1 / 2 + 1 / 4 + 1) * Real.sqrt ε) +
            M_Ω * (‖K_p‖ * (C_N / (c_L / 2) ^ (h + 2)) * (1 / 2 + 1) * Real.sqrt ε) +
            M_Ω * (C_low * ((h + 1 : ℕ) : ℝ) * max 1 (r_star ^ (2 * h)) * r_star * Real.sqrt ε) +
            (M_c0 * (r₁ * B_out_c0) + M_Ω * (r₁ * B_out_c) + M_out) * (Real.sqrt ε_star * Real.sqrt ε) := by
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_left hint_gin hM_c0_nn
          · exact mul_le_mul_of_nonneg_left hint_gN hM_Ω_nn
          · exact mul_le_mul_of_nonneg_left hint_glow hM_Ω_nn
          · exact mul_le_mul_of_nonneg_left hε_le_sqrt (by positivity)
      _ = C_tot * Real.sqrt ε := by dsimp only [C_tot, B_out_c0, B_out_c]; ring
  -- Step 3: Conclude `Tendsto` from `hquad_scaled` + `hrem_bound` + `iteratedDeriv_comp_radial_ray`!
  refine ⟨hL_pos, ?_⟩
  have hrad_lim : Tendsto (fun ε : ℝ =>
      (ε : ℂ) * iteratedDeriv r_sing (fun t : ℝ => X_p (((1 - t : ℝ) : ℂ) * ζ)) ε)
      (𝓝[>] (0 : ℝ)) (𝓝 ((h.factorial : ℂ) * isingSaddleAmplitude p j)) := by
    have hrem_zero : Tendsto (fun ε : ℝ =>
        (ε : ℂ) * (iteratedDeriv r_sing (fun t : ℝ => X_p (((1 - t : ℝ) : ℂ) * ζ)) ε -
          ∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁,
            K_p * (c₀ ω * (r : ℂ) ^ (2 * h + 1) /
              (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ (h + 2))) ∂μ_Ω))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ε : ℝ => C_tot * Real.sqrt ε) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hε_star_pos] with ε hε
        exact hrem_bound ε hε
      · have hsqrt0 : Tendsto (fun ε : ℝ => C_tot * Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 (C_tot * Real.sqrt 0)) :=
          (continuous_const.mul Real.continuous_sqrt).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [Real.sqrt_zero] using hsqrt0
    have hsum := hquad_scaled.add hrem_zero
    rw [add_zero] at hsum
    exact hsum.congr fun ε => by ring
  have hdiv_lim := hrad_lim.div_const ((-ζ) ^ r_sing)
  refine hdiv_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have hU_mem : ((1 - ε : ℝ) : ℂ) * ζ ∈ U := by rw [hζ_eq]; exact hray_U ε hε
  rw [iteratedDeriv_comp_radial_ray hU hXp_diff ζ r_sing hU_mem]
  field_simp [hζ_ne]

end NonlinearMorseBlowup

/-! ## Section 3: Glue Interface 3 — Lower-Sector Holomorphicity (`n < p`), Schwarz Boundary Uniqueness, Graded-Regularity Natural Boundary & Differential Transcendence Bridge, and End-to-End Capstone -/

section GlueInterface3AndCapstone

/-! ### Section 3.1: Closed-Torus Displacement Field, Chebyshev Velocity Covariance & Lower-Sector Holomorphicity (`n < p`) -/

/-- Hyperplane-tangent closed-torus displacement field
`B_j(w) = (1/n) ∑_k g(w_k) - g(w_j)` from Lemma 3.1 (`main_standalone.tex`). -/
@[expose] noncomputable def torusDisplacementB (n : ℕ) (g : ℝ → ℝ) (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  (∑ k : Fin n, g (w k)) / (n : ℝ) - g (w j)

/-- Exact hyperplane tangency: `∑_{j=1}^n B_j(w) = 0` for every `n ≥ 1`. -/
theorem sum_torusDisplacementB_eq_zero {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ) (w : Fin n → ℝ) :
    ∑ j : Fin n, torusDisplacementB n g w j = 0 := by
  unfold torusDisplacementB
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]
  ring

/-- Exact Chebyshev velocity-covariance identity on the constrained torus:
`-(∑_j V(w_j) B_j(w)) = (1 / (2n)) ∑_{i, j} (V(w_i) - V(w_j)) (g(w_i) - g(w_j))`. -/
theorem chebyshev_velocity_covariance_identity {n : ℕ} (hn : 0 < n)
    (V g : ℝ → ℝ) (w : Fin n → ℝ) :
    -(∑ j : Fin n, V (w j) * torusDisplacementB n g w j) =
      (1 / (2 * (n : ℝ))) *
        ∑ i : Fin n, ∑ j : Fin n, (V (w i) - V (w j)) * (g (w i) - g (w j)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hexp : (∑ i : Fin n, ∑ j : Fin n, (V (w i) - V (w j)) * (g (w i) - g (w j))) =
      2 * (n : ℝ) * (∑ i : Fin n, V (w i) * g (w i)) -
        2 * (∑ i : Fin n, V (w i)) * (∑ j : Fin n, g (w j)) := by
    have hsplit : ∀ i : Fin n,
        (∑ j : Fin n, (V (w i) - V (w j)) * (g (w i) - g (w j))) =
          (n : ℝ) * (V (w i) * g (w i)) - V (w i) * (∑ j : Fin n, g (w j)) -
            g (w i) * (∑ j : Fin n, V (w j)) + ∑ j : Fin n, V (w j) * g (w j) := by
      intro i
      have hterm : ∀ j : Fin n, (V (w i) - V (w j)) * (g (w i) - g (w j)) =
          V (w i) * g (w i) - V (w i) * g (w j) - g (w i) * V (w j) + V (w j) * g (w j) := by
        intro j; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hexp]
  have hlhs : -(∑ j : Fin n, V (w j) * torusDisplacementB n g w j) =
      (∑ j : Fin n, V (w j) * g (w j)) - (∑ j : Fin n, V (w j)) * ((∑ k : Fin n, g (w k)) / (n : ℝ)) := by
    unfold torusDisplacementB
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [hlhs]
  field_simp [hn0]

/-- **Chebyshev Velocity-Covariance Positivity (Lemma 3.1):**
Whenever `V` and `g` are both strictly increasing on `S ⊆ ℝ` and the torus configuration `w : Fin n → ℝ`
lies in `S` and is NOT all-equal, the first-order real-part drift `-(∑_j V(w_j) B_j(w))` is strictly positive. -/
theorem chebyshev_velocity_covariance_pos_of_not_all_eq {n : ℕ} (hn : 0 < n)
    {S : Set ℝ} {V g : ℝ → ℝ} (hV : StrictMonoOn V S) (hg : StrictMonoOn g S)
    {w : Fin n → ℝ} (hw : ∀ j : Fin n, w j ∈ S) (hnot : ¬ ∀ i j : Fin n, w i = w j) :
    0 < -(∑ j : Fin n, V (w j) * torusDisplacementB n g w j) := by
  rw [chebyshev_velocity_covariance_identity hn V g w]
  refine mul_pos (by positivity) ?_
  push Not at hnot
  obtain ⟨i₀, j₀, hne⟩ := hnot
  have hterm_nn : ∀ i j : Fin n, 0 ≤ (V (w i) - V (w j)) * (g (w i) - g (w j)) := by
    intro i j
    rcases lt_trichotomy (w i) (w j) with hlt | heq | hgt
    · have h1 : V (w i) < V (w j) := hV (hw i) (hw j) hlt
      have h2 : g (w i) < g (w j) := hg (hw i) (hw j) hlt
      nlinarith
    · simp [heq]
    · have h1 : V (w j) < V (w i) := hV (hw j) (hw i) hgt
      have h2 : g (w j) < g (w i) := hg (hw j) (hw i) hgt
      nlinarith
  have hpair_pos : 0 < (V (w i₀) - V (w j₀)) * (g (w i₀) - g (w j₀)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : V (w i₀) < V (w j₀) := hV (hw i₀) (hw j₀) hlt
      have h2 : g (w i₀) < g (w j₀) := hg (hw i₀) (hw j₀) hlt
      nlinarith
    · have h1 : V (w j₀) < V (w i₀) := hV (hw j₀) (hw i₀) hgt
      have h2 : g (w j₀) < g (w i₀) := hg (hw j₀) (hw i₀) hgt
      nlinarith
  have hinner_pos : 0 < ∑ j : Fin n, (V (w i₀) - V (w j)) * (g (w i₀) - g (w j)) :=
    Finset.sum_pos' (fun j _ => hterm_nn i₀ j) ⟨j₀, Finset.mem_univ _, hpair_pos⟩
  exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j)
    ⟨i₀, Finset.mem_univ _, hinner_pos⟩

/-- **Strict Monotonicity of the Ising Dispersion Band Velocity (`V(w) = -φ'(w)`):**
For every `C ∈ (0, 2)`, the band velocity `V(w) = sin w / sin(dispersionPhase C w)` is strictly
increasing on `(-arccos(C - 1), arccos(C - 1))`, powered directly by `IsingProp21.dispersionPhase_second_deriv_neg`. -/
theorem dispVelocity_strictMonoOn {C : ℝ} (hC0 : 0 < C) (hC2 : C < 2) :
    StrictMonoOn (fun w : ℝ => Real.sin w / Real.sin (dispersionPhase C w))
      (Ioo (-Real.arccos (C - 1)) (Real.arccos (C - 1))) := by
  let d : ℝ := Real.arccos (C - 1)
  have hderiv : ∀ w ∈ Ioo (-d) d,
      HasDerivAt (fun t : ℝ => Real.sin t / Real.sin (dispersionPhase C t))
        (-(-C * (1 - Real.cos w * Real.cos (dispersionPhase C w)) /
          Real.sin (dispersionPhase C w) ^ 3)) w := by
    intro w hw
    have hw_abs : |w| < d := abs_lt.mpr hw
    have h2 := (dispersionPhase_second_hasDerivAt hC0 hC2 hw_abs).fun_neg
    have hfun : (fun t : ℝ => -(-Real.sin t / Real.sin (dispersionPhase C t))) =
        fun t : ℝ => Real.sin t / Real.sin (dispersionPhase C t) := by
      ext t; ring
    rwa [hfun] at h2
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-d) d) ?_ ?_
  · exact fun w hw => (hderiv w hw).continuousAt.continuousWithinAt
  · intro w hw
    have hw_mem : w ∈ Ioo (-d) d := by rwa [interior_Ioo] at hw
    rw [(hderiv w hw_mem).deriv]
    exact neg_pos.mpr (dispersionPhase_second_deriv_neg hC0 hC2 (abs_lt.mpr hw_mem))

/-- **Arithmetic Exclusion of All-Equal Stationary Poles for Odd Sectors `n < p` (`IsingTorsion`):**
Directly invokes `IsingTorsion.no_odd_nickel_cosine_collision_lt_prime` to prove that at a primitive
`p`-th root angle `α = 2π j / p` (`p ∤ j`), NO odd sector `1 ≤ n < p` admits an all-equal resonant
configuration `w_1 = ... = w_n = 2π k / n` with collective phase `n φ = 2π m`. -/
theorem no_all_equal_stationary_pole_lt_prime {p n : ℕ}
    (hp : Nat.Prime p) (hn : Odd n) (hnp : n < p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (k m : ℤ) :
    Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) + Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) ≠
      2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) :=
  IsingTorsion.no_odd_nickel_cosine_collision_lt_prime hp hn hnp j k m hj

/-- **GLUE INTERFACE 3a CLOSED — Lower-Sector Holomorphicity (`n < p` → `hL_diff`, `hL_eq`, `hL_cont`):**
For every prime `p ≥ 5` and primitive `p`-th root `ζ = exp(2π i j / p)` (`p ∤ j`), if each odd lower
sector `X_n` (`1 ≤ n < p`) admits a non-pinched compact-torus integral continuation
`∫ w in angleCube (n - 1), G_n w s` on an open neighborhood `V_n` of `ζ` (guaranteed away from the
empty Nickel collision locus certified by `IsingTorsion.no_odd_nickel_cosine_collision_lt_prime`), then
the finite lower-sector sum `L_low s = ∑_{n ∈ (Ico 1 p).filter Odd} X_n s` is holomorphic on `U`,
extends holomorphically across an open neighborhood `V` of `ζ`, and satisfies `hL_diff`, `hL_eq`, and
`hL_cont` at EVERY derivative order `r : ℕ` (in particular `r = (p^2 - 1)/2`)! -/
theorem lower_sectors_holomorphic_at_prime_root
    {p : ℕ} (hp : Nat.Prime p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    {U U_bar : Set ℂ} (hU : IsOpen U)
    (X_low : ℕ → ℂ → ℂ)
    (V_n : ℕ → Set ℂ)
    (G_n : ∀ n : ℕ, (Fin (n - 1) → ℝ) → ℂ → ℂ)
    (hX_diff : ∀ n ∈ (Finset.Ico 1 p).filter Odd, DifferentiableOn ℂ (X_low n) U)
    (hV_open : ∀ n ∈ (Finset.Ico 1 p).filter Odd, IsOpen (V_n n))
    (hζ_V : ∀ n ∈ (Finset.Ico 1 p).filter Odd,
      Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ))) ∈ V_n n)
    (hG_cont : ∀ n ∈ (Finset.Ico 1 p).filter Odd,
      ContinuousOn (Function.uncurry (G_n n)) (angleCube (n - 1) ×ˢ V_n n))
    (hG_hol : ∀ n ∈ (Finset.Ico 1 p).filter Odd, ∀ w ∈ angleCube (n - 1),
      DifferentiableOn ℂ (G_n n w) (V_n n))
    (hX_eq_G : ∀ n ∈ (Finset.Ico 1 p).filter Odd, ∀ s ∈ U ∩ V_n n,
      X_low n s = ∫ w : Fin (n - 1) → ℝ in angleCube (n - 1), G_n n w s) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
    let S_low : Finset ℕ := (Finset.Ico 1 p).filter Odd
    let L_low : ℂ → ℂ := fun s => ∑ n ∈ S_low, X_low n s
    (∀ n, Odd n → n < p → ∀ k m : ℤ,
      Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) + Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) ≠
        2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ))) ∧
    DifferentiableOn ℂ L_low U ∧
    ∃ V : Set ℂ, IsOpen V ∧ ζ ∈ V ∧
      ∃ L_ext : ℂ → ℂ, DifferentiableOn ℂ L_ext V ∧
        (∀ s ∈ U ∩ V, L_low s = L_ext s) ∧
        ∀ r : ℕ, ∃ T_low : ℂ → ℂ,
          (∀ s ∈ U, iteratedDeriv r L_low s = T_low s) ∧
          ContinuousWithinAt T_low U_bar ζ := by
  classical
  intro ζ S_low L_low
  have hnc : ∀ n, Odd n → n < p → ∀ k m : ℤ,
      Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) + Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) ≠
        2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) := fun n hn hnp k m =>
    no_all_equal_stationary_pole_lt_prime hp hn hnp j hj k m
  have hL_diff : DifferentiableOn ℂ L_low U :=
    DifferentiableOn.fun_sum fun n hn => hX_diff n hn
  let V : Set ℂ := ⋂ n ∈ S_low, V_n n
  have hV_isOpen : IsOpen V := isOpen_biInter_finset fun n hn => hV_open n hn
  have hζ_mem_V : ζ ∈ V := Set.mem_iInter₂.mpr fun n hn => hζ_V n hn
  let X_ext : ℕ → ℂ → ℂ := fun n s => ∫ w : Fin (n - 1) → ℝ in angleCube (n - 1), G_n n w s
  have hXext_diff : ∀ n ∈ S_low, DifferentiableOn ℂ (X_ext n) (V_n n) := fun n hn =>
    differentiableOn_setIntegral_of_compact_holomorphic
      (isCompact_univ_pi fun _ => isCompact_Icc)
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      ((isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne)
      (hV_open n hn) (hG_cont n hn) (hG_hol n hn)
  let L_ext : ℂ → ℂ := fun s => ∑ n ∈ S_low, X_ext n s
  have hLext_diff : DifferentiableOn ℂ L_ext V :=
    DifferentiableOn.fun_sum fun n hn =>
      (hXext_diff n hn).mono (Set.biInter_subset_of_mem hn)
  have hL_eq_ext : ∀ s ∈ U ∩ V, L_low s = L_ext s := by
    intro s hs
    refine Finset.sum_congr rfl fun n hn => hX_eq_G n hn s ⟨hs.1, Set.mem_iInter₂.mp hs.2 n hn⟩
  refine ⟨hnc, hL_diff, V, hV_isOpen, hζ_mem_V, L_ext, hLext_diff, hL_eq_ext, fun r => ?_⟩
  let T_low : ℂ → ℂ := fun s => if s ∈ U then iteratedDeriv r L_low s else iteratedDeriv r L_ext s
  refine ⟨T_low, fun s hs => by simp [T_low, hs], ?_⟩
  have hiter_eq_on : ∀ s ∈ U ∩ V, iteratedDeriv r L_low s = iteratedDeriv r L_ext s := by
    intro s hs
    have hev : L_low =ᶠ[𝓝 s] L_ext := by
      filter_upwards [(hU.inter hV_isOpen).mem_nhds hs] with z hz
      exact hL_eq_ext z hz
    exact hev.iteratedDeriv_eq r
  have hT_ev : T_low =ᶠ[𝓝 ζ] iteratedDeriv r L_ext := by
    filter_upwards [hV_isOpen.mem_nhds hζ_mem_V] with s hs
    dsimp only [T_low]
    split_ifs with hsU
    · exact hiter_eq_on s ⟨hsU, hs⟩
    · rfl
  have hcont_ext : ContinuousAt (iteratedDeriv r L_ext) ζ :=
    (differentiableOn_iteratedDeriv_of_isOpen hV_isOpen hLext_diff r).continuousOn.continuousAt
      (hV_isOpen.mem_nhds hζ_mem_V)
  exact (hcont_ext.congr hT_ev.symm).continuousWithinAt

/-! ### Section 3.2: Density of Primitive Prime Roots on Every Open Arc of `[0, 2π]` -/

/-- **Density of Primitive Prime Roots on Open Arcs:**
For every open arc `(θ₁, θ₂) ⊆ (0, 2π)` and every lower cutoff `P₀ : ℕ`, there exist a prime
`p ≥ max 5 P₀` and an integer `j` with `p ∤ j` such that `2π j / p ∈ (θ₁, θ₂)`. -/
theorem dense_primitive_prime_roots_on_arc {θ₁ θ₂ : ℝ}
    (h0 : 0 ≤ θ₁) (hlt : θ₁ < θ₂) (h2pi : θ₂ ≤ 2 * Real.pi) (P₀ : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ max 5 P₀ ≤ p ∧
      ∃ j : ℤ, ¬ ((p : ℤ) ∣ j) ∧ 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo θ₁ θ₂ := by
  have hdiff_pos : 0 < θ₂ - θ₁ := sub_pos.mpr hlt
  set N : ℕ := max (max 5 P₀) (Nat.ceil (4 * Real.pi / (θ₂ - θ₁)) + 1)
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  have hp_ge : max 5 P₀ ≤ p := (le_max_left _ _).trans hpN
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_gt_ceil : 4 * Real.pi / (θ₂ - θ₁) < (p : ℝ) := by
    have h1 : (Nat.ceil (4 * Real.pi / (θ₂ - θ₁)) : ℝ) < (p : ℝ) := by
      have : Nat.ceil (4 * Real.pi / (θ₂ - θ₁)) + 1 ≤ p := (le_max_right _ _).trans hpN
      exact_mod_cast (Nat.lt_of_succ_le this)
    exact (Nat.le_ceil _).trans_lt h1
  have hstep : 2 * Real.pi / (p : ℝ) < (θ₂ - θ₁) / 2 := by
    rw [div_lt_iff₀ hp_pos]
    have hmul : 4 * Real.pi < (p : ℝ) * (θ₂ - θ₁) := (div_lt_iff₀ hdiff_pos).mp hp_gt_ceil
    linarith
  set j : ℤ := ⌊(p : ℝ) * θ₁ / (2 * Real.pi)⌋ + 1
  have hj_gt : (p : ℝ) * θ₁ / (2 * Real.pi) < (j : ℝ) := by
    dsimp only [j]; push_cast; exact Int.lt_floor_add_one _
  have hj_le : (j : ℝ) ≤ (p : ℝ) * θ₁ / (2 * Real.pi) + 1 := by
    dsimp only [j]; push_cast; linarith [Int.floor_le ((p : ℝ) * θ₁ / (2 * Real.pi))]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmem_l : θ₁ < 2 * Real.pi * (j : ℝ) / (p : ℝ) := by
    rw [lt_div_iff₀ hp_pos]
    have hmul := (div_lt_iff₀ h2pi_pos).mp hj_gt
    nlinarith
  have hmem_r : 2 * Real.pi * (j : ℝ) / (p : ℝ) < θ₂ := by
    have h1 : 2 * Real.pi * (j : ℝ) / (p : ℝ) ≤ θ₁ + 2 * Real.pi / (p : ℝ) := by
      rw [div_le_iff₀ hp_pos]
      have hmul : (j : ℝ) * (2 * Real.pi) ≤ (p : ℝ) * θ₁ + 2 * Real.pi := by
        have := mul_le_mul_of_nonneg_right hj_le h2pi_pos.le
        rw [add_mul, one_mul, div_mul_cancel₀ _ h2pi_pos.ne'] at this
        exact this
      have hr : (θ₁ + 2 * Real.pi / (p : ℝ)) * (p : ℝ) = (p : ℝ) * θ₁ + 2 * Real.pi := by
        field_simp [hp_pos.ne']
      linarith
    linarith
  have hj_pos_r : (0 : ℝ) < (j : ℝ) := by
    have : 0 < 2 * Real.pi * (j : ℝ) / (p : ℝ) := h0.trans_lt hmem_l
    nlinarith [mul_pos h2pi_pos (inv_pos.mpr hp_pos), div_eq_mul_inv (2 * Real.pi * (j : ℝ)) (p : ℝ)]
  have hj_lt_p_r : (j : ℝ) < (p : ℝ) := by
    have h1 : 2 * Real.pi * (j : ℝ) / (p : ℝ) < 2 * Real.pi := hmem_r.trans_le h2pi
    rw [div_lt_iff₀ hp_pos] at h1
    nlinarith [h2pi_pos]
  have hj_pos : (0 : ℤ) < j := by exact_mod_cast hj_pos_r
  have hj_lt_p : j < (p : ℤ) := by exact_mod_cast hj_lt_p_r
  have hndvd : ¬ ((p : ℤ) ∣ j) := by
    rintro ⟨t, ht⟩
    have ht_pos : 1 ≤ t := by nlinarith
    nlinarith
  exact ⟨p, hp, hp_ge, j, hndvd, hmem_l, hmem_r⟩

/-! ### Section 3.3: Schwarz Boundary Uniqueness on Open Unit-Circle Arcs (via Morera's Theorem) -/

/-- Helper: On the open rectangle `Ioo θ₁ θ₂ ×ℂ Ioo (-1) 1`, if `S` is holomorphic on the open unit
disk `Metric.ball 0 1` and vanishes continuously on the open arc `{exp(i θ) | θ ∈ (θ₁, θ₂)}`, then
`F(w) = if 0 < w.im then S(exp(i w)) else 0` is holomorphic on the entire rectangle by Morera's
theorem, hence identically `0` on the disk! -/
theorem holomorphic_disk_eq_zero_of_vanish_on_open_arc {S : ℂ → ℂ} {θ₁ θ₂ : ℝ}
    (hθ : θ₁ < θ₂)
    (hS_diff : DifferentiableOn ℂ S (Metric.ball (0 : ℂ) 1))
    (hS_lim : ∀ θ ∈ Ioo θ₁ θ₂,
      Tendsto S (𝓝[Metric.ball (0 : ℂ) 1] (Complex.exp (Complex.I * (θ : ℂ)))) (𝓝 0)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, S z = 0 := by
  let R : Set ℂ := Ioo θ₁ θ₂ ×ℂ Ioo (-1 : ℝ) 1
  let R_pos : Set ℂ := Ioo θ₁ θ₂ ×ℂ Ioo (0 : ℝ) 1
  have hR_open : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have hR_conv : Convex ℝ R := by
    intro x hx y hy a b ha hb hab
    simp only [R, Complex.mem_reProdIm, Complex.real_smul, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] at hx hy ⊢
    exact ⟨convex_Ioo θ₁ θ₂ hx.1 hy.1 ha hb hab, convex_Ioo (-1) 1 hx.2 hy.2 ha hb hab⟩
  let F : ℂ → ℂ := fun w => if 0 < w.im then S (Complex.exp (Complex.I * w)) else 0
  have hexp_norm : ∀ w : ℂ, ‖Complex.exp (Complex.I * w)‖ = Real.exp (-w.im) := fun w => by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hexp_ball : ∀ w : ℂ, 0 < w.im → Complex.exp (Complex.I * w) ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right, hexp_norm]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hF_diff_pos : DifferentiableOn ℂ F {w : ℂ | 0 < w.im} := by
    have hcomp : DifferentiableOn ℂ (fun w : ℂ => S (Complex.exp (Complex.I * w))) {w : ℂ | 0 < w.im} :=
      hS_diff.comp (Complex.differentiable_exp.comp (differentiable_const Complex.I |>.mul differentiable_id)).differentiableOn
        fun w hw => hexp_ball w hw
    exact hcomp.congr fun w hw => by simp [F, Set.mem_ofPred_eq.mp hw]
  -- Step 1: Continuity of `F` on `R`.
  have hF_cont : ContinuousOn F R := by
    intro w₀ hw₀
    rcases lt_trichotomy (0 : ℝ) w₀.im with hpos | hzero | hneg
    · have hopen_pos : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      exact (hF_diff_pos.continuousOn.continuousAt (hopen_pos.mem_nhds hpos)).continuousWithinAt
    · have hF0 : F w₀ = 0 := by simp [F, ← hzero]
      have hw₀_eq : w₀ = (w₀.re : ℂ) := Complex.ext rfl (by simp [← hzero])
      have hcont_at : ContinuousAt F w₀ := by
        rw [ContinuousAt, hF0, Metric.tendsto_nhds]
        intro ε hε
        have hlim := Metric.tendsto_nhdsWithin_nhds.mp (hS_lim w₀.re hw₀.1) ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := hlim
        have hexp_cont : ContinuousAt (fun w : ℂ => Complex.exp (Complex.I * w)) w₀ :=
          (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
        obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hexp_cont δ hδ_pos
        filter_upwards [Metric.ball_mem_nhds w₀ hη_pos] with w hw
        by_cases hw_im : 0 < w.im
        · simp only [F, hw_im, ↓reduceIte]
          have hdist : dist (Complex.exp (Complex.I * w)) (Complex.exp (Complex.I * (w₀.re : ℂ))) < δ := by
            rw [← hw₀_eq]; exact hη (Metric.mem_ball.mp hw)
          exact hδ (hexp_ball w hw_im) hdist
        · simp only [F, hw_im, ↓reduceIte, dist_self]; exact hε
      exact hcont_at.continuousWithinAt
    · have hopen_neg : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
      have hev : F =ᶠ[𝓝 w₀] fun _ => (0 : ℂ) := by
        filter_upwards [hopen_neg.mem_nhds hneg] with w hw
        simp [F, not_lt.mpr hw.le]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  -- Step 2: Conservativity of `F` on `R` via Cauchy-Goursat on upper sub-rectangles.
  have hrect_upper : ∀ z w : ℂ, Complex.Rectangle z w ⊆ R → 0 ≤ min z.im w.im →
      (∫ x : ℝ in z.re..w.re, F (x + z.im * Complex.I)) -
      (∫ x : ℝ in z.re..w.re, F (x + w.im * Complex.I)) +
      Complex.I • (∫ y : ℝ in z.im..w.im, F (w.re + y * Complex.I)) -
      Complex.I • (∫ y : ℝ in z.im..w.im, F (z.re + y * Complex.I)) = 0 := by
    intro z w hzw hmin
    refine Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F z w
      (hF_cont.mono hzw) ?_
    refine hF_diff_pos.mono fun u hu => ?_
    exact lt_of_le_of_lt hmin hu.2.1
  have hF_cons : Complex.IsConservativeOn F R := by
    intro z w hzw
    rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
    by_cases h1 : 0 ≤ min z.im w.im
    · exact hrect_upper z w hzw h1
    · by_cases h2 : max z.im w.im ≤ 0
      · have hzero_on : ∀ u ∈ Complex.Rectangle z w, F u = 0 := fun u hu => by
          have him : u.im ≤ 0 := (Set.mem_uIcc.mp hu.2).elim (fun h => h.2.trans (le_trans (le_max_right _ _) h2))
            (fun h => h.2.trans (le_trans (le_max_left _ _) h2))
          simp [F, not_lt.mpr him]
        have hI1 : (∫ x : ℝ in z.re..w.re, F (x + z.im * Complex.I)) = 0 :=
          (intervalIntegral.integral_congr fun x hx => hzero_on _
            ⟨by simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re] using hx,
             by simp [Complex.add_im, Complex.ofReal_im, Complex.mul_im]⟩).trans
            intervalIntegral.integral_zero
        have hI2 : (∫ x : ℝ in z.re..w.re, F (x + w.im * Complex.I)) = 0 :=
          (intervalIntegral.integral_congr fun x hx => hzero_on _
            ⟨by simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re] using hx,
             by simp [Complex.add_im, Complex.ofReal_im, Complex.mul_im]⟩).trans
            intervalIntegral.integral_zero
        have hI3 : (∫ y : ℝ in z.im..w.im, F (w.re + y * Complex.I)) = 0 :=
          (intervalIntegral.integral_congr fun y hy => hzero_on _
            ⟨by simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re],
             by simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im] using hy⟩).trans
            intervalIntegral.integral_zero
        have hI4 : (∫ y : ℝ in z.im..w.im, F (z.re + y * Complex.I)) = 0 :=
          (intervalIntegral.integral_congr fun y hy => hzero_on _
            ⟨by simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re],
             by simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im] using hy⟩).trans
            intervalIntegral.integral_zero
        rw [hI1, hI2, hI3, hI4]; simp
      · push Not at h1 h2
        have hint_vert : ∀ x_val : ℝ, x_val ∈ Set.uIcc z.re w.re → ∀ a b : ℝ,
            a ∈ Set.uIcc z.im w.im → b ∈ Set.uIcc z.im w.im →
            IntervalIntegrable (fun y : ℝ => F (x_val + y * Complex.I)) volume a b := by
          intro x_val hx a b ha hb
          refine ContinuousOn.intervalIntegrable ?_
          refine hF_cont.comp (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) ?_
          intro y hy
          refine hzw ⟨?_, ?_⟩
          · simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re] using hx
          · simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im] using Set.uIcc_subset_uIcc ha hb hy
        have h0_mem : (0 : ℝ) ∈ Set.uIcc z.im w.im := by
          rw [Set.uIcc, Set.mem_Icc]; exact ⟨h1.le, h2.le⟩
        rcases le_or_gt z.im w.im with hzw_im | hwz_im
        · have hz_neg : z.im < 0 := by rwa [min_eq_left hzw_im] at h1
          have hw_pos : 0 < w.im := by rwa [max_eq_right hzw_im] at h2
          let z₀ : ℂ := ⟨z.re, 0⟩
          have hrect_sub : Complex.Rectangle z₀ w ⊆ Complex.Rectangle z w := by
            intro u hu
            refine ⟨hu.1, Set.uIcc_subset_uIcc h0_mem Set.right_mem_uIcc hu.2⟩
          have hbot_eq : (∫ x : ℝ in z.re..w.re, F (x + z.im * Complex.I)) =
              (∫ x : ℝ in z₀.re..w.re, F (x + z₀.im * Complex.I)) := by
            refine intervalIntegral.integral_congr fun x _ => ?_
            simp [F, z₀, not_lt.mpr hz_neg.le]
          have hv1 : (∫ y : ℝ in z.im..w.im, F (w.re + y * Complex.I)) =
              ∫ y : ℝ in z₀.im..w.im, F (w.re + y * Complex.I) := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint_vert w.re Set.right_mem_uIcc z.im 0 Set.left_mem_uIcc h0_mem)
              (hint_vert w.re Set.right_mem_uIcc 0 w.im h0_mem Set.right_mem_uIcc)]
            have hzero_seg : (∫ y : ℝ in z.im..0, F (w.re + y * Complex.I)) = 0 :=
              (intervalIntegral.integral_congr fun y hy => by
                have hy0 : y ≤ 0 := by rw [Set.uIcc_of_le hz_neg.le] at hy; exact hy.2
                simp [F, not_lt.mpr hy0]).trans intervalIntegral.integral_zero
            rw [hzero_seg, zero_add]
          have hv2 : (∫ y : ℝ in z.im..w.im, F (z.re + y * Complex.I)) =
              ∫ y : ℝ in z₀.im..w.im, F (z₀.re + y * Complex.I) := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint_vert z.re Set.left_mem_uIcc z.im 0 Set.left_mem_uIcc h0_mem)
              (hint_vert z.re Set.left_mem_uIcc 0 w.im h0_mem Set.right_mem_uIcc)]
            have hzero_seg : (∫ y : ℝ in z.im..0, F (z.re + y * Complex.I)) = 0 :=
              (intervalIntegral.integral_congr fun y hy => by
                have hy0 : y ≤ 0 := by rw [Set.uIcc_of_le hz_neg.le] at hy; exact hy.2
                simp [F, not_lt.mpr hy0]).trans intervalIntegral.integral_zero
            rw [hzero_seg, zero_add]
          rw [hbot_eq, hv1, hv2]
          exact hrect_upper z₀ w (hrect_sub.trans hzw) (le_min le_rfl hw_pos.le)
        · have hw_neg : w.im < 0 := by rwa [min_eq_right hwz_im.le] at h1
          have hz_pos : 0 < z.im := by rwa [max_eq_left hwz_im.le] at h2
          let w₀ : ℂ := ⟨w.re, 0⟩
          have hrect_sub : Complex.Rectangle z w₀ ⊆ Complex.Rectangle z w := by
            intro u hu
            refine ⟨hu.1, Set.uIcc_subset_uIcc Set.left_mem_uIcc h0_mem hu.2⟩
          have htop_eq : (∫ x : ℝ in z.re..w.re, F (x + w.im * Complex.I)) =
              (∫ x : ℝ in z.re..w₀.re, F (x + w₀.im * Complex.I)) := by
            refine intervalIntegral.integral_congr fun x _ => ?_
            simp [F, w₀, not_lt.mpr hw_neg.le]
          have hv1 : (∫ y : ℝ in z.im..w.im, F (w.re + y * Complex.I)) =
              ∫ y : ℝ in z.im..w₀.im, F (w₀.re + y * Complex.I) := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint_vert w.re Set.right_mem_uIcc z.im 0 Set.left_mem_uIcc h0_mem)
              (hint_vert w.re Set.right_mem_uIcc 0 w.im h0_mem Set.right_mem_uIcc)]
            have hzero_seg : (∫ y : ℝ in (0 : ℝ)..w.im, F (w.re + y * Complex.I)) = 0 :=
              (intervalIntegral.integral_congr fun y hy => by
                have hy0 : y ≤ 0 := by rw [Set.uIcc_of_ge hw_neg.le] at hy; exact hy.2
                simp [F, not_lt.mpr hy0]).trans intervalIntegral.integral_zero
            rw [hzero_seg, add_zero]
          have hv2 : (∫ y : ℝ in z.im..w.im, F (z.re + y * Complex.I)) =
              ∫ y : ℝ in z.im..w₀.im, F (z.re + y * Complex.I) := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint_vert z.re Set.left_mem_uIcc z.im 0 Set.left_mem_uIcc h0_mem)
              (hint_vert z.re Set.left_mem_uIcc 0 w.im h0_mem Set.right_mem_uIcc)]
            have hzero_seg : (∫ y : ℝ in (0 : ℝ)..w.im, F (z.re + y * Complex.I)) = 0 :=
              (intervalIntegral.integral_congr fun y hy => by
                have hy0 : y ≤ 0 := by rw [Set.uIcc_of_ge hw_neg.le] at hy; exact hy.2
                simp [F, not_lt.mpr hy0]).trans intervalIntegral.integral_zero
            rw [hzero_seg, add_zero]
          rw [htop_eq, hv1, hv2]
          exact hrect_upper z w₀ (hrect_sub.trans hzw) (le_min hz_pos.le le_rfl)
  -- Step 3: Morera's theorem + Identity Theorem on `R`, then on `Metric.ball 0 1`!
  have hF_diff : DifferentiableOn ℂ F R :=
    (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hR_open).mp ⟨hF_cons, hF_cont⟩
  have hF_an : AnalyticOnNhd ℂ F R := hF_diff.analyticOnNhd hR_open
  let w_neg : ℂ := ⟨(θ₁ + θ₂) / 2, -1 / 2⟩
  have hw_neg_mem : w_neg ∈ R := by
    simp only [R, Complex.mem_reProdIm, w_neg]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  have hF_ev0 : F =ᶠ[𝓝 w_neg] 0 := by
    have hopen_neg : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    filter_upwards [hopen_neg.mem_nhds (by simp [w_neg]; norm_num : w_neg.im < 0)] with w hw
    simp [F, not_lt.mpr hw.le]
  have hF_zero_R : Set.EqOn F 0 R :=
    hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hR_conv.isPreconnected hw_neg_mem hF_ev0
  -- Transfer `F = 0` on `R_pos` to `S = 0` on `Metric.ball 0 1` via isolated zeros at `z₀`.
  let w_pos : ℂ := ⟨(θ₁ + θ₂) / 2, 1 / 2⟩
  let z₀ : ℂ := Complex.exp (Complex.I * w_pos)
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := hexp_ball w_pos (by simp [w_pos])
  have hS_an : AnalyticOnNhd ℂ S (Metric.ball (0 : ℂ) 1) := hS_diff.analyticOnNhd Metric.isOpen_ball
  have hS_freq : ∃ᶠ z in 𝓝[≠] z₀, S z = 0 := by
    let u : ℕ → ℂ := fun k => Complex.exp (Complex.I * ⟨(θ₁ + θ₂) / 2, 1 / 2 + 1 / ((k : ℝ) + 4)⟩)
    have hu_lim : Tendsto u atTop (𝓝 z₀) := by
      have hw_lim : Tendsto (fun k : ℕ => (⟨(θ₁ + θ₂) / 2, 1 / 2 + 1 / ((k : ℝ) + 4)⟩ : ℂ))
          atTop (𝓝 w_pos) := by
        have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 4)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have him : Tendsto (fun k : ℕ => (1 : ℝ) / 2 + 1 / ((k : ℝ) + 4)) atTop (𝓝 (1 / 2)) := by
          simpa using tendsto_const_nhds.add hinv
        have hmk : (fun k : ℕ => (⟨(θ₁ + θ₂) / 2, 1 / 2 + 1 / ((k : ℝ) + 4)⟩ : ℂ)) =
            fun (k : ℕ) => (((θ₁ + θ₂) / 2 : ℝ) : ℂ) + (((1 / 2 + 1 / ((k : ℝ) + 4) : ℝ) : ℂ) * Complex.I) := by
          funext k
          apply Complex.ext
          · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im]; ring
          · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
              Complex.ofReal_re, Complex.I_im]; ring
        rw [hmk]
        have hw_eq : w_pos = (((θ₁ + θ₂) / 2 : ℝ) : ℂ) + (((1 / 2 : ℝ) : ℂ) * Complex.I) := by
          apply Complex.ext <;> simp [w_pos]
        rw [hw_eq]
        exact tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I)
      exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp hw_lim
    have hu_ne : ∀ k : ℕ, u k ≠ z₀ := by
      intro k heq
      have hnorm := congrArg norm heq
      dsimp only [u, z₀] at hnorm
      rw [hexp_norm, hexp_norm] at hnorm
      have hinj := Real.exp_injective hnorm
      simp only [w_pos] at hinj
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 4) := by positivity
      linarith
    have hu_zero : ∀ k : ℕ, S (u k) = 0 := by
      intro k
      let wk : ℂ := ⟨(θ₁ + θ₂) / 2, 1 / 2 + 1 / ((k : ℝ) + 4)⟩
      have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 4) := by positivity
      have hle_k : 1 / ((k : ℝ) + 4) ≤ 1 / 4 := by
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hwk_R : wk ∈ R := by
        simp only [R, Complex.mem_reProdIm, wk]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hF_wk : F wk = 0 := hF_zero_R hwk_R
      have hwk_im : 0 < wk.im := by simp only [wk]; linarith
      dsimp only [F] at hF_wk
      rwa [ite_eq_left_iff.mpr fun h => (h hwk_im).elim] at hF_wk
    exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
      (Eventually.of_forall hu_ne)).frequently (Frequently.of_forall hu_zero)
  exact hS_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hz₀_mem hS_freq

/-! ### Section 3.4: Formal Differential Polynomial Engine (`MvPolynomial (Option ℕ) ℂ`), Radial Jet Bounds, Natural Boundary & Graded-`C^r` Nonlinear Differential Transcendence -/

/-- Evaluates a differential polynomial `P ∈ ℂ[s, Y_0, Y_1, ...]` (modeled as
`MvPolynomial (Option ℕ) ℂ` with `none ↦ s` and `some j ↦ iteratedDeriv j f s`) at `(f, s)`. -/
@[expose] noncomputable def evalJet (f : ℂ → ℂ) (s : ℂ) (P : MvPolynomial (Option ℕ) ℂ) : ℂ :=
  MvPolynomial.aeval (fun v : Option ℕ => match v with
    | none => s
    | some j => iteratedDeriv j f s) P

/-- The total differential operator `d/ds` on `MvPolynomial (Option ℕ) ℂ`, sending
`X none ↦ 1` and `X (some j) ↦ X (some (j + 1))`. -/
@[expose] noncomputable def totalDeriv :
    Derivation ℂ (MvPolynomial (Option ℕ) ℂ) (MvPolynomial (Option ℕ) ℂ) :=
  MvPolynomial.mkDerivation ℂ (fun v : Option ℕ => match v with
    | none => 1
    | some j => MvPolynomial.X (some (j + 1)))

/-- A differential polynomial `P` has differential order at most `k` if no jet variable
`Y_j` (`some j`) with `j > k` appears in `P.vars`. -/
@[expose] def hasOrderLe (P : MvPolynomial (Option ℕ) ℂ) (k : ℕ) : Prop :=
  ∀ j : ℕ, k < j → some j ∉ P.vars

/-- Chain rule for differential polynomial evaluation:
`d/ds (evalJet f s P) = evalJet f s (totalDeriv P)`. -/
theorem hasDerivAt_evalJet {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {s : ℂ} (hs : s ∈ U) (P : MvPolynomial (Option ℕ) ℂ) :
    HasDerivAt (fun z => evalJet f z P) (evalJet f s (totalDeriv P)) s := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have hfn : (fun z => evalJet f z (MvPolynomial.C a)) = fun _ => a := by
        ext z; simp [evalJet]
      rw [hfn, ← MvPolynomial.algebraMap_eq, totalDeriv.map_algebraMap]
      have h0 : evalJet f s 0 = 0 := map_zero _
      rw [h0]
      exact hasDerivAt_const s a
  | add p q ihp ihq =>
      have hfn : (fun z => evalJet f z (p + q)) = fun z => evalJet f z p + evalJet f z q := by
        ext z; simp [evalJet, map_add]
      rw [hfn, map_add, evalJet, map_add]
      exact ihp.add ihq
  | mul_X p v ihp =>
      have hfn : (fun z => evalJet f z (p * MvPolynomial.X v)) =
          fun z => evalJet f z p * evalJet f z (MvPolynomial.X v) := by
        ext z; simp [evalJet, map_mul]
      have hX : HasDerivAt (fun z => evalJet f z (MvPolynomial.X v))
          (evalJet f s (totalDeriv (MvPolynomial.X v))) s := by
        cases v with
        | none =>
            have h1 : (fun z => evalJet f z (MvPolynomial.X none)) = id := by
              ext z; simp [evalJet]
            rw [h1, totalDeriv, MvPolynomial.mkDerivation_X]
            simp [evalJet, hasDerivAt_id]
        | some j =>
            have h1 : (fun z => evalJet f z (MvPolynomial.X (some j))) = iteratedDeriv j f := by
              ext z; simp [evalJet]
            rw [h1, totalDeriv, MvPolynomial.mkDerivation_X]
            have h2 : evalJet f s (MvPolynomial.X (some (j + 1))) = iteratedDeriv (j + 1) f s := by
              simp [evalJet]
            rw [h2, iteratedDeriv_succ]
            exact ((differentiableOn_iteratedDeriv_of_isOpen hU hf j).differentiableAt
              (hU.mem_nhds hs)).hasDerivAt
      rw [hfn, totalDeriv.leibniz p (MvPolynomial.X v)]
      refine (ihp.mul hX).congr_deriv ?_
      simp only [evalJet, smul_eq_mul, map_add, map_mul]
      ring

/-- Holomorphicity of `s ↦ evalJet f s P` on any open set `U` where `f` is holomorphic. -/
theorem differentiableOn_evalJet {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (P : MvPolynomial (Option ℕ) ℂ) :
    DifferentiableOn ℂ (fun z => evalJet f z P) U := fun _s hs =>
  (hasDerivAt_evalJet hU hf hs P).differentiableAt.differentiableWithinAt

/-- Iterated differentiation preserves vanishing differential relations on open sets. -/
theorem evalJet_iterated_totalDeriv_eq_zero {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {P : MvPolynomial (Option ℕ) ℂ}
    (hP : ∀ s ∈ U, evalJet f s P = 0) :
    ∀ (m : ℕ), ∀ s ∈ U, evalJet f s (totalDeriv^[m] P) = 0
  | 0, s, hs => hP s hs
  | m + 1, s, hs => by
      rw [Function.iterate_succ_apply']
      have ih := evalJet_iterated_totalDeriv_eq_zero hU hf hP m
      have hev : (fun z => evalJet f z (totalDeriv^[m] P)) =ᶠ[𝓝 s] fun _ => (0 : ℂ) := by
        filter_upwards [hU.mem_nhds hs] with z hz
        exact ih z hz
      have hd1 := (hasDerivAt_evalJet hU hf hs (totalDeriv^[m] P)).deriv
      have hd2 : deriv (fun z => evalJet f z (totalDeriv^[m] P)) s = 0 := by
        rw [hev.deriv_eq, deriv_const]
      rw [← hd1, hd2]

private lemma vars_pderiv_subset (v : Option ℕ) (P : MvPolynomial (Option ℕ) ℂ) :
    (MvPolynomial.pderiv v P).vars ⊆ P.vars := by
  classical
  intro w hw
  rw [MvPolynomial.mem_vars_iff_mem_support] at hw ⊢
  obtain ⟨m, hm_supp, hw_m⟩ := hw
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm_supp
  have hP_ne : P.coeff (m + Finsupp.single v 1) ≠ 0 := left_ne_zero_of_mul hm_supp
  refine ⟨m + Finsupp.single v 1, MvPolynomial.mem_support_iff.mpr hP_ne, ?_⟩
  rw [Finsupp.mem_support_iff] at hw_m ⊢
  rw [Finsupp.add_apply]
  omega

private lemma hasOrderLe_pderiv {P : MvPolynomial (Option ℕ) ℂ} {k : ℕ}
    (hP : hasOrderLe P k) (v : Option ℕ) : hasOrderLe (MvPolynomial.pderiv v P) k := fun j hj hmem =>
  hP j hj (vars_pderiv_subset v P hmem)

private lemma hasOrderLe_add {P Q : MvPolynomial (Option ℕ) ℂ} {k : ℕ}
    (hP : hasOrderLe P k) (hQ : hasOrderLe Q k) : hasOrderLe (P + Q) k := by
  classical
  intro j hj hmem
  rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset P Q hmem) with h1 | h2
  · exact hP j hj h1
  · exact hQ j hj h2

private lemma hasOrderLe_mul {P Q : MvPolynomial (Option ℕ) ℂ} {k : ℕ}
    (hP : hasOrderLe P k) (hQ : hasOrderLe Q k) : hasOrderLe (P * Q) k := by
  classical
  intro j hj hmem
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul P Q hmem) with h1 | h2
  · exact hP j hj h1
  · exact hQ j hj h2

private lemma hasOrderLe_mono {P : MvPolynomial (Option ℕ) ℂ} {k₁ k₂ : ℕ}
    (hP : hasOrderLe P k₁) (hk : k₁ ≤ k₂) : hasOrderLe P k₂ := fun j hj =>
  hP j (lt_of_le_of_lt hk hj)

private lemma totalDeriv_eq_sum_pderiv {P : MvPolynomial (Option ℕ) ℂ} {k : ℕ}
    (hP : hasOrderLe P k) :
    totalDeriv P = MvPolynomial.pderiv none P +
      ∑ j ∈ Finset.range (k + 1), MvPolynomial.pderiv (some j) P * MvPolynomial.X (some (j + 1)) := by
  classical
  have hP_eq : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) :=
    MvPolynomial.as_sum P
  have hterm : ∀ s ∈ P.support,
      totalDeriv (MvPolynomial.monomial s (P.coeff s)) =
        MvPolynomial.pderiv none (MvPolynomial.monomial s (P.coeff s)) +
          ∑ j ∈ Finset.range (k + 1),
            MvPolynomial.pderiv (some j) (MvPolynomial.monomial s (P.coeff s)) *
              MvPolynomial.X (some (j + 1)) := by
    intro s hs
    have hs_sub : s.support ⊆ insert none ((Finset.range (k + 1)).image some) := by
      intro v hv
      have hv_vars : v ∈ P.vars := MvPolynomial.support_subset_vars_of_mem_support hs hv
      cases v with
      | none => exact Finset.mem_insert_self _ _
      | some j =>
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩)
          by_contra hlt
          push Not at hlt
          exact hP j (Nat.lt_of_succ_le hlt) hv_vars
    rw [totalDeriv, MvPolynomial.mkDerivation_monomial, Finsupp.sum, Finset.smul_sum]
    have hsum_ext :
        (∑ v ∈ s.support, (P.coeff s) •
          (MvPolynomial.monomial (s - Finsupp.single v 1) (s v : ℂ) •
            (match v with | none => (1 : MvPolynomial (Option ℕ) ℂ) | some j => MvPolynomial.X (some (j + 1))))) =
        ∑ v ∈ insert none ((Finset.range (k + 1)).image some),
          MvPolynomial.pderiv v (MvPolynomial.monomial s (P.coeff s)) *
            (match v with | none => (1 : MvPolynomial (Option ℕ) ℂ) | some j => MvPolynomial.X (some (j + 1))) := by
      rw [← Finset.sum_subset hs_sub]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [MvPolynomial.pderiv_monomial, smul_eq_mul, ← MvPolynomial.C_mul', ← mul_assoc,
          MvPolynomial.C_mul_monomial]
      · intro v _ hv_not
        have hsv : s v = 0 := Finsupp.notMem_support_iff.mp hv_not
        simp [MvPolynomial.pderiv_monomial, hsv]
    rw [hsum_ext, Finset.sum_insert (by simp), mul_one,
      Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
  conv_lhs => rw [hP_eq]
  conv_rhs => rw [hP_eq]
  rw [map_sum, map_sum]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hterm

private lemma hasOrderLe_totalDeriv {P : MvPolynomial (Option ℕ) ℂ} {k : ℕ}
    (hP : hasOrderLe P k) : hasOrderLe (totalDeriv P) (k + 1) := by
  classical
  rw [totalDeriv_eq_sum_pderiv hP]
  refine hasOrderLe_add (hasOrderLe_mono (hasOrderLe_pderiv hP none) (Nat.le_succ k)) ?_
  intro j hj hmem
  have hsub := MvPolynomial.vars_sum_subset _ _ hmem
  rw [Finset.mem_biUnion] at hsub
  obtain ⟨i, hi_mem, hi_vars⟩ := hsub
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hi_vars) with h1 | h2
  · exact hasOrderLe_pderiv hP (some i) j (by omega) h1
  · rw [MvPolynomial.vars_X] at h2
    have heq := Option.some.inj (Finset.mem_singleton.mp h2)
    omega

/-- **Iterated Total-Derivative Separant Decomposition:**
If `P ∈ ℂ[s, Y_0, ..., Y_k]` has order `≤ k`, then for every `m ≥ 1`,
`totalDeriv^[m] P = (∂P / ∂Y_k) * Y_{k + m} + Q_m` where `Q_m` has order `≤ k + m - 1`! -/
theorem iterated_totalDeriv_decomp {P : MvPolynomial (Option ℕ) ℂ} {k : ℕ}
    (hP : hasOrderLe P k) :
    ∀ (m : ℕ), 1 ≤ m →
      ∃ Q : MvPolynomial (Option ℕ) ℂ,
        hasOrderLe Q (k + m - 1) ∧
        totalDeriv^[m] P = MvPolynomial.pderiv (some k) P * MvPolynomial.X (some (k + m)) + Q
  | 0, hm => by omega
  | 1, _ => by
      classical
      rw [Function.iterate_one, totalDeriv_eq_sum_pderiv hP, Finset.sum_range_succ]
      let Q : MvPolynomial (Option ℕ) ℂ :=
        MvPolynomial.pderiv none P +
          ∑ j ∈ Finset.range k, MvPolynomial.pderiv (some j) P * MvPolynomial.X (some (j + 1))
      refine ⟨Q, ?_, by dsimp only [Q]; ring⟩
      have hQ_ord : hasOrderLe Q k := by
        refine hasOrderLe_add (hasOrderLe_pderiv hP none) ?_
        intro j hj hmem
        have hsub := MvPolynomial.vars_sum_subset _ _ hmem
        rw [Finset.mem_biUnion] at hsub
        obtain ⟨i, hi_mem, hi_vars⟩ := hsub
        have hi_lt : i < k := Finset.mem_range.mp hi_mem
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hi_vars) with h1 | h2
        · exact hasOrderLe_pderiv hP (some i) j hj h1
        · rw [MvPolynomial.vars_X] at h2
          have heq := Option.some.inj (Finset.mem_singleton.mp h2)
          omega
      simpa using hQ_ord
  | m + 2, _ => by
      classical
      obtain ⟨Q_prev, hQ_ord, hprev⟩ := iterated_totalDeriv_decomp hP (m + 1) (by omega)
      rw [Function.iterate_succ_apply', hprev, map_add, totalDeriv.leibniz]
      have hX_d : totalDeriv (MvPolynomial.X (some (k + (m + 1)))) =
          MvPolynomial.X (some (k + (m + 2))) := by
        rw [totalDeriv, MvPolynomial.mkDerivation_X]
        congr 2
      rw [hX_d]
      let S := MvPolynomial.pderiv (some k) P
      let Q_next : MvPolynomial (Option ℕ) ℂ :=
        totalDeriv S * MvPolynomial.X (some (k + (m + 1))) + totalDeriv Q_prev
      refine ⟨Q_next, ?_, ?_⟩
      · have hS_ord : hasOrderLe (totalDeriv S) (k + (m + 1)) :=
          hasOrderLe_mono (hasOrderLe_totalDeriv (hasOrderLe_pderiv hP (some k))) (by omega)
        have hX_ord : hasOrderLe (MvPolynomial.X (some (k + (m + 1))) : MvPolynomial (Option ℕ) ℂ)
            (k + (m + 1)) := by
          intro j hj hmem
          rw [MvPolynomial.vars_X] at hmem
          have := Option.some.inj (Finset.mem_singleton.mp hmem)
          omega
        have hQp_ord : hasOrderLe (totalDeriv Q_prev) (k + (m + 1)) := by
          have := hasOrderLe_totalDeriv hQ_ord
          convert this using 1; omega
        have htot : hasOrderLe Q_next (k + (m + 1)) :=
          hasOrderLe_add (hasOrderLe_mul hS_ord hX_ord) hQp_ord
        convert htot using 1; omega
      · dsimp only [Q_next, S]
        simp only [smul_eq_mul]
        ring

/-- Characteristic-zero non-vanishing of partial derivative when `degreeOf v P > 0`. -/
theorem pderiv_ne_zero_of_degreeOf_pos {v : Option ℕ} {P : MvPolynomial (Option ℕ) ℂ}
    (hdeg : 0 < MvPolynomial.degreeOf v P) : MvPolynomial.pderiv v P ≠ 0 := by
  classical
  have hv_mem : v ∈ P.vars := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hdeg.ne'
  obtain ⟨s, hs_supp, hv_s⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hv_mem
  have hsv_pos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv_s)
  let m : Option ℕ →₀ ℕ := s - Finsupp.single v 1
  have hm_add : m + Finsupp.single v 1 = s := by
    ext w
    simp only [m, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hw
    · subst hw; omega
    · omega
  intro hzero
  have hcoeff := congrArg (fun (Q : MvPolynomial (Option ℕ) ℂ) => Q.coeff m) hzero
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hm_add] at hcoeff
  have hP_ne : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs_supp
  have hnat_ne : ((m v : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m v))
  exact mul_ne_zero hP_ne hnat_ne hcoeff

/-- Strict degree drop under partial differentiation in characteristic zero. -/
theorem degreeOf_pderiv_lt {v : Option ℕ} {P : MvPolynomial (Option ℕ) ℂ}
    (hdeg : 0 < MvPolynomial.degreeOf v P) :
    MvPolynomial.degreeOf v (MvPolynomial.pderiv v P) < MvPolynomial.degreeOf v P := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  refine (Finset.sup_lt_iff hdeg).mpr fun (m : Option ℕ →₀ ℕ) hm => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  let s_add : Option ℕ →₀ ℕ := m + Finsupp.single v 1
  have hs_supp : s_add ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hle : s_add v ≤ MvPolynomial.degreeOf v P := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun s : Option ℕ →₀ ℕ => s v) hs_supp
  have hs_val : s_add v = m v + 1 := by simp [s_add]
  omega

/-- Elementary FTC radial jet growth from an inverse-`ε` blowup at order `r ≥ 1`:
all lower jets `j ≤ r - 1` grow at most like `O(1 + log(1/ε))` along `(1 - ε) ζ`. -/
theorem radial_jet_bounds_of_inv_eps_blowup {f : ℂ → ℂ} {ζ L : ℂ} {r : ℕ}
    (hr : 1 ≤ r) (hζ : ‖ζ‖ = 1)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hblow : Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r f (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) (1 / 2), ∃ M ≥ 1,
      ∀ j < r, ∀ ε ∈ Ioo (0 : ℝ) δ₀,
        ‖iteratedDeriv j f (((1 - ε : ℝ) : ℂ) * ζ)‖ ≤ M * (1 + Real.log (1 / ε)) := by
  -- Step 1: Extract `δ₀ ∈ (0, 1/2)` and `M_r ≥ 1` with `‖f^{(r)}((1 - ε) ζ)‖ ≤ M_r / ε`.
  have hbd_ev := Metric.tendsto_nhds.mp hblow 1 one_pos
  rw [eventually_nhdsWithin_iff] at hbd_ev
  obtain ⟨δ_raw, hδ_raw_pos, hδ_raw⟩ := Metric.eventually_nhds_iff.mp hbd_ev
  set δ₀ : ℝ := min (1 / 4) (δ_raw / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (half_pos hδ_raw_pos)
  have hδ₀_lt : δ₀ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ₀_mem : δ₀ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hδ₀_pos, hδ₀_lt⟩
  set M_r : ℝ := ‖L‖ + 1
  have hMr_ge1 : 1 ≤ M_r := by dsimp only [M_r]; linarith [norm_nonneg L]
  have hr_bd : ∀ t ∈ Ioc (0 : ℝ) δ₀, ‖iteratedDeriv r f (((1 - t : ℝ) : ℂ) * ζ)‖ ≤ M_r / t := by
    intro t ht
    have hdist : dist t 0 < δ_raw := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_raw_pos))
    have h1 := hδ_raw hdist ht.1
    rw [dist_eq_norm] at h1
    have h2 : ‖(t : ℂ) * iteratedDeriv r f (((1 - t : ℝ) : ℂ) * ζ)‖ ≤ M_r := by
      have := norm_sub_norm_le ((t : ℂ) * iteratedDeriv r f (((1 - t : ℝ) : ℂ) * ζ)) L
      dsimp only [M_r]; linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at h2
    exact (le_div_iff₀' ht.1).mpr h2
  -- Helper: Radial FTC step along `t ↦ iteratedDeriv k f ((1 - t) ζ)` on `[ε, δ₀]`.
  have hray_ball : ∀ t ∈ Icc (0 : ℝ) δ₀, t ≠ 0 → (((1 - t : ℝ) : ℂ) * ζ) ∈ Metric.ball (0 : ℂ) 1 := by
    intro t ht ht0
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, hζ, mul_one,
      Real.norm_of_nonneg (by linarith [ht.2, hδ₀_lt])]
    linarith
  have hray_deriv : ∀ k : ℕ, ∀ t ∈ Ioc (0 : ℝ) δ₀,
      HasDerivAt (fun x : ℝ => iteratedDeriv k f (((1 - x : ℝ) : ℂ) * ζ))
        ((-ζ) * iteratedDeriv (k + 1) f (((1 - t : ℝ) : ℂ) * ζ)) t := by
    intro k t ht
    have ht_mem : (((1 - t : ℝ) : ℂ) * ζ) ∈ Metric.ball (0 : ℂ) 1 :=
      hray_ball t ⟨ht.1.le, ht.2⟩ ht.1.ne'
    have h1 : HasDerivAt (fun x : ℝ => (((1 - x : ℝ) : ℂ) * ζ)) (-ζ) t := by
      have ha : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1 : ℝ) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hc : HasDerivAt (fun x : ℝ => ((1 - x : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) t := ha.ofReal_comp
      simpa using hc.mul_const ζ
    have h2 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f (((1 - t : ℝ) : ℂ) * ζ))
        (((1 - t : ℝ) : ℂ) * ζ) := by
      rw [iteratedDeriv_succ]
      exact ((differentiableOn_iteratedDeriv_of_isOpen Metric.isOpen_ball hf k).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht_mem)).hasDerivAt
    have hc := ((h2.hasFDerivAt.restrictScalars ℝ).comp t h1.hasFDerivAt).hasDerivAt
    refine hc.congr_deriv ?_
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  -- Step 2: Bound `iteratedDeriv (r - 1) f` by `M1 * (1 + log(1/ε))`.
  have hlog_ge0 : ∀ t ∈ Ioc (0 : ℝ) δ₀, 0 ≤ Real.log (1 / t) := fun t ht =>
    Real.log_nonneg (by rw [le_div_iff₀ ht.1]; linarith [ht.2, hδ₀_lt])
  set M_top : ℝ := max 1 (‖iteratedDeriv (r - 1) f (((1 - δ₀ : ℝ) : ℂ) * ζ)‖ + M_r)
  have htop_bd : ∀ t ∈ Ioc (0 : ℝ) δ₀,
      ‖iteratedDeriv (r - 1) f (((1 - t : ℝ) : ℂ) * ζ)‖ ≤ M_top * (1 + Real.log (1 / t)) := by
    intro t ht
    have hd : ∀ x ∈ Set.uIcc t δ₀,
        HasDerivAt (fun u : ℝ => iteratedDeriv (r - 1) f (((1 - u : ℝ) : ℂ) * ζ))
          ((-ζ) * iteratedDeriv r f (((1 - x : ℝ) : ℂ) * ζ)) x := by
      intro x hx
      rw [Set.uIcc_of_le ht.2] at hx
      have hx' : x ∈ Ioc (0 : ℝ) δ₀ := ⟨ht.1.trans_le hx.1, hx.2⟩
      simpa [Nat.sub_add_cancel hr] using hray_deriv (r - 1) x hx'
    have hcont_d : ContinuousOn (fun x : ℝ => (-ζ) * iteratedDeriv r f (((1 - x : ℝ) : ℂ) * ζ))
        (Icc t δ₀) := by
      refine continuousOn_const.mul ((differentiableOn_iteratedDeriv_of_isOpen Metric.isOpen_ball hf r).continuousOn.comp ?_ ?_)
      · exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).continuousOn
      · intro x hx; exact hray_ball x ⟨ht.1.le.trans hx.1, hx.2⟩ (ht.1.trans_le hx.1).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le ht.2]))
    have hsub_norm : ‖iteratedDeriv (r - 1) f (((1 - t : ℝ) : ℂ) * ζ)‖ ≤
        ‖iteratedDeriv (r - 1) f (((1 - δ₀ : ℝ) : ℂ) * ζ)‖ +
          ‖∫ x : ℝ in t..δ₀, (-ζ) * iteratedDeriv r f (((1 - x : ℝ) : ℂ) * ζ)‖ := by
      have heq : iteratedDeriv (r - 1) f (((1 - t : ℝ) : ℂ) * ζ) =
          iteratedDeriv (r - 1) f (((1 - δ₀ : ℝ) : ℂ) * ζ) -
            ∫ x : ℝ in t..δ₀, (-ζ) * iteratedDeriv r f (((1 - x : ℝ) : ℂ) * ζ) := by
        linear_combination hftc
      rw [heq]; exact norm_sub_le _ _
    have hint_le : ‖∫ x : ℝ in t..δ₀, (-ζ) * iteratedDeriv r f (((1 - x : ℝ) : ℂ) * ζ)‖ ≤
        M_r * Real.log (1 / t) := by
      have hdom : IntervalIntegrable (fun x : ℝ => M_r / x) volume t δ₀ :=
        ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id
          fun x hx => by rw [Set.uIcc_of_le ht.2] at hx; exact (ht.1.trans_le hx.1).ne')
      have h1 := intervalIntegral.norm_integral_le_of_norm_le ht.2 (f := fun x : ℝ => (-ζ) * iteratedDeriv r f (((1 - x : ℝ) : ℂ) * ζ))
        (g := fun x : ℝ => M_r / x)
        (Eventually.of_forall fun x hx => by
          rw [norm_mul, norm_neg, hζ, one_mul]
          exact hr_bd x ⟨ht.1.trans hx.1, hx.2⟩) hdom
      have h2 : (∫ x : ℝ in t..δ₀, M_r / x) = M_r * Real.log (δ₀ / t) := by
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht.1 hδ₀_pos]
        rw [div_eq_mul_inv]
      rw [h2] at h1
      have hlog_le : Real.log (δ₀ / t) ≤ Real.log (1 / t) :=
        Real.log_le_log (div_pos hδ₀_pos ht.1) (div_le_div_of_nonneg_right (by linarith) ht.1.le)
      exact h1.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    have hMtop_nn : 0 ≤ M_top := by positivity
    have hlog_nn := hlog_ge0 t ht
    calc ‖iteratedDeriv (r - 1) f (((1 - t : ℝ) : ℂ) * ζ)‖
        ≤ ‖iteratedDeriv (r - 1) f (((1 - δ₀ : ℝ) : ℂ) * ζ)‖ + M_r * Real.log (1 / t) := by linarith
      _ ≤ M_top * 1 + M_top * Real.log (1 / t) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hlog_nn)
          · rw [mul_one]; exact (le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
          · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_max_right _ _)
      _ = M_top * (1 + Real.log (1 / t)) := by ring
  -- Step 3: Prove by downward induction on `d = (r - 1) - j` that every `j < r` has an `O(1 + log(1/t))` bound!
  have hall : ∀ d : ℕ, ∀ j : ℕ, j + d = r - 1 →
      ∃ M_j ≥ (1 : ℝ), ∀ t ∈ Ioc (0 : ℝ) δ₀,
        ‖iteratedDeriv j f (((1 - t : ℝ) : ℂ) * ζ)‖ ≤ M_j * (1 + Real.log (1 / t)) := by
    intro d
    induction d with
    | zero =>
        intro j hj
        have hjeq : j = r - 1 := by omega
        subst hjeq
        exact ⟨M_top, le_max_left _ _, htop_bd⟩
    | succ d ih =>
        intro j hj
        obtain ⟨M_next, hMnext_ge1, hnext_bd⟩ := ih (j + 1) (by omega)
        set M_j : ℝ := max 1 (‖iteratedDeriv j f (((1 - δ₀ : ℝ) : ℂ) * ζ)‖ + M_next * (δ₀ + 4 * Real.sqrt δ₀))
        refine ⟨M_j, le_max_left _ _, fun t ht => ?_⟩
        have hd : ∀ x ∈ Set.uIcc t δ₀,
            HasDerivAt (fun u : ℝ => iteratedDeriv j f (((1 - u : ℝ) : ℂ) * ζ))
              ((-ζ) * iteratedDeriv (j + 1) f (((1 - x : ℝ) : ℂ) * ζ)) x := by
          intro x hx
          rw [Set.uIcc_of_le ht.2] at hx
          exact hray_deriv j x ⟨ht.1.trans_le hx.1, hx.2⟩
        have hcont_d : ContinuousOn (fun x : ℝ => (-ζ) * iteratedDeriv (j + 1) f (((1 - x : ℝ) : ℂ) * ζ))
            (Icc t δ₀) := by
          refine continuousOn_const.mul ((differentiableOn_iteratedDeriv_of_isOpen Metric.isOpen_ball hf (j + 1)).continuousOn.comp ?_ ?_)
          · exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).continuousOn
          · intro x hx; exact hray_ball x ⟨ht.1.le.trans hx.1, hx.2⟩ (ht.1.trans_le hx.1).ne'
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le ht.2]))
        have hsub_norm : ‖iteratedDeriv j f (((1 - t : ℝ) : ℂ) * ζ)‖ ≤
            ‖iteratedDeriv j f (((1 - δ₀ : ℝ) : ℂ) * ζ)‖ +
              ‖∫ x : ℝ in t..δ₀, (-ζ) * iteratedDeriv (j + 1) f (((1 - x : ℝ) : ℂ) * ζ)‖ := by
          have heq : iteratedDeriv j f (((1 - t : ℝ) : ℂ) * ζ) =
              iteratedDeriv j f (((1 - δ₀ : ℝ) : ℂ) * ζ) -
                ∫ x : ℝ in t..δ₀, (-ζ) * iteratedDeriv (j + 1) f (((1 - x : ℝ) : ℂ) * ζ) := by
            linear_combination hftc
          rw [heq]; exact norm_sub_le _ _
        -- Bound `1 + log(1/x) ≤ 1 + 2 / √x` and integrate `∫_t^{δ₀} (1 + 2 / √x) dx ≤ δ₀ + 4 √δ₀`!
        have hlog_sqrt : ∀ x > 0, Real.log (1 / x) ≤ 2 / Real.sqrt x := by
          intro x hx
          have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
          have h1 : Real.log (1 / x) = 2 * Real.log (1 / Real.sqrt x) := by
            rw [show (1 : ℝ) / x = (1 / Real.sqrt x) ^ 2 by rw [div_pow, one_pow, Real.sq_sqrt hx.le],
              Real.log_pow]; ring
          have h2 : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x :=
            (Real.log_le_sub_one_of_pos (div_pos one_pos hsq_pos)).trans (by linarith)
          rw [h1, show 2 / Real.sqrt x = 2 * (1 / Real.sqrt x) by ring]
          linarith
        have hint_dom : IntervalIntegrable (fun x : ℝ => M_next * (1 + 2 / Real.sqrt x)) volume t δ₀ := by
          refine ContinuousOn.intervalIntegrable ?_
          exact continuousOn_const.mul (continuousOn_const.add
            (continuousOn_const.div (Real.continuous_sqrt.continuousOn) fun x hx => by
              rw [Set.uIcc_of_le ht.2] at hx
              exact (Real.sqrt_pos.mpr (ht.1.trans_le hx.1)).ne'))
        have h1 := intervalIntegral.norm_integral_le_of_norm_le ht.2
          (f := fun x : ℝ => (-ζ) * iteratedDeriv (j + 1) f (((1 - x : ℝ) : ℂ) * ζ))
          (g := fun x : ℝ => M_next * (1 + 2 / Real.sqrt x))
          (Eventually.of_forall fun x hx => by
            rw [norm_mul, norm_neg, hζ, one_mul]
            exact (hnext_bd x ⟨ht.1.trans hx.1, hx.2⟩).trans
              (mul_le_mul_of_nonneg_left (add_le_add_right (hlog_sqrt x (ht.1.trans hx.1)) 1) (by positivity)))
          hint_dom
        have hftc_sq : (∫ x : ℝ in t..δ₀, (1 : ℝ) + 2 / Real.sqrt x) =
            (δ₀ + 4 * Real.sqrt δ₀) - (t + 4 * Real.sqrt t) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x + 4 * Real.sqrt x) ?_ ?_
          · intro x hx
            rw [Set.uIcc_of_le ht.2] at hx
            have hx_pos : 0 < x := ht.1.trans_le hx.1
            have hsq : HasDerivAt (fun u : ℝ => 4 * Real.sqrt u) (4 * (1 / (2 * Real.sqrt x))) x := by
              simpa using ((hasDerivAt_id x).sqrt hx_pos.ne').const_mul 4
            refine ((hasDerivAt_id x).fun_add hsq).congr_deriv ?_
            have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
            field_simp [hsq_ne]; ring
          · exact ContinuousOn.intervalIntegrable (continuousOn_const.add
              (continuousOn_const.div Real.continuous_sqrt.continuousOn fun x hx => by
                rw [Set.uIcc_of_le ht.2] at hx
                exact (Real.sqrt_pos.mpr (ht.1.trans_le hx.1)).ne'))
        have hM_int : (∫ x : ℝ in t..δ₀, M_next * (1 + 2 / Real.sqrt x)) =
            M_next * ((δ₀ + 4 * Real.sqrt δ₀) - (t + 4 * Real.sqrt t)) := by
          rw [intervalIntegral.integral_const_mul, hftc_sq]
        rw [hM_int] at h1
        have hle_const : ‖iteratedDeriv j f (((1 - t : ℝ) : ℂ) * ζ)‖ ≤ M_j := by
          have hpos_sub : 0 ≤ t + 4 * Real.sqrt t :=
            add_nonneg ht.1.le (mul_nonneg (by norm_num) (Real.sqrt_nonneg t))
          have hbound : M_next * ((δ₀ + 4 * Real.sqrt δ₀) - (t + 4 * Real.sqrt t)) ≤
              M_next * (δ₀ + 4 * Real.sqrt δ₀) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith [hMnext_ge1])
          exact (hsub_norm.trans (add_le_add_right (h1.trans hbound) _)).trans (le_max_right _ _)
        calc ‖iteratedDeriv j f (((1 - t : ℝ) : ℂ) * ζ)‖
            ≤ M_j := hle_const
          _ = M_j * 1 := (mul_one _).symm
          _ ≤ M_j * (1 + Real.log (1 / t)) :=
              mul_le_mul_of_nonneg_left (by linarith [hlog_ge0 t ht]) (by positivity)
  -- Step 4: Take the finite maximum `M` over `j ∈ Finset.range r`.
  choose M_fn hM_ge1 hM_bd using fun j (hj : j < r) => hall (r - 1 - j) j (by omega)
  let M_fin : ℕ → ℝ := fun j => if h : j < r then M_fn j h else 1
  set M : ℝ := max 1 ((Finset.range r).sup' (Finset.nonempty_range_iff.mpr (by omega)) M_fin)
  refine ⟨δ₀, hδ₀_mem, M, le_max_left _ _, fun j hj ε hε => ?_⟩
  have hle_M : M_fn j hj ≤ M := by
    have h1 : M_fin j ≤ (Finset.range r).sup' (Finset.nonempty_range_iff.mpr (by omega)) M_fin :=
      Finset.le_sup' M_fin (Finset.mem_range.mpr hj)
    have h2 : M_fin j = M_fn j hj := by simp [M_fin, hj]
    exact h2 ▸ h1.trans (le_max_right _ _)
  exact (hM_bd j hj ε ⟨hε.1, hε.2.le⟩).trans
    (mul_le_mul_of_nonneg_right hle_M (by linarith [hlog_ge0 ε ⟨hε.1, hε.2.le⟩]))

private lemma tendsto_eps_mul_one_add_log_pow_zero (d : ℕ) :
    Tendsto (fun ε : ℝ => ε * (1 + Real.log (1 / ε)) ^ d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set m : ℕ := 2 * d + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  refine squeeze_zero_norm' (a := fun ε : ℝ => ((m : ℝ) + 1) ^ d * Real.sqrt ε) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    have hu_ge1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε.1]; linarith [hε.2]
    have hu_pos : (0 : ℝ) < 1 / ε := by positivity
    have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg hu_ge1
    have hlog_le : Real.log (1 / ε) ≤ (m : ℝ) * (1 / ε) ^ ((m : ℝ)⁻¹) := by
      have h1 : Real.log ((1 / ε) ^ ((m : ℝ)⁻¹)) ≤ (1 / ε) ^ ((m : ℝ)⁻¹) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)).trans (by linarith)
      rw [Real.log_rpow hu_pos] at h1
      have := mul_le_mul_of_nonneg_left h1 hm_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at this
    have hrpow_ge1 : (1 : ℝ) ≤ (1 / ε) ^ ((m : ℝ)⁻¹) :=
      Real.one_le_rpow hu_ge1 (inv_nonneg.mpr hm_pos.le)
    have hbase : 1 + Real.log (1 / ε) ≤ ((m : ℝ) + 1) * (1 / ε) ^ ((m : ℝ)⁻¹) := by nlinarith
    have hpow : (1 + Real.log (1 / ε)) ^ d ≤ ((m : ℝ) + 1) ^ d * (1 / ε) ^ ((d : ℝ) / (m : ℝ)) := by
      calc (1 + Real.log (1 / ε)) ^ d
          ≤ (((m : ℝ) + 1) * (1 / ε) ^ ((m : ℝ)⁻¹)) ^ d :=
            pow_le_pow_left₀ (by linarith) hbase d
        _ = ((m : ℝ) + 1) ^ d * ((1 / ε) ^ ((m : ℝ)⁻¹)) ^ d := mul_pow _ _ _
        _ = ((m : ℝ) + 1) ^ d * (1 / ε) ^ ((d : ℝ) / (m : ℝ)) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, inv_mul_eq_div]
    have hdm_lt : (d : ℝ) / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hm_pos zero_lt_two]
      have : (m : ℝ) = 2 * (d : ℝ) + 1 := by dsimp only [m]; push_cast; ring
      linarith
    have hrpow_half : (1 / ε) ^ ((d : ℝ) / (m : ℝ)) ≤ (1 / ε) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hu_ge1 hdm_lt
    have hε_mul : ε * (1 / ε) ^ ((1 : ℝ) / 2) = Real.sqrt ε := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
      have hsq_mul : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.1.le
      field_simp [hsq_pos.ne']
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg hε.1.le (pow_nonneg (by linarith) d))]
    calc ε * (1 + Real.log (1 / ε)) ^ d
        ≤ ε * (((m : ℝ) + 1) ^ d * (1 / ε) ^ ((d : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow hε.1.le
      _ ≤ ε * (((m : ℝ) + 1) ^ d * (1 / ε) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_half (by positivity)) hε.1.le
      _ = ((m : ℝ) + 1) ^ d * (ε * (1 / ε) ^ ((1 : ℝ) / 2)) := by ring
      _ = ((m : ℝ) + 1) ^ d * Real.sqrt ε := by rw [hε_mul]
  · have hlim : Tendsto (fun ε : ℝ => ((m : ℝ) + 1) ^ d * Real.sqrt ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (((m : ℝ) + 1) ^ d * Real.sqrt 0)) :=
      ((continuous_const.mul Real.continuous_sqrt).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.sqrt_zero] using hlim

private lemma tendsto_finset_sum_aux {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod_aux {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (h i (Finset.mem_insert_self i s)).mul
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Vanishing of Lower-Order Differential Polynomials under `ε`-Scaling:**
If `ε * f^{(r)}((1 - ε) ζ) → L` (`r ≥ 1`, `‖ζ‖ = 1`), then for EVERY differential polynomial
`Q ∈ ℂ[s, Y_0, ..., Y_{r-1}]` (`hasOrderLe Q (r - 1)`), `ε * evalJet f ((1 - ε) ζ) Q → 0`. -/
theorem tendsto_eps_mul_evalJet_zero_of_order_lt {f : ℂ → ℂ} {ζ L : ℂ} {r : ℕ}
    (hr : 1 ≤ r) (hζ : ‖ζ‖ = 1)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hblow : Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r f (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 L))
    {Q : MvPolynomial (Option ℕ) ℂ} (hQ : hasOrderLe Q (r - 1)) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * evalJet f (((1 - ε : ℝ) : ℂ) * ζ) Q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  obtain ⟨δ₀, hδ₀, M, hM_ge1, hjet_bd⟩ := radial_jet_bounds_of_inv_eps_blowup hr hζ hf hblow
  have hQ_eq : Q = ∑ s ∈ Q.support, MvPolynomial.monomial s (Q.coeff s) := MvPolynomial.as_sum Q
  -- Show each monomial `s ∈ Q.support` gives `ε * evalJet f ((1 - ε) ζ) (monomial s c) → 0`.
  have hmon : ∀ s ∈ Q.support,
      Tendsto (fun ε : ℝ => (ε : ℂ) * evalJet f (((1 - ε : ℝ) : ℂ) * ζ) (MvPolynomial.monomial s (Q.coeff s)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro s hs
    set deg_s : ℕ := ∑ v ∈ s.support, s v
    refine squeeze_zero_norm' (a := fun ε : ℝ => ‖Q.coeff s‖ * M ^ deg_s * (ε * (1 + Real.log (1 / ε)) ^ deg_s)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ₀.1] with ε hε
      have hlog_nn : 0 ≤ Real.log (1 / ε) :=
        Real.log_nonneg (by rw [le_div_iff₀ hε.1]; linarith [hε.2, hδ₀.2])
      have hlog1 : 1 ≤ 1 + Real.log (1 / ε) := by linarith
      have hval_bd : ∀ v ∈ s.support,
          ‖(match v with | none => (((1 - ε : ℝ) : ℂ) * ζ) | some j => iteratedDeriv j f (((1 - ε : ℝ) : ℂ) * ζ))‖ ≤
            M * (1 + Real.log (1 / ε)) := by
        intro v hv
        cases v with
        | none =>
            rw [norm_mul, Complex.norm_real, hζ, mul_one, Real.norm_of_nonneg (by linarith [hε.2, hδ₀.2])]
            calc 1 - ε ≤ 1 := by linarith [hε.1]
              _ ≤ M * (1 + Real.log (1 / ε)) := by nlinarith
        | some j =>
            have hj_lt : j < r := by
              by_contra hge
              push Not at hge
              have hj_gt : r - 1 < j := by omega
              exact hQ j hj_gt (MvPolynomial.support_subset_vars_of_mem_support hs hv)
            exact hjet_bd j hj_lt ε hε
      rw [evalJet, MvPolynomial.aeval_monomial]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, Finsupp.prod]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le, norm_prod]
      have hprod_le : (∏ v ∈ s.support,
          ‖(match v with | none => (((1 - ε : ℝ) : ℂ) * ζ) | some j => iteratedDeriv j f (((1 - ε : ℝ) : ℂ) * ζ)) ^ s v‖) ≤
          (M * (1 + Real.log (1 / ε))) ^ deg_s := by
        calc ∏ v ∈ s.support,
              ‖(match v with | none => (((1 - ε : ℝ) : ℂ) * ζ) | some j => iteratedDeriv j f (((1 - ε : ℝ) : ℂ) * ζ)) ^ s v‖
            ≤ ∏ v ∈ s.support, (M * (1 + Real.log (1 / ε))) ^ s v := by
              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv => ?_
              rw [norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (hval_bd v hv) (s v)
          _ = (M * (1 + Real.log (1 / ε))) ^ deg_s := by
              dsimp only [deg_s]; rw [Finset.prod_pow_eq_pow_sum]
      calc ε * (‖Q.coeff s‖ * ∏ v ∈ s.support,
              ‖(match v with | none => (((1 - ε : ℝ) : ℂ) * ζ) | some j => iteratedDeriv j f (((1 - ε : ℝ) : ℂ) * ζ)) ^ s v‖)
          ≤ ε * (‖Q.coeff s‖ * (M * (1 + Real.log (1 / ε))) ^ deg_s) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)) hε.1.le
        _ = ‖Q.coeff s‖ * M ^ deg_s * (ε * (1 + Real.log (1 / ε)) ^ deg_s) := by rw [mul_pow]; ring
    · simpa using (tendsto_eps_mul_one_add_log_pow_zero deg_s).const_mul (‖Q.coeff s‖ * M ^ deg_s)
  have hsum_lim := tendsto_finset_sum_aux Q.support hmon
  simp only [Finset.sum_const_zero] at hsum_lim
  refine hsum_lim.congr fun ε => ?_
  conv_rhs => rw [hQ_eq]
  rw [evalJet, map_sum, Finset.mul_sum]
  rfl

/-- **Natural Boundary on an Open Unit-Circle Arc from Dense Prime-Root Blowups:**
If `X` is holomorphic on `Metric.ball 0 1` and blows up in order `(p^2 - 1)/2` at dense primitive
prime roots on `(θ₁, θ₂)`, then `X` admits NO holomorphic continuation across ANY point `exp(i θ)`
(`θ ∈ (θ₁, θ₂)`). -/
theorem natural_boundary_of_dense_prime_blowups {X : ℂ → ℂ} {θ₁ θ₂ : ℝ}
    (hblowup : ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo θ₁ θ₂ → ∀ P₀ : ℕ,
      ∃ p : ℕ, Nat.Prime p ∧ max 5 P₀ ≤ p ∧ ∃ j : ℤ, ¬ ((p : ℤ) ∣ j) ∧
        2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo a b ∧
        ∃ L_p : ℂ, L_p ≠ 0 ∧
          Tendsto (fun ε : ℝ =>
            (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X
              (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))))
            (𝓝[>] (0 : ℝ)) (𝓝 L_p)) :
    ∀ θ ∈ Ioo θ₁ θ₂, ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ Complex.exp (Complex.I * (θ : ℂ)) ∈ V ∧
        DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z := by
  intro θ hθ ⟨V, G, hV_open, hθ_V, hG_diff, hXG⟩
  have hcont_arc : Continuous (fun φ : ℝ => Complex.exp (Complex.I * (φ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hpre_open : IsOpen ((fun φ : ℝ => Complex.exp (Complex.I * (φ : ℂ))) ⁻¹' V) :=
    hV_open.preimage hcont_arc
  have hpre_inter : IsOpen (((fun φ : ℝ => Complex.exp (Complex.I * (φ : ℂ))) ⁻¹' V) ∩ Ioo θ₁ θ₂) :=
    hpre_open.inter isOpen_Ioo
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_inter θ ⟨hθ_V, hθ⟩
  have hsub_arc : Ioo (θ - δ) (θ + δ) ⊆ Ioo θ₁ θ₂ := fun φ hφ =>
    (hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hφ.1, hφ.2])).2
  obtain ⟨p, _hp, _hp5, j, _hj, hφ_mem, L_p, hLp_ne, hlim⟩ :=
    hblowup (θ - δ) (θ + δ) (by linarith) hsub_arc 5
  let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
  have hζ_V : ζ ∈ V := by
    have harg : Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)) =
        Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have hζ_eq : ζ = Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)) := by
      dsimp only [ζ]; rw [harg]
    rw [hζ_eq]
    exact (hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hφ_mem.1, hφ_mem.2])).1
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    have harg : Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)) =
        (((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg]; exact Complex.norm_exp_ofReal_mul_I _
  -- Along `(1 - ε) ζ` for small `ε > 0`, `X = G` on an open neighborhood, so `iteratedDeriv r X = iteratedDeriv r G`.
  have hray_lim : Tendsto (fun ε : ℝ => (((1 - ε : ℝ) : ℂ) * ζ)) (𝓝[>] (0 : ℝ)) (𝓝 ζ) := by
    have h1 : Tendsto (fun ε : ℝ => (((1 - ε : ℝ) : ℂ) * ζ)) (𝓝 (0 : ℝ)) (𝓝 (((1 - (0 : ℝ) : ℝ) : ℂ) * ζ)) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).continuousAt
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hev_V : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (((1 - ε : ℝ) : ℂ) * ζ) ∈ V ∩ Metric.ball (0 : ℂ) 1 := by
    filter_upwards [hray_lim.eventually (hV_open.mem_nhds hζ_V), Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hεV hε1
    refine ⟨hεV, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, hζ_norm, mul_one,
      Real.norm_of_nonneg (by linarith [hε1.2])]
    linarith [hε1.1]
  have hiter_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      iteratedDeriv ((p ^ 2 - 1) / 2) X (((1 - ε : ℝ) : ℂ) * ζ) =
        iteratedDeriv ((p ^ 2 - 1) / 2) G (((1 - ε : ℝ) : ℂ) * ζ) := by
    filter_upwards [hev_V] with ε hε
    have hev : X =ᶠ[𝓝 (((1 - ε : ℝ) : ℂ) * ζ)] G := by
      filter_upwards [(hV_open.inter Metric.isOpen_ball).mem_nhds hε] with z hz
      exact hXG z hz
    exact hev.iteratedDeriv_eq _
  have hG_cont : ContinuousAt (iteratedDeriv ((p ^ 2 - 1) / 2) G) ζ :=
    (differentiableOn_iteratedDeriv_of_isOpen hV_open hG_diff _).continuousOn.continuousAt
      (hV_open.mem_nhds hζ_V)
  have hlim_zero : Tendsto (fun ε : ℝ =>
      (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) G (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hε0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      have h1 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt
      simpa using h1.mono_left nhdsWithin_le_nhds
    have hGlim := hG_cont.tendsto.comp hray_lim
    simpa using hε0.mul hGlim
  have hlim_G : Tendsto (fun ε : ℝ =>
      (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) G (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 L_p) :=
    hlim.congr' (by filter_upwards [hiter_eq] with ε hε; rw [hε])
  exact hLp_ne (tendsto_nhds_unique hlim_G hlim_zero)

/-- **Full Unit-Circle Natural Boundary from the Four Open Quadrant Arcs:**
If `X` has no holomorphic continuation across any point of the four open quadrant arcs
`(0, π/2)`, `(π/2, π)`, `(π, 3π/2)`, `(3π/2, 2π)`, then `|s| = 1` is a complete natural boundary
(including all four axial points `±1, ±i`). -/
theorem unit_circle_natural_boundary_of_four_quadrants {X : ℂ → ℂ}
    (hQ1 : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ Complex.exp (Complex.I * (θ : ℂ)) ∈ V ∧
        DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z)
    (hQ2 : ∀ θ ∈ Ioo (Real.pi / 2) Real.pi, ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ Complex.exp (Complex.I * (θ : ℂ)) ∈ V ∧
        DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z)
    (hQ3 : ∀ θ ∈ Ioo Real.pi (3 * Real.pi / 2), ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ Complex.exp (Complex.I * (θ : ℂ)) ∈ V ∧
        DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z)
    (hQ4 : ∀ θ ∈ Ioo (3 * Real.pi / 2) (2 * Real.pi), ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ Complex.exp (Complex.I * (θ : ℂ)) ∈ V ∧
        DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z) :
    ∀ ζ : ℂ, ‖ζ‖ = 1 → ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ ζ ∈ V ∧ DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z := by
  intro ζ hζ ⟨V, G, hV_open, hζ_V, hG_diff, hXG⟩
  -- Write `ζ = exp(i θ₀)` with `θ₀ ∈ [0, 2π)`; an open neighborhood of `θ₀` meets one of the four open quadrants!
  have hζ_ne : ζ ≠ 0 := by intro h0; subst h0; simp at hζ
  let θ₀ : ℝ := if 0 ≤ Complex.arg ζ then Complex.arg ζ else Complex.arg ζ + 2 * Real.pi
  have hexp_θ₀ : Complex.exp (Complex.I * (θ₀ : ℂ)) = ζ := by
    have hnorm_arg : Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) = ζ := by
      have := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ, Complex.ofReal_one, one_mul] at this
      exact this
    dsimp only [θ₀]
    split_ifs
    · rw [mul_comm Complex.I]; exact hnorm_arg
    · push_cast
      rw [mul_add, Complex.exp_add, show Complex.I * (2 * Real.pi : ℂ) = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one, mul_comm Complex.I]
      exact hnorm_arg
  have hθ₀_range : 0 ≤ θ₀ ∧ θ₀ < 2 * Real.pi := by
    have harg := Complex.neg_pi_lt_arg ζ
    have harg_le := Complex.arg_le_pi ζ
    dsimp only [θ₀]
    split_ifs with h0
    · exact ⟨h0, by linarith [Real.pi_pos]⟩
    · push Not at h0; exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcont_arc : Continuous (fun φ : ℝ => Complex.exp (Complex.I * (φ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hpre_open : IsOpen ((fun φ : ℝ => Complex.exp (Complex.I * (φ : ℂ))) ⁻¹' V) :=
    hV_open.preimage hcont_arc
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open θ₀ (by simpa [hexp_θ₀] using hζ_V)
  -- Pick a point `φ` in `(θ₀ - δ, θ₀ + δ)` strictly inside one of the 4 open quadrants!
  set ε : ℝ := min (δ / 2) (Real.pi / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by positivity)
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hε_le_pi4 : ε ≤ Real.pi / 4 := min_le_right _ _
  have hV_at : ∀ φ : ℝ, |φ - θ₀| < δ → Complex.exp (Complex.I * (φ : ℂ)) ∈ V := fun φ hφ =>
    hδ_sub (by rwa [Metric.mem_ball, Real.dist_eq])
  by_cases h1 : θ₀ < Real.pi / 2
  · by_cases h10 : 0 < θ₀
    · exact hQ1 θ₀ ⟨h10, h1⟩ ⟨V, G, hV_open, by simpa [hexp_θ₀] using hζ_V, hG_diff, hXG⟩
    · have h0 : θ₀ = 0 := le_antisymm (not_lt.mp h10) hθ₀_range.1
      exact hQ1 ε ⟨hε_pos, by linarith [Real.pi_pos]⟩
        ⟨V, G, hV_open, hV_at ε (by rw [h0, sub_zero, abs_of_pos hε_pos]; exact hε_lt_δ), hG_diff, hXG⟩
  · push Not at h1
    by_cases h2 : θ₀ < Real.pi
    · by_cases h20 : Real.pi / 2 < θ₀
      · exact hQ2 θ₀ ⟨h20, h2⟩ ⟨V, G, hV_open, by simpa [hexp_θ₀] using hζ_V, hG_diff, hXG⟩
      · have hpi2 : θ₀ = Real.pi / 2 := le_antisymm (not_lt.mp h20) h1
        exact hQ2 (Real.pi / 2 + ε) ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨V, G, hV_open, hV_at _ (by rw [hpi2]; simpa [abs_of_pos hε_pos] using hε_lt_δ), hG_diff, hXG⟩
    · push Not at h2
      by_cases h3 : θ₀ < 3 * Real.pi / 2
      · by_cases h30 : Real.pi < θ₀
        · exact hQ3 θ₀ ⟨h30, h3⟩ ⟨V, G, hV_open, by simpa [hexp_θ₀] using hζ_V, hG_diff, hXG⟩
        · have hpi : θ₀ = Real.pi := le_antisymm (not_lt.mp h30) h2
          exact hQ3 (Real.pi + ε) ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨V, G, hV_open, hV_at _ (by rw [hpi]; simpa [abs_of_pos hε_pos] using hε_lt_δ), hG_diff, hXG⟩
      · push Not at h3
        by_cases h40 : 3 * Real.pi / 2 < θ₀
        · exact hQ4 θ₀ ⟨h40, hθ₀_range.2⟩ ⟨V, G, hV_open, by simpa [hexp_θ₀] using hζ_V, hG_diff, hXG⟩
        · have h3pi2 : θ₀ = 3 * Real.pi / 2 := le_antisymm (not_lt.mp h40) h3
          exact hQ4 (3 * Real.pi / 2 + ε) ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨V, G, hV_open, hV_at _ (by rw [h3pi2]; simpa [abs_of_pos hε_pos] using hε_lt_δ), hG_diff, hXG⟩

private lemma poly_eq_zero_of_no_jet_vars_and_vanish_on_ball {X : ℂ → ℂ}
    {P : MvPolynomial (Option ℕ) ℂ}
    (hno_jet : ∀ j : ℕ, some j ∉ P.vars)
    (hvanish : ∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s P = 0) : P = 0 := by
  classical
  let φ : Option ℕ → Polynomial ℂ := fun v => match v with
    | none => Polynomial.X
    | some _ => 0
  let q : Polynomial ℂ := MvPolynomial.aeval φ P
  have hP_eq : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) :=
    MvPolynomial.as_sum P
  have hm_none : ∀ m ∈ P.support, ∀ v ∈ m.support, v = none := by
    intro m hm v hv
    cases v with
    | none => rfl
    | some j => exact (hno_jet j (MvPolynomial.support_subset_vars_of_mem_support hm hv)).elim
  -- Step 1: `Polynomial.eval s q = evalJet X s P` for every `s : ℂ`.
  have hq_eval : ∀ s : ℂ, Polynomial.eval s q = evalJet X s P := by
    intro s
    conv_lhs => dsimp only [q]; rw [hP_eq, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    conv_rhs => rw [hP_eq, evalJet, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Polynomial.coe_evalRingHom, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
      RingHom.id_apply, Finsupp.prod, Polynomial.eval_mul, Polynomial.algebraMap_eq, Polynomial.eval_C]
    congr 1
    rw [← Polynomial.coe_evalRingHom, map_prod]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [hm_none m hm v hv, Polynomial.coe_evalRingHom, Polynomial.eval_pow]
    simp [φ]
  -- Step 2: `q = 0` because `q` vanishes at `u k = (1 / (k + 2) : ℂ) ∈ Metric.ball 0 1` for all `k : ℕ`.
  have hq_zero : q = 0 := by
    by_contra hq_ne
    let u : ℕ → ℂ := fun k => (((1 : ℝ) / ((k : ℝ) + 2) : ℝ) : ℂ)
    have hu_inj : Function.Injective u := by
      intro a b hab
      have hre := congrArg Complex.re hab
      dsimp only [u] at hre
      simp only [Complex.ofReal_re] at hre
      have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
      have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
      have heq : (a : ℝ) + 2 = (b : ℝ) + 2 := by
        field_simp [ha.ne', hb.ne'] at hre
        linarith
      exact_mod_cast (show (a : ℝ) = (b : ℝ) by linarith)
    have hinf : (Set.range u).Infinite := Set.infinite_range_of_injective hu_inj
    obtain ⟨z, ⟨k, rfl⟩, hz_not⟩ := hinf.exists_notMem_finset q.roots.toFinset
    have hu_ball : u k ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2))]
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hroot : Polynomial.IsRoot q (u k) := by
      rw [Polynomial.IsRoot, hq_eval (u k)]
      exact hvanish (u k) hu_ball
    exact hz_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hroot))
  -- Step 3: `P = Polynomial.aeval (MvPolynomial.X none) q = 0`.
  have hP_recover : Polynomial.aeval (MvPolynomial.X none : MvPolynomial (Option ℕ) ℂ) q = P := by
    conv_lhs => dsimp only [q]; rw [hP_eq, map_sum, map_sum]
    conv_rhs => rw [hP_eq]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod, map_mul, map_prod, map_pow,
      Polynomial.algebraMap_eq, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have hprod : (∏ v ∈ m.support, Polynomial.aeval (MvPolynomial.X none : MvPolynomial (Option ℕ) ℂ) (φ v) ^ m v) =
        ∏ v ∈ m.support, (MvPolynomial.X v : MvPolynomial (Option ℕ) ℂ) ^ m v := by
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [hm_none m hm v hv]
      simp [φ]
    rw [hprod]
    exact (MvPolynomial.monomial_eq (s := m) (a := P.coeff m)).symm
  rw [← hP_recover, hq_zero, map_zero]

/-- **GLUE INTERFACE 3b CLOSED — Graded-`C^r` Nonlinear Differential Transcendence over `ℂ[s]`:**
If `X` is holomorphic on `Metric.ball 0 1`, admits a continuous `C^k` boundary extension on some
nonempty open subarc `J_k ⊆ (θ₁, θ₂)` for every `k : ℕ`, AND has dense prime-root order-`(p^2-1)/2`
inverse-`ε` blowups across `(θ₁, θ₂)`, then `X` satisfies NO nontrivial algebraic differential
equation `P(s, X, X', ..., X^{(k)}) = 0` of ANY order `k` and ANY degree over `ℂ[s]`! -/
theorem graded_Cr_differential_transcendence {X : ℂ → ℂ} {θ₁ θ₂ : ℝ}
    (hX_diff : DifferentiableOn ℂ X (Metric.ball (0 : ℂ) 1))
    (hgraded : ∀ k : ℕ, ∃ a_k b_k : ℝ, a_k < b_k ∧ Ioo a_k b_k ⊆ Ioo θ₁ θ₂ ∧
      ∃ g_k : Fin (k + 1) → ℝ → ℂ,
        (∀ j : Fin (k + 1), ContinuousOn (g_k j) (Ioo a_k b_k)) ∧
        ∀ j : Fin (k + 1), ∀ θ ∈ Ioo a_k b_k,
          Tendsto (iteratedDeriv j.1 X)
            (𝓝[Metric.ball (0 : ℂ) 1] (Complex.exp (Complex.I * (θ : ℂ))))
            (𝓝 (g_k j θ)))
    (hblowup : ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo θ₁ θ₂ → ∀ P₀ : ℕ,
      ∃ p : ℕ, Nat.Prime p ∧ max 5 P₀ ≤ p ∧ ∃ j : ℤ, ¬ ((p : ℤ) ∣ j) ∧
        2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo a b ∧
        ∃ L_p : ℂ, L_p ≠ 0 ∧
          Tendsto (fun ε : ℝ =>
            (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X
              (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))))
            (𝓝[>] (0 : ℝ)) (𝓝 L_p)) :
    ∀ P : MvPolynomial (Option ℕ) ℂ, P ≠ 0 →
      ¬ ∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s P = 0 := by
  classical
  -- Prove by nested strong induction on `(order k, leading degree d)` that no nonzero `P` vanishes on `ball 0 1`.
  have hmain : ∀ k : ℕ, ∀ P : MvPolynomial (Option ℕ) ℂ,
      hasOrderLe P k → P ≠ 0 → (∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s P = 0) → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih_k =>
        have hdeg_ind : ∀ d : ℕ, ∀ P : MvPolynomial (Option ℕ) ℂ,
            MvPolynomial.degreeOf (some k) P = d → hasOrderLe P k → P ≠ 0 →
            (∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s P = 0) → False := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ih_d =>
              intro P hdegP hordP hPne hPvan
              by_cases hd0 : d = 0
              · subst hd0
                have hnot_k : some k ∉ P.vars := by
                  rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hdegP
                cases k with
                | zero =>
                    have hno_jet : ∀ j : ℕ, some j ∉ P.vars := fun j => by
                      cases j with
                      | zero => exact hnot_k
                      | succ j' => exact hordP (j' + 1) (Nat.succ_pos _)
                    exact hPne (poly_eq_zero_of_no_jet_vars_and_vanish_on_ball hno_jet hPvan)
                | succ k' =>
                    have hord_prev : hasOrderLe P k' := by
                      intro j hj
                      by_cases hjk : j = k' + 1
                      · subst hjk; exact hnot_k
                      · exact hordP j (by omega)
                    exact ih_k k' (Nat.lt_succ_self k') P hord_prev hPne hPvan
              · have hd_pos : 0 < MvPolynomial.degreeOf (some k) P := by omega
                let S := MvPolynomial.pderiv (some k) P
                have hS_ne : S ≠ 0 := pderiv_ne_zero_of_degreeOf_pos hd_pos
                have hS_ord : hasOrderLe S k := hasOrderLe_pderiv hordP (some k)
                have hS_deg_lt : MvPolynomial.degreeOf (some k) S < d := hdegP ▸ degreeOf_pderiv_lt hd_pos
                -- Step 1: Obtain `C^k` boundary extension on an open subarc `Ioo a_k b_k ⊆ Ioo θ₁ θ₂`.
                obtain ⟨a_k, b_k, hab_k, hsub_k, g_k, hg_cont, hg_lim⟩ := hgraded k
                let S_bdy : ℝ → ℂ := fun θ => MvPolynomial.aeval (fun v : Option ℕ => match v with
                  | none => Complex.exp (Complex.I * (θ : ℂ))
                  | some j => if h : j ≤ k then g_k ⟨j, Nat.lt_succ_of_le h⟩ θ else 0) S
                -- Continuity of `S_bdy` on `Ioo a_k b_k` and boundary limit `evalJet X · S → S_bdy θ`.
                have hSbdy_cont : ContinuousOn S_bdy (Ioo a_k b_k) := by
                  have hgen : ∀ Q : MvPolynomial (Option ℕ) ℂ,
                      ContinuousOn (fun θ : ℝ => MvPolynomial.aeval (fun v : Option ℕ => match v with
                        | none => Complex.exp (Complex.I * (θ : ℂ))
                        | some j => if h : j ≤ k then g_k ⟨j, Nat.lt_succ_of_le h⟩ θ else 0) Q)
                        (Ioo a_k b_k) := by
                    intro Q
                    induction Q using MvPolynomial.induction_on with
                    | C a => simpa using continuousOn_const
                    | add p q hp hq =>
                        exact (hp.add hq).congr fun θ _ => by simp [map_add]
                    | mul_X p v hp =>
                        simp only [map_mul, MvPolynomial.aeval_X]
                        refine hp.mul ?_
                        cases v with
                        | none =>
                            exact (Complex.continuous_exp.comp
                              (continuous_const.mul Complex.continuous_ofReal)).continuousOn
                        | some j =>
                            dsimp only
                            split_ifs with hjk
                            · exact hg_cont ⟨j, Nat.lt_succ_of_le hjk⟩
                            · exact continuousOn_const
                  exact hgen S
                have hS_lim : ∀ θ ∈ Ioo a_k b_k,
                    Tendsto (fun s => evalJet X s S)
                      (𝓝[Metric.ball (0 : ℂ) 1] (Complex.exp (Complex.I * (θ : ℂ))))
                      (𝓝 (S_bdy θ)) := by
                  intro θ hθ
                  -- Induction on monomials of `S` (all variables in `S.vars` have `none` or `some j` with `j ≤ k`).
                  have hS_eq : S = ∑ m ∈ S.support, MvPolynomial.monomial m (S.coeff m) :=
                    MvPolynomial.as_sum S
                  have hmon_lim : ∀ m ∈ S.support,
                      Tendsto (fun s => evalJet X s (MvPolynomial.monomial m (S.coeff m)))
                        (𝓝[Metric.ball (0 : ℂ) 1] (Complex.exp (Complex.I * (θ : ℂ))))
                        (𝓝 (MvPolynomial.aeval (fun v : Option ℕ => match v with
                          | none => Complex.exp (Complex.I * (θ : ℂ))
                          | some j => if h : j ≤ k then g_k ⟨j, Nat.lt_succ_of_le h⟩ θ else 0)
                          (MvPolynomial.monomial m (S.coeff m)))) := by
                    intro m hm
                    simp only [evalJet, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
                      RingHom.id_apply, Finsupp.prod]
                    refine (tendsto_finset_prod_aux m.support fun v hv => ?_).const_mul (S.coeff m)
                    refine Tendsto.pow ?_ (m v)
                    cases v with
                    | none => exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
                    | some j =>
                        have hjk : j ≤ k := by
                          by_contra hgt
                          push Not at hgt
                          exact hS_ord j hgt (MvPolynomial.support_subset_vars_of_mem_support hm hv)
                        simp only [hjk, ↓reduceDIte]
                        exact hg_lim ⟨j, Nat.lt_succ_of_le hjk⟩ θ hθ
                  have hsum := tendsto_finset_sum_aux S.support hmon_lim
                  have heq_f : (fun s => ∑ m ∈ S.support, evalJet X s (MvPolynomial.monomial m (S.coeff m))) =
                      fun s => evalJet X s S := by
                    ext s
                    conv_rhs => rw [hS_eq]
                    rw [evalJet, map_sum]
                    rfl
                  have heq_v : (∑ m ∈ S.support, MvPolynomial.aeval (fun v : Option ℕ => match v with
                        | none => Complex.exp (Complex.I * (θ : ℂ))
                        | some j => if h : j ≤ k then g_k ⟨j, Nat.lt_succ_of_le h⟩ θ else 0)
                        (MvPolynomial.monomial m (S.coeff m))) = S_bdy θ := by
                    conv_rhs => dsimp only [S_bdy]; rw [hS_eq]
                    rw [map_sum]
                  rwa [heq_f, heq_v] at hsum
                -- Step 2: Show `S_bdy θ = 0` for EVERY `θ ∈ Ioo a_k b_k` using dense prime blowups!
                have hSbdy_zero : ∀ θ ∈ Ioo a_k b_k, S_bdy θ = 0 := by
                  intro θ₀ hθ₀
                  by_contra hne0
                  have hopen_ne : IsOpen (Ioo a_k b_k ∩ {θ : ℝ | S_bdy θ ≠ 0}) :=
                    hSbdy_cont.isOpen_inter_preimage isOpen_Ioo (isOpen_ne (x := (0 : ℂ)))
                  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_ne θ₀ ⟨hθ₀, hne0⟩
                  have hsub_ab : Ioo (θ₀ - δ) (θ₀ + δ) ⊆ Ioo a_k b_k := fun φ hφ =>
                    (hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hφ.1, hφ.2])).1
                  obtain ⟨p, _hp, hp_ge, j, _hj, hφ_mem, L_p, hLp_ne, hblow⟩ :=
                    hblowup (θ₀ - δ) (θ₀ + δ) (by linarith) (hsub_ab.trans hsub_k) (2 * k + 5)
                  let φ : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
                  let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
                  have hζ_eq_φ : ζ = Complex.exp (Complex.I * (φ : ℂ)) := by
                    dsimp only [ζ, φ]; push_cast; ring_nf
                  have hζ_norm : ‖ζ‖ = 1 := by
                    rw [hζ_eq_φ, mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I φ
                  set r_p : ℕ := (p ^ 2 - 1) / 2
                  have hr_gt : k + 2 ≤ r_p := by
                    have hp5 : 2 * k + 5 ≤ p := (le_max_right 5 (2 * k + 5)).trans hp_ge
                    have hp2 : (2 * k + 5) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
                    have hp2' : 4 * k + 25 ≤ p ^ 2 := by nlinarith
                    dsimp only [r_p]
                    omega
                  set m : ℕ := r_p - k
                  have hm1 : 1 ≤ m := by omega
                  have hkm : k + m = r_p := by omega
                  obtain ⟨Q_m, hQm_ord, hdecomp⟩ := iterated_totalDeriv_decomp hordP m hm1
                  have hQm_ord' : hasOrderLe Q_m (r_p - 1) := by convert hQm_ord using 1; omega
                  -- Along `(1 - ε) ζ`: `0 = S_fn((1-ε)ζ) * (ε * X^{(r_p)}((1-ε)ζ)) + ε * evalJet X ((1-ε)ζ) Q_m`.
                  have hray_in : Tendsto (fun ε : ℝ => (((1 - ε : ℝ) : ℂ) * ζ))
                      (𝓝[>] (0 : ℝ)) (𝓝[Metric.ball (0 : ℂ) 1] (Complex.exp (Complex.I * (φ : ℂ)))) := by
                    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
                    · rw [← hζ_eq_φ]
                      have h1 : Tendsto (fun ε : ℝ => (((1 - ε : ℝ) : ℂ) * ζ)) (𝓝 (0 : ℝ))
                          (𝓝 (((1 - (0 : ℝ) : ℝ) : ℂ) * ζ)) :=
                        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).continuousAt
                      simpa using h1.mono_left nhdsWithin_le_nhds
                    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
                      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, hζ_norm, mul_one,
                        Real.norm_of_nonneg (by linarith [hε.2])]
                      linarith [hε.1]
                  have hS_rad : Tendsto (fun ε : ℝ => evalJet X (((1 - ε : ℝ) : ℂ) * ζ) S)
                      (𝓝[>] (0 : ℝ)) (𝓝 (S_bdy φ)) :=
                    (hS_lim φ (hsub_ab hφ_mem)).comp hray_in
                  have hQ_rad : Tendsto (fun ε : ℝ => (ε : ℂ) * evalJet X (((1 - ε : ℝ) : ℂ) * ζ) Q_m)
                      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
                    tendsto_eps_mul_evalJet_zero_of_order_lt (by omega) hζ_norm hX_diff hblow hQm_ord'
                  have hprod_lim := (hS_rad.mul hblow).add hQ_rad
                  rw [add_zero] at hprod_lim
                  have hzero_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
                      evalJet X (((1 - ε : ℝ) : ℂ) * ζ) S *
                        ((ε : ℂ) * iteratedDeriv r_p X (((1 - ε : ℝ) : ℂ) * ζ)) +
                        (ε : ℂ) * evalJet X (((1 - ε : ℝ) : ℂ) * ζ) Q_m = 0 := by
                    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
                    have hs_ball : (((1 - ε : ℝ) : ℂ) * ζ) ∈ Metric.ball (0 : ℂ) 1 := by
                      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, hζ_norm, mul_one,
                        Real.norm_of_nonneg (by linarith [hε.2])]
                      linarith [hε.1]
                    have htot0 := evalJet_iterated_totalDeriv_eq_zero Metric.isOpen_ball hX_diff hPvan m _ hs_ball
                    rw [hdecomp, hkm] at htot0
                    have hexp : evalJet X (((1 - ε : ℝ) : ℂ) * ζ)
                        (S * MvPolynomial.X (some r_p) + Q_m) =
                        evalJet X (((1 - ε : ℝ) : ℂ) * ζ) S *
                          iteratedDeriv r_p X (((1 - ε : ℝ) : ℂ) * ζ) +
                          evalJet X (((1 - ε : ℝ) : ℂ) * ζ) Q_m := by
                      simp [evalJet, S]
                    rw [hexp] at htot0
                    linear_combination (ε : ℂ) * htot0
                  have hSL0 : S_bdy φ * L_p = 0 :=
                    tendsto_nhds_unique hprod_lim (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h => h.symm))
                  have hSφ0 : S_bdy φ = 0 := (mul_eq_zero.mp hSL0).resolve_right hLp_ne
                  have hSφ_ne : S_bdy φ ≠ 0 :=
                    (hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hφ_mem.1, hφ_mem.2])).2
                  exact hSφ_ne hSφ0
                -- Step 3: Schwarz boundary uniqueness (`holomorphic_disk_eq_zero_of_vanish_on_open_arc`) forces `evalJet X · S ≡ 0` on `ball 0 1`!
                have hS_van : ∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s S = 0 :=
                  holomorphic_disk_eq_zero_of_vanish_on_open_arc hab_k
                    (differentiableOn_evalJet Metric.isOpen_ball hX_diff S)
                    (fun θ hθ => by simpa [hSbdy_zero θ hθ] using hS_lim θ hθ)
                exact ih_d (MvPolynomial.degreeOf (some k) S) hS_deg_lt S rfl hS_ord hS_ne hS_van
        intro P hordP hPne hPvan
        exact hdeg_ind (MvPolynomial.degreeOf (some k) P) P rfl hordP hPne hPvan
  intro P hPne hPvan
  -- Every polynomial `P : MvPolynomial (Option ℕ) ℂ` has finite variable set, hence finite order `k`.
  let k : ℕ := P.vars.sup (fun v => match v with | none => 0 | some j => j)
  have hordP : hasOrderLe P k := by
    intro j hj hmem
    have hle : j ≤ k := Finset.le_sup (f := fun v => match v with | none => 0 | some j => j) hmem
    omega
  exact hmain k P hordP hPne hPvan

/-! ### Section 3.5: First-Quadrant Ray Helper, Physical-Tail `C^k` Theorem, and End-to-End Capstones -/

/-- Exact radial-derivative prefactor `(-2p)^(h+1) * (h+1)!` appearing in Proposition 3.3. -/
noncomputable abbrev isingSaddleRadialPrefactor (p : ℕ) : ℂ :=
  (-2 * (p : ℂ)) ^ ((p ^ 2 - 3) / 2 + 1) * (((p ^ 2 - 3) / 2 + 1).factorial : ℂ)

/-- Exact Proposition 3.3 angular Mehta-Hermite spherical constant at `ζ = exp(2π i j / p)`. -/
noncomputable abbrev isingSaddleAngConst (p : ℕ) (j : ℤ) : ℂ :=
  let α : ℝ := 2 * Real.pi * j / p
  let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  let u : ℂ := (Real.sin α : ℂ)
  (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ζ / (p.factorial : ℂ)) *
    (((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) / (Real.sqrt p : ℂ)) *
    mehtaHermiteSphereIntegral p *
    (((-Complex.I * u) ^ p)⁻¹ * ((-2 * Complex.I * u) ^ (p * (p - 1)))⁻¹)

/-- Along any open first-quadrant collar arc `θ ∈ (arccos(C_max/2), arccos(C_min/2))`,
`ζ = exp(i θ)` lies in `isingCollarBar C_min C_max E₀` and the inward radial ray `(1 - ε) ζ`
enters `isingCollarOpen C_min C_max E₀` for all sufficiently small `ε > 0`. -/
theorem firstQuadrant_ray_mem_collarOpen {C_min C_max E₀ θ : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2) (hE₀ : 0 < E₀)
    (hθ : θ ∈ Ioo (Real.arccos (C_max / 2)) (Real.arccos (C_min / 2))) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ isingCollarBar C_min C_max E₀ ∧
    ∃ ε_ray > 0, ∀ ε ∈ Ioo (0 : ℝ) ε_ray,
      (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈ isingCollarOpen C_min C_max E₀ := by
  have hθ_pos : 0 < θ := (Real.arccos_pos.mpr (by linarith)).trans hθ.1
  have hθ_lt_pi2 : θ < Real.pi / 2 :=
    hθ.2.trans (by rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith))
  have hcos_gt : C_min < 2 * Real.cos θ := by
    have h1 : Real.cos (Real.arccos (C_min / 2)) < Real.cos θ :=
      Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_lt_pi2.le.trans (by linarith [Real.pi_pos])⟩
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hθ.2
    rw [Real.cos_arccos (by linarith) (by linarith)] at h1; linarith
  have hcos_lt : 2 * Real.cos θ < C_max := by
    have h1 : Real.cos θ < Real.cos (Real.arccos (C_max / 2)) :=
      Real.strictAntiOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        ⟨hθ_pos.le, hθ_lt_pi2.le.trans (by linarith [Real.pi_pos])⟩ hθ.1
    rw [Real.cos_arccos (by linarith) (by linarith)] at h1; linarith
  exact unitCircle_firstQuadrant_mem_collar hE₀ hθ_pos hθ_lt_pi2 hcos_gt hcos_lt

/-- **Unconditional Physical-Tail `C^k` Extension on a First-Quadrant Collar (Glue Interface 1 Payoff):**
For EVERY compact first-quadrant collar `[C_min, C_max] ⊂ (0, 2)` and EVERY `(m, k)` with
`2 * k + 4 < m^2`, the ACTUAL physical odd-sector Ising tail
`Tail_phys m b s = ∑'_{n ≥ m odd} b s * ∑'_q isingLatticeSiteIntegral n q s`
admits a uniform `C^k` boundary extension `T j` (`j ≤ k`) on `isingCollarBar C_min C_max E₀`
with ZERO abstract `hF_eq4`/`hF_eq5` hypotheses! -/
theorem prop21_physical_tail_Ck_extension {C_min C_max : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2)
    {m k : ℕ} (hthresh : 2 * k + 4 < m ^ 2) :
    ∃ E₀ > 0, ∀ {b : ℂ → ℂ} {M_b : ℝ}, 0 ≤ M_b →
      DifferentiableOn ℂ b (isingCollarOpen C_min C_max E₀) →
      (∀ j ≤ k, ContinuousOn (iteratedDeriv j b) (isingCollarBar C_min C_max E₀)) →
      (∀ j ≤ k, ∀ s ∈ isingCollarBar C_min C_max E₀, ‖iteratedDeriv j b s‖ ≤ M_b) →
      ∃ T : ℕ → ℂ → ℂ,
        (∀ j ≤ k, ContinuousOn (T j) (isingCollarBar C_min C_max E₀)) ∧
        (∀ j ≤ k, ∀ s ∈ isingCollarOpen C_min C_max E₀,
          iteratedDeriv j (fun z : ℂ =>
            ∑' n : {n : ℕ // m ≤ n ∧ Odd n}, b z * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q z) s =
            T j s) := by
  obtain ⟨E₀, hE₀_pos, F_ext, B₁, hB₁, c_γ, hcγ, C_many, hCmany, C_few, hCfew,
      hF_eq_phys, hF_diff, hF_cont, hF_eq4, hF_eq5⟩ :=
    prop21_physical_derive_eq4_and_eq5 hC0 hC_le hC2 k
  refine ⟨E₀, hE₀_pos, fun {b M_b} hMb hb_diff hb_cont hb_bd => ?_⟩
  let F_odd : ℕ → (ℤ × ℤ) → ℂ → ℂ := fun n q s => if Odd n then F_ext n q s else 0
  have hiter0 : ∀ (r : ℕ) (z : ℂ), iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) z = 0 := fun r z => by
    induction r generalizing z with
    | zero => simp
    | succ r ih => rw [iteratedDeriv_succ, show iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) = 0 by ext u; exact ih u]; simp
  have hFodd_diff : ∀ n ≥ m, ∀ q : ℤ × ℤ, DifferentiableOn ℂ (F_odd n q) (isingCollarOpen C_min C_max E₀) := by
    intro n _ q
    by_cases hn : Odd n
    · have : F_odd n q = F_ext n q := by ext s; simp [F_odd, hn]
      rw [this]; exact hF_diff n q
    · have : F_odd n q = fun _ => 0 := by ext s; simp [F_odd, hn]
      rw [this]; exact differentiableOn_const 0
  have hFodd_cont : ∀ n ≥ m, ∀ j ≤ k, ∀ q : ℤ × ℤ,
      ContinuousOn (iteratedDeriv j (F_odd n q)) (isingCollarBar C_min C_max E₀) := by
    intro n _ j _ q
    by_cases hn : Odd n
    · have : F_odd n q = F_ext n q := by ext s; simp [F_odd, hn]
      rw [this]; exact hF_cont n j q
    · have : F_odd n q = fun _ => 0 := by ext s; simp [F_odd, hn]
      rw [this]
      have hz : iteratedDeriv j (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := by ext s; exact hiter0 j s
      rw [hz]; exact continuousOn_const
  have hFodd_eq4 : ∀ n, 2 * k + 5 ≤ n → ∀ j ≤ k, ∀ q : ℤ × ℤ, ∀ s ∈ isingCollarBar C_min C_max E₀,
      ‖iteratedDeriv j (F_odd n q) s‖ ≤
        C_many * (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
          (1 + c_γ * (n : ℝ) * (latticeRadius q : ℝ)) ^ j *
          (1 + (latticeRadius q : ℝ)) ^ (-(n : ℝ) / 2) := by
    intro n _ j hj q s hs
    by_cases hn : Odd n
    · have : F_odd n q = F_ext n q := by ext z; simp [F_odd, hn]
      rw [this]; exact hF_eq4 n hn j hj q s hs
    · have : F_odd n q = fun _ => 0 := by ext z; simp [F_odd, hn]
      rw [this, hiter0, norm_zero]
      have hrad : (0 : ℝ) ≤ (1 : ℝ) + (latticeRadius q : ℝ) := by positivity
      positivity
  have hFodd_eq5 : ∀ n, m ≤ n → n ≤ 2 * k + 4 → ∀ j ≤ k, ∀ q : ℤ × ℤ, ∀ s ∈ isingCollarBar C_min C_max E₀,
      ‖iteratedDeriv j (F_odd n q) s‖ ≤
        C_few n * (1 + (latticeRadius q : ℝ)) ^ ((j : ℝ) - (n : ℝ) ^ 2 / 2) := by
    intro n _ _ j hj q s hs
    by_cases hn : Odd n
    · have : F_odd n q = F_ext n q := by ext z; simp [F_odd, hn]
      rw [this]; exact hF_eq5 n hn j hj q s hs
    · have : F_odd n q = fun _ => 0 := by ext z; simp [F_odd, hn]
      rw [this, hiter0, norm_zero]
      exact mul_nonneg (hCfew n) (Real.rpow_nonneg (by positivity) _)
  obtain ⟨T, hT_cont, _, hT_eq, _⟩ := prop21_tail_uniform_Ck_extension hthresh
    (isingCollarOpen_isOpen C_min C_max E₀) (isingCollarOpen_subset_bar C_min C_max E₀)
    hMb hb_diff hb_cont hb_bd hB₁ hcγ hCmany hCfew hFodd_diff hFodd_cont hFodd_eq4 hFodd_eq5
  refine ⟨T, hT_cont, fun j hj s hs => ?_⟩
  have hev : (fun z : ℂ =>
      ∑' n : {n : ℕ // m ≤ n ∧ Odd n}, b z * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q z) =ᶠ[𝓝 s]
      (fun z : ℂ => ∑' n : {n : ℕ // m ≤ n ∧ Odd n}, b z * ∑' q : ℤ × ℤ, F_odd n.1 q z) := by
    filter_upwards [(isingCollarOpen_isOpen C_min C_max E₀).mem_nhds hs] with z hz
    refine tsum_congr fun n => ?_
    congr 1
    refine tsum_congr fun q => ?_
    simp only [F_odd, n.2.2, ↓reduceIte]
    exact (hF_eq_phys n.1 q z hz).symm
  rw [hev.iteratedDeriv_eq j]
  exact hT_eq j hj s hs

/-- **Unified Single-Prime Non-Cancellation Theorem Wired Directly to All Three Glue Interfaces:**
Combines Glue Interface 1 (`prop21_physical_derive_eq4_and_eq5` on the ACTUAL physical
`isingLatticeSiteIntegral`), Glue Interface 2 (`nonlinear_morse_saddle_blowup`), Glue Interface 3a
(`lower_sectors_holomorphic_at_prime_root` + `IsingTorsion.no_odd_nickel_cosine_collision_lt_prime`),
and `IsingProp21.ising_prop21_prime_saddle_non_cancellation_capstone` — eliminating ALL abstract
`hF_eq4`, `hF_eq5`, `hXp_blowup`, `hL_eq`, `hL_cont`, and `L_p ≠ 0` hypotheses! -/
theorem ising_collar_prime_non_cancellation_from_physical_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ_Ω : Measure Ω) [IsFiniteMeasure μ_Ω]
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    {C_min C_max : ℝ} (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2)
    (hθ_arc : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.arccos (C_max / 2)) (Real.arccos (C_min / 2))) :
    ∃ E₀ > 0,
      let U := isingCollarOpen C_min C_max E₀
      let U_bar := isingCollarBar C_min C_max E₀
      let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
      let h : ℕ := (p ^ 2 - 3) / 2
      let r_sing : ℕ := (p ^ 2 - 1) / 2
      let L_p : ℂ := ((h.factorial : ℂ) * isingSaddleAmplitude p j) / (-ζ) ^ r_sing
      ∀ {b : ℂ → ℂ} {M_b : ℝ}, 0 ≤ M_b →
        DifferentiableOn ℂ b U →
        (∀ r ≤ r_sing, ContinuousOn (iteratedDeriv r b) U_bar) →
        (∀ r ≤ r_sing, ∀ s ∈ U_bar, ‖iteratedDeriv r b s‖ ≤ M_b) →
      -- Glue Interface 3a inputs (lower odd sectors `1 ≤ n < p`):
      ∀ (X_low : ℕ → ℂ → ℂ) (V_n : ℕ → Set ℂ) (G_n : ∀ n : ℕ, (Fin (n - 1) → ℝ) → ℂ → ℂ),
        (∀ n ∈ (Finset.Ico 1 p).filter Odd, DifferentiableOn ℂ (X_low n) U) →
        (∀ n ∈ (Finset.Ico 1 p).filter Odd, IsOpen (V_n n)) →
        (∀ n ∈ (Finset.Ico 1 p).filter Odd, ζ ∈ V_n n) →
        (∀ n ∈ (Finset.Ico 1 p).filter Odd, ContinuousOn (Function.uncurry (G_n n)) (angleCube (n - 1) ×ˢ V_n n)) →
        (∀ n ∈ (Finset.Ico 1 p).filter Odd, ∀ w ∈ angleCube (n - 1), DifferentiableOn ℂ (G_n n w) (V_n n)) →
        (∀ n ∈ (Finset.Ico 1 p).filter Odd, ∀ s ∈ U ∩ V_n n,
          X_low n s = ∫ w : Fin (n - 1) → ℝ in angleCube (n - 1), G_n n w s) →
      -- Glue Interface 2 inputs (local Morse saddle representation of `X_p`):
      ∀ {X_p : ℂ → ℂ} {ε₀ r₁ : ℝ}, 0 < ε₀ → 0 < r₁ →
        DifferentiableOn ℂ X_p U →
        (∀ ε ∈ Ioo (0 : ℝ) ε₀, (((1 - ε : ℝ) : ℂ) * ζ) ∈ U) →
      ∀ {c₀ : Ω → ℂ} {L R N_rem G_low : ℝ → ℝ → Ω → ℂ} {G_out : ℝ → ℂ}
        {C_R C_N C_low M_out : ℝ},
        0 ≤ C_R → 0 ≤ C_N → 0 ≤ C_low → 0 ≤ M_out →
        Integrable c₀ μ_Ω →
        (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω,
          L ε r ω = 2 * (p : ℂ) * (ε : ℂ) +
            (Complex.I * (Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) : ℂ) /
              (Real.sin (2 * Real.pi * (j : ℝ) / (p : ℝ)) : ℂ)) * (r : ℂ) ^ 2 + R ε r ω) →
        (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω,
          ‖R ε r ω‖ ≤ C_R * (ε ^ 2 + ε * r + r ^ 3)) →
        (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω,
          ‖N_rem ε r ω‖ ≤ C_N * (ε + r) * r ^ (2 * h + 1)) →
        (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω,
          ‖G_low ε r ω‖ ≤ C_low * ∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1)) →
        (∀ ε ∈ Ioo (0 : ℝ) ε₀, ‖G_out ε‖ ≤ M_out) →
        (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω, L ε r ω ≠ 0) →
        (∀ r_s ∈ Ioo (0 : ℝ) r₁, ∃ c_away > 0,
          ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc r_s r₁, ∀ ω : Ω, c_away ≤ ‖L ε r ω‖) →
        (∀ ε ∈ Ioo (0 : ℝ) ε₀,
          Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) =>
            isingSaddleRadialPrefactor p *
              ((c₀ ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) / L ε r ω ^ (h + 2)) + G_low ε r ω)
            (μ_Ω.prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) r₁)))) →
        (∀ ε ∈ Ioo (0 : ℝ) ε₀,
          Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) =>
            isingSaddleRadialPrefactor p *
              (c₀ ω * (r : ℂ) ^ (2 * h + 1) /
                (2 * (p : ℂ) * (ε : ℂ) +
                  (Complex.I * (Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) : ℂ) /
                    (Real.sin (2 * Real.pi * (j : ℝ) / (p : ℝ)) : ℂ)) * (r : ℂ) ^ 2) ^ (h + 2)))
            (μ_Ω.prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) r₁)))) →
        (∫ ω : Ω, c₀ ω ∂μ_Ω) = isingSaddleAngConst p j →
        (∀ ε ∈ Ioo (0 : ℝ) ε₀,
          iteratedDeriv r_sing (fun t : ℝ => X_p (((1 - t : ℝ) : ℂ) * ζ)) ε =
            (∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁,
              isingSaddleRadialPrefactor p *
                ((c₀ ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) / L ε r ω ^ (h + 2)) +
              G_low ε r ω) ∂μ_Ω) + G_out ε) →
      let Tail_phys : ℂ → ℂ := fun s =>
        ∑' n : {n : ℕ // p + 2 ≤ n ∧ Odd n}, b s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q s
      let X_total : ℂ → ℂ := fun s =>
        (∑ n ∈ (Finset.Ico 1 p).filter Odd, X_low n s) + X_p s + Tail_phys s
      (∀ n, Odd n → n < p → ∀ k m : ℤ,
        Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) + Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) ≠
          2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ))) ∧
      0 < ‖L_p‖ ∧
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing X_total (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 L_p) ∧
      ¬ ∃ G : ℂ → ℂ, ContinuousWithinAt G U_bar ζ ∧
        ∀ ε ∈ Ioo (0 : ℝ) ε₀, iteratedDeriv r_sing X_total (((1 - ε : ℝ) : ℂ) * ζ) =
          G (((1 - ε : ℝ) : ℂ) * ζ) := by
  obtain ⟨E₀, hE₀_pos, F_ext, B₁, hB₁, c_γ, hcγ, C_many, hCmany, C_few, hCfew,
      hF_eq_phys, hF_diff, hF_cont, hF_eq4, hF_eq5⟩ :=
    prop21_physical_derive_eq4_and_eq5 hC0 hC_le hC2 ((p ^ 2 - 1) / 2)
  refine ⟨E₀, hE₀_pos, ?_⟩
  intro U U_bar ζ h r_sing L_p b M_b hMb hb_diff hb_cont hb_bd
    X_low V_n G_n hX_diff hV_open hζ_V hG_cont hG_hol hX_eq_G
    X_p ε₀ r₁ hε₀ hr₁ hXp_diff hray_U
    c₀ L R N_rem G_low G_out C_R C_N C_low M_out
    hCR hCN hClow hMout hc₀_int hL_eq hR_bd hN_bd hGlow_bd hGout_bd hL_ne hL_aw
    hF_int hL0_int hc₀_val hrep
    Tail_phys X_total
  -- Step 1: Lower-sector holomorphicity & `IsingTorsion` non-collision via Glue Interface 3a.
  obtain ⟨hnc, hL_diff, _, _, _, _, _, _, hT_low_all⟩ :=
    lower_sectors_holomorphic_at_prime_root hp j hj (isingCollarOpen_isOpen C_min C_max E₀)
      X_low V_n G_n hX_diff hV_open hζ_V hG_cont hG_hol hX_eq_G
  obtain ⟨T_low, hL_eq_T, hL_cont⟩ := hT_low_all r_sing
  -- Step 2: Prime-sector blowup via Glue Interface 2 (`nonlinear_morse_saddle_blowup`).
  have hζ_eq_real : Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)) = ζ := by
    dsimp only [ζ]; push_cast; ring_nf
  have hζ_bar : ζ ∈ U_bar := by
    rw [← hζ_eq_real]
    exact (firstQuadrant_ray_mem_collarOpen hC0 hC_le hC2 hE₀_pos hθ_arc).1
  have hXp_blow := nonlinear_morse_saddle_blowup (μ_Ω := μ_Ω) hp hp5 j hj
    (isingCollarOpen_isOpen C_min C_max E₀) hXp_diff hε₀ hr₁
    (fun ε hε => by rw [hζ_eq_real]; exact hray_U ε hε)
    hCR hCN hClow hMout hc₀_int hL_eq hR_bd hN_bd hGlow_bd hGout_bd hL_ne hL_aw
    hF_int hL0_int hc₀_val (fun ε hε => by simpa only [hζ_eq_real] using hrep ε hε)
  -- Step 3: Adapt `F_ext` to `F_odd` and invoke `IsingProp21.ising_prop21_prime_saddle_non_cancellation_capstone`!
  let F_odd : ℕ → (ℤ × ℤ) → ℂ → ℂ := fun n q s => if Odd n then F_ext n q s else 0
  have hiter0 : ∀ (r : ℕ) (z : ℂ), iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) z = 0 := fun r z => by
    induction r generalizing z with
    | zero => simp
    | succ r ih => rw [iteratedDeriv_succ, show iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) = 0 by ext u; exact ih u]; simp
  have hcap := ising_prop21_prime_saddle_non_cancellation_capstone hp hp5 j hj
    (isingCollarOpen_isOpen C_min C_max E₀) (isingCollarOpen_subset_bar C_min C_max E₀)
    hε₀ hMb hb_diff hb_cont hb_bd hB₁ hcγ hCmany hCfew
    (F := F_odd)
    (fun n _ q => by
      by_cases hn : Odd n
      · have : F_odd n q = F_ext n q := by ext s; simp [F_odd, hn]
        rw [this]; exact hF_diff n q
      · have : F_odd n q = fun _ => 0 := by ext s; simp [F_odd, hn]
        rw [this]; exact differentiableOn_const 0)
    (fun n _ r _ q => by
      by_cases hn : Odd n
      · have : F_odd n q = F_ext n q := by ext s; simp [F_odd, hn]
        rw [this]; exact hF_cont n r q
      · have : F_odd n q = fun _ => 0 := by ext s; simp [F_odd, hn]
        rw [this]
        have hz : iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := by ext s; exact hiter0 r s
        rw [hz]; exact continuousOn_const)
    (fun n _ r hr q s hs => by
      by_cases hn : Odd n
      · have : F_odd n q = F_ext n q := by ext z; simp [F_odd, hn]
        rw [this]; exact hF_eq4 n hn r hr q s hs
      · have : F_odd n q = fun _ => 0 := by ext z; simp [F_odd, hn]
        rw [this, hiter0, norm_zero]
        have hrad : (0 : ℝ) ≤ (1 : ℝ) + (latticeRadius q : ℝ) := by positivity
        positivity)
    (fun n _ _ r hr q s hs => by
      by_cases hn : Odd n
      · have : F_odd n q = F_ext n q := by ext z; simp [F_odd, hn]
        rw [this]; exact hF_eq5 n hn r hr q s hs
      · have : F_odd n q = fun _ => 0 := by ext z; simp [F_odd, hn]
        rw [this, hiter0, norm_zero]
        exact mul_nonneg (hCfew n) (Real.rpow_nonneg (by positivity) _))
    hζ_bar hray_U hL_diff hXp_diff hL_eq_T hL_cont hXp_blow.2
  -- Step 4: Identify `X_total` with `X_cap` on the open collar `U` (`F_odd = isingLatticeSiteIntegral` for odd `n`)!
  let Tail_cap : ℂ → ℂ := fun s =>
    ∑' n : {n : ℕ // p + 2 ≤ n ∧ Odd n}, b s * ∑' q : ℤ × ℤ, F_odd n.1 q s
  let X_cap : ℂ → ℂ := fun s => (∑ n ∈ (Finset.Ico 1 p).filter Odd, X_low n s) + X_p s + Tail_cap s
  have hX_eq_U : ∀ s ∈ U, X_total s = X_cap s := by
    intro s hs
    dsimp only [X_total, X_cap, Tail_phys, Tail_cap]
    congr 1
    refine tsum_congr fun n => ?_
    congr 1
    refine tsum_congr fun q => ?_
    simp only [F_odd, n.2.2, ↓reduceIte]
    exact (hF_eq_phys n.1 q s hs).symm
  have hiter_eq_U : ∀ s ∈ U, iteratedDeriv r_sing X_total s = iteratedDeriv r_sing X_cap s := fun s hs => by
    have hev : X_total =ᶠ[𝓝 s] X_cap := by
      filter_upwards [(isingCollarOpen_isOpen C_min C_max E₀).mem_nhds hs] with z hz
      exact hX_eq_U z hz
    exact hev.iteratedDeriv_eq r_sing
  refine ⟨hnc, hcap.1, ?_, ?_⟩
  · refine hcap.2.1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    rw [hiter_eq_U _ (hray_U ε hε)]
  · rintro ⟨G, hG_cont, hG_eq⟩
    exact hcap.2.2 ⟨G, hG_cont, fun ε hε => by rw [← hiter_eq_U _ (hray_U ε hε)]; exact hG_eq ε hε⟩

/-- **END-TO-END ISING SUSCEPTIBILITY CAPSTONE (`PakPrimes.IsingEndToEnd.ising_end_to_end_capstone`):**
Integrates ALL FIVE certified layers in one unified theorem:
1. `PakPrimes.IsingTorsion` (cyclotomic non-collision for all odd `n < p` & physical two-saddle selection),
2. `PakPrimes.IsingProp21` (Hadamard bordered-determinant bound, Gaussian-Vandermonde estimates, `C^k` tail
   summability, exact non-zero saddle amplitude `A_p(ζ_p) ≠ 0`, non-cancellation capstone),
3. **Glue Interface 1** (`prop21_physical_derive_eq4_and_eq5` + `prop21_physical_tail_Ck_extension` on the
   ACTUAL physical lattice-sum integrals `isingLatticeSiteIntegral`),
4. **Glue Interface 2** (`nonlinear_morse_saddle_blowup` deriving `hXp_blowup` from local Morse data),
5. **Glue Interface 3** (`lower_sectors_holomorphic_at_prime_root` + `dense_primitive_prime_roots_on_arc` +
   `holomorphic_disk_eq_zero_of_vanish_on_open_arc` + `natural_boundary_of_dense_prime_blowups` +
   `graded_Cr_differential_transcendence`),

proving simultaneously:
- **(I)** Cyclotomic odd-sector non-collision for all primes `p ≥ 5` and odd `n < p`,
- **(II)** Unconditional `C^k` continuation of the physical odd-sector lattice tail on the collar,
- **(III)** Exact non-zero prime-sector blowup `ε * X^{(r_p)}((1 - ε) ζ_p) → L_p ≠ 0` at every
  primitive prime root `ζ_p` on the open first-quadrant arc `Ioo θ₁ θ₂`,
- **(IV)** Dense natural boundary across the entire open arc `Ioo θ₁ θ₂` (no holomorphic continuation
  across ANY point `exp(i θ)`), AND
- **(V)** Full nonlinear differential transcendence of `X` over `ℂ[s]` (no nonzero differential
  polynomial `P ∈ MvPolynomial (Option ℕ) ℂ` of ANY order or degree vanishes on `(s, X, X', ...)`). -/
theorem ising_end_to_end_capstone
    {X : ℂ → ℂ} {C_min C_max : ℝ}
    (hC0 : 0 < C_min) (hClt : C_min < C_max) (hC2 : C_max < 2)
    (hX_disk : DifferentiableOn ℂ X (Metric.ball (0 : ℂ) 1))
    -- Smooth physical prefactor `b` on the collar:
    {b : ℂ → ℂ} (hb_disk : DifferentiableOn ℂ b (Metric.ball (0 : ℂ) 1))
    (hb_collar : ∀ k : ℕ, ∀ E₀ > 0, ∃ M_b ≥ 0,
      (∀ r ≤ k, ContinuousOn (iteratedDeriv r b) (isingCollarBar C_min C_max E₀)) ∧
      (∀ r ≤ k, ∀ s ∈ isingCollarBar C_min C_max E₀, ‖iteratedDeriv r b s‖ ≤ M_b))
    -- Physical sector decomposition + Glue Interface 2 & 3a data at every primitive prime root on the arc:
    (hprime_data : ∀ (p : ℕ), Nat.Prime p → 5 ≤ p → ∀ (j : ℤ), ¬ ((p : ℤ) ∣ j) →
      2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.arccos (C_max / 2)) (Real.arccos (C_min / 2)) →
      ∀ E₀ > 0,
        let U := isingCollarOpen C_min C_max E₀
        let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
        let h : ℕ := (p ^ 2 - 3) / 2
        let r_sing : ℕ := (p ^ 2 - 1) / 2
        ∃ (X_low : ℕ → ℂ → ℂ) (V_n : ℕ → Set ℂ) (G_n : ∀ n : ℕ, (Fin (n - 1) → ℝ) → ℂ → ℂ)
          (X_p : ℂ → ℂ),
          (∀ s ∈ U, X s =
            (∑ n ∈ (Finset.Ico 1 p).filter Odd, X_low n s) + X_p s +
              ∑' n : {n : ℕ // p + 2 ≤ n ∧ Odd n}, b s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q s) ∧
          (∀ n ∈ (Finset.Ico 1 p).filter Odd, DifferentiableOn ℂ (X_low n) U) ∧
          (∀ n ∈ (Finset.Ico 1 p).filter Odd, IsOpen (V_n n)) ∧
          (∀ n ∈ (Finset.Ico 1 p).filter Odd, ζ ∈ V_n n) ∧
          (∀ n ∈ (Finset.Ico 1 p).filter Odd,
            ContinuousOn (Function.uncurry (G_n n)) (angleCube (n - 1) ×ˢ V_n n)) ∧
          (∀ n ∈ (Finset.Ico 1 p).filter Odd, ∀ w ∈ angleCube (n - 1),
            DifferentiableOn ℂ (G_n n w) (V_n n)) ∧
          (∀ n ∈ (Finset.Ico 1 p).filter Odd, ∀ s ∈ U ∩ V_n n,
            X_low n s = ∫ w : Fin (n - 1) → ℝ in angleCube (n - 1), G_n n w s) ∧
          DifferentiableOn ℂ X_p U ∧
          ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ_Ω : Measure Ω) (_ : IsFiniteMeasure μ_Ω)
            (ε₀ r₁ : ℝ) (_ : 0 < ε₀) (_ : 0 < r₁)
            (c₀ : Ω → ℂ) (L R N_rem G_low : ℝ → ℝ → Ω → ℂ) (G_out : ℝ → ℂ)
            (C_R C_N C_low M_out : ℝ),
            0 ≤ C_R ∧ 0 ≤ C_N ∧ 0 ≤ C_low ∧ 0 ≤ M_out ∧
            (∀ ε ∈ Ioo (0 : ℝ) ε₀, (((1 - ε : ℝ) : ℂ) * ζ) ∈ U) ∧
            Integrable c₀ μ_Ω ∧
            (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω,
              L ε r ω = 2 * (p : ℂ) * (ε : ℂ) +
                (Complex.I * (Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) : ℂ) /
                  (Real.sin (2 * Real.pi * (j : ℝ) / (p : ℝ)) : ℂ)) * (r : ℂ) ^ 2 + R ε r ω) ∧
            (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω,
              ‖R ε r ω‖ ≤ C_R * (ε ^ 2 + ε * r + r ^ 3)) ∧
            (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω,
              ‖N_rem ε r ω‖ ≤ C_N * (ε + r) * r ^ (2 * h + 1)) ∧
            (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω,
              ‖G_low ε r ω‖ ≤ C_low * ∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1)) ∧
            (∀ ε ∈ Ioo (0 : ℝ) ε₀, ‖G_out ε‖ ≤ M_out) ∧
            (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : Ω, L ε r ω ≠ 0) ∧
            (∀ r_s ∈ Ioo (0 : ℝ) r₁, ∃ c_away > 0,
              ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc r_s r₁, ∀ ω : Ω, c_away ≤ ‖L ε r ω‖) ∧
            (∀ ε ∈ Ioo (0 : ℝ) ε₀,
              Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) =>
                isingSaddleRadialPrefactor p *
                  ((c₀ ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) / L ε r ω ^ (h + 2)) + G_low ε r ω)
                (μ_Ω.prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) r₁)))) ∧
            (∀ ε ∈ Ioo (0 : ℝ) ε₀,
              Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) =>
                isingSaddleRadialPrefactor p *
                  (c₀ ω * (r : ℂ) ^ (2 * h + 1) /
                    (2 * (p : ℂ) * (ε : ℂ) +
                      (Complex.I * (Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) : ℂ) /
                        (Real.sin (2 * Real.pi * (j : ℝ) / (p : ℝ)) : ℂ)) * (r : ℂ) ^ 2) ^ (h + 2)))
                (μ_Ω.prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) r₁)))) ∧
            (∫ ω : Ω, c₀ ω ∂μ_Ω) = isingSaddleAngConst p j ∧
            (∀ ε ∈ Ioo (0 : ℝ) ε₀,
              iteratedDeriv r_sing (fun t : ℝ => X_p (((1 - t : ℝ) : ℂ) * ζ)) ε =
                (∫ ω : Ω, (∫ r : ℝ in (0 : ℝ)..r₁,
                  isingSaddleRadialPrefactor p *
                    ((c₀ ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) / L ε r ω ^ (h + 2)) +
                  G_low ε r ω) ∂μ_Ω) + G_out ε))
    -- Graded finite-sector holomorphicity on nonempty open subarcs `Ioo a_k b_k` (combined automatically
    -- with Glue Interface 1's unconditional physical-tail `C^k` extension on the collar!):
    (hfin_hol : ∀ k : ℕ, ∀ E₀ > 0,
      ∃ a_k b_k : ℝ, a_k < b_k ∧
        Ioo a_k b_k ⊆ Ioo (Real.arccos (C_max / 2)) (Real.arccos (C_min / 2)) ∧
        ∃ (V_k : Set ℂ) (L_k : ℂ → ℂ),
          IsOpen V_k ∧ (∀ θ ∈ Ioo a_k b_k, Complex.exp (Complex.I * (θ : ℂ)) ∈ V_k) ∧
          DifferentiableOn ℂ L_k V_k ∧
          ∀ s ∈ isingCollarOpen C_min C_max E₀ ∩ V_k,
            X s = L_k s +
              ∑' n : {n : ℕ // 2 * k + 5 ≤ n ∧ Odd n},
                b s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q s) :
    let θ₁ : ℝ := Real.arccos (C_max / 2)
    let θ₂ : ℝ := Real.arccos (C_min / 2)
    -- (I) Cyclotomic odd-sector non-collision for all primes `p ≥ 5` and odd `n < p`:
    (∀ p : ℕ, Nat.Prime p → ∀ n, Odd n → n < p → ∀ j k m : ℤ, ¬ ((p : ℤ) ∣ j) →
      Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) + Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) ≠
        2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ))) ∧
    -- (II) Exact non-zero prime-sector blowup at every primitive prime root on `Ioo θ₁ θ₂`:
    (∀ (p : ℕ), Nat.Prime p → 5 ≤ p → ∀ (j : ℤ), ¬ ((p : ℤ) ∣ j) →
      2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo θ₁ θ₂ →
      let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
      let L_p : ℂ := ((((p ^ 2 - 3) / 2).factorial : ℂ) * isingSaddleAmplitude p j) /
        (-ζ) ^ ((p ^ 2 - 1) / 2)
      0 < ‖L_p‖ ∧
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 L_p)) ∧
    -- (III) Natural boundary across the entire open arc `Ioo θ₁ θ₂`:
    (∀ θ ∈ Ioo θ₁ θ₂, ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ Complex.exp (Complex.I * (θ : ℂ)) ∈ V ∧
        DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z) ∧
    -- (IV) Full nonlinear differential transcendence of `X` over `ℂ[s]`:
    (∀ P : MvPolynomial (Option ℕ) ℂ, P ≠ 0 →
      ¬ ∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s P = 0) := by
  intro θ₁ θ₂
  have hC_le : C_min ≤ C_max := hClt.le
  have hθ1_nn : 0 ≤ θ₁ := Real.arccos_nonneg _
  have hθ2_le_2pi : θ₂ ≤ 2 * Real.pi := (Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])
  -- (I) Arithmetic non-collision from `IsingTorsion`:
  have hI : ∀ p : ℕ, Nat.Prime p → ∀ n, Odd n → n < p → ∀ j k m : ℤ, ¬ ((p : ℤ) ∣ j) →
      Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) + Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) ≠
        2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) := fun p hp n hn hnp j k m hj =>
    no_all_equal_stationary_pole_lt_prime hp hn hnp j hj k m
  -- (II) Exact non-zero prime-sector blowup at every primitive prime root on `Ioo θ₁ θ₂`:
  have hII : ∀ (p : ℕ), Nat.Prime p → 5 ≤ p → ∀ (j : ℤ), ¬ ((p : ℤ) ∣ j) →
      2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo θ₁ θ₂ →
      let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
      let L_p : ℂ := ((((p ^ 2 - 3) / 2).factorial : ℂ) * isingSaddleAmplitude p j) /
        (-ζ) ^ ((p ^ 2 - 1) / 2)
      0 < ‖L_p‖ ∧
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 L_p) := by
    intro p hp hp5 j hj hφ_arc ζ L_p
    -- Extract the single-prime theorem's collar `E₀` (using `Unit` placeholder? No, we need the `Ω` from `hprime_data`!).
    -- First obtain `E₀` from `prop21_physical_derive_eq4_and_eq5` directly via `ising_collar_prime_non_cancellation_from_physical_tail`?
    -- Better: obtain `E₀` from `prop21_physical_derive_eq4_and_eq5` and instantiate `hprime_data`, then pass `Ω` to
    -- `ising_collar_prime_non_cancellation_from_physical_tail`? Wait: `E₀` in `ising_collar_prime_non_cancellation_from_physical_tail`
    -- is existentially quantified BEFORE `Ω` doesn't depend on `E₀`, while here `hprime_data` works for EVERY `E₀ > 0`!
    -- Even cleaner: obtain `E₀` via `prop21_physical_derive_eq4_and_eq5` (which doesn't depend on `Ω`), get `Ω` from `hprime_data ... E₀`,
    -- and then call `ising_collar_prime_non_cancellation_from_physical_tail`? No, its `E₀` might differ from the first if we aren't careful,
    -- EXCEPT `hprime_data` holds for ALL `E₀ > 0`! So we can invoke `prop21_physical_derive_eq4_and_eq5` once and wire directly!
    obtain ⟨E₀, hE₀_pos, F_ext, B₁, hB₁, c_γ, hcγ, C_many, hCmany, C_few, hCfew,
        hF_eq_phys, hF_diff, hF_cont, hF_eq4, hF_eq5⟩ :=
      prop21_physical_derive_eq4_and_eq5 hC0 hC_le hC2 ((p ^ 2 - 1) / 2)
    obtain ⟨M_b, hMb, hb_cont, hb_bd⟩ := hb_collar ((p ^ 2 - 1) / 2) E₀ hE₀_pos
    have hb_open : DifferentiableOn ℂ b (isingCollarOpen C_min C_max E₀) :=
      hb_disk.mono fun s hs => by rw [Metric.mem_ball, dist_zero_right]; exact hs.2.2.1
    obtain ⟨X_low, V_n, G_n, X_p, hX_decomp, hX_diff, hV_open, hζ_V, hG_cont, hG_hol, hX_eq_G, hXp_diff,
        Ω, instM, μ_Ω, instFin, ε₀, r₁, hε₀, hr₁, c₀, L, R, N_rem, G_low, G_out,
        C_R, C_N, C_low, M_out, hCR, hCN, hClow, hMout, hray_U,
        hc₀_int, hL_eq, hR_bd, hN_bd, hGlow_bd, hGout_bd, hL_ne, hL_aw,
        hF_int, hL0_int, hc₀_val, hrep⟩ :=
      hprime_data p hp hp5 j hj hφ_arc E₀ hE₀_pos
    let : MeasurableSpace Ω := instM
    let : IsFiniteMeasure μ_Ω := instFin
    obtain ⟨_, hL_diff, _, _, _, _, _, _, hT_low_all⟩ :=
      lower_sectors_holomorphic_at_prime_root hp j hj (isingCollarOpen_isOpen C_min C_max E₀)
        X_low V_n G_n hX_diff hV_open hζ_V hG_cont hG_hol hX_eq_G
    obtain ⟨T_low, hL_eq_T, hL_cont⟩ := hT_low_all ((p ^ 2 - 1) / 2)
    have hζ_eq_real : Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)) = ζ := by
      dsimp only [ζ]; push_cast; ring_nf
    have hζ_bar : ζ ∈ isingCollarBar C_min C_max E₀ := by
      rw [← hζ_eq_real]
      exact (firstQuadrant_ray_mem_collarOpen hC0 hC_le hC2 hE₀_pos hφ_arc).1
    have hXp_blow := nonlinear_morse_saddle_blowup (μ_Ω := μ_Ω) hp hp5 j hj
      (isingCollarOpen_isOpen C_min C_max E₀) hXp_diff hε₀ hr₁
      (fun ε hε => by rw [hζ_eq_real]; exact hray_U ε hε)
      hCR hCN hClow hMout hc₀_int hL_eq hR_bd hN_bd hGlow_bd hGout_bd hL_ne hL_aw
      hF_int hL0_int hc₀_val (fun ε hε => by simpa only [hζ_eq_real] using hrep ε hε)
    let F_odd : ℕ → (ℤ × ℤ) → ℂ → ℂ := fun n q s => if Odd n then F_ext n q s else 0
    have hiter0 : ∀ (r : ℕ) (z : ℂ), iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) z = 0 := fun r z => by
      induction r generalizing z with
      | zero => simp
      | succ r ih => rw [iteratedDeriv_succ, show iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) = 0 by ext u; exact ih u]; simp
    have hcap := ising_prop21_prime_saddle_non_cancellation_capstone hp hp5 j hj
      (isingCollarOpen_isOpen C_min C_max E₀) (isingCollarOpen_subset_bar C_min C_max E₀)
      hε₀ hMb hb_open hb_cont hb_bd hB₁ hcγ hCmany hCfew
      (F := F_odd)
      (fun n _ q => by
        by_cases hn : Odd n
        · have : F_odd n q = F_ext n q := by ext s; simp [F_odd, hn]
          rw [this]; exact hF_diff n q
        · have : F_odd n q = fun _ => 0 := by ext s; simp [F_odd, hn]
          rw [this]; exact differentiableOn_const 0)
      (fun n _ r _ q => by
        by_cases hn : Odd n
        · have : F_odd n q = F_ext n q := by ext s; simp [F_odd, hn]
          rw [this]; exact hF_cont n r q
        · have : F_odd n q = fun _ => 0 := by ext s; simp [F_odd, hn]
          rw [this]
          have hz : iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := by ext s; exact hiter0 r s
          rw [hz]; exact continuousOn_const)
      (fun n _ r hr q s hs => by
        by_cases hn : Odd n
        · have : F_odd n q = F_ext n q := by ext z; simp [F_odd, hn]
          rw [this]; exact hF_eq4 n hn r hr q s hs
        · have : F_odd n q = fun _ => 0 := by ext z; simp [F_odd, hn]
          rw [this, hiter0, norm_zero]
          have hrad : (0 : ℝ) ≤ (1 : ℝ) + (latticeRadius q : ℝ) := by positivity
          positivity)
      (fun n _ _ r hr q s hs => by
        by_cases hn : Odd n
        · have : F_odd n q = F_ext n q := by ext z; simp [F_odd, hn]
          rw [this]; exact hF_eq5 n hn r hr q s hs
        · have : F_odd n q = fun _ => 0 := by ext z; simp [F_odd, hn]
          rw [this, hiter0, norm_zero]
          exact mul_nonneg (hCfew n) (Real.rpow_nonneg (by positivity) _))
      hζ_bar hray_U hL_diff hXp_diff hL_eq_T hL_cont hXp_blow.2
    let X_cap : ℂ → ℂ := fun s =>
      (∑ n ∈ (Finset.Ico 1 p).filter Odd, X_low n s) + X_p s +
        ∑' n : {n : ℕ // p + 2 ≤ n ∧ Odd n}, b s * ∑' q : ℤ × ℤ, F_odd n.1 q s
    have hX_eq_cap : ∀ s ∈ isingCollarOpen C_min C_max E₀, X s = X_cap s := by
      intro s hs
      rw [hX_decomp s hs]
      dsimp only [X_cap]
      congr 1
      refine tsum_congr fun n => ?_
      congr 1
      refine tsum_congr fun q => ?_
      simp only [F_odd, n.2.2, ↓reduceIte]
      exact (hF_eq_phys n.1 q s hs).symm
    refine ⟨hcap.1, hcap.2.1.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hev : X =ᶠ[𝓝 (((1 - ε : ℝ) : ℂ) * ζ)] X_cap := by
      filter_upwards [(isingCollarOpen_isOpen C_min C_max E₀).mem_nhds (hray_U ε hε)] with z hz
      exact hX_eq_cap z hz
    rw [hev.iteratedDeriv_eq _]
  -- Dense prime-root blowups across `Ioo θ₁ θ₂`:
  have hdense_blow : ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo θ₁ θ₂ → ∀ P₀ : ℕ,
      ∃ p : ℕ, Nat.Prime p ∧ max 5 P₀ ≤ p ∧ ∃ j : ℤ, ¬ ((p : ℤ) ∣ j) ∧
        2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo a b ∧
        ∃ L_p : ℂ, L_p ≠ 0 ∧
          Tendsto (fun ε : ℝ =>
            (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X
              (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))))
            (𝓝[>] (0 : ℝ)) (𝓝 L_p) := by
    intro a b hab hsub P₀
    have ha0 : 0 ≤ a := by
      by_contra hlt
      push Not at hlt
      have h1 : (a + min b 0) / 2 ∈ Ioo a b := ⟨by linarith [lt_min hab hlt],
        by linarith [min_le_left b 0]⟩
      have h2 := hsub h1
      have : (a + min b 0) / 2 < 0 := by linarith [min_le_right b 0]
      linarith [h2.1, hθ1_nn]
    have hb2pi : b ≤ 2 * Real.pi := by
      by_contra hgt
      push Not at hgt
      have h1 : (max a (2 * Real.pi) + b) / 2 ∈ Ioo a b :=
        ⟨by linarith [le_max_left a (2 * Real.pi), max_lt hab hgt],
         by linarith [max_lt hab hgt]⟩
      have h2 := hsub h1
      have : 2 * Real.pi < (max a (2 * Real.pi) + b) / 2 := by linarith [le_max_right a (2 * Real.pi)]
      linarith [h2.2, hθ2_le_2pi]
    obtain ⟨p, hp, hp_ge, j, hj, hφ_ab⟩ := dense_primitive_prime_roots_on_arc ha0 hab hb2pi P₀
    have hp5 : 5 ≤ p := (le_max_left 5 P₀).trans hp_ge
    obtain ⟨hLp_pos, hlim⟩ := hII p hp hp5 j hj (hsub hφ_ab)
    exact ⟨p, hp, hp_ge, j, hj, hφ_ab, _, norm_pos_iff.mp hLp_pos, hlim⟩
  -- (III) Natural boundary across `Ioo θ₁ θ₂`:
  have hIII := natural_boundary_of_dense_prime_blowups hdense_blow
  -- (IV) Graded `C^k` boundary extension on nonempty subarcs `Ioo a_k b_k` from Glue Interface 1 + `hfin_hol`,
  -- yielding full nonlinear differential transcendence over `ℂ[s]`!
  have hgraded : ∀ k : ℕ, ∃ a_k b_k : ℝ, a_k < b_k ∧ Ioo a_k b_k ⊆ Ioo θ₁ θ₂ ∧
      ∃ g_k : Fin (k + 1) → ℝ → ℂ,
        (∀ j : Fin (k + 1), ContinuousOn (g_k j) (Ioo a_k b_k)) ∧
        ∀ j : Fin (k + 1), ∀ θ ∈ Ioo a_k b_k,
          Tendsto (iteratedDeriv j.1 X)
            (𝓝[Metric.ball (0 : ℂ) 1] (Complex.exp (Complex.I * (θ : ℂ))))
            (𝓝 (g_k j θ)) := by
    intro k
    have hthresh : 2 * k + 4 < (2 * k + 5) ^ 2 := by nlinarith
    obtain ⟨E₀, hE₀_pos, htail_ext⟩ := prop21_physical_tail_Ck_extension hC0 hC_le hC2 hthresh
    obtain ⟨M_b, hMb, hb_cont, hb_bd⟩ := hb_collar k E₀ hE₀_pos
    have hb_open : DifferentiableOn ℂ b (isingCollarOpen C_min C_max E₀) :=
      hb_disk.mono fun s hs => by rw [Metric.mem_ball, dist_zero_right]; exact hs.2.2.1
    obtain ⟨T, hT_cont, hT_eq⟩ := htail_ext hMb hb_open hb_cont hb_bd
    obtain ⟨a_k, b_k, hab_k, hsub_k, V_k, L_k, hVk_open, hVk_arc, hLk_diff, hX_eq_Lk⟩ :=
      hfin_hol k E₀ hE₀_pos
    let g_k : Fin (k + 1) → ℝ → ℂ := fun j θ =>
      iteratedDeriv j.1 L_k (Complex.exp (Complex.I * (θ : ℂ))) +
        T j.1 (Complex.exp (Complex.I * (θ : ℂ)))
    refine ⟨a_k, b_k, hab_k, hsub_k, g_k, ?_, ?_⟩
    · intro j
      have harc_cont : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hL_cont : ContinuousOn (fun θ : ℝ => iteratedDeriv j.1 L_k (Complex.exp (Complex.I * (θ : ℂ))))
          (Ioo a_k b_k) :=
        (differentiableOn_iteratedDeriv_of_isOpen hVk_open hLk_diff j.1).continuousOn.comp
          harc_cont.continuousOn fun θ hθ => hVk_arc θ hθ
      have hT_arc : ContinuousOn (fun θ : ℝ => T j.1 (Complex.exp (Complex.I * (θ : ℂ)))) (Ioo a_k b_k) :=
        (hT_cont j.1 (Nat.lt_succ_iff.mp j.2)).comp harc_cont.continuousOn fun θ hθ =>
          (firstQuadrant_ray_mem_collarOpen hC0 hC_le hC2 hE₀_pos (hsub_k hθ)).1
      exact hL_cont.add hT_arc
    · intro j θ hθ
      let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hθ_collar := hsub_k hθ
      have hζ_bar := (firstQuadrant_ray_mem_collarOpen hC0 hC_le hC2 hE₀_pos hθ_collar).1
      -- Show `Metric.ball 0 1 ∩ W ⊆ isingCollarOpen C_min C_max E₀ ∩ V_k` for a small open neighborhood `W` of `ζ`!
      have hθ_pos : 0 < θ := (Real.arccos_pos.mpr (by linarith)).trans hθ_collar.1
      have hθ_lt_pi2 : θ < Real.pi / 2 :=
        hθ_collar.2.trans (by rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith))
      have hζ_re_pos : 0 < ζ.re := by
        dsimp only [ζ]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_pi2⟩
      have hζ_im_pos : 0 < ζ.im := by
        dsimp only [ζ]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
        exact Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
      have hζ_sum_re : (ζ + ζ⁻¹).re ∈ Ioo C_min C_max := by
        have hζ_norm : ‖ζ‖ = 1 := by
          dsimp only [ζ]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
        have hinv : ζ⁻¹ = starRingEnd ℂ ζ := by
          rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ_norm]; simp
        have hre : (ζ + ζ⁻¹).re = 2 * Real.cos θ := by
          rw [hinv]; simp only [Complex.add_re, Complex.conj_re, ζ, mul_comm Complex.I,
            Complex.exp_ofReal_mul_I_re]; ring
        rw [hre]
        constructor
        · have h1 := Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_lt_pi2.le.trans (by linarith [Real.pi_pos])⟩
            ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hθ_collar.2
          rw [Real.cos_arccos (by linarith) (by linarith)] at h1; linarith
        · have h1 := Real.strictAntiOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
            ⟨hθ_pos.le, hθ_lt_pi2.le.trans (by linarith [Real.pi_pos])⟩ hθ_collar.1
          rw [Real.cos_arccos (by linarith) (by linarith)] at h1; linarith
      have hζ_sum_im : -(ζ + ζ⁻¹).im < E₀ := by
        have hζ_norm : ‖ζ‖ = 1 := by
          dsimp only [ζ]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
        have hinv : ζ⁻¹ = starRingEnd ℂ ζ := by
          rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ_norm]; simp
        have him : (ζ + ζ⁻¹).im = 0 := by rw [hinv]; simp
        rw [him, neg_zero]; exact hE₀_pos
      let W : Set ℂ := V_k ∩ {s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im} ∩
        {s : ℂ | (s + s⁻¹).re ∈ Ioo C_min C_max} ∩ {s : ℂ | -(s + s⁻¹).im < E₀}
      have hW_open : IsOpen W := by
        have hopen_nz : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
        have hopen_im : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
        have hsum_cont : ContinuousOn (fun s : ℂ => s + s⁻¹) {s : ℂ | 0 < s.re} :=
          continuousOn_id.add (continuousOn_id.inv₀ fun s hs h0 => by
            dsimp only [id] at h0; rw [h0] at hs; simp at hs)
        have hopen_C : IsOpen ({s : ℂ | 0 < s.re} ∩ {s : ℂ | (s + s⁻¹).re ∈ Ioo C_min C_max}) :=
          (Complex.continuous_re.comp_continuousOn hsum_cont).isOpen_inter_preimage hopen_nz isOpen_Ioo
        have hopen_E : IsOpen ({s : ℂ | 0 < s.re} ∩ {s : ℂ | -(s + s⁻¹).im < E₀}) :=
          ((Complex.continuous_im.comp_continuousOn hsum_cont).neg).isOpen_inter_preimage hopen_nz isOpen_Iio
        have hW_eq : W = V_k ∩ {s : ℂ | 0 < s.im} ∩
            ({s : ℂ | 0 < s.re} ∩ {s : ℂ | (s + s⁻¹).re ∈ Ioo C_min C_max}) ∩
            ({s : ℂ | 0 < s.re} ∩ {s : ℂ | -(s + s⁻¹).im < E₀}) := by
          ext s; simp only [W, Set.mem_inter_iff]; tauto
        rw [hW_eq]
        exact ((hVk_open.inter hopen_im).inter hopen_C).inter hopen_E
      have hW_mem : ζ ∈ W := ⟨⟨⟨⟨hVk_arc θ hθ, hζ_re_pos⟩, hζ_im_pos⟩, hζ_sum_re⟩, hζ_sum_im⟩
      have hW_sub : W ∩ Metric.ball (0 : ℂ) 1 ⊆ isingCollarOpen C_min C_max E₀ ∩ V_k := by
        intro s hs
        have hs1 : ‖s‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hs.2
        have hre_pos : 0 < s.re := hs.1.1.1.1.2
        have him_pos : 0 < s.im := hs.1.1.1.2
        have hnsq_pos : 0 < Complex.normSq s := Complex.normSq_pos.mpr (by intro h0; rw [h0] at hre_pos; simp at hre_pos)
        have hnsq_lt1 : Complex.normSq s < 1 := by
          rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg s]
        have hneg_im_pos : 0 < -(s + s⁻¹).im := by
          rw [Complex.add_im, Complex.inv_im]
          have hrew : -(s.im + -s.im / Complex.normSq s) = s.im * (1 - Complex.normSq s) / Complex.normSq s := by
            field_simp [hnsq_pos.ne']; ring
          rw [hrew]
          exact div_pos (mul_pos him_pos (sub_pos.mpr hnsq_lt1)) hnsq_pos
        exact ⟨⟨hre_pos, him_pos, hs1, hs.1.1.2, hneg_im_pos, hs.1.2⟩, hs.1.1.1.1.1⟩
      have hiter_ev : ∀ᶠ s in 𝓝[Metric.ball (0 : ℂ) 1] ζ,
          iteratedDeriv j.1 X s = iteratedDeriv j.1 L_k s + T j.1 s := by
        filter_upwards [nhdsWithin_le_nhds (hW_open.mem_nhds hW_mem), self_mem_nhdsWithin] with s hsW hsB
        have hs_both := hW_sub ⟨hsW, hsB⟩
        have hev : X =ᶠ[𝓝 s] fun z => L_k z +
            ∑' n : {n : ℕ // 2 * k + 5 ≤ n ∧ Odd n}, b z * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q z := by
          filter_upwards [((isingCollarOpen_isOpen C_min C_max E₀).inter hVk_open).mem_nhds hs_both] with z hz
          exact hX_eq_Lk z hz
        rw [hev.iteratedDeriv_eq j.1]
        have hTail_diff : DifferentiableOn ℂ (fun z =>
            ∑' n : {n : ℕ // 2 * k + 5 ≤ n ∧ Odd n}, b z * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q z)
            (isingCollarOpen C_min C_max E₀ ∩ V_k) := by
          have hsub_fn : ∀ z ∈ isingCollarOpen C_min C_max E₀ ∩ V_k,
              (∑' n : {n : ℕ // 2 * k + 5 ≤ n ∧ Odd n}, b z * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q z) =
              X z - L_k z := fun z hz => by linear_combination -(hX_eq_Lk z hz)
          exact ((hX_disk.mono fun z hz => by rw [Metric.mem_ball, dist_zero_right]; exact hz.1.2.2.1).sub
            (hLk_diff.mono Set.inter_subset_right)).congr hsub_fn
        have hU_open_int : IsOpen (isingCollarOpen C_min C_max E₀ ∩ V_k) :=
          (isingCollarOpen_isOpen C_min C_max E₀).inter hVk_open
        have hadd := iteratedDeriv_fun_add (n := j.1)
          (((hLk_diff.mono Set.inter_subset_right).analyticOnNhd hU_open_int s hs_both).contDiffAt (n := (j.1 : WithTop ℕ∞)))
          ((hTail_diff.analyticOnNhd hU_open_int s hs_both).contDiffAt (n := (j.1 : WithTop ℕ∞)))
        rw [hadd, hT_eq j.1 (Nat.lt_succ_iff.mp j.2) s hs_both.1]
      have hL_lim : Tendsto (iteratedDeriv j.1 L_k) (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 (iteratedDeriv j.1 L_k ζ)) :=
        ((differentiableOn_iteratedDeriv_of_isOpen hVk_open hLk_diff j.1).continuousOn.continuousAt
          (hVk_open.mem_nhds (hVk_arc θ hθ))).tendsto.mono_left nhdsWithin_le_nhds
      have hT_lim : Tendsto (T j.1) (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝 (T j.1 ζ)) := by
        have hsub_filt : 𝓝[Metric.ball (0 : ℂ) 1] ζ ≤ 𝓝[isingCollarBar C_min C_max E₀] ζ := by
          rw [nhdsWithin_le_iff]
          filter_upwards [nhdsWithin_le_nhds (hW_open.mem_nhds hW_mem), self_mem_nhdsWithin] with s hsW hsB
          exact isingCollarOpen_subset_bar C_min C_max E₀ (hW_sub ⟨hsW, hsB⟩).1
        exact ((hT_cont j.1 (Nat.lt_succ_iff.mp j.2)).continuousWithinAt hζ_bar).tendsto.mono_left hsub_filt
      exact (hL_lim.add hT_lim).congr' (hiter_ev.mono fun _ h => h.symm)
  have hIV := graded_Cr_differential_transcendence hX_disk hgraded hdense_blow
  exact ⟨hI, hII, hIII, hIV⟩

end GlueInterface3AndCapstone

/-! ## Section 4: In-File Concrete Non-Degenerate Witnesses & Axiom Audits -/

section ConcreteWitnesses

open scoped Classical

/-- **Concrete Glue Interface 1 Witness (`isingGamma`, Holomorphicity, Pair-Denominator Non-Vanishing
& Reflected Pair-Pole Avoidance):**
Verifies exact exterior branch inversion `cosh(isingGamma 2) = 2`, `sinh(isingGamma 2) ≠ 0`,
`DifferentiableWithinAt ℂ isingGamma isingSlitDomain 2`, non-vanishing pair denominator on `(2, 3)`,
and the reflected pair-pole avoidance identity at `(a, η, t, w) = (π/4, 1/5, 1/2, π/6)`. -/
private theorem witness_isingGamma_and_reflected_pole_avoidance :
    Complex.cosh (isingGamma (2 : ℂ)) = (2 : ℂ) ∧
    Complex.sinh (isingGamma (2 : ℂ)) ≠ 0 ∧
    DifferentiableWithinAt ℂ isingGamma isingSlitDomain (2 : ℂ) ∧
    Complex.sinh ((isingGamma (2 : ℂ) + isingGamma (3 : ℂ)) / 2) ≠ 0 ∧
    let ψ := isingCutoffBump (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
    isingDispY (Real.pi / 4) ((1 / 2 : ℝ) * (1 / 5)) ψ (-(Real.pi / 6)) +
      isingDispY (Real.pi / 4) ((1 / 2 : ℝ) * (1 / 5)) ψ (Real.pi / 6) =
      2 * (1 / 2 : ℝ) * (1 / 5) * (Real.pi / 4) * ψ (Real.pi / 6) := by
  have h2_mem : (2 : ℂ) ∈ isingSlitDomain := ⟨Or.inl (by norm_num), Or.inr (by norm_num)⟩
  have h3_mem : (3 : ℂ) ∈ isingSlitDomain := ⟨Or.inl (by norm_num), Or.inr (by norm_num)⟩
  have hd_pos : 0 < Real.pi / 2 := by positivity
  have hd_pi : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  refine ⟨cosh_isingGamma h2_mem, sinh_isingGamma_ne_zero h2_mem,
    differentiableOn_isingGamma (2 : ℂ) h2_mem,
    ising_pair_sinh_ne_zero_on_slitDomain h2_mem h3_mem, ?_⟩
  exact (prop21_reflected_pair_pole_avoidance
    (isingCutoffBump_even hd_pos hd_pi)
    (isingCutoffBump_eq_zero_endpoints hd_pos hd_pi).1
    (isingCutoffBump_eq_zero_endpoints hd_pos hd_pi).2
    (Real.pi / 4) (1 / 5) (t := 1 / 2) (by norm_num)).1 (Real.pi / 6)

/-- **Concrete Physical-Tail `C^2` Collar Witness (Actual `isingLatticeSiteIntegral`!):**
Directly instantiates `prop21_physical_tail_Ck_extension` on `[C_min, C_max] = [1/2, 3/2]`,
`(m, k) = (5, 2)`, with non-trivial prefactor `b(s) = 1 + s`. -/
private theorem witness_prop21_physical_tail_Ck_extension_k2 :
    ∃ E₀ : ℝ, 0 < E₀ ∧ ∃ T : ℕ → ℂ → ℂ,
      (∀ j ≤ 2, ContinuousOn (T j) (isingCollarBar (1 / 2) (3 / 2) E₀)) ∧
      (∀ j ≤ 2, ∀ s ∈ isingCollarOpen (1 / 2) (3 / 2) E₀,
        iteratedDeriv j (fun z : ℂ =>
          ∑' n : {n : ℕ // 5 ≤ n ∧ Odd n}, (1 + z) * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q z) s =
          T j s) := by
  obtain ⟨E₀, hE₀_pos, htail⟩ := prop21_physical_tail_Ck_extension
    (C_min := 1 / 2) (C_max := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
    (m := 5) (k := 2) (by decide)
  have hb_diff : DifferentiableOn ℂ (fun z : ℂ => (1 : ℂ) + z) (isingCollarOpen (1 / 2) (3 / 2) E₀) :=
    (differentiableOn_const (1 : ℂ)).add differentiableOn_id
  have hd1 : deriv (fun z : ℂ => (1 : ℂ) + z) = fun _ => (1 : ℂ) := by
    ext z; simp
  have hd2 : iteratedDeriv 2 (fun z : ℂ => (1 : ℂ) + z) = fun _ => (0 : ℂ) := by
    ext z; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
  have hb_cont : ∀ j ≤ 2, ContinuousOn (iteratedDeriv j (fun z : ℂ => (1 : ℂ) + z))
      (isingCollarBar (1 / 2) (3 / 2) E₀) := by
    intro j hj
    match j with
    | 0 => rw [iteratedDeriv_zero]; exact (continuous_const.add continuous_id).continuousOn
    | 1 => rw [iteratedDeriv_one, hd1]; exact continuousOn_const
    | 2 => rw [hd2]; exact continuousOn_const
    | j' + 3 => omega
  have hb_bd : ∀ j ≤ 2, ∀ s ∈ isingCollarBar (1 / 2) (3 / 2) E₀,
      ‖iteratedDeriv j (fun z : ℂ => (1 : ℂ) + z) s‖ ≤ (2 : ℝ) := by
    intro j hj s hs
    match j with
    | 0 =>
        rw [iteratedDeriv_zero]
        calc ‖(1 : ℂ) + s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add (by norm_num) hs.2.2.1
          _ = 2 := by norm_num
    | 1 => rw [iteratedDeriv_one, hd1, norm_one]; norm_num
    | 2 => rw [hd2, norm_zero]; norm_num
    | j' + 3 => omega
  obtain ⟨T, hT_cont, hT_eq⟩ := htail (b := fun z => (1 : ℂ) + z) (M_b := 2) (by norm_num) hb_diff hb_cont hb_bd
  exact ⟨E₀, hE₀_pos, T, hT_cont, hT_eq⟩

/-- **Concrete `p = 5` Mehta–Hermite Assembly Witness:**
Verifies `mehta_hermite_saddle_amplitude_eq` at `p = 5, j = 1` (`h = 11`). -/
private theorem witness_mehta_hermite_p5 :
    let α : ℝ := 2 * Real.pi * (1 : ℤ) / (5 : ℕ)
    let D : ℂ := Complex.I * (Real.cos α : ℂ) / (Real.sin α : ℂ)
    isingSaddleAngConst 5 1 * (-((-2 * (5 : ℂ)) ^ 11 / (2 * D ^ 12))) =
      isingSaddleAmplitude 5 1 := by
  simpa [isingSaddleAngConst] using mehta_hermite_saddle_amplitude_eq (p := 5) (by decide) (by decide) 1 (by decide)

private lemma witness_volume_angleCube (m : ℕ) :
    (volume (angleCube m)).toReal = (2 * Real.pi) ^ m := by
  have hpi : (volume (angleCube m)) = ∏ _i : Fin m, volume (Icc (-Real.pi) Real.pi) := by
    change (Measure.pi fun _ : Fin m => (volume : Measure ℝ))
      (Set.univ.pi fun _ : Fin m => Icc (-Real.pi) Real.pi) = _
    rw [Measure.pi_pi]
  rw [hpi, ENNReal.toReal_prod]
  simp only [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; ring

/-- **Concrete `n = 3` Chebyshev Velocity-Covariance, Torsion Exclusion & `p = 5` Lower-Sector Witness:**
Instantiates `sum_torusDisplacementB_eq_zero`, `dispVelocity_strictMonoOn`,
`chebyshev_velocity_covariance_pos_of_not_all_eq` on `w = ![-1/4, 0, 1/4]` at `C = 1`,
`no_all_equal_stationary_pole_lt_prime` at `(p, n) = (5, 3)`,
AND `lower_sectors_holomorphic_at_prime_root` at `p = 5, j = 1` with non-trivial sectors `X_low n s = n * s`. -/
private theorem witness_chebyshev_and_lower_sectors_p5 :
    let w : Fin 3 → ℝ := ![-1 / 4, 0, 1 / 4]
    let V : ℝ → ℝ := fun x => Real.sin x / Real.sin (dispersionPhase 1 x)
    (∑ j : Fin 3, torusDisplacementB 3 Real.sin w j = 0) ∧
    (0 < -(∑ j : Fin 3, V (w j) * torusDisplacementB 3 Real.sin w j)) ∧
    (Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) +
        Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) ≠
      2 * Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ))) ∧
    (∃ V_open : Set ℂ, IsOpen V_open ∧ Complex.exp (Complex.I * (2 * Real.pi * ((1 : ℤ) : ℂ) / ((5 : ℕ) : ℂ))) ∈ V_open ∧
      ∃ L_ext : ℂ → ℂ, DifferentiableOn ℂ L_ext V_open ∧
        ∀ s ∈ Metric.ball (0 : ℂ) 1 ∩ V_open,
          (∑ n ∈ (Finset.Ico (1 : ℕ) 5).filter Odd, (n : ℂ) * s) = L_ext s) := by
  intro w V
  have hsum0 : ∑ j : Fin 3, torusDisplacementB 3 Real.sin w j = 0 :=
    sum_torusDisplacementB_eq_zero (by decide) Real.sin w
  have hd_eq : Real.arccos ((1 : ℝ) - 1) = Real.pi / 2 := by simp [Real.arccos_zero]
  have hV_mono : StrictMonoOn V (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    rw [← hd_eq]; exact dispVelocity_strictMonoOn (by norm_num) (by norm_num)
  have hg_mono : StrictMonoOn Real.sin (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    Real.strictMonoOn_sin.mono Ioo_subset_Icc_self
  have hw_mem : ∀ j : Fin 3, w j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro j
    fin_cases j <;> simp [w]
    all_goals try constructor
    all_goals linarith [Real.two_le_pi]
  have hnot_eq : ¬ ∀ i j : Fin 3, w i = w j := by
    intro hall
    have h01 := hall 0 1
    simp [w] at h01
  have hcov_pos : 0 < -(∑ j : Fin 3, V (w j) * torusDisplacementB 3 Real.sin w j) :=
    chebyshev_velocity_covariance_pos_of_not_all_eq (by decide) hV_mono hg_mono hw_mem hnot_eq
  have htors := no_all_equal_stationary_pole_lt_prime (p := 5) (by decide) (n := 3) (by decide) (by decide)
    (j := 1) (by decide) 1 1
  -- Lower-sector holomorphicity at `p = 5, j = 1` with `X_low n s = n * s`.
  have hlow := lower_sectors_holomorphic_at_prime_root (p := 5) (by decide) (j := 1) (by decide)
    (U := Metric.ball (0 : ℂ) 1) (U_bar := Metric.closedBall (0 : ℂ) 1) Metric.isOpen_ball
    (X_low := fun n s => (n : ℂ) * s)
    (V_n := fun _ => Set.univ)
    (G_n := fun n _ s => ((n : ℂ) * s) / ((2 * Real.pi : ℂ) ^ (n - 1)))
    (fun n _ => (differentiableOn_const _).mul differentiableOn_id)
    (fun _ _ => isOpen_univ)
    (fun _ _ => Set.mem_univ _)
    (fun n _ => (((continuous_const.mul continuous_snd).div_const _)).continuousOn)
    (fun n _ _ _ => ((differentiableOn_const _).mul differentiableOn_id).div_const _)
    (fun n _ s _ => by
      rw [MeasureTheory.setIntegral_const, Measure.real, witness_volume_angleCube, Complex.real_smul]
      have h2pi_ne : ((2 * Real.pi : ℂ) ^ (n - 1)) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      push_cast
      field_simp [h2pi_ne])
  obtain ⟨_, _, V_open, hV_open, hζ_V, L_ext, hLext_diff, hL_eq_ext, _⟩ := hlow
  exact ⟨hsum0, hcov_pos, htors, V_open, hV_open, hζ_V, L_ext, hLext_diff, hL_eq_ext⟩

/-- **Concrete Density, Schwarz Boundary Uniqueness & Nonlinear Order-2 ADE Engine Witness:**
Exercises `dense_primitive_prime_roots_on_arc` on `(π/6, π/3)` with `P₀ = 7`,
`holomorphic_disk_eq_zero_of_vanish_on_open_arc` on the non-trivial factorization
`f(z) = (z^2 + 1) - (z + i)(z - i)`, and `iterated_totalDeriv_decomp` +
`pderiv_ne_zero_of_degreeOf_pos` + `degreeOf_pderiv_lt` on the nonlinear order-2 ADE
`P = Y_2^2 + s * Y_1 - Y_0^3`. -/
private theorem witness_dense_primes_schwarz_and_nonlinear_ade :
    (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ ∃ j : ℤ, ¬ ((p : ℤ) ∣ j) ∧
      2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 6) (Real.pi / 3)) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, (z ^ 2 + 1) - (z + Complex.I) * (z - Complex.I) = 0) ∧
    let P : MvPolynomial (Option ℕ) ℂ :=
      MvPolynomial.X (some 2) ^ 2 + MvPolynomial.X none * MvPolynomial.X (some 1) -
        MvPolynomial.X (some 0) ^ 3
    MvPolynomial.pderiv (some 2) P ≠ 0 ∧
    MvPolynomial.degreeOf (some 2) (MvPolynomial.pderiv (some 2) P) < MvPolynomial.degreeOf (some 2) P ∧
    (∃ Q : MvPolynomial (Option ℕ) ℂ, hasOrderLe Q 3 ∧
      totalDeriv^[2] P = MvPolynomial.pderiv (some 2) P * MvPolynomial.X (some 4) + Q) := by
  obtain ⟨p, hp, hp7, j, hj, hmem⟩ := dense_primitive_prime_roots_on_arc
    (θ₁ := Real.pi / 6) (θ₂ := Real.pi / 3)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) 7
  have hschwarz : ∀ z ∈ Metric.ball (0 : ℂ) 1, (z ^ 2 + 1) - (z + Complex.I) * (z - Complex.I) = 0 := by
    have hf_diff : DifferentiableOn ℂ (fun z : ℂ => (z ^ 2 + 1) - (z + Complex.I) * (z - Complex.I))
        (Metric.ball (0 : ℂ) 1) := by
      intro z _; fun_prop
    have hf_van : ∀ θ ∈ Ioo (Real.pi / 6) (Real.pi / 3),
        Tendsto (fun z : ℂ => (z ^ 2 + 1) - (z + Complex.I) * (z - Complex.I))
          (𝓝[Metric.ball (0 : ℂ) 1] (Complex.exp (Complex.I * (θ : ℂ)))) (𝓝 (0 : ℂ)) := by
      intro θ _
      have hcont : Continuous (fun z : ℂ => (z ^ 2 + 1) - (z + Complex.I) * (z - Complex.I)) := by fun_prop
      have h0 : (Complex.exp (Complex.I * (θ : ℂ)) ^ 2 + 1) -
          (Complex.exp (Complex.I * (θ : ℂ)) + Complex.I) * (Complex.exp (Complex.I * (θ : ℂ)) - Complex.I) = 0 := by
        ring_nf; simp [Complex.I_sq]
      rw [← h0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact holomorphic_disk_eq_zero_of_vanish_on_open_arc (θ₁ := Real.pi / 6) (θ₂ := Real.pi / 3)
      (by linarith [Real.pi_pos]) hf_diff hf_van
  refine ⟨⟨p, hp, (le_max_right 5 7).trans hp7, j, hj, hmem⟩, hschwarz, ?_⟩
  intro P
  have hcoeff : P.coeff (Finsupp.single (some 2) 2) = 1 := by
    dsimp only [P]
    rw [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h1 : (MvPolynomial.X (some 2) ^ 2 : MvPolynomial (Option ℕ) ℂ).coeff (Finsupp.single (some 2) 2) = 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; simp
    have h2 : (MvPolynomial.X none * MvPolynomial.X (some 1) : MvPolynomial (Option ℕ) ℂ).coeff
        (Finsupp.single (some 2) 2) = 0 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (none : Option ℕ) 1 + Finsupp.single (some 1) 1 ≠ Finsupp.single (some 2) 2 := by
        intro h
        have := congrArg (fun f : Option ℕ →₀ ℕ => f (some 2)) h
        simp at this
      simp [hne]
    have h3 : (MvPolynomial.X (some 0) ^ 3 : MvPolynomial (Option ℕ) ℂ).coeff (Finsupp.single (some 2) 2) = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (some 0 : Option ℕ) 3 ≠ Finsupp.single (some 2) 2 := by
        intro h
        have := congrArg (fun f : Option ℕ →₀ ℕ => f (some 2)) h
        simp at this
      simp [hne]
    rw [h1, h2, h3]; ring
  have hdeg_pos : 0 < MvPolynomial.degreeOf (some 2) P := by
    have hge2 : 2 ≤ MvPolynomial.degreeOf (some 2) P := by
      rw [MvPolynomial.degreeOf_eq_sup]
      have hsupp : Finsupp.single (some 2 : Option ℕ) 2 ∈ P.support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
      simpa using Finset.le_sup (f := fun s : Option ℕ →₀ ℕ => s (some 2)) hsupp
    omega
  have hord2 : hasOrderLe P 2 := by
    intro j hj hmem
    dsimp only [P] at hmem
    rw [sub_eq_add_neg] at hmem
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hmem) with h1 | h2
    · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h1) with h1a | h1b
      · have := MvPolynomial.vars_pow _ 2 h1a
        rw [MvPolynomial.vars_X] at this
        have := Option.some.inj (Finset.mem_singleton.mp this); omega
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1b) with h1ba | h1bb
        · rw [MvPolynomial.vars_X] at h1ba; simp at h1ba
        · rw [MvPolynomial.vars_X] at h1bb
          have := Option.some.inj (Finset.mem_singleton.mp h1bb); omega
    · rw [MvPolynomial.vars_neg] at h2
      have := MvPolynomial.vars_pow _ 3 h2
      rw [MvPolynomial.vars_X] at this
      have := Option.some.inj (Finset.mem_singleton.mp this); omega
  obtain ⟨Q, hQ_ord, hQ_eq⟩ := iterated_totalDeriv_decomp hord2 2 (by decide)
  refine ⟨pderiv_ne_zero_of_degreeOf_pos hdeg_pos, degreeOf_pderiv_lt hdeg_pos, Q, ?_, hQ_eq⟩
  simpa using hQ_ord

private lemma witness_one_sub_div_mem_slitPlane {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) :
    (1 - z / ζ) ∈ Complex.slitPlane ∧ 1 - z / ζ ≠ 0 := by
  have hre : 0 < (1 - z / ζ).re := by
    have hnorm : ‖z / ζ‖ < 1 := by rw [norm_div, hζ, div_one]; exact hz
    have hle : (z / ζ).re ≤ ‖z / ζ‖ := Complex.re_le_norm _
    rw [Complex.sub_re, Complex.one_re]; linarith
  exact ⟨Or.inl hre, fun h0 => by rw [h0, Complex.zero_re] at hre; linarith⟩

private lemma witness_iteratedDeriv_affine_pow_eq_zero (a b : ℂ) :
    ∀ (m k : ℕ), m < k → iteratedDeriv k (fun w : ℂ => (a * w + b) ^ m) = 0
  | 0, k + 1, _ => by
      ext z; rw [iteratedDeriv_succ']
      have h0 : deriv (fun _ : ℂ => (1 : ℂ)) = 0 := by ext w; exact deriv_const w (1 : ℂ)
      simp [h0]
  | m + 1, k + 1, hmk => by
      have hd : deriv (fun w : ℂ => (a * w + b) ^ (m + 1)) =
          fun w : ℂ => (((m + 1 : ℕ) : ℂ) * a) * (a * w + b) ^ m := by
        ext w
        have hlin : HasDerivAt (fun u : ℂ => a * u + b) a w := by
          simpa using ((hasDerivAt_id w).const_mul a).add_const b
        rw [(hlin.fun_pow (m + 1)).deriv]; simp only [Nat.add_sub_cancel]; ring
      ext z
      rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field,
        witness_iteratedDeriv_affine_pow_eq_zero a b m k (by omega)]
      simp

private lemma witness_iteratedDeriv_one_sub_div_pow_mul_log {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∀ (m : ℕ) (z : ℂ), ‖z‖ < 1 →
      iteratedDeriv (m + 1) (fun w : ℂ => (1 - w / ζ) ^ m * Complex.log (1 - w / ζ)) z =
        ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ)) / (ζ ^ (m + 1) * (1 - z / ζ))
  | 0, z, hz => by
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; norm_num at hζ
      have hslit := witness_one_sub_div_mem_slitPlane hζ hz
      have hlin : HasDerivAt (fun w : ℂ => 1 - w / ζ) (-ζ⁻¹) z := by
        simpa [one_div] using ((hasDerivAt_id z).div_const ζ).const_sub (1 : ℂ)
      have hlog : HasDerivAt (fun w : ℂ => Complex.log (1 - w / ζ)) ((1 - z / ζ)⁻¹ * (-ζ⁻¹)) z := by
        simpa only [Function.comp_def] using (Complex.hasDerivAt_log hslit.1).comp z hlin
      have hfun : (fun w : ℂ => (1 - w / ζ) ^ 0 * Complex.log (1 - w / ζ)) =
          fun w : ℂ => Complex.log (1 - w / ζ) := by ext w; simp
      rw [hfun, iteratedDeriv_one, hlog.deriv]
      simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one]
      have hne := hslit.2
      field_simp [hζ0, hne]
  | m + 1, z, hz => by
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; norm_num at hζ
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hderiv_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1,
          deriv (fun u : ℂ => (1 - u / ζ) ^ (m + 1) * Complex.log (1 - u / ζ)) w =
            (-(((m + 1 : ℕ) : ℂ) / ζ)) * ((1 - w / ζ) ^ m * Complex.log (1 - w / ζ)) +
            (-ζ⁻¹) * (1 - w / ζ) ^ m := by
        intro w hw
        have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hws := witness_one_sub_div_mem_slitPlane hζ hw1
        have hlin : HasDerivAt (fun u : ℂ => 1 - u / ζ) (-ζ⁻¹) w := by
          simpa [one_div] using ((hasDerivAt_id w).div_const ζ).const_sub (1 : ℂ)
        have hp : HasDerivAt (fun u : ℂ => (1 - u / ζ) ^ (m + 1))
            (((m + 1 : ℕ) : ℂ) * (1 - w / ζ) ^ m * (-ζ⁻¹)) w := by
          simpa using hlin.fun_pow (m + 1)
        have hc : HasDerivAt (fun u : ℂ => Complex.log (1 - u / ζ)) ((1 - w / ζ)⁻¹ * (-ζ⁻¹)) w := by
          simpa only [Function.comp_def] using (Complex.hasDerivAt_log hws.1).comp w hlin
        rw [(hp.fun_mul hc).deriv]
        have hpow_mul : (1 - w / ζ) ^ (m + 1) * (1 - w / ζ)⁻¹ = (1 - w / ζ) ^ m := by
          rw [pow_succ, mul_assoc, mul_inv_cancel₀ hws.2, mul_one]
        calc ((m + 1 : ℕ) : ℂ) * (1 - w / ζ) ^ m * (-ζ⁻¹) * Complex.log (1 - w / ζ) +
              (1 - w / ζ) ^ (m + 1) * ((1 - w / ζ)⁻¹ * (-ζ⁻¹))
            = (-(((m + 1 : ℕ) : ℂ) / ζ)) * ((1 - w / ζ) ^ m * Complex.log (1 - w / ζ)) +
              (-ζ⁻¹) * ((1 - w / ζ) ^ (m + 1) * (1 - w / ζ)⁻¹) := by
              rw [div_eq_mul_inv]; ring
          _ = (-(((m + 1 : ℕ) : ℂ) / ζ)) * ((1 - w / ζ) ^ m * Complex.log (1 - w / ζ)) +
              (-ζ⁻¹) * (1 - w / ζ) ^ m := by rw [hpow_mul]
      have hev : deriv (fun u : ℂ => (1 - u / ζ) ^ (m + 1) * Complex.log (1 - u / ζ)) =ᶠ[𝓝 z]
          fun w : ℂ => (-(((m + 1 : ℕ) : ℂ) / ζ)) * ((1 - w / ζ) ^ m * Complex.log (1 - w / ζ)) +
            (-ζ⁻¹) * (1 - w / ζ) ^ m := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w hw
        exact hderiv_ball w hw
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq (m + 1)]
      have hf1_diff : DifferentiableOn ℂ (fun w : ℂ =>
          (-(((m + 1 : ℕ) : ℂ) / ζ)) * ((1 - w / ζ) ^ m * Complex.log (1 - w / ζ))) (Metric.ball (0 : ℂ) 1) := by
        intro w hw
        have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hlin : DifferentiableAt ℂ (fun u : ℂ => 1 - u / ζ) w := by fun_prop
        have hlog : DifferentiableAt ℂ (fun u : ℂ => Complex.log (1 - u / ζ)) w := by
          simpa only [Function.comp_def] using
            (Complex.differentiableAt_log (witness_one_sub_div_mem_slitPlane hζ hw1).1).comp w hlin
        exact ((differentiableAt_const _).mul ((hlin.pow m).mul hlog)).differentiableWithinAt
      have hf2_diff : DifferentiableOn ℂ (fun w : ℂ => (-ζ⁻¹) * (1 - w / ζ) ^ m) (Metric.ball (0 : ℂ) 1) := by
        intro w _; exact ((differentiableAt_const _).mul (((differentiableAt_const 1).sub
          (differentiableAt_id.div_const ζ)).pow m)).differentiableWithinAt
      rw [iteratedDeriv_fun_add (n := m + 1)
        ((hf1_diff.analyticOnNhd Metric.isOpen_ball z hz_ball).contDiffAt (n := ((m + 1 : ℕ) : WithTop ℕ∞)))
        ((hf2_diff.analyticOnNhd Metric.isOpen_ball z hz_ball).contDiffAt (n := ((m + 1 : ℕ) : WithTop ℕ∞)))]
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
        witness_iteratedDeriv_one_sub_div_pow_mul_log hζ m z hz]
      have haff : (fun w : ℂ => (1 - w / ζ) ^ m) = fun w : ℂ => ((-ζ⁻¹) * w + 1) ^ m := by
        ext w; congr 1; ring
      rw [haff, witness_iteratedDeriv_affine_pow_eq_zero (-ζ⁻¹) 1 m (m + 1) (Nat.lt_succ_self m)]
      simp only [Pi.zero_apply, mul_zero, add_zero, Nat.factorial_succ]
      push_cast
      have hne := (witness_one_sub_div_mem_slitPlane hζ hz).2
      field_simp [hζ0, hne]
      ring

/-- **Concrete `p = 5` Nonlinear Morse-Lemma Blowup & End-to-End Physical-Tail Non-Cancellation Witness:**
Constructs an explicit non-degenerate `(X_p, c₀, L, R, N_rem, G_low, G_out)` witness at `p = 5, j = 1`
on `Ω = Fin 2` with non-constant angular weights `(1/3, 2/3)`, directly instantiating BOTH
`nonlinear_morse_saddle_blowup` AND `ising_collar_prime_non_cancellation_from_physical_tail`
with the **ACTUAL physical odd-sector lattice tail** `∑'_{n ≥ 7 odd} (1 + s) * ∑'_q isingLatticeSiteIntegral n q s`
and non-trivial lower sectors `X_low n s = n * s`! -/
private theorem witness_ising_collar_prime_non_cancellation_p5 :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ((1 : ℤ) : ℂ) / ((5 : ℕ) : ℂ)))
    let L_p : ℂ := ((((5 ^ 2 - 3) / 2).factorial : ℂ) * isingSaddleAmplitude 5 1) / (-ζ) ^ ((5 ^ 2 - 1) / 2)
    ∃ E₀ : ℝ, 0 < E₀ ∧
    ∃ (X_p : ℂ → ℂ) (c₀ : Fin 2 → ℂ) (L R N_rem G_low : ℝ → ℝ → Fin 2 → ℂ),
      (∀ ε ∈ Ioo (0 : ℝ) (1 / 4), ∀ r ∈ Icc (0 : ℝ) 1, ∀ ω : Fin 2,
        L ε r ω = 2 * ((5 : ℕ) : ℂ) * (ε : ℂ) +
          (Complex.I * (Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℂ) /
            (Real.sin (2 * Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) : ℂ)) * (r : ℂ) ^ 2 + R ε r ω ∧
        ‖R ε r ω‖ ≤ 0 * (ε ^ 2 + ε * r + r ^ 3) ∧
        ‖N_rem ε r ω‖ ≤ 0 * (ε + r) * r ^ (2 * ((5 ^ 2 - 3) / 2) + 1) ∧
        ‖G_low ε r ω‖ ≤ 0 * ∑ k ∈ Finset.range ((5 ^ 2 - 3) / 2 + 1),
          r ^ (2 * ((5 ^ 2 - 3) / 2) + 1) / (ε + r ^ 2) ^ (k + 1)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) (1 / 4),
        Integrable (Function.uncurry fun (ω : Fin 2) (r : ℝ) =>
          isingSaddleRadialPrefactor 5 *
            ((c₀ ω * (r : ℂ) ^ (2 * ((5 ^ 2 - 3) / 2) + 1) + N_rem ε r ω) / L ε r ω ^ ((5 ^ 2 - 3) / 2 + 2)) +
          G_low ε r ω)
          (Measure.count.prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)))) ∧
      0 < ‖L_p‖ ∧
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv ((5 ^ 2 - 1) / 2) X_p (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 L_p) ∧
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv ((5 ^ 2 - 1) / 2) (fun s =>
          (∑ n ∈ (Finset.Ico (1 : ℕ) 5).filter Odd, (n : ℂ) * s) + X_p s +
            ∑' n : {n : ℕ // 7 ≤ n ∧ Odd n}, (1 + s) * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q s)
          (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 L_p) := by
  intro ζ L_p
  let C_min : ℝ := 2 * Real.cos (9 * Real.pi / 20)
  let C_max : ℝ := 1
  have hC0 : 0 < C_min := mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hC_lt : C_min < C_max := by
    have hcos : Real.cos (9 * Real.pi / 20) < Real.cos (Real.pi / 3) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at hcos
    dsimp only [C_min, C_max]; linarith
  have hθ_arc : 2 * Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∈ Ioo (Real.arccos (C_max / 2)) (Real.arccos (C_min / 2)) := by
    have ha1 : Real.arccos (C_max / 2) = Real.pi / 3 := by
      dsimp only [C_max]; rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    have ha2 : Real.arccos (C_min / 2) = 9 * Real.pi / 20 := by
      dsimp only [C_min]; rw [mul_div_cancel_left₀ _ two_ne_zero,
        Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    rw [ha1, ha2]
    push_cast
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨E₀, hE₀_pos, hmain⟩ := ising_collar_prime_non_cancellation_from_physical_tail
    (Ω := Fin 2) (μ_Ω := Measure.count) (p := 5) (by decide) (by decide) (j := 1) (by decide)
    hC0 hC_lt.le (by norm_num) hθ_arc
  let U := isingCollarOpen C_min C_max E₀
  let U_bar := isingCollarBar C_min C_max E₀
  have hζ_eq_real : Complex.exp (Complex.I * ((2 * Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) : ℝ) : ℂ)) = ζ := by
    dsimp only [ζ]; push_cast; ring_nf
  obtain ⟨_, ε_ray, hε_ray_pos, hray_mem⟩ := firstQuadrant_ray_mem_collarOpen hC0 hC_lt.le (by norm_num) hE₀_pos hθ_arc
  set ε₀ : ℝ := min (1 / 4) ε_ray
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) hε_ray_pos
  have hray_U : ∀ ε ∈ Ioo (0 : ℝ) ε₀, (((1 - ε : ℝ) : ℂ) * ζ) ∈ U := fun ε hε => by
    rw [← hζ_eq_real]; exact hray_mem ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  -- Prefactor `b(s) = 1 + s`:
  have hb_diff : DifferentiableOn ℂ (fun z : ℂ => (1 : ℂ) + z) U :=
    (differentiableOn_const (1 : ℂ)).add differentiableOn_id
  have hd1 : deriv (fun z : ℂ => (1 : ℂ) + z) = fun _ => (1 : ℂ) := by
    ext z; simp
  have hiter0 : ∀ (m : ℕ) (z : ℂ), iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) z = 0 := fun m z => by
    induction m generalizing z with
    | zero => simp
    | succ m ih => rw [iteratedDeriv_succ, show iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) = 0 by ext u; exact ih u]; simp
  have hd_ge2 : ∀ m : ℕ, 2 ≤ m → iteratedDeriv m (fun z : ℂ => (1 : ℂ) + z) = fun _ => (0 : ℂ) := by
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    ext z
    rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', deriv_const']
    exact hiter0 m' z
  have hb_cont : ∀ r ≤ (5 ^ 2 - 1) / 2, ContinuousOn (iteratedDeriv r (fun z : ℂ => (1 : ℂ) + z)) U_bar := by
    intro r _
    match r with
    | 0 => rw [iteratedDeriv_zero]; exact (continuous_const.add continuous_id).continuousOn
    | 1 => rw [iteratedDeriv_one, hd1]; exact continuousOn_const
    | r' + 2 => rw [hd_ge2 (r' + 2) (by omega)]; exact continuousOn_const
  have hb_bd : ∀ r ≤ (5 ^ 2 - 1) / 2, ∀ s ∈ U_bar,
      ‖iteratedDeriv r (fun z : ℂ => (1 : ℂ) + z) s‖ ≤ (2 : ℝ) := by
    intro r _ s hs
    match r with
    | 0 =>
        rw [iteratedDeriv_zero]
        calc ‖(1 : ℂ) + s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add (by norm_num) hs.2.2.1
          _ = 2 := by norm_num
    | 1 => rw [iteratedDeriv_one, hd1, norm_one]; norm_num
    | r' + 2 => rw [hd_ge2 (r' + 2) (by omega), norm_zero]; norm_num
  -- Prime sector `X_p(s) = (L_p * (-ζ)^12 / h!) * ((1 - s / ζ)^11 * log(1 - s / ζ))`:
  set h5 : ℕ := (5 ^ 2 - 3) / 2
  have hh5 : h5 = 11 := by decide
  have hr5 : (5 ^ 2 - 1) / 2 = h5 + 1 := by decide
  let X_p : ℂ → ℂ := fun s =>
    (L_p * (-ζ) ^ (h5 + 1) / (h5.factorial : ℂ)) * ((1 - s / ζ) ^ h5 * Complex.log (1 - s / ζ))
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [← hζ_eq_real, mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0] at hζ_norm; simp at hζ_norm
  have hXp_diff : DifferentiableOn ℂ X_p U := by
    intro z hz
    have hz1 : ‖z‖ < 1 := hz.2.2.1
    have hzs := witness_one_sub_div_mem_slitPlane hζ_norm hz1
    have hlin : DifferentiableAt ℂ (fun u : ℂ => 1 - u / ζ) z := by fun_prop
    have hlog : DifferentiableAt ℂ (fun u : ℂ => Complex.log (1 - u / ζ)) z := by
      simpa only [Function.comp_def] using (Complex.differentiableAt_log hzs.1).comp z hlin
    exact ((differentiableAt_const _).mul ((hlin.pow h5).mul hlog)).differentiableWithinAt
  -- Exact Morse model on `Ω = Fin 2` with weights `(1/3, 2/3)` and bounded exterior integral `G_out`:
  let c₀ : Fin 2 → ℂ := fun i => if i = 0 then (1 / 3 : ℂ) * isingSaddleAngConst 5 1 else (2 / 3 : ℂ) * isingSaddleAngConst 5 1
  set α : ℝ := 2 * Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)
  let D : ℂ := Complex.I * (Real.cos α : ℂ) / (Real.sin α : ℂ)
  let L_mod : ℝ → ℝ → Fin 2 → ℂ := fun ε r _ => 2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2
  have hsc := sin_and_cos_prime_root_ne_zero (p := 5) (by decide) (by decide) 1 (by decide)
  have hD_rew : D = Complex.I * ((Real.cos α / Real.sin α : ℝ) : ℂ) := by dsimp only [D]; push_cast; ring
  have hDim_ne : D.im ≠ 0 := by
    rw [hD_rew, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simpa [α] using div_ne_zero hsc.2 hsc.1
  have hD_cond : 0 < D.re ∨ D.im ≠ 0 := Or.inr hDim_ne
  have hDim_pos : 0 < |D.im| := abs_pos.mpr hDim_ne
  have hc₀_sum : (∫ ω : Fin 2, c₀ ω ∂Measure.count) = isingSaddleAngConst 5 1 := by
    rw [MeasureTheory.integral_fintype Integrable.of_finite]
    simp [Fin.sum_univ_two, c₀, Measure.real]; ring
  have hL_lb : ∀ (ε : ℝ), 0 < ε → ∀ r : ℝ, |D.im| * r ^ 2 ≤ ‖2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
    intro ε _ r
    have him : (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2).im = D.im * r ^ 2 := by
      rw [hD_rew]
      have hr2 : ((r : ℂ) ^ 2).re = r ^ 2 ∧ ((r : ℂ) ^ 2).im = 0 := by
        rw [← Complex.ofReal_pow]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Nat.cast_ofNat, hr2.1, hr2.2]
      ring
    calc |D.im| * r ^ 2 = |D.im * r ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      _ = |(2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2).im| := by rw [him]
      _ ≤ ‖2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := Complex.abs_im_le_norm _
  have hL_ne_all : ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, ∀ ω : Fin 2, L_mod ε r ω ≠ 0 := by
    intro ε hε r _
    dsimp only [L_mod]
    have hre : (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2).re = 10 * ε := by
      rw [hD_rew]
      have hr2 : ((r : ℂ) ^ 2).re = r ^ 2 ∧ ((r : ℂ) ^ 2).im = 0 := by
        rw [← Complex.ofReal_pow]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Nat.cast_ofNat, hr2.1, hr2.2]
      ring
    intro h0; rw [h0] at hre; simp at hre; linarith
  have hL_ne : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) 1, ∀ ω : Fin 2, L_mod ε r ω ≠ 0 :=
    fun ε hε r _ ω => hL_ne_all ε hε.1 r ω
  have hL_aw : ∀ r_s ∈ Ioo (0 : ℝ) 1, ∃ c_away > 0,
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc r_s 1, ∀ ω : Fin 2, c_away ≤ ‖L_mod ε r ω‖ := by
    intro r_s hr_s
    refine ⟨|D.im| * r_s ^ 2, mul_pos hDim_pos (sq_pos_of_pos hr_s.1), fun ε hε r hr _ => ?_⟩
    exact (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hr_s.1, hr.1]) hr.1) hDim_pos.le).trans
      (hL_lb ε hε.1 r)
  let G_out : ℝ → ℂ := fun ε =>
    isingSaddleRadialPrefactor 5 * isingSaddleAngConst 5 1 *
      ∫ r : ℝ in Ioi (1 : ℝ), (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13
  have hint_1inf : ∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun r : ℝ => (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13)
        (Ioi (1 : ℝ)) volume := by
    intro ε hε
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul (|D.im| ^ 13)⁻¹).mono' ?_ ?_
    · refine (ContinuousOn.div (Complex.continuous_ofReal.continuousOn.pow 23)
        ((continuousOn_const.add (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2))).pow 13)
        fun r hr => ?_).aestronglyMeasurable measurableSet_Ioi
      have hrp : 0 < r := zero_lt_one.trans hr
      have hlb := hL_lb ε hε r
      exact pow_ne_zero 13 fun h0 => by
        have h0' : 2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 = 0 := h0
        rw [h0', norm_zero] at hlb; nlinarith [mul_pos hDim_pos (sq_pos_of_pos hrp)]
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
      have hr_pos : 0 < r := zero_lt_one.trans hr
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hdiv : r ^ 23 / ‖2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ ^ 13 ≤
          r ^ 23 / (|D.im| * r ^ 2) ^ 13 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) (hL_lb ε hε r) 13)
      refine hdiv.trans_eq ?_
      rw [mul_pow, ← pow_mul, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
      field_simp [hDim_pos.ne', hr_pos.ne']
  -- Bound `G_out(ε)` uniformly by `M_out := ‖K_5 * A_ang‖ / (2 * |D.im|^13)`!
  have hGout_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ‖G_out ε‖ ≤ ‖isingSaddleRadialPrefactor 5 * isingSaddleAngConst 5 1‖ / (2 * |D.im| ^ 13) := by
    intro ε hε
    dsimp only [G_out]
    rw [norm_mul, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hdom_int : IntegrableOn (fun r : ℝ => (|D.im| ^ 13)⁻¹ * r ^ (-3 : ℝ)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul _
    have hpt : ∀ r ∈ Ioi (1 : ℝ),
        ‖(r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13‖ ≤ (|D.im| ^ 13)⁻¹ * r ^ (-3 : ℝ) := by
      intro r hr
      have hr_pos : 0 < r := zero_lt_one.trans hr
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hdiv : r ^ 23 / ‖2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ ^ 13 ≤
          r ^ 23 / (|D.im| * r ^ 2) ^ 13 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) (hL_lb ε hε.1 r) 13)
      refine hdiv.trans_eq ?_
      rw [mul_pow, ← pow_mul, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
      field_simp [hDim_pos.ne', hr_pos.ne']
    have hint_le : ‖∫ r : ℝ in Ioi (1 : ℝ), (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13‖ ≤
        ∫ r : ℝ in Ioi (1 : ℝ), (|D.im| ^ 13)⁻¹ * r ^ (-3 : ℝ) :=
      (MeasureTheory.norm_integral_le_integral_norm _).trans
        (MeasureTheory.setIntegral_mono_on (hint_1inf ε hε.1).norm hdom_int measurableSet_Ioi hpt)
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one] at hint_le
    refine hint_le.trans_eq ?_
    norm_num
  -- Exact identity: `(h5! * A_5) / ε = I_{[0,1]}(ε) + G_out(ε)` by scaling `radial_saddle_integral_eq`!
  have hrep : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      iteratedDeriv ((5 ^ 2 - 1) / 2) (fun t : ℝ => X_p (((1 - t : ℝ) : ℂ) * ζ)) ε =
        (∫ ω : Fin 2, (∫ r : ℝ in (0 : ℝ)..1,
          isingSaddleRadialPrefactor 5 *
            ((c₀ ω * (r : ℂ) ^ (2 * ((5 ^ 2 - 3) / 2) + 1) + (0 : ℂ)) / L_mod ε r ω ^ ((5 ^ 2 - 3) / 2 + 2)) +
          (0 : ℂ)) ∂Measure.count) + G_out ε := by
    intro ε hε
    have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.1.ne'
    have hh5_ne : (h5.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h5)
    have hLp_eq : L_p = ((h5.factorial : ℂ) * isingSaddleAmplitude 5 1) / (-ζ) ^ (h5 + 1) := rfl
    have hrad_lhs : iteratedDeriv (h5 + 1) (fun t : ℝ => X_p (((1 - t : ℝ) : ℂ) * ζ)) ε =
        ((h5.factorial : ℂ) * isingSaddleAmplitude 5 1) / (ε : ℂ) := by
      have hU_mem : (((1 - ε : ℝ) : ℂ) * ζ) ∈ U := hray_U ε hε
      rw [iteratedDeriv_comp_radial_ray (isingCollarOpen_isOpen C_min C_max E₀) hXp_diff ζ (h5 + 1) hU_mem]
      have hnorm_s : ‖(((1 - ε : ℝ) : ℂ) * ζ)‖ < 1 := hU_mem.2.2.1
      dsimp only [X_p]
      rw [iteratedDeriv_const_mul_field, witness_iteratedDeriv_one_sub_div_pow_mul_log hζ_norm h5 _ hnorm_s]
      have hdiv_s : 1 - (((1 - ε : ℝ) : ℂ) * ζ) / ζ = (ε : ℂ) := by
        rw [mul_div_cancel_right₀ _ hζ_ne]; push_cast; ring
      rw [hdiv_s]
      have hneg : (-ζ) ^ (h5 + 1) = (-1 : ℂ) ^ (h5 + 1) * ζ ^ (h5 + 1) := by rw [← mul_pow]; congr 1; ring
      have hsq1 : ((-1 : ℂ) ^ (h5 + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hLp_eq, hneg]
      have hne_z : ζ ^ (h5 + 1) ≠ 0 := pow_ne_zero _ hζ_ne
      have hne_m : (-1 : ℂ) ^ (h5 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hζ_ne, hne_z, hne_m, hε_ne, hh5_ne]
      rw [hsq1, one_mul]
    have hfull_int : ∫ r : ℝ in Ioi (0 : ℝ), (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13 =
        1 / (4 * ((5 : ℕ) : ℂ) * ((12 : ℕ) : ℂ) * D ^ 12 * (ε : ℂ)) := by
      have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
      have hsq_c : ((Real.sqrt ε : ℝ) : ℂ) ^ 2 = (ε : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hε.1.le]
      have hscale := MeasureTheory.integral_comp_mul_left_Ioi
        (fun r : ℝ => (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) 0 hsq_pos
      rw [mul_zero] at hscale
      have hsimp : (fun y : ℝ => (((Real.sqrt ε * y : ℝ) : ℂ) ^ 23 /
            (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * ((Real.sqrt ε * y : ℝ) : ℂ) ^ 2) ^ 13)) =
          fun y : ℝ => (((Real.sqrt ε : ℝ) : ℂ) * (ε : ℂ))⁻¹ *
            ((y : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) + D * (y : ℂ) ^ 2) ^ 13) := by
        funext y
        have hsq_ne : ((Real.sqrt ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
        push_cast
        rw [mul_pow, mul_pow, show (Real.sqrt ε : ℂ) ^ 23 = (Real.sqrt ε : ℂ) * ((Real.sqrt ε : ℂ) ^ 2) ^ 11 by ring,
          hsq_c, show 2 * (5 : ℂ) * (ε : ℂ) + D * ((ε : ℂ) * (y : ℂ) ^ 2) = (ε : ℂ) * (2 * (5 : ℂ) + D * (y : ℂ) ^ 2) by ring,
          mul_pow]
        field_simp [hsq_ne, hε_ne]
        rw [hsq_c]
      rw [hsimp, MeasureTheory.integral_const_mul] at hscale
      have hrad := radial_saddle_integral_eq 11 (p := 5) (by norm_num) hD_cond
      rw [show 2 * 11 + 1 = 23 by decide, show 11 + 2 = 13 by decide, show 11 + 1 = 12 by decide] at hrad
      have hrad' : ∫ y : ℝ in Ioi (0 : ℝ), (y : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) + D * (y : ℂ) ^ 2) ^ 13 =
          1 / (4 * ((5 : ℕ) : ℂ) * ((12 : ℕ) : ℂ) * D ^ 12) := by
        simpa using hrad
      rw [hrad'] at hscale
      have hinv_smul : ((Real.sqrt ε)⁻¹ : ℝ) •
          (∫ r : ℝ in Ioi (0 : ℝ), (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) =
          (((Real.sqrt ε : ℝ) : ℂ) * (ε : ℂ))⁻¹ * (1 / (4 * ((5 : ℕ) : ℂ) * ((12 : ℕ) : ℂ) * D ^ 12)) := hscale.symm
      rw [Complex.real_smul] at hinv_smul
      have hsq_ne : ((Real.sqrt ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
      have h1 := congrArg (fun z => ((Real.sqrt ε : ℝ) : ℂ) * z) hinv_smul
      push_cast at h1 ⊢
      rw [← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul] at h1
      rw [h1]
      field_simp [hsq_ne, hε_ne]
    have hsplit_int : (∫ r : ℝ in Ioi (0 : ℝ), (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) =
        (∫ r : ℝ in (0 : ℝ)..1, (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) +
        (∫ r : ℝ in Ioi (1 : ℝ), (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) := by
      have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1.2 hx2
      have hcont_01 : ContinuousOn (fun r : ℝ => (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13)
          (Icc (0 : ℝ) 1) :=
        ContinuousOn.div (Complex.continuous_ofReal.continuousOn.pow 23)
          ((continuousOn_const.add (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2))).pow 13)
          fun r hr => pow_ne_zero 13 (hL_ne ε hε r hr 0)
      have hint_01 : IntegrableOn
          (fun r : ℝ => (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13)
          (Ioc (0 : ℝ) 1) volume :=
        hcont_01.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_01 (hint_1inf ε hε.1),
        ← intervalIntegral.integral_of_le zero_le_one]
    have hmehta' : isingSaddleAngConst 5 1 * (-((-2 * ((5 : ℕ) : ℂ)) ^ 11 / (2 * D ^ 12))) =
        isingSaddleAmplitude 5 1 := witness_mehta_hermite_p5
    have h_const_eq : isingSaddleRadialPrefactor 5 * isingSaddleAngConst 5 1 *
        (1 / (4 * ((5 : ℕ) : ℂ) * ((12 : ℕ) : ℂ) * D ^ 12 * (ε : ℂ))) =
        ((h5.factorial : ℂ) * isingSaddleAmplitude 5 1) / (ε : ℂ) := by
      have hD_ne : D ≠ 0 := by intro h0; rw [h0] at hDim_ne; simp at hDim_ne
      have hfac_succ : ((h5 + 1).factorial : ℂ) = ((12 : ℕ) : ℂ) * (h5.factorial : ℂ) := by
        rw [Nat.factorial_succ, hh5]; push_cast; ring
      have hpref : isingSaddleRadialPrefactor 5 = (-2 * ((5 : ℕ) : ℂ)) ^ (h5 + 1) * ((h5 + 1).factorial : ℂ) := rfl
      rw [← hmehta', hpref, hfac_succ, hh5]
      have h12 : ((12 : ℕ) : ℂ) ≠ 0 := by norm_num
      have h5ne : ((5 : ℕ) : ℂ) ≠ 0 := by norm_num
      field_simp [hD_ne, hε_ne, h12, h5ne]
      ring
    rw [hr5, hrad_lhs, ← h_const_eq, ← hfull_int, hsplit_int, mul_add]
    congr 1
    have h2h : 2 * ((5 ^ 2 - 3) / 2) + 1 = 23 := by decide
    have hh2 : (5 ^ 2 - 3) / 2 + 2 = 13 := by decide
    simp only [add_zero, L_mod, h2h, hh2]
    have hpull : ∀ ω : Fin 2, (∫ r : ℝ in (0 : ℝ)..1,
        isingSaddleRadialPrefactor 5 * (c₀ ω * (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13)) =
        c₀ ω * (isingSaddleRadialPrefactor 5 *
          ∫ r : ℝ in (0 : ℝ)..1, (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) := by
      intro ω
      have hfn : (fun r : ℝ => isingSaddleRadialPrefactor 5 *
            (c₀ ω * (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13)) =
          fun r : ℝ => (c₀ ω * isingSaddleRadialPrefactor 5) *
            ((r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) := by
        funext r; ring
      rw [hfn, intervalIntegral.integral_const_mul]; ring
    simp_rw [hpull, MeasureTheory.integral_mul_const, hc₀_sum]
    ring
  have hslice_int_all : ∀ ε : ℝ, 0 < ε →
      Integrable (Function.uncurry fun (ω : Fin 2) (r : ℝ) =>
        isingSaddleRadialPrefactor 5 *
          (c₀ ω * (r : ℂ) ^ (2 * ((5 ^ 2 - 3) / 2) + 1) / L_mod ε r ω ^ ((5 ^ 2 - 3) / 2 + 2)))
        (Measure.count.prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) := by
    intro ε hε
    have hcont_01 : ContinuousOn (fun r : ℝ => (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13)
        (Icc (0 : ℝ) 1) :=
      ContinuousOn.div (Complex.continuous_ofReal.continuousOn.pow 23)
        ((continuousOn_const.add (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2))).pow 13)
        fun r _ => pow_ne_zero 13 (hL_ne_all ε hε r 0)
    have hint_r : Integrable (fun r : ℝ => (r : ℂ) ^ 23 / (2 * ((5 : ℕ) : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13)
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) :=
      hcont_01.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hprod := (Integrable.of_finite (μ := (Measure.count : Measure (Fin 2)))
      (f := fun ω : Fin 2 => isingSaddleRadialPrefactor 5 * c₀ ω)).mul_prod hint_r
    exact hprod.congr (Eventually.of_forall fun p => by
      dsimp only [Function.uncurry, L_mod]
      have h2h : 2 * ((5 ^ 2 - 3) / 2) + 1 = 23 := by decide
      have hh2 : (5 ^ 2 - 3) / 2 + 2 = 13 := by decide
      rw [h2h, hh2]; ring)
  have hmorse := nonlinear_morse_saddle_blowup (Ω := Fin 2) (μ_Ω := Measure.count)
    (p := 5) (by decide) (by decide) (j := 1) (by decide)
    (U := U) (isingCollarOpen_isOpen C_min C_max E₀) hXp_diff hε₀_pos one_pos
    (fun ε hε => by rw [hζ_eq_real]; exact hray_U ε hε)
    (c₀ := c₀) (L := L_mod) (R := fun _ _ _ => 0) (N_rem := fun _ _ _ => 0) (G_low := fun _ _ _ => 0)
    (G_out := G_out) (C_R := 0) (C_N := 0) (C_low := 0)
    (M_out := ‖isingSaddleRadialPrefactor 5 * isingSaddleAngConst 5 1‖ / (2 * |D.im| ^ 13))
    le_rfl le_rfl le_rfl (by positivity)
    Integrable.of_finite (fun _ _ _ _ _ => by simp [L_mod, D, α])
    (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp)
    (fun _ _ _ _ _ => by simp) hGout_bd hL_ne hL_aw
    (fun ε hε => by
      simpa only [add_zero, isingSaddleRadialPrefactor] using hslice_int_all ε hε.1)
    (fun ε hε => by
      simpa only [L_mod, D, α, isingSaddleRadialPrefactor] using hslice_int_all ε hε.1)
    hc₀_sum (fun ε hε => by
      rw [hζ_eq_real]
      simpa only [isingSaddleRadialPrefactor] using hrep ε hε)
  have hres := hmain (b := fun z => (1 : ℂ) + z) (M_b := 2) (by norm_num) hb_diff hb_cont hb_bd
    (fun n s => (n : ℂ) * s) (fun _ => Set.univ) (fun n _ s => ((n : ℂ) * s) / ((2 * Real.pi : ℂ) ^ (n - 1)))
    (fun n _ => (differentiableOn_const _).mul differentiableOn_id)
    (fun _ _ => isOpen_univ) (fun _ _ => Set.mem_univ _)
    (fun n _ => (((continuous_const.mul continuous_snd).div_const _)).continuousOn)
    (fun n _ _ _ => ((differentiableOn_const _).mul differentiableOn_id).div_const _)
    (fun n _ s _ => by
      rw [MeasureTheory.setIntegral_const, Measure.real, witness_volume_angleCube, Complex.real_smul]
      have h2pi_ne : ((2 * Real.pi : ℂ) ^ (n - 1)) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      push_cast; field_simp [h2pi_ne])
    (X_p := X_p) (ε₀ := ε₀) (r₁ := 1) hε₀_pos one_pos hXp_diff hray_U
    (c₀ := c₀) (L := L_mod) (R := fun _ _ _ => 0) (N_rem := fun _ _ _ => 0) (G_low := fun _ _ _ => 0)
    (G_out := G_out) (C_R := 0) (C_N := 0) (C_low := 0)
    (M_out := ‖isingSaddleRadialPrefactor 5 * isingSaddleAngConst 5 1‖ / (2 * |D.im| ^ 13))
    le_rfl le_rfl le_rfl (by positivity)
    Integrable.of_finite (fun _ _ _ _ _ => by simp [L_mod, D, α])
    (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp)
    (fun _ _ _ _ _ => by simp) hGout_bd hL_ne hL_aw
    (fun ε hε => by simpa only [add_zero] using hslice_int_all ε hε.1)
    (fun ε hε => by simpa only [L_mod, D, α] using hslice_int_all ε hε.1)
    hc₀_sum hrep
  refine ⟨E₀, hE₀_pos, X_p, c₀, L_mod, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0,
    fun _ _ _ _ _ => ⟨by simp [L_mod, D, α], by simp, by simp, by simp⟩,
    fun ε hε => by simpa only [add_zero] using hslice_int_all ε hε.1,
    hres.2.1, ?_, hres.2.2.1⟩
  simpa only [hζ_eq_real] using hmorse.2

end ConcreteWitnesses

#print axioms differentiableOn_isingGamma
#print axioms cosh_isingGamma
#print axioms sinh_isingGamma_ne_zero
#print axioms ising_pair_sinh_ne_zero_on_slitDomain
#print axioms prop21_reflected_pair_pole_avoidance
#print axioms isingPhysicalSiteIntegral_eq_deformed
#print axioms prop21_uniform_collar_decay_and_slit
#print axioms prop21_physical_derive_eq4_and_eq5
#print axioms prop21_physical_tail_Ck_extension
#print axioms mehta_hermite_saddle_amplitude_eq
#print axioms nonlinear_morse_saddle_blowup
#print axioms chebyshev_velocity_covariance_pos_of_not_all_eq
#print axioms dispVelocity_strictMonoOn
#print axioms no_all_equal_stationary_pole_lt_prime
#print axioms lower_sectors_holomorphic_at_prime_root
#print axioms dense_primitive_prime_roots_on_arc
#print axioms holomorphic_disk_eq_zero_of_vanish_on_open_arc
#print axioms hasDerivAt_evalJet
#print axioms iterated_totalDeriv_decomp
#print axioms radial_jet_bounds_of_inv_eps_blowup
#print axioms tendsto_eps_mul_evalJet_zero_of_order_lt
#print axioms natural_boundary_of_dense_prime_blowups
#print axioms unit_circle_natural_boundary_of_four_quadrants
#print axioms graded_Cr_differential_transcendence
#print axioms ising_collar_prime_non_cancellation_from_physical_tail
#print axioms ising_end_to_end_capstone
#print axioms witness_isingGamma_and_reflected_pole_avoidance
#print axioms witness_prop21_physical_tail_Ck_extension_k2
#print axioms witness_mehta_hermite_p5
#print axioms witness_chebyshev_and_lower_sectors_p5
#print axioms witness_dense_primes_schwarz_and_nonlinear_ade
#print axioms witness_ising_collar_prime_non_cancellation_p5

end IsingEndToEnd
