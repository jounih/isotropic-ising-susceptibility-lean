module

public import PakPrimes.IsingFullCircleAndFDA
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! # Global Open-Disk Definition of 2D Square-Lattice Ising Susceptibility (`Interface 2`)

Constructs the concrete global open-disk Wu–McCoy–Tracy–Barouch high-temperature 2D square-lattice
Ising susceptibility `isingSusceptibilityX : ℂ → ℂ` directly on `Metric.ball (0 : ℂ) 1` without
branch cuts or `s = 0` removable-pole artifacts, discharging `Interface 2` of
`insights/ISING_TIER_L1_CLOSING_BLUEPRINT_2026_12_25.md`:

1. **Branch-Cut-Free Disk Dispersion Root `y(c, s) = s * y_tilde(c, s)` (Section 1):**
   - For `|c| ≤ 1` (`c = cos w`) and `‖s‖ < 1`, proves `1 + s^2 - c s ≠ 0` and
     `1 - μ(c, s)^2 ∈ Complex.slitPlane` (`μ(c, s) = s / (1 + s^2 - c s)`) everywhere on
     `Metric.ball (0 : ℂ) 1` via Joukowsky exclusion `s + s⁻¹ ∉ [-2, 2]`.
   - Proves the dispersion quadratic `y + y⁻¹ = 2 (s + s⁻¹ - c)` (`s ≠ 0`), strict unit-disk
     confinement `‖y(c, s)‖ < 1`, and **Schwarz-Lemma uniform bounds**
     `‖y(c, s)‖ ≤ ‖s‖` and `‖y_tilde(c, s)‖ ≤ 1` across the entire open unit disk `‖s‖ < 1`.
2. **Global Open-Disk Sector Holomorphicity & Uniform Hadamard Weierstrass M-Test (Section 2):**
   - Manifestly cancels `1 / s` in `isingPrefactorAt s` against `s^n * (s^2)^(n(n-1)/2)` to
     `s^(n^2 - 1) * (1 - s^4)^(1/4)` (`isingDiskIntegrand`, `isingDiskSectorIntegral`).
   - Proves `DifferentiableOn ℂ (isingDiskSectorIntegral n) (Metric.ball 0 1)` for every `n ≥ 1`.
   - Combines a direct small-disk bound (`‖s‖ ≤ 1/3`) with `IsingProp21.bordered_det_eq_all_odd` +
     `IsingProp21.hadamard_det_sq_le` (`1/3 < ‖s‖ ≤ r < 1`) and
     `IsingProp21.summable_hadamard_over_factorial` +
     `Complex.differentiableOn_tsum_of_summable_norm` to prove unconditionally:
     `DifferentiableOn ℂ isingSusceptibilityX (Metric.ball (0 : ℂ) 1)`.
3. **Schwarz Real-Symmetry, Exact `s = 0` & `n = 1` Checks, Upper-Disk Sector Agreement &
   Concrete Full-Circle + `F_DA` Capstone (Section 3):**
   - Proves `isingSusceptibilityX (star s) = star (isingSusceptibilityX s)` on `Metric.ball 0 1`,
     `(isingSusceptibilityX (s : ℂ)).im = 0` on `(-1, 1)`, and `isingSusceptibilityX 0 = 1`.
   - Proves `isingDiskSectorIntegral n s = isingConstrainedSectorIntegral n s` for every odd `n`
     on `{‖s‖ < 1 ∧ 0 < s.im}` (covering BOTH Q1 and Q2 simultaneously!) and on `(0, 1)`.
   - Plugs `isingSusceptibilityX` directly into `IsingFullCircleAndFDA`, eliminating `{X}`,
     `hX_disk`, `hX_real`, and `tsum` splitting completely.
-/

set_option warningAsError true
set_option maxHeartbeats 1200000

public section

namespace IsingEndToEnd.DiskDefinition

open scoped BigOperators Matrix ComplexOrder Interval Topology Differential
open Complex Real Matrix Filter MeasureTheory Set IsingProp21 IsingEndToEnd
  IsingEndToEnd.Bridges IsingEndToEnd.FullUnconditional IsingEndToEnd.FullCircleAndFDA
  PakPrimes.StokesSpectralAlgebra

/-! ## Section 1: Branch-Cut-Free Disk Dispersion Root `y(c, s) = s * y_tilde(c, s)` -/

/-- Polynomial denominator `A(c, s) = 1 + s^2 - c s` of `μ(c, s) = s / A(c, s)`. -/
@[expose] noncomputable def isingDiskDenomA (c : ℝ) (s : ℂ) : ℂ :=
  1 + s ^ 2 - (c : ℂ) * s

/-- Dimensionless dispersion ratio `μ(c, s) = s / (1 + s^2 - c s)`. -/
@[expose] noncomputable def isingDiskMu (c : ℝ) (s : ℂ) : ℂ :=
  s / isingDiskDenomA c s

/-- Principal slit-plane square root `σ(c, s) = √(1 - μ(c, s)^2)` on `Metric.ball 0 1`. -/
@[expose] noncomputable def isingDiskSigma (c : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (Complex.log (1 - isingDiskMu c s ^ 2) / 2)

/-- Pole-free rescaled dispersion root `y_tilde(c, s) = 1 / (A(c, s) * (1 + σ(c, s)))`. -/
@[expose] noncomputable def isingDiskYTilde (c : ℝ) (s : ℂ) : ℂ :=
  (isingDiskDenomA c s * (1 + isingDiskSigma c s))⁻¹

/-- Branch-cut-free disk dispersion root `y(c, s) = s * y_tilde(c, s)` (`= exp(-γ)` on physical sheets). -/
@[expose] noncomputable def isingDiskY (c : ℝ) (s : ℂ) : ℂ :=
  s * isingDiskYTilde c s

/-- Nonsingular fourth-root factor `(1 - s^4)^(1/4) = s * isingPrefactorAt s` on `Metric.ball 0 1`. -/
@[expose] noncomputable def isingFourthRootPrefactor (s : ℂ) : ℂ :=
  (1 - s ^ 4) ^ ((1 / 4 : ℝ) : ℂ)

/-- **Joukowsky Punctured-Disk Exclusion:**
For every `s ∈ Metric.ball (0 : ℂ) 1` with `s ≠ 0`, `s + s⁻¹` never hits the real segment `[-2, 2]`. -/
public theorem joukowsky_ne_ofReal_of_abs_le_two {s : ℂ} (hs0 : s ≠ 0) (hs1 : ‖s‖ < 1)
    {r : ℝ} (hr : |r| ≤ 2) :
    s + s⁻¹ ≠ (r : ℂ) := by
  intro heq
  by_cases him : s.im = 0
  · have hs_eq : s = (s.re : ℂ) := Complex.ext rfl him
    let x : ℝ := s.re
    have hx_ne : x ≠ 0 := fun h0 => hs0 (by rw [hs_eq]; change ((x : ℝ) : ℂ) = 0; rw [h0, Complex.ofReal_zero])
    have hx_abs : |x| < 1 := by
      have h := hs1; rw [hs_eq, Complex.norm_real, Real.norm_eq_abs] at h; exact h
    have hx_add : x + x⁻¹ = r := by
      have h1 : ((x + x⁻¹ : ℝ) : ℂ) = (r : ℂ) := by
        rw [Complex.ofReal_add, Complex.ofReal_inv]; dsimp only [x]; rwa [← hs_eq]
      exact Complex.ofReal_injective h1
    have hdiff_ne : x - x⁻¹ ≠ 0 := by
      intro hd0
      have hx2 : x ^ 2 = 1 := by
        have h := sub_eq_zero.mp hd0
        field_simp [hx_ne] at h
        linarith only [h]
      have habs2 : |x| ^ 2 < 1 := by
        simpa using pow_lt_one₀ (abs_nonneg x) hx_abs two_ne_zero
      rw [sq_abs, hx2] at habs2
      exact lt_irrefl (1 : ℝ) habs2
    have hdiff_pos : 0 < (x - x⁻¹) ^ 2 := sq_pos_of_ne_zero hdiff_ne
    have hident : (x + x⁻¹) ^ 2 - 4 = (x - x⁻¹) ^ 2 := by
      field_simp [hx_ne]; ring
    have hr_sq_le : r ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg r) hr 2
      rw [sq_abs] at h
      linarith only [h]
    rw [hx_add] at hident
    linarith only [hdiff_pos, hident, hr_sq_le]
  · have hN_eq : Complex.normSq s = ‖s‖ ^ 2 := Complex.normSq_eq_norm_sq s
    have hN_pos : 0 < Complex.normSq s := by
      rw [hN_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hs0)
    have hN_lt1 : Complex.normSq s < 1 := by
      rw [hN_eq]; simpa using pow_lt_one₀ (norm_nonneg s) hs1 two_ne_zero
    have him_lhs : (s + s⁻¹).im ≠ 0 := by
      rw [Complex.add_im, Complex.inv_im]
      have hrew : s.im + -s.im / Complex.normSq s =
          s.im * (Complex.normSq s - 1) / Complex.normSq s := by
        field_simp [hN_pos.ne']; ring
      rw [hrew]
      exact div_ne_zero (mul_ne_zero him (sub_ne_zero.mpr hN_lt1.ne)) hN_pos.ne'
    have him_rhs : (s + s⁻¹).im = 0 := by rw [heq, Complex.ofReal_im]
    exact him_lhs him_rhs

public lemma isingDiskDenomA_ne_zero {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    isingDiskDenomA c s ≠ 0 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [isingDiskDenomA]
  · intro hA0
    have hjs : s + s⁻¹ = (c : ℂ) := by
      have h1 : (s + s⁻¹ - (c : ℂ)) * s = isingDiskDenomA c s := by
        unfold isingDiskDenomA; field_simp [hs0]; ring
      rw [hA0] at h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hs0)
    exact joukowsky_ne_ofReal_of_abs_le_two hs0 hs (hc.trans (by norm_num)) hjs

/-- **Universal Open-Disk Slit-Plane Confinement (`1 - μ(c, s)^2 ∈ Complex.slitPlane`):**
Holds for EVERY `c ∈ [-1, 1]` and EVERY `s ∈ Metric.ball (0 : ℂ) 1`. -/
public theorem one_sub_isingDiskMu_sq_mem_slitPlane {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    1 - isingDiskMu c s ^ 2 ∈ Complex.slitPlane := by
  set μ : ℂ := isingDiskMu c s
  by_contra hnot
  rw [Complex.mem_slitPlane_iff] at hnot
  push Not at hnot
  obtain ⟨hre_le, him_eq⟩ := hnot
  have him_prod : μ.re * μ.im = 0 := by
    have h1 : -(μ.re * μ.im + μ.im * μ.re) = 0 := by
      simpa [sq, Complex.sub_im, Complex.mul_im] using him_eq
    linarith only [h1]
  rcases mul_eq_zero.mp him_prod with hre0 | him0
  · have hre_gt : 0 < (1 - μ ^ 2).re := by
      have h1 : (1 - μ ^ 2).re = 1 + μ.im ^ 2 := by
        simp [sq, Complex.sub_re, Complex.mul_re, hre0]
      rw [h1]
      linarith only [sq_nonneg μ.im]
    linarith only [hre_le, hre_gt]
  · have hre_sq : 1 ≤ μ.re ^ 2 := by
      have h1 : (1 - μ ^ 2).re = 1 - μ.re ^ 2 := by
        simp [sq, Complex.sub_re, Complex.mul_re, him0]
      linarith only [hre_le, h1]
    let a : ℝ := μ.re
    have hμ_re_ne : a ≠ 0 := by
      intro h0; dsimp only [a] at h0; rw [h0] at hre_sq; norm_num at hre_sq
    have habs_ge1 : 1 ≤ |a| := by
      change 1 ≤ |μ.re|; nlinarith only [hre_sq, sq_abs μ.re, abs_nonneg μ.re]
    have hinv_abs_le1 : |a⁻¹| ≤ 1 := by
      rw [abs_inv]; exact inv_le_one_of_one_le₀ habs_ge1
    have hμ_eq : μ = (a : ℂ) := Complex.ext rfl him0
    have hμ_ne : μ ≠ 0 := by rw [hμ_eq]; exact Complex.ofReal_ne_zero.mpr hμ_re_ne
    have hs0 : s ≠ 0 := by
      intro h0; apply hμ_ne; dsimp only [μ, isingDiskMu]; rw [h0, zero_div]
    have hinv_eq : s + s⁻¹ - (c : ℂ) = ((a⁻¹ : ℝ) : ℂ) := by
      have h1 : μ⁻¹ = isingDiskDenomA c s / s := by
        dsimp only [μ, isingDiskMu]; rw [inv_div]
      have h2 : isingDiskDenomA c s / s = s + s⁻¹ - (c : ℂ) := by
        unfold isingDiskDenomA; field_simp [hs0]; ring
      have h3 : μ⁻¹ = ((a⁻¹ : ℝ) : ℂ) := by rw [hμ_eq, ← Complex.ofReal_inv]
      rw [← h2, ← h1, h3]
    have hjs : s + s⁻¹ = ((c + a⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_add]; linear_combination hinv_eq
    have hr_le2 : |c + a⁻¹| ≤ 2 :=
      (abs_add_le c a⁻¹).trans (by linarith only [hc, hinv_abs_le1])
    exact joukowsky_ne_ofReal_of_abs_le_two hs0 hs hr_le2 hjs

public lemma isingDiskSigma_sq {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    isingDiskSigma c s ^ 2 = 1 - isingDiskMu c s ^ 2 := by
  have hslit := one_sub_isingDiskMu_sq_mem_slitPlane hc hs
  have hne : 1 - isingDiskMu c s ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  unfold isingDiskSigma
  rw [← Complex.exp_nat_mul,
    show (2 : ℕ) * (Complex.log (1 - isingDiskMu c s ^ 2) / 2) =
      Complex.log (1 - isingDiskMu c s ^ 2) by push_cast; ring,
    Complex.exp_log hne]

public lemma isingDiskSigma_re_pos {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    0 < (isingDiskSigma c s).re := by
  set z : ℂ := 1 - isingDiskMu c s ^ 2
  have hz : z ∈ Complex.slitPlane := one_sub_isingDiskMu_sq_mem_slitPlane hc hs
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have harg_lt : z.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz)
  have hcos_pos : 0 < Real.cos (z.arg / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [harg_gt], by linarith only [harg_lt]⟩
  unfold isingDiskSigma
  change 0 < (Complex.exp (Complex.log z / 2)).re
  rw [Complex.exp_re, Complex.div_ofNat_im, Complex.log_im]
  exact mul_pos (Real.exp_pos _) hcos_pos

public lemma one_add_isingDiskSigma_ne_zero {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    1 + isingDiskSigma c s ≠ 0 := by
  intro h0
  have hre : (1 + isingDiskSigma c s).re = 0 := by rw [h0, Complex.zero_re]
  rw [Complex.add_re, Complex.one_re] at hre
  linarith only [hre, isingDiskSigma_re_pos hc hs]

public lemma isingDiskYTilde_ne_zero {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    isingDiskYTilde c s ≠ 0 :=
  inv_ne_zero (mul_ne_zero (isingDiskDenomA_ne_zero hc hs) (one_add_isingDiskSigma_ne_zero hc hs))

public theorem differentiableOn_isingDiskYTilde {c : ℝ} (hc : |c| ≤ 1) :
    DifferentiableOn ℂ (isingDiskYTilde c) (Metric.ball (0 : ℂ) 1) := by
  intro s hs
  have hs_lt : ‖s‖ < 1 := mem_ball_zero_iff.mp hs
  have hA_diff : DifferentiableAt ℂ (isingDiskDenomA c) s := by
    unfold isingDiskDenomA
    exact ((differentiableAt_const (1 : ℂ)).add (differentiableAt_id.pow 2)).sub
      ((differentiableAt_const (c : ℂ)).mul differentiableAt_id)
  have hA_ne : isingDiskDenomA c s ≠ 0 := isingDiskDenomA_ne_zero hc hs_lt
  have hμ_diff : DifferentiableAt ℂ (isingDiskMu c) s :=
    differentiableAt_id.div hA_diff hA_ne
  have hsub_diff : DifferentiableAt ℂ (fun z : ℂ => 1 - isingDiskMu c z ^ 2) s :=
    (differentiableAt_const (1 : ℂ)).sub (hμ_diff.pow 2)
  have hlog_diff : DifferentiableAt ℂ (fun z : ℂ => Complex.log (1 - isingDiskMu c z ^ 2)) s := by
    change DifferentiableAt ℂ (Complex.log ∘ fun z : ℂ => 1 - isingDiskMu c z ^ 2) s
    exact DifferentiableAt.comp s
      (Complex.differentiableAt_log (one_sub_isingDiskMu_sq_mem_slitPlane hc hs_lt)) hsub_diff
  have hσ_diff : DifferentiableAt ℂ (isingDiskSigma c) s :=
    (hlog_diff.div_const 2).cexp
  have hyt_diff : DifferentiableAt ℂ (isingDiskYTilde c) s :=
    (hA_diff.mul ((differentiableAt_const (1 : ℂ)).add hσ_diff)).inv
      (mul_ne_zero hA_ne (one_add_isingDiskSigma_ne_zero hc hs_lt))
  exact hyt_diff.differentiableWithinAt

public theorem differentiableOn_isingDiskY {c : ℝ} (hc : |c| ≤ 1) :
    DifferentiableOn ℂ (isingDiskY c) (Metric.ball (0 : ℂ) 1) :=
  differentiableOn_id.mul (differentiableOn_isingDiskYTilde hc)

public theorem continuousOn_isingDiskYTilde :
    ContinuousOn (fun p : ℝ × ℂ => isingDiskYTilde p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ Metric.ball (0 : ℂ) 1) := by
  let U : Set (ℝ × ℂ) := Icc (-1 : ℝ) 1 ×ˢ Metric.ball (0 : ℂ) 1
  have hA_cont : Continuous (fun p : ℝ × ℂ => isingDiskDenomA p.1 p.2) :=
    (continuous_const.add (continuous_snd.pow 2)).sub
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
  have hμ_cont : ContinuousOn (fun p : ℝ × ℂ => isingDiskMu p.1 p.2) U :=
    continuousOn_snd.div hA_cont.continuousOn fun p hp =>
      isingDiskDenomA_ne_zero (abs_le.mpr hp.1) (mem_ball_zero_iff.mp hp.2)
  have harg_cont : ContinuousOn (fun p : ℝ × ℂ => 1 - isingDiskMu p.1 p.2 ^ 2) U :=
    continuousOn_const.sub (hμ_cont.pow 2)
  have hlog_cont : ContinuousOn (fun p : ℝ × ℂ => Complex.log (1 - isingDiskMu p.1 p.2 ^ 2)) U :=
    fun p hp =>
      ContinuousAt.comp_continuousWithinAt (g := Complex.log)
        (f := fun q : ℝ × ℂ => 1 - isingDiskMu q.1 q.2 ^ 2)
        (Complex.differentiableAt_log (one_sub_isingDiskMu_sq_mem_slitPlane
          (abs_le.mpr hp.1) (mem_ball_zero_iff.mp hp.2))).continuousAt
        (harg_cont p hp)
  have hσ_cont : ContinuousOn (fun p : ℝ × ℂ => isingDiskSigma p.1 p.2) U :=
    Complex.continuous_exp.comp_continuousOn (hlog_cont.div_const 2)
  exact (hA_cont.continuousOn.mul (continuousOn_const.add hσ_cont)).inv₀ fun p hp =>
    mul_ne_zero
      (isingDiskDenomA_ne_zero (abs_le.mpr hp.1) (mem_ball_zero_iff.mp hp.2))
      (one_add_isingDiskSigma_ne_zero (abs_le.mpr hp.1) (mem_ball_zero_iff.mp hp.2))

public theorem continuousOn_isingDiskY :
    ContinuousOn (fun p : ℝ × ℂ => isingDiskY p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ Metric.ball (0 : ℂ) 1) :=
  continuousOn_snd.mul continuousOn_isingDiskYTilde

/-- **Dispersion Quadratic Identity (`y + y⁻¹ = 2 (s + s⁻¹ - c)`):** -/
public theorem isingDiskY_add_inv {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs0 : s ≠ 0) (hs1 : ‖s‖ < 1) :
    isingDiskY c s + (isingDiskY c s)⁻¹ = 2 * (s + s⁻¹ - (c : ℂ)) := by
  set A : ℂ := isingDiskDenomA c s
  set μ : ℂ := isingDiskMu c s
  set σ : ℂ := isingDiskSigma c s
  set y : ℂ := isingDiskY c s
  have hA_ne : A ≠ 0 := isingDiskDenomA_ne_zero hc hs1
  have h1σ_ne : 1 + σ ≠ 0 := one_add_isingDiskSigma_ne_zero hc hs1
  have hμ_ne : μ ≠ 0 := div_ne_zero hs0 hA_ne
  have hy_eq : y = μ / (1 + σ) := by
    dsimp only [y, isingDiskY, isingDiskYTilde, μ, isingDiskMu, A, σ]
    field_simp [hA_ne, h1σ_ne]
  have hσ2 : σ ^ 2 = 1 - μ ^ 2 := isingDiskSigma_sq hc hs1
  have hnum : μ * μ + (1 + σ) * (1 + σ) = 2 * (1 + σ) := by linear_combination hσ2
  have h1 : y + y⁻¹ = 2 / μ := by
    rw [hy_eq, inv_div, div_add_div _ _ h1σ_ne hμ_ne, hnum, mul_comm (1 + σ) μ,
      mul_div_mul_right 2 μ h1σ_ne]
  rw [h1]
  dsimp only [μ, isingDiskMu, A, isingDiskDenomA]
  field_simp [hs0, hA_ne]; ring

@[simp] public lemma isingDiskDenomA_zero (c : ℝ) : isingDiskDenomA c 0 = 1 := by
  simp [isingDiskDenomA]

@[simp] public lemma isingDiskMu_zero (c : ℝ) : isingDiskMu c 0 = 0 := by
  simp [isingDiskMu, isingDiskDenomA]

@[simp] public lemma isingDiskSigma_zero (c : ℝ) : isingDiskSigma c 0 = 1 := by
  simp [isingDiskSigma, isingDiskMu_zero]

@[simp] public lemma isingDiskYTilde_zero (c : ℝ) : isingDiskYTilde c 0 = (2 : ℂ)⁻¹ := by
  unfold isingDiskYTilde; rw [isingDiskDenomA_zero, isingDiskSigma_zero]; norm_num

@[simp] public lemma isingDiskY_zero (c : ℝ) : isingDiskY c 0 = 0 := by
  simp [isingDiskY]

/-- **Strict Unit-Disk Confinement (`‖y(c, s)‖ < 1` Everywhere on `Metric.ball 0 1`):** -/
public theorem norm_isingDiskY_lt_one {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖isingDiskY c s‖ < 1 := by
  by_contra hnot
  push Not at hnot
  let g : ℝ → ℝ := fun t => ‖isingDiskY c ((t : ℂ) * s)‖
  have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * s ∈ Metric.ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg s) ht.2).trans_lt hs
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    have hmap : ContinuousOn (fun t : ℝ => (t : ℂ) * s) (Icc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    exact continuous_norm.comp_continuousOn
      ((differentiableOn_isingDiskY hc).continuousOn.comp hmap hseg_ball)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : 1 ≤ g 1 := by simpa [g] using hnot
  have hmem : (1 : ℝ) ∈ g '' Icc (0 : ℝ) 1 :=
    intermediate_value_Icc zero_le_one hg_cont ⟨by rw [hg0]; exact zero_le_one, hg1⟩
  obtain ⟨t, ht, hgt⟩ := hmem
  set s₁ : ℂ := (t : ℂ) * s
  set y₁ : ℂ := isingDiskY c s₁
  have hs₁_lt : ‖s₁‖ < 1 := mem_ball_zero_iff.mp (hseg_ball t ht)
  have hy₁_norm : ‖y₁‖ = 1 := hgt
  have hs₁_ne : s₁ ≠ 0 := by
    intro h0
    have : ‖y₁‖ = 0 := by dsimp only [y₁]; rw [h0, isingDiskY_zero, norm_zero]
    linarith only [hy₁_norm, this]
  have hy₁_ne : y₁ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hy₁_norm; norm_num at hy₁_norm
  have hy₁_inv : y₁⁻¹ = starRingEnd ℂ y₁ := by
    apply mul_left_cancel₀ hy₁_ne
    rw [mul_inv_cancel₀ hy₁_ne, Complex.mul_conj, Complex.normSq_eq_norm_sq, hy₁_norm, one_pow,
      Complex.ofReal_one]
  have hadd_real : y₁ + y₁⁻¹ = ((2 * y₁.re : ℝ) : ℂ) := by
    rw [hy₁_inv]; apply Complex.ext <;> simp [two_mul]
  have hquad := isingDiskY_add_inv hc hs₁_ne hs₁_lt
  change y₁ + y₁⁻¹ = 2 * (s₁ + s₁⁻¹ - (c : ℂ)) at hquad
  rw [hadd_real] at hquad
  have hjs : s₁ + s₁⁻¹ = ((c + y₁.re : ℝ) : ℂ) := by
    push_cast at hquad ⊢; linear_combination -((1 / 2 : ℂ) * hquad)
  have hre_abs : |y₁.re| ≤ 1 := (Complex.abs_re_le_norm y₁).trans_eq hy₁_norm
  have hr_le2 : |c + y₁.re| ≤ 2 :=
    (abs_add_le c y₁.re).trans (by linarith only [hc, hre_abs])
  exact joukowsky_ne_ofReal_of_abs_le_two hs₁_ne hs₁_lt hr_le2 hjs

/-- **Schwarz-Lemma Uniform Bounds (`‖y(c, s)‖ ≤ ‖s‖` & `‖y_tilde(c, s)‖ ≤ 1` on `Metric.ball 0 1`):** -/
public theorem norm_isingDiskY_le_norm {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖isingDiskY c s‖ ≤ ‖s‖ :=
  Complex.norm_le_norm_of_mapsTo_ball (differentiableOn_isingDiskY hc)
    (fun _ hz => mem_closedBall_zero_iff.mpr
      (norm_isingDiskY_lt_one hc (mem_ball_zero_iff.mp hz)).le)
    (isingDiskY_zero c) hs

public theorem norm_isingDiskYTilde_le_one {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖isingDiskYTilde c s‖ ≤ 1 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [isingDiskYTilde_zero]; norm_num
  · have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hmul : ‖s‖ * ‖isingDiskYTilde c s‖ ≤ ‖s‖ * 1 := by
      rw [← norm_mul, mul_one]; exact norm_isingDiskY_le_norm hc hs
    exact le_of_mul_le_mul_left hmul hpos

/-! ## Section 2: Global Open-Disk Sector Holomorphicity & Uniform Hadamard Weierstrass M-Test -/

/-- Branch-cut-free, pole-free `n`-particle Wu–McCoy–Tracy–Barouch integrand on `Metric.ball 0 1`. -/
@[expose] noncomputable def isingDiskIntegrand (n : ℕ) (s : ℂ)
    (w : Fin (n - 1) → ℝ) : ℂ :=
  let Z : Fin n → ℝ := liftTorus n w
  let yt : Fin n → ℂ := fun k => isingDiskYTilde (Real.cos (Z k)) s
  let y : Fin n → ℂ := fun k => isingDiskY (Real.cos (Z k)) s
  let Y : ℂ := ∏ k : Fin n, y k
  ((isingFourthRootPrefactor s * s ^ (n ^ 2 - 1)) / (n.factorial : ℂ)) *
    ((2 * Real.pi : ℂ) ^ (-(n - 1 : ℕ) : ℤ)) *
    ((1 + Y) / (1 - Y)) *
    (∏ k : Fin n, (2 * yt k) / (1 - y k ^ 2)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) /
        (1 - y p.1 * y p.2) ^ 2)

/-- Branch-cut-free `n`-particle sector integral `X^{(n)}(s)` on `Metric.ball (0 : ℂ) 1`. -/
@[expose] noncomputable def isingDiskSectorIntegral (n : ℕ) (s : ℂ) : ℂ :=
  ∫ w : Fin (n - 1) → ℝ in angleCube (n - 1), isingDiskIntegrand n s w

/-- **Concrete Global Open-Disk High-Temperature 2D Square-Lattice Ising Susceptibility:**
`isingSusceptibilityX s = ∑_{n ≥ 1 odd} isingDiskSectorIntegral n s` on `Metric.ball (0 : ℂ) 1`. -/
@[expose] noncomputable def isingSusceptibilityX (s : ℂ) : ℂ :=
  ∑' n : {n : ℕ // Odd n}, isingDiskSectorIntegral n.1 s

public lemma one_sub_pow4_mem_slitPlane_of_norm_lt_one {s : ℂ} (hs : ‖s‖ < 1) :
    1 - s ^ 4 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hs4 : ‖s ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)
  have hre : (s ^ 4).re ≤ ‖s ^ 4‖ := Complex.re_le_norm (s ^ 4)
  rw [Complex.sub_re, Complex.one_re]
  linarith only [hs4, hre]

public theorem differentiableOn_isingFourthRootPrefactor :
    DifferentiableOn ℂ isingFourthRootPrefactor (Metric.ball (0 : ℂ) 1) := by
  unfold isingFourthRootPrefactor
  exact (((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 4)).cpow_const
    fun _ hs => one_sub_pow4_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hs))

private lemma card_strictPairs_fin (n : ℕ) :
    2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card + n = n ^ 2 := by
  let P_lt := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  let P_gt := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
  let P_eq := Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)
  have hgt_eq : P_gt.card = P_lt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro q hq
      simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨(q.2, q.1), hq, rfl⟩
  have heq_card : P_eq.card = n := by
    refine (Finset.card_bij (fun p _ => p.1) (t := (Finset.univ : Finset (Fin n))) ?_ ?_ ?_).trans
      (by simp)
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [P_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
    · intro i _
      refine ⟨(i, i), ?_, rfl⟩
      simp [P_eq]
  have hdisj1 : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [P_lt, P_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdisj2 : Disjoint (P_lt ∪ P_gt) P_eq := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with hlt | hgt
    · exact hlt.ne h2
    · exact hgt.ne h2.symm
  have hunion : (P_lt ∪ P_gt) ∪ P_eq = (Finset.univ : Finset (Fin n × Fin n)) := by
    ext ⟨a, b⟩
    simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have htot : ((P_lt ∪ P_gt) ∪ P_eq).card = n ^ 2 := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hgt_eq, heq_card] at htot
  change 2 * P_lt.card + n = n ^ 2
  omega

private lemma norm_prod_isingDiskY_le {n : ℕ} (hn1 : 1 ≤ n) (w : Fin (n - 1) → ℝ)
    {s : ℂ} (hs : ‖s‖ < 1) :
    ‖∏ k : Fin n, isingDiskY (Real.cos (liftTorus n w k)) s‖ ≤ ‖s‖ := by
  calc ‖∏ k : Fin n, isingDiskY (Real.cos (liftTorus n w k)) s‖
      = ∏ k : Fin n, ‖isingDiskY (Real.cos (liftTorus n w k)) s‖ := norm_prod _ _
    _ ≤ ∏ _k : Fin n, ‖s‖ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ =>
          norm_isingDiskY_le_norm (Real.abs_cos_le_one _) hs
    _ = ‖s‖ ^ n := by simp
    _ ≤ ‖s‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg s) hs.le hn1
    _ = ‖s‖ := pow_one _

private lemma one_sub_prod_isingDiskY_ne_zero {n : ℕ} (hn1 : 1 ≤ n) (w : Fin (n - 1) → ℝ)
    {s : ℂ} (hs : ‖s‖ < 1) :
    1 - ∏ k : Fin n, isingDiskY (Real.cos (liftTorus n w k)) s ≠ 0 := by
  intro h0
  have h1 : ‖∏ k : Fin n, isingDiskY (Real.cos (liftTorus n w k)) s‖ = 1 := by
    rw [← sub_eq_zero.mp h0, norm_one]
  linarith only [h1, norm_prod_isingDiskY_le hn1 w hs, hs]

private lemma one_sub_mul_isingDiskY_ne_zero (c₁ c₂ : ℝ) (hc₁ : |c₁| ≤ 1) (hc₂ : |c₂| ≤ 1)
    {s : ℂ} (hs : ‖s‖ < 1) :
    1 - isingDiskY c₁ s * isingDiskY c₂ s ≠ 0 := by
  intro h0
  have h1 : ‖isingDiskY c₁ s * isingDiskY c₂ s‖ = 1 := by
    rw [← sub_eq_zero.mp h0, norm_one]
  have h2 : ‖isingDiskY c₁ s * isingDiskY c₂ s‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_isingDiskY_lt_one hc₂ hs).le).trans_lt
      (norm_isingDiskY_lt_one hc₁ hs)
  linarith only [h1, h2]

private lemma differentiableOn_finsetProd_local {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ}
    {U : Set ℂ} (hf : ∀ i ∈ S, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z : ℂ => ∏ i ∈ S, f i z) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a S ha ih =>
      have hrew : (fun z : ℂ => ∏ i ∈ insert a S, f i z) = fun z => f a z * ∏ i ∈ S, f i z := by
        ext z; exact Finset.prod_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a S)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finsetProd_local {ι α : Type*} [TopologicalSpace α] (S : Finset ι)
    {f : ι → α → ℂ} {U : Set α} (hf : ∀ i ∈ S, ContinuousOn (f i) U) :
    ContinuousOn (fun x : α => ∏ i ∈ S, f i x) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a S ha ih =>
      have hrew : (fun x : α => ∏ i ∈ insert a S, f i x) = fun x => f a x * ∏ i ∈ S, f i x := by
        ext x; exact Finset.prod_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a S)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_liftTorus_coord (n : ℕ) (k : Fin n) :
    Continuous (fun w : Fin (n - 1) → ℝ => liftTorus n w k) := by
  unfold liftTorus
  split_ifs with hk
  · exact continuous_apply (⟨k.val, hk⟩ : Fin (n - 1))
  · suffices hsum : ∀ S : Finset (Fin (n - 1)),
        Continuous (fun w : Fin (n - 1) → ℝ => ∑ a ∈ S, w a) from
      (hsum Finset.univ).neg
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : Fin (n - 1) → ℝ => (0 : ℝ))
    | insert a S ha ih =>
        have hrew : (fun w : Fin (n - 1) → ℝ => ∑ x ∈ insert a S, w x) =
            fun w => w a + ∑ x ∈ S, w x := by ext w; exact Finset.sum_insert ha
        rw [hrew]; exact (continuous_apply a).add ih

/-- **Global Open-Disk Holomorphicity of Every Individual Sector `X^{(n)}(s)` (`n ≥ 1`):** -/
public theorem differentiableOn_isingDiskSectorIntegral {n : ℕ} (hn1 : 1 ≤ n) :
    DifferentiableOn ℂ (isingDiskSectorIntegral n) (Metric.ball (0 : ℂ) 1) := by
  have hK_comp : IsCompact (angleCube (n - 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hK_meas : MeasurableSet (angleCube (n - 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hK_fin : (volume : Measure (Fin (n - 1) → ℝ)) (angleCube (n - 1)) ≠ ⊤ := by
    rw [show angleCube (n - 1) = Set.univ.pi (fun _ => Icc (-Real.pi) Real.pi) from rfl,
      MeasureTheory.volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc]
  refine differentiableOn_setIntegral_of_compact_holomorphic hK_comp hK_meas hK_fin
    Metric.isOpen_ball ?_ ?_
  · -- Joint continuity on `angleCube (n - 1) ×ˢ Metric.ball (0 : ℂ) 1`
    let W : Set ((Fin (n - 1) → ℝ) × ℂ) := angleCube (n - 1) ×ˢ Metric.ball (0 : ℂ) 1
    have hmap_k : ∀ k : Fin n,
        ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
          (Real.cos (liftTorus n p.1 k), p.2)) W := fun k =>
      ((Real.continuous_cos.comp ((continuous_liftTorus_coord n k).comp continuous_fst)).prodMk
        continuous_snd).continuousOn
    have hmaps_k : ∀ k : Fin n,
        MapsTo (fun p : (Fin (n - 1) → ℝ) × ℂ => (Real.cos (liftTorus n p.1 k), p.2))
          W (Icc (-1 : ℝ) 1 ×ˢ Metric.ball (0 : ℂ) 1) := fun k p hp =>
      ⟨⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, hp.2⟩
    have hyt_k : ∀ k : Fin n,
        ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
          isingDiskYTilde (Real.cos (liftTorus n p.1 k)) p.2) W := fun k =>
      continuousOn_isingDiskYTilde.comp (hmap_k k) (hmaps_k k)
    have hy_k : ∀ k : Fin n,
        ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
          isingDiskY (Real.cos (liftTorus n p.1 k)) p.2) W := fun k =>
      continuousOn_isingDiskY.comp (hmap_k k) (hmaps_k k)
    have hY : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        ∏ k : Fin n, isingDiskY (Real.cos (liftTorus n p.1 k)) p.2) W :=
      continuousOn_finsetProd_local Finset.univ fun k _ => hy_k k
    have hpref : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        ((isingFourthRootPrefactor p.2 * p.2 ^ (n ^ 2 - 1)) / (n.factorial : ℂ)) *
          ((2 * Real.pi : ℂ) ^ (-(n - 1 : ℕ) : ℤ))) W :=
      (((differentiableOn_isingFourthRootPrefactor.continuousOn.comp continuousOn_snd
        (fun (_ : (Fin (n - 1) → ℝ) × ℂ) (hp : _ ∈ W) => hp.2)).mul
          (continuousOn_snd.pow _)).div_const _).mul continuousOn_const
    have hcot : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        (1 + ∏ k : Fin n, isingDiskY (Real.cos (liftTorus n p.1 k)) p.2) /
          (1 - ∏ k : Fin n, isingDiskY (Real.cos (liftTorus n p.1 k)) p.2)) W :=
      (continuousOn_const.add hY).div (continuousOn_const.sub hY) fun p hp =>
        one_sub_prod_isingDiskY_ne_zero hn1 p.1 (mem_ball_zero_iff.mp hp.2)
    have hprod1 : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        ∏ k : Fin n, (2 * isingDiskYTilde (Real.cos (liftTorus n p.1 k)) p.2) /
          (1 - isingDiskY (Real.cos (liftTorus n p.1 k)) p.2 ^ 2)) W :=
      continuousOn_finsetProd_local Finset.univ fun k _ =>
        (continuousOn_const.mul (hyt_k k)).div (continuousOn_const.sub ((hy_k k).pow 2)) fun p hp => by
          rw [sq]
          exact one_sub_mul_isingDiskY_ne_zero _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            (mem_ball_zero_iff.mp hp.2)
    have hprod2 : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
          (4 * (Real.sin ((liftTorus n p.1 q.1 - liftTorus n p.1 q.2) / 2) : ℂ) ^ 2 *
            isingDiskYTilde (Real.cos (liftTorus n p.1 q.1)) p.2 *
            isingDiskYTilde (Real.cos (liftTorus n p.1 q.2)) p.2) /
            (1 - isingDiskY (Real.cos (liftTorus n p.1 q.1)) p.2 *
              isingDiskY (Real.cos (liftTorus n p.1 q.2)) p.2) ^ 2) W :=
      continuousOn_finsetProd_local _ fun q _ => by
        have hsin : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
            (Real.sin ((liftTorus n p.1 q.1 - liftTorus n p.1 q.2) / 2) : ℂ)) W :=
          (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
            ((((continuous_liftTorus_coord n q.1).comp continuous_fst).sub
              ((continuous_liftTorus_coord n q.2).comp continuous_fst)).div_const 2))).continuousOn
        exact (((continuousOn_const.mul (hsin.pow 2)).mul (hyt_k q.1)).mul (hyt_k q.2)).div
          ((continuousOn_const.sub ((hy_k q.1).mul (hy_k q.2))).pow 2) fun p hp =>
            pow_ne_zero 2 (one_sub_mul_isingDiskY_ne_zero _ _ (Real.abs_cos_le_one _)
              (Real.abs_cos_le_one _) (mem_ball_zero_iff.mp hp.2))
    exact (((hpref.mul hcot).mul hprod1).mul hprod2)
  · -- Holomorphicity in `s ∈ Metric.ball (0 : ℂ) 1` for each fixed `w`
    intro w _
    let B1 : Set ℂ := Metric.ball (0 : ℂ) 1
    have hyt_k : ∀ k : Fin n,
        DifferentiableOn ℂ (isingDiskYTilde (Real.cos (liftTorus n w k))) B1 := fun k =>
      differentiableOn_isingDiskYTilde (Real.abs_cos_le_one _)
    have hy_k : ∀ k : Fin n,
        DifferentiableOn ℂ (isingDiskY (Real.cos (liftTorus n w k))) B1 := fun k =>
      differentiableOn_isingDiskY (Real.abs_cos_le_one _)
    have hY : DifferentiableOn ℂ
        (fun s : ℂ => ∏ k : Fin n, isingDiskY (Real.cos (liftTorus n w k)) s) B1 :=
      differentiableOn_finsetProd_local Finset.univ fun k _ => hy_k k
    have hpref : DifferentiableOn ℂ (fun s : ℂ =>
        ((isingFourthRootPrefactor s * s ^ (n ^ 2 - 1)) / (n.factorial : ℂ)) *
          ((2 * Real.pi : ℂ) ^ (-(n - 1 : ℕ) : ℤ))) B1 :=
      (((differentiableOn_isingFourthRootPrefactor.mul (differentiableOn_id.pow _)).div_const _).mul
        (differentiableOn_const _))
    have hcot : DifferentiableOn ℂ (fun s : ℂ =>
        (1 + ∏ k : Fin n, isingDiskY (Real.cos (liftTorus n w k)) s) /
          (1 - ∏ k : Fin n, isingDiskY (Real.cos (liftTorus n w k)) s)) B1 :=
      ((differentiableOn_const (1 : ℂ)).add hY).div ((differentiableOn_const (1 : ℂ)).sub hY)
        fun s hs => one_sub_prod_isingDiskY_ne_zero hn1 w (mem_ball_zero_iff.mp hs)
    have hprod1 : DifferentiableOn ℂ (fun s : ℂ =>
        ∏ k : Fin n, (2 * isingDiskYTilde (Real.cos (liftTorus n w k)) s) /
          (1 - isingDiskY (Real.cos (liftTorus n w k)) s ^ 2)) B1 :=
      differentiableOn_finsetProd_local Finset.univ fun k _ =>
        ((differentiableOn_const (2 : ℂ)).mul (hyt_k k)).div
          ((differentiableOn_const (1 : ℂ)).sub ((hy_k k).pow 2)) fun s hs => by
            rw [sq]
            exact one_sub_mul_isingDiskY_ne_zero _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
              (mem_ball_zero_iff.mp hs)
    have hprod2 : DifferentiableOn ℂ (fun s : ℂ =>
        ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
          (4 * (Real.sin ((liftTorus n w q.1 - liftTorus n w q.2) / 2) : ℂ) ^ 2 *
            isingDiskYTilde (Real.cos (liftTorus n w q.1)) s *
            isingDiskYTilde (Real.cos (liftTorus n w q.2)) s) /
            (1 - isingDiskY (Real.cos (liftTorus n w q.1)) s *
              isingDiskY (Real.cos (liftTorus n w q.2)) s) ^ 2) B1 :=
      differentiableOn_finsetProd_local _ fun q _ =>
        (((differentiableOn_const _).mul (hyt_k q.1)).mul (hyt_k q.2)).div
          (((differentiableOn_const (1 : ℂ)).sub ((hy_k q.1).mul (hy_k q.2))).pow 2) fun s hs =>
            pow_ne_zero 2 (one_sub_mul_isingDiskY_ne_zero _ _ (Real.abs_cos_le_one _)
              (Real.abs_cos_le_one _) (mem_ball_zero_iff.mp hs))
    exact (((hpref.mul hcot).mul hprod1).mul hprod2)

/-- **Uniform Subdisk Hadamard Bound for Odd Sectors (`‖s‖ ≤ r < 1`):**
Combines the direct small-disk bound (`‖s‖ ≤ 1/3`, where `(1/9) * 4 / (8/9)^2 = 9/16 ≤ 1`)
with `IsingProp21.bordered_det_eq_all_odd` + `IsingProp21.hadamard_det_sq_le` on `1/3 < ‖s‖ ≤ r`. -/
public theorem norm_isingDiskSectorIntegral_le_on_closedBall {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ (C_r B_r : ℝ), 0 ≤ C_r ∧ 0 ≤ B_r ∧
      ∀ (n : ℕ), Odd n → ∀ s ∈ Metric.closedBall (0 : ℂ) r,
        ‖isingDiskSectorIntegral n s‖ ≤
          C_r * B_r ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ) := by
  have hcl_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr1
  obtain ⟨M_pref_raw, hM_pref_raw⟩ :=
    (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
      (differentiableOn_isingFourthRootPrefactor.continuousOn.mono hcl_sub)
  let M_pref : ℝ := max M_pref_raw 1
  have hM_pref_pos : 0 < M_pref := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_pref_bd : ∀ s ∈ Metric.closedBall (0 : ℂ) r, ‖isingFourthRootPrefactor s‖ ≤ M_pref :=
    fun s hs => (hM_pref_raw s hs).trans (le_max_left _ _)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith only [hr0, hr1]
  let B₀ : ℝ := 2 / (1 - r ^ 2)
  have hB₀_ge2 : 2 ≤ B₀ := by
    dsimp only [B₀]
    rw [le_div_iff₀ h1mr2_pos]
    nlinarith only [sq_nonneg r]
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (by norm_num) hB₀_ge2
  let C_r : ℝ := M_pref * (2 / (1 - r)) * (3 * B₀)
  let B_r : ℝ := B₀ ^ 2
  refine ⟨C_r, B_r, by positivity, by positivity, ?_⟩
  intro n hn s hs_cl
  have hn1 : 1 ≤ n := hn.pos
  have hs_le_r : ‖s‖ ≤ r := mem_closedBall_zero_iff.mp hs_cl
  have hs_lt1 : ‖s‖ < 1 := hs_le_r.trans_lt hr1
  -- Pointwise integrand bound across `w ∈ angleCube (n - 1)`
  have hint_bd : ∀ w ∈ angleCube (n - 1),
      ‖isingDiskIntegrand n s w‖ ≤
        ((2 * Real.pi) ^ (-(n - 1 : ℕ) : ℤ)) *
          (C_r * B_r ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) := by
    intro w _
    let Z : Fin n → ℝ := liftTorus n w
    let yt : Fin n → ℂ := fun k => isingDiskYTilde (Real.cos (Z k)) s
    let y : Fin n → ℂ := fun k => isingDiskY (Real.cos (Z k)) s
    let Y : ℂ := ∏ k : Fin n, y k
    let P_lt := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
    have hcard_pairs : 2 * P_lt.card + n = n ^ 2 := card_strictPairs_fin n
    have hy_le_s : ∀ k : Fin n, ‖y k‖ ≤ ‖s‖ := fun k =>
      norm_isingDiskY_le_norm (Real.abs_cos_le_one _) hs_lt1
    have hy_le_r : ∀ k : Fin n, ‖y k‖ ≤ r := fun k => (hy_le_s k).trans hs_le_r
    have hyt_le1 : ∀ k : Fin n, ‖yt k‖ ≤ 1 := fun k =>
      norm_isingDiskYTilde_le_one (Real.abs_cos_le_one _) hs_lt1
    have h1my2_lb : ∀ i j : Fin n, 1 - r ^ 2 ≤ ‖1 - y i * y j‖ := fun i j => by
      have h1 : ‖y i * y j‖ ≤ r ^ 2 := by
        rw [norm_mul, sq]; exact mul_le_mul (hy_le_r i) (hy_le_r j) (norm_nonneg _) hr0.le
      have h2 : 1 - ‖y i * y j‖ ≤ ‖(1 : ℂ) - y i * y j‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (y i * y j)
      linarith only [h1, h2]
    have hcot_bd : ‖(1 + Y) / (1 - Y)‖ ≤ 2 / (1 - r) := by
      have hY_le : ‖Y‖ ≤ r := (norm_prod_isingDiskY_le hn1 w hs_lt1).trans hs_le_r
      have hnum : ‖(1 : ℂ) + Y‖ ≤ 2 :=
        (norm_add_le 1 Y).trans (by rw [norm_one]; linarith only [hY_le, hr1])
      have hden : 1 - r ≤ ‖(1 : ℂ) - Y‖ := by
        have h := norm_sub_norm_le (1 : ℂ) Y
        rw [norm_one] at h; linarith only [h, hY_le]
      rw [norm_div]
      exact div_le_div₀ (by norm_num) hnum h1mr_pos hden
    have h2pi_norm : ‖((2 * Real.pi : ℂ) ^ (-(n - 1 : ℕ) : ℤ))‖ =
        (2 * Real.pi) ^ (-(n - 1 : ℕ) : ℤ) := by
      rw [norm_zpow, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hfac_norm : ‖(n.factorial : ℂ)‖ = (n.factorial : ℝ) := Complex.norm_natCast _
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hnp1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n + 1)) (by positivity)
    -- Rewrite `isingDiskIntegrand` to isolate the core `s^(n^2-1) * (∏ 2/(1-y^2)) * [(∏ yt) * ∏ pairs]`
    have hint_factor : isingDiskIntegrand n s w =
        (isingFourthRootPrefactor s / (n.factorial : ℂ)) *
          ((2 * Real.pi : ℂ) ^ (-(n - 1 : ℕ) : ℤ)) *
          ((1 + Y) / (1 - Y)) *
          (∏ k : Fin n, (2 : ℂ) / (1 - y k ^ 2)) *
          (s ^ (n ^ 2 - 1) * (∏ k : Fin n, yt k) *
            ∏ p ∈ P_lt,
              (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) /
                (1 - y p.1 * y p.2) ^ 2) := by
      unfold isingDiskIntegrand
      dsimp only [Z, yt, y, Y, P_lt]
      have hsplit1 : (∏ k : Fin n, (2 * yt k) / (1 - y k ^ 2)) =
          (∏ k : Fin n, (2 : ℂ) / (1 - y k ^ 2)) * (∏ k : Fin n, yt k) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => by ring
      rw [hsplit1]; ring
    have hprod_2 : ‖∏ k : Fin n, (2 : ℂ) / (1 - y k ^ 2)‖ ≤ B₀ ^ n := by
      rw [norm_prod]
      calc ∏ k : Fin n, ‖(2 : ℂ) / (1 - y k ^ 2)‖
          ≤ ∏ _k : Fin n, B₀ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => by
            rw [norm_div, Complex.norm_ofNat, sq]
            exact div_le_div₀ (by norm_num) le_rfl h1mr2_pos (h1my2_lb k k)
        _ = B₀ ^ n := by simp
    -- Bound the core factor `‖s^(n^2-1) * (∏ yt) * ∏ pairs‖ ≤ 3 * B₀^(n + 1) * (n + 1)^((n + 1)/2)`
    have hcore_bd : ‖s ^ (n ^ 2 - 1) * (∏ k : Fin n, yt k) *
        ∏ p ∈ P_lt,
          (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) /
            (1 - y p.1 * y p.2) ^ 2‖ ≤
        (3 * B₀) * B₀ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      by_cases hs_small : ‖s‖ ≤ 1 / 3
      · -- Regime A: `‖s‖ ≤ 1 / 3` (direct `(1/9) * 4 / (8/9)^2 = 9/16 ≤ 1` contraction!)
        have h2P_le : 2 * P_lt.card ≤ n ^ 2 - 1 := by omega
        have hs_pow_le : ‖s ^ (n ^ 2 - 1)‖ ≤ (‖s‖ ^ 2) ^ P_lt.card := by
          rw [norm_pow, ← pow_mul]
          exact pow_le_pow_of_le_one (norm_nonneg s) (hs_small.trans (by norm_num)) h2P_le
        have hyt_prod_le1 : ‖∏ k : Fin n, yt k‖ ≤ 1 := by
          rw [norm_prod]
          calc ∏ k : Fin n, ‖yt k‖ ≤ ∏ _k : Fin n, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hyt_le1 k
            _ = 1 := by simp
        have hpair_prod_le1 : (‖s‖ ^ 2) ^ P_lt.card *
            ‖∏ p ∈ P_lt,
              (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) /
                (1 - y p.1 * y p.2) ^ 2‖ ≤ 1 := by
          rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          calc ∏ p ∈ P_lt, (‖s‖ ^ 2 *
                ‖(4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) /
                  (1 - y p.1 * y p.2) ^ 2‖)
              ≤ ∏ _p ∈ P_lt, (1 : ℝ) := Finset.prod_le_prod₀
                (fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)) fun p _ => by
                  have hs2 : ‖s‖ ^ 2 ≤ 1 / 9 := by nlinarith only [hs_small, norm_nonneg s]
                  have hy_p : ‖y p.1 * y p.2‖ ≤ 1 / 9 := by
                    rw [norm_mul]
                    exact (mul_le_mul (hy_le_s p.1) (hy_le_s p.2) (norm_nonneg _)
                      (norm_nonneg _)).trans (by rw [← sq]; exact hs2)
                  have hden_lb : (8 / 9 : ℝ) ≤ ‖(1 : ℂ) - y p.1 * y p.2‖ := by
                    have h := norm_sub_norm_le (1 : ℂ) (y p.1 * y p.2)
                    rw [norm_one] at h; linarith only [h, hy_p]
                  have hden2_lb : (64 / 81 : ℝ) ≤ ‖(1 - y p.1 * y p.2) ^ 2‖ := by
                    rw [norm_pow]; nlinarith only [hden_lb]
                  have hsin_le1 : ‖(Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2‖ ≤ 1 := by
                    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
                    exact Real.sin_sq_le_one _
                  have hnum_le4 : ‖4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 *
                      yt p.1 * yt p.2‖ ≤ 4 := by
                    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
                    have h1 : 4 * ‖(Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2‖ ≤ 4 := by
                      linarith only [hsin_le1]
                    have h2 : 4 * ‖(Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2‖ * ‖yt p.1‖ ≤ 4 :=
                      (mul_le_of_le_one_right (by positivity) (hyt_le1 p.1)).trans h1
                    exact (mul_le_of_le_one_right (by positivity) (hyt_le1 p.2)).trans h2
                  rw [norm_div]
                  have hdiv : ‖4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2‖ /
                      ‖(1 - y p.1 * y p.2) ^ 2‖ ≤ 4 / (64 / 81) :=
                    div_le_div₀ (by norm_num) hnum_le4 (by norm_num) hden2_lb
                  nlinarith only [hs2, hdiv, sq_nonneg ‖s‖]
            _ = 1 := by simp
        have hle1 : ‖s ^ (n ^ 2 - 1) * (∏ k : Fin n, yt k) *
            ∏ p ∈ P_lt,
              (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) /
                (1 - y p.1 * y p.2) ^ 2‖ ≤ 1 := by
          rw [norm_mul, norm_mul]
          calc ‖s ^ (n ^ 2 - 1)‖ * ‖∏ k : Fin n, yt k‖ * ‖∏ p ∈ P_lt, _‖
              ≤ (‖s‖ ^ 2) ^ P_lt.card * 1 * ‖∏ p ∈ P_lt, _‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hs_pow_le hyt_prod_le1 (norm_nonneg _) (pow_nonneg (sq_nonneg ‖s‖) _))
                  (norm_nonneg _)
            _ ≤ 1 := by simpa only [mul_one] using hpair_prod_le1
        have hge1 : (1 : ℝ) ≤ (3 * B₀) * B₀ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
          have hB_pow : (1 : ℝ) ≤ B₀ ^ n := one_le_pow₀ (by linarith only [hB₀_ge2])
          have h3B : (1 : ℝ) ≤ 3 * B₀ := by linarith only [hB₀_ge2]
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3B hB_pow) hnp1_ge1
        exact hle1.trans hge1
      · -- Regime B: `1 / 3 < ‖s‖ ≤ r < 1` (`bordered_det_eq_all_odd` + `hadamard_det_sq_le`!)
        push Not at hs_small
        have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith only [hs_small])
        have hsinv_le3 : ‖s⁻¹‖ ≤ 3 := by
          rw [norm_inv]
          exact (inv_le_iff_one_le_mul₀' (by linarith only [hs_small])).mpr (by linarith only [hs_small])
        have hy_ne : ∀ k : Fin n, y k ≠ 0 := fun k =>
          mul_ne_zero hs0 (isingDiskYTilde_ne_zero (Real.abs_cos_le_one _) hs_lt1)
        let u : Fin n → ℂ := fun k => Complex.exp (((Z k / 2 : ℝ) : ℂ) * Complex.I)
        let v : Fin n → ℂ := fun k => Complex.exp (Complex.log (y k) / 2)
        let d : Fin n → ℂ := fun k => u k * v k
        let e : Fin n → ℂ := fun k => (u k)⁻¹ * v k
        have hu_ne : ∀ k : Fin n, u k ≠ 0 := fun _ => Complex.exp_ne_zero _
        have hu_norm : ∀ k : Fin n, ‖u k‖ = 1 := fun k => Complex.norm_exp_ofReal_mul_I _
        have hv_sq : ∀ k : Fin n, v k ^ 2 = y k := fun k => by
          dsimp only [v]
          rw [← Complex.exp_nat_mul,
            show (2 : ℕ) * (Complex.log (y k) / 2) = Complex.log (y k) by push_cast; ring,
            Complex.exp_log (hy_ne k)]
        have hv_norm_le1 : ∀ k : Fin n, ‖v k‖ ≤ 1 := fun k => by
          have hsq : ‖v k‖ ^ 2 ≤ 1 := by
            rw [← norm_pow, hv_sq k]; exact (hy_le_r k).trans hr1.le
          nlinarith only [hsq, norm_nonneg (v k)]
        have hde : ∀ k : Fin n, d k * e k = y k := fun k => by
          dsimp only [d, e]; field_simp [hu_ne k]; exact hv_sq k
        have hd2_e2 : ∀ k : Fin n, d k ^ 2 + e k ^ 2 = 2 * (Real.cos (Z k) : ℂ) * y k := fun k => by
          have hu2 : u k ^ 2 + ((u k)⁻¹) ^ 2 = 2 * (Real.cos (Z k) : ℂ) := by
            dsimp only [u]
            rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg,
              Complex.ofReal_cos, Complex.cos]
            have h1 : (2 : ℕ) * (((Z k / 2 : ℝ) : ℂ) * Complex.I) = (Z k : ℂ) * Complex.I := by
              push_cast; ring
            have h2 : -((Z k : ℂ) * Complex.I) = -(Z k : ℂ) * Complex.I := by ring
            rw [h1, h2]; ring
          calc d k ^ 2 + e k ^ 2 = (u k ^ 2 + ((u k)⁻¹) ^ 2) * v k ^ 2 := by dsimp only [d, e]; ring
            _ = 2 * (Real.cos (Z k) : ℂ) * y k := by rw [hu2, hv_sq k]
        have hdisp : ∀ k : Fin n, (1 + d k ^ 2) * (1 + e k ^ 2) = 2 * (s + s⁻¹) * d k * e k := fun k => by
          have hquad := isingDiskY_add_inv (Real.abs_cos_le_one (Z k)) hs0 hs_lt1
          change y k + (y k)⁻¹ = 2 * (s + s⁻¹ - (Real.cos (Z k) : ℂ)) at hquad
          have hmul := congrArg (fun t => t * y k) hquad
          have hl : (y k + (y k)⁻¹) * y k = y k ^ 2 + 1 := by field_simp [hy_ne k]
          rw [hl] at hmul
          calc (1 + d k ^ 2) * (1 + e k ^ 2)
              = 1 + (d k ^ 2 + e k ^ 2) + (d k * e k) ^ 2 := by ring
            _ = (y k ^ 2 + 1) + 2 * (Real.cos (Z k) : ℂ) * y k := by rw [hd2_e2 k, hde k]; ring
            _ = 2 * (s + s⁻¹) * y k := by rw [hmul]; ring
            _ = 2 * (s + s⁻¹) * d k * e k := by rw [← hde k]; ring
        have hden : ∀ i j : Fin n, i ≠ j → 1 - d i * e i * d j * e j ≠ 0 := fun i j _ => by
          rw [show d i * e i * d j * e j = (d i * e i) * (d j * e j) by ring, hde i, hde j]
          exact one_sub_mul_isingDiskY_ne_zero _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) hs_lt1
        let H : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
          if i = j then 0 else (d i * e j - d j * e i) / (Complex.I * (1 - d i * e i * d j * e j))
        have hdet_id : (borderedMatrix H d).det =
            (∏ i : Fin n, d i ^ 2) * ∏ p ∈ P_lt, H p.1 p.2 ^ 2 :=
          bordered_det_eq_all_odd hn d e hdisp hden
        have hH_formula : ∀ i j : Fin n, i ≠ j →
            H i j = (2 * v i * v j * (Real.sin ((Z i - Z j) / 2) : ℂ)) / (1 - y i * y j) := by
          intro i j hij
          have hnum_u : u i * (u j)⁻¹ - u j * (u i)⁻¹ =
              2 * Complex.I * (Real.sin ((Z i - Z j) / 2) : ℂ) := by
            dsimp only [u]
            rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← Complex.exp_sub, ← Complex.exp_sub,
              Complex.ofReal_sin, Complex.sin]
            have h1 : ((Z i / 2 : ℝ) : ℂ) * Complex.I - ((Z j / 2 : ℝ) : ℂ) * Complex.I =
                (((Z i - Z j) / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
            have h2 : ((Z j / 2 : ℝ) : ℂ) * Complex.I - ((Z i / 2 : ℝ) : ℂ) * Complex.I =
                -(((Z i - Z j) / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
            have h3 : -(((Z i - Z j) / 2 : ℝ) : ℂ) * Complex.I =
                -((((Z i - Z j) / 2 : ℝ) : ℂ) * Complex.I) := by ring
            rw [h1, h2, h3]
            linear_combination -(Complex.exp (-((((Z i - Z j) / 2 : ℝ) : ℂ) * Complex.I)) -
              Complex.exp ((((Z i - Z j) / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
          have hnum : d i * e j - d j * e i =
              Complex.I * (2 * v i * v j * (Real.sin ((Z i - Z j) / 2) : ℂ)) := by
            calc d i * e j - d j * e i = v i * v j * (u i * (u j)⁻¹ - u j * (u i)⁻¹) := by
                  dsimp only [d, e]; ring
              _ = Complex.I * (2 * v i * v j * (Real.sin ((Z i - Z j) / 2) : ℂ)) := by
                  rw [hnum_u]; ring
          have hden_eq : d i * e i * d j * e j = y i * y j := by
            rw [show d i * e i * d j * e j = (d i * e i) * (d j * e j) by ring, hde i, hde j]
          dsimp only [H]
          simp only [Matrix.of_apply, hij, ↓reduceIte, hnum, hden_eq]
          exact mul_div_mul_left _ _ Complex.I_ne_zero
        -- Bound every entry of `A := borderedMatrix H d` by `B₀`
        let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := borderedMatrix H d
        have hA_entry_bd : ∀ a b : Fin (n + 1), ‖A a b‖ ≤ B₀ := by
          intro a b
          refine Fin.lastCases ?_ (fun a' => ?_) a
          · refine Fin.lastCases ?_ (fun b' => ?_) b
            · dsimp only [A]; rw [borderedMatrix_last_last, norm_zero]; exact hB₀_pos.le
            · dsimp only [A]; rw [borderedMatrix_last_castSucc]
              dsimp only [d]; rw [norm_mul, hu_norm b', one_mul]
              exact (hv_norm_le1 b').trans (by linarith only [hB₀_ge2])
          · refine Fin.lastCases ?_ (fun b' => ?_) b
            · dsimp only [A]; rw [borderedMatrix_castSucc_last, norm_neg]
              dsimp only [d]; rw [norm_mul, hu_norm a', one_mul]
              exact (hv_norm_le1 a').trans (by linarith only [hB₀_ge2])
            · dsimp only [A]; rw [borderedMatrix_castSucc_castSucc]
              by_cases hab : a' = b'
              · subst hab; simp [H, hB₀_pos.le]
              · rw [hH_formula a' b' hab, norm_div]
                have hnum2 : ‖2 * v a' * v b' * (Real.sin ((Z a' - Z b') / 2) : ℂ)‖ ≤ 2 := by
                  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                    Real.norm_eq_abs]
                  have h1 : 2 * ‖v a'‖ ≤ 2 := by linarith only [hv_norm_le1 a']
                  have h2 : 2 * ‖v a'‖ * ‖v b'‖ ≤ 2 :=
                    (mul_le_of_le_one_right (by positivity) (hv_norm_le1 b')).trans h1
                  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans h2
                exact div_le_div₀ (by norm_num) hnum2 h1mr2_pos (h1my2_lb a' b')
        -- Apply Hadamard's determinant inequality `hadamard_det_sq_le A`
        have hdet_bd : ‖A.det‖ ≤ B₀ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
          have hsq : ‖A.det‖ ^ 2 ≤
              (B₀ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) ^ 2 := by
            calc ‖A.det‖ ^ 2
                ≤ ∏ j : Fin (n + 1), ∑ i : Fin (n + 1), ‖A i j‖ ^ 2 := hadamard_det_sq_le A
              _ ≤ ∏ _j : Fin (n + 1), ∑ _i : Fin (n + 1), B₀ ^ 2 :=
                  Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                    fun j _ => Finset.sum_le_sum fun i _ =>
                      pow_le_pow_left₀ (norm_nonneg _) (hA_entry_bd i j) 2
              _ = (((n + 1 : ℕ) : ℝ) * B₀ ^ 2) ^ (n + 1) := by
                  simp [Finset.sum_const, Finset.prod_const, nsmul_eq_mul]
              _ = (B₀ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) ^ 2 := by
                  have hB_pow : (B₀ ^ 2) ^ (n + 1) = (B₀ ^ (n + 1)) ^ 2 := by
                    rw [← pow_mul, ← pow_mul, mul_comm 2 (n + 1)]
                  have hN_pow : (((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) ^ 2 =
                      ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
                    rw [← Real.rpow_natCast _ 2,
                      ← Real.rpow_mul (Nat.cast_nonneg (n + 1)),
                      show (((n + 1 : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) by
                        push_cast; ring,
                      Real.rpow_natCast]
                  rw [mul_pow, hB_pow, ← hN_pow, mul_pow, mul_comm]
          exact le_of_sq_le_sq hsq (by positivity)
        -- Exact algebraic link between `A.det` and the core integrand product
        have hcore_eq : s ^ (n ^ 2 - 1) * (∏ k : Fin n, yt k) *
            (∏ p ∈ P_lt,
              (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) /
                (1 - y p.1 * y p.2) ^ 2) =
            s⁻¹ * (∏ k : Fin n, u k ^ 2)⁻¹ * A.det := by
          have hd_prod : ∏ k : Fin n, d k ^ 2 =
              (∏ k : Fin n, u k ^ 2) * s ^ n * (∏ k : Fin n, yt k) := by
            have h1 : ∀ k : Fin n, d k ^ 2 = u k ^ 2 * (s * yt k) := fun k => by
              dsimp only [d]; rw [mul_pow, hv_sq k]; rfl
            simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin]
            ring
          have hH_prod : ∏ p ∈ P_lt, H p.1 p.2 ^ 2 =
              (s ^ 2) ^ P_lt.card *
                ∏ p ∈ P_lt,
                  (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) /
                    (1 - y p.1 * y p.2) ^ 2 := by
            rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun p hp => ?_
            have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            rw [hH_formula p.1 p.2 hp_lt.ne, div_pow]
            have hnum_sq : (2 * v p.1 * v p.2 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ)) ^ 2 =
                s ^ 2 * (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) := by
              calc (2 * v p.1 * v p.2 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ)) ^ 2
                  = 4 * (v p.1 ^ 2) * (v p.2 ^ 2) * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 := by ring
                _ = s ^ 2 * (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) := by
                    rw [hv_sq p.1, hv_sq p.2]; dsimp only [y, isingDiskY]; ring
            rw [hnum_sq, mul_div_assoc]
          have hs_exp : s⁻¹ * s ^ n * (s ^ 2) ^ P_lt.card = s ^ (n ^ 2 - 1) := by
            rw [← pow_mul, mul_assoc, ← pow_add]
            have hn2 : n + 2 * P_lt.card = (n ^ 2 - 1) + 1 := by omega
            rw [hn2, pow_succ', inv_mul_cancel_left₀ hs0]
          have hu_prod_ne : (∏ k : Fin n, u k ^ 2) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero 2 (hu_ne k)
          dsimp only [A]
          rw [hdet_id, hd_prod, hH_prod]
          calc s ^ (n ^ 2 - 1) * (∏ k : Fin n, yt k) * (∏ p ∈ P_lt, _)
              = (s⁻¹ * s ^ n * (s ^ 2) ^ P_lt.card) * (∏ k : Fin n, yt k) * (∏ p ∈ P_lt, _) := by
                  rw [hs_exp]
            _ = s⁻¹ * ((∏ k : Fin n, u k ^ 2)⁻¹ * (∏ k : Fin n, u k ^ 2)) *
                  (s ^ n * (∏ k : Fin n, yt k) * ((s ^ 2) ^ P_lt.card * (∏ p ∈ P_lt, _))) := by
                  rw [inv_mul_cancel₀ hu_prod_ne]; ring
            _ = s⁻¹ * (∏ k : Fin n, u k ^ 2)⁻¹ *
                  (((∏ k : Fin n, u k ^ 2) * s ^ n * (∏ k : Fin n, yt k)) *
                    ((s ^ 2) ^ P_lt.card * (∏ p ∈ P_lt, _))) := by ring
        rw [hcore_eq, norm_mul, norm_mul, norm_inv, norm_inv]
        have hu_prod_norm : ‖∏ k : Fin n, u k ^ 2‖ = 1 := by
          rw [norm_prod]; simp [norm_pow, hu_norm]
        rw [hu_prod_norm, inv_one, mul_one]
        calc ‖s‖⁻¹ * ‖A.det‖
            ≤ 3 * (B₀ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) :=
              mul_le_mul (by rwa [← norm_inv]) hdet_bd (norm_nonneg _) (by norm_num)
          _ = (3 * B₀) * B₀ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
              rw [pow_succ]; ring
    -- Assemble all 5 factors of `hint_factor`
    rw [hint_factor, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, h2pi_norm, hfac_norm]
    have hpref_div : ‖isingFourthRootPrefactor s‖ / (n.factorial : ℝ) ≤
        M_pref / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right (hM_pref_bd s hs_cl) hfac_pos.le
    calc (‖isingFourthRootPrefactor s‖ / (n.factorial : ℝ)) *
          ((2 * Real.pi) ^ (-(n - 1 : ℕ) : ℤ)) *
          ‖(1 + Y) / (1 - Y)‖ *
          ‖∏ k : Fin n, (2 : ℂ) / (1 - y k ^ 2)‖ *
          ‖s ^ (n ^ 2 - 1) * (∏ k : Fin n, yt k) * ∏ p ∈ P_lt, _‖
        ≤ (M_pref / (n.factorial : ℝ)) *
            ((2 * Real.pi) ^ (-(n - 1 : ℕ) : ℤ)) *
            (2 / (1 - r)) *
            (B₀ ^ n) *
            ((3 * B₀) * B₀ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
          refine mul_le_mul ?_ hcore_bd (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ hprod_2 (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ hcot_bd (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hpref_div (by positivity)
      _ = ((2 * Real.pi) ^ (-(n - 1 : ℕ) : ℤ)) *
            (C_r * B_r ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) := by
          dsimp only [C_r, B_r]; rw [sq, mul_pow]; ring
  -- Integrate `hint_bd` over `angleCube (n - 1)` (`volume.real = (2 * π) ^ (n - 1)`)
  have hvol_real : (volume : Measure (Fin (n - 1) → ℝ)).real (angleCube (n - 1)) =
      (2 * Real.pi) ^ (n - 1) := by
    rw [Measure.real, show angleCube (n - 1) = Set.univ.pi (fun _ => Icc (-Real.pi) Real.pi) from rfl,
      MeasureTheory.volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hmeas : MeasurableSet (angleCube (n - 1)) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  unfold isingDiskSectorIntegral
  calc ‖∫ w : Fin (n - 1) → ℝ in angleCube (n - 1), isingDiskIntegrand n s w‖
      ≤ (((2 * Real.pi) ^ (-(n - 1 : ℕ) : ℤ)) *
          (C_r * B_r ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ))) *
          (volume : Measure (Fin (n - 1) → ℝ)).real (angleCube (n - 1)) :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const
          (by rw [show angleCube (n - 1) = Set.univ.pi (fun _ => Icc (-Real.pi) Real.pi) from rfl,
              MeasureTheory.volume_pi, Measure.pi_pi]; simp [Real.volume_Icc])
          fun w hw => hint_bd w hw
    _ = C_r * B_r ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ) := by
        rw [hvol_real, _root_.zpow_neg, zpow_natCast]
        have h2pi_ne : (2 * Real.pi) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by positivity)
        field_simp [h2pi_ne]

/-- **Summability of `isingSusceptibilityX` on Every Subdisk `Metric.closedBall 0 r` (`0 < r < 1`):** -/
public theorem summable_isingDiskSectorIntegral_on_closedBall {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ u : {n : ℕ // Odd n} → ℝ, Summable u ∧
      ∀ (n : {n : ℕ // Odd n}), ∀ s ∈ Metric.closedBall (0 : ℂ) r,
        ‖isingDiskSectorIntegral n.1 s‖ ≤ u n := by
  obtain ⟨C_r, B_r, _, hBr_nn, hbd⟩ := norm_isingDiskSectorIntegral_le_on_closedBall hr0 hr1
  let u_nat : ℕ → ℝ := fun m =>
    C_r * (B_r ^ m * ((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * ((m + 1 : ℕ) : ℝ) ^ 0 /
      (m.factorial : ℝ))
  have hu_nat_sum : Summable u_nat :=
    (summable_hadamard_over_factorial hBr_nn 0).mul_left C_r
  refine ⟨fun n => u_nat n.1, hu_nat_sum.comp_injective Subtype.val_injective, ?_⟩
  intro n s hs
  dsimp only [u_nat]
  rw [pow_zero, mul_one, ← mul_div_assoc, ← mul_assoc]
  exact hbd n.1 n.2 s hs

/-- **MAIN INTERFACE-2 THEOREM — Unconditional Global Open-Disk Holomorphicity of `isingSusceptibilityX`:**
`isingSusceptibilityX` is complex-differentiable throughout the entire open unit disk
`Metric.ball (0 : ℂ) 1` (including `s = 0`), completely eliminating the abstract `{X}` and `hX_disk`
hypotheses! -/
public theorem differentiableOn_isingSusceptibilityX :
    DifferentiableOn ℂ isingSusceptibilityX (Metric.ball (0 : ℂ) 1) := by
  intro s₀ hs₀
  have hs₀_lt : ‖s₀‖ < 1 := mem_ball_zero_iff.mp hs₀
  let r : ℝ := (‖s₀‖ + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith only [norm_nonneg s₀]
  have hr1 : r < 1 := by dsimp only [r]; linarith only [hs₀_lt]
  have hs₀_in : s₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]; dsimp only [r]; linarith only [hs₀_lt]
  obtain ⟨u, hu_sum, hu_bd⟩ := summable_isingDiskSectorIntegral_on_closedBall hr0 hr1
  have hdiff_r : DifferentiableOn ℂ isingSusceptibilityX (Metric.ball (0 : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum
      (fun n => (differentiableOn_isingDiskSectorIntegral n.2.pos).mono
        (Metric.ball_subset_ball hr1.le))
      Metric.isOpen_ball
      (fun n w hw => hu_bd n w (Metric.ball_subset_closedBall hw))
  exact (hdiff_r.differentiableAt (Metric.isOpen_ball.mem_nhds hs₀_in)).differentiableWithinAt

/-! ## Section 3: Schwarz Real-Symmetry, `s = 0` Check, Upper-Disk Sector Agreement & Capstone -/

public lemma isingDiskYTilde_conj {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    isingDiskYTilde c (starRingEnd ℂ s) = starRingEnd ℂ (isingDiskYTilde c s) := by
  have hs_c : ‖starRingEnd ℂ s‖ < 1 := by simpa using hs
  have hA : isingDiskDenomA c (starRingEnd ℂ s) = starRingEnd ℂ (isingDiskDenomA c s) := by
    unfold isingDiskDenomA; simp
  have hμ : isingDiskMu c (starRingEnd ℂ s) = starRingEnd ℂ (isingDiskMu c s) := by
    unfold isingDiskMu; rw [hA, map_div₀]
  have harg : 1 - isingDiskMu c (starRingEnd ℂ s) ^ 2 =
      starRingEnd ℂ (1 - isingDiskMu c s ^ 2) := by
    rw [hμ]; simp
  have hslit := one_sub_isingDiskMu_sq_mem_slitPlane hc hs
  have hlog : Complex.log (1 - isingDiskMu c (starRingEnd ℂ s) ^ 2) =
      starRingEnd ℂ (Complex.log (1 - isingDiskMu c s ^ 2)) := by
    rw [harg, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hslit)]
  have hσ : isingDiskSigma c (starRingEnd ℂ s) = starRingEnd ℂ (isingDiskSigma c s) := by
    unfold isingDiskSigma
    rw [hlog, ← Complex.exp_conj]
    congr 1; rw [map_div₀, map_ofNat]
  unfold isingDiskYTilde
  rw [hA, hσ]
  simp

public lemma isingDiskY_conj {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    isingDiskY c (starRingEnd ℂ s) = starRingEnd ℂ (isingDiskY c s) := by
  unfold isingDiskY; rw [isingDiskYTilde_conj hc hs, map_mul]

public lemma isingFourthRootPrefactor_conj {s : ℂ} (hs : ‖s‖ < 1) :
    isingFourthRootPrefactor (starRingEnd ℂ s) = starRingEnd ℂ (isingFourthRootPrefactor s) := by
  have hs_c : ‖starRingEnd ℂ s‖ < 1 := by simpa using hs
  have hslit_c := one_sub_pow4_mem_slitPlane_of_norm_lt_one hs_c
  unfold isingFourthRootPrefactor
  have h4 : ((1 / 4 : ℝ) : ℂ) = starRingEnd ℂ ((1 / 4 : ℝ) : ℂ) :=
    (Complex.conj_ofReal (1 / 4 : ℝ)).symm
  conv_lhs => rw [h4]
  rw [Complex.cpow_conj _ _ (Complex.slitPlane_arg_ne_pi hslit_c)]
  have hc1 : starRingEnd ℂ (1 - (starRingEnd ℂ s) ^ 4) = 1 - s ^ 4 := by
    rw [map_sub, map_one, map_pow, starRingEnd_self_apply]
  rw [hc1]

public theorem isingSusceptibilityX_conj {s : ℂ} (hs : ‖s‖ < 1) :
    isingSusceptibilityX (starRingEnd ℂ s) = starRingEnd ℂ (isingSusceptibilityX s) := by
  have hsec_conj : ∀ n : {n : ℕ // Odd n},
      isingDiskSectorIntegral n.1 (starRingEnd ℂ s) =
        starRingEnd ℂ (isingDiskSectorIntegral n.1 s) := by
    intro n
    have hint_conj : ∀ w : Fin (n.1 - 1) → ℝ,
        isingDiskIntegrand n.1 (starRingEnd ℂ s) w =
          starRingEnd ℂ (isingDiskIntegrand n.1 s w) := by
      intro w
      unfold isingDiskIntegrand
      simp only [isingFourthRootPrefactor_conj hs, isingDiskYTilde_conj (Real.abs_cos_le_one _) hs,
        isingDiskY_conj (Real.abs_cos_le_one _) hs, map_mul, map_div₀, map_add, map_sub, map_one,
        map_pow, map_zpow₀, map_prod, map_natCast, map_ofNat, Complex.conj_ofReal]
    unfold isingDiskSectorIntegral
    simp_rw [hint_conj]
    exact integral_conj
  unfold isingSusceptibilityX
  simp_rw [hsec_conj]
  exact (ContinuousLinearEquiv.map_tsum Complex.conjCLE).symm

/-- **Unconditional Real-Valuedness of `isingSusceptibilityX` on `(-1, 1)` (Discharging `hX_real`!):** -/
public theorem isingSusceptibilityX_im_eq_zero_of_Ioo {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    (isingSusceptibilityX (s : ℂ)).im = 0 := by
  have hs_norm : ‖(s : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hs
  have hconj := isingSusceptibilityX_conj hs_norm
  rw [Complex.conj_ofReal] at hconj
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  linarith only [him]

/-- **Exact Infinite-Temperature Normalization `isingSusceptibilityX 0 = 1`:** -/
public theorem isingSusceptibilityX_zero : isingSusceptibilityX 0 = 1 := by
  have hsec1 : isingDiskSectorIntegral 1 0 = 1 := by
    have hcube0 : angleCube (1 - 1) = (Set.univ : Set (Fin 0 → ℝ)) := by
      ext w; simp [angleCube]
    have hvol0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp,
        MeasureTheory.volume_pi, Measure.pi_pi]
      simp
    have hvol0_r : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      simp [Measure.real, hvol0]
    have hconst : ∀ w : Fin 0 → ℝ, isingDiskIntegrand 1 0 w = 1 := by
      intro w
      unfold isingDiskIntegrand isingFourthRootPrefactor
      have hemp : (Finset.univ.filter (fun p : Fin 1 × Fin 1 => p.1 < p.2)) = ∅ := by
        ext ⟨a, b⟩; fin_cases a; fin_cases b; simp
      rw [hemp]
      simp [isingDiskYTilde_zero, isingDiskY_zero]
    unfold isingDiskSectorIntegral
    rw [hcube0]
    simp_rw [hconst]
    rw [MeasureTheory.setIntegral_const, hvol0_r, one_smul]
  have hsec_gt1 : ∀ n : {n : ℕ // Odd n}, n ≠ ⟨1, odd_one⟩ →
      isingDiskSectorIntegral n.1 0 = 0 := by
    intro n hn_ne
    have hn_gt1 : 1 < n.1 := by
      have hpos := n.2.pos
      have hne1 : n.1 ≠ 1 := fun h => hn_ne (Subtype.ext h)
      omega
    have hsq_gt1 : 1 < n.1 ^ 2 := by nlinarith only [hn_gt1]
    have hpow0 : (0 : ℂ) ^ (n.1 ^ 2 - 1) = 0 :=
      zero_pow (by omega)
    unfold isingDiskSectorIntegral isingDiskIntegrand
    simp [hpow0]
  unfold isingSusceptibilityX
  rw [tsum_eq_single ⟨1, odd_one⟩ hsec_gt1]
  exact hsec1

/-- **Exact Identification `isingDiskY (cos w) s = exp(-isingDisp s w)` on the Entire Upper Half-Disk
`{‖s‖ < 1 ∧ 0 < s.im}` AND on the Positive Real Segment `(0, 1)`:** -/
public theorem isingDiskY_eq_exp_neg_isingDisp (w : ℝ) {s : ℂ} (hs1 : ‖s‖ < 1)
    (hdom : 0 < s.im ∨ (0 < s.re ∧ s.im = 0)) :
    isingDiskY (Real.cos w) s = Complex.exp (-isingDisp s (w : ℂ)) := by
  have hs0 : s ≠ 0 := by
    rcases hdom with him | ⟨hre, _⟩
    · intro h0; rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him
    · intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  set ζ : ℂ := s + s⁻¹ - Complex.cos (w : ℂ)
  have hζ_slit_and_re : ζ ∈ isingSlitDomain ∧ 0 < (isingGamma ζ).re := by
    rcases hdom with him_pos | ⟨hre_pos, him0⟩
    · have hN_eq : Complex.normSq s = ‖s‖ ^ 2 := Complex.normSq_eq_norm_sq s
      have hN_pos : 0 < Complex.normSq s := by
        rw [hN_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hs0)
      have hN_lt1 : Complex.normSq s < 1 := by
        rw [hN_eq]; simpa using pow_lt_one₀ (norm_nonneg s) hs1 two_ne_zero
      have hζ_im_neg : ζ.im < 0 := by
        dsimp only [ζ]
        rw [ ← Complex.ofReal_cos, Complex.sub_im, Complex.add_im, Complex.inv_im,
          Complex.ofReal_im, sub_zero]
        have hrew : s.im + -s.im / Complex.normSq s =
            s.im * (Complex.normSq s - 1) / Complex.normSq s := by
          field_simp [hN_pos.ne']; ring
        rw [hrew]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg him_pos (sub_neg.mpr hN_lt1)) hN_pos
      have hζ_slit : ζ ∈ isingSlitDomain :=
        ⟨Or.inr (by simp [hζ_im_neg.ne]),
          Or.inl (by simp; linarith only [hζ_im_neg])⟩
      exact ⟨hζ_slit, (isingGamma_re_pos_and_sinh_lb_of_im_neg hζ_slit hζ_im_neg).1⟩
    · have hs_eq : s = (s.re : ℂ) := Complex.ext rfl him0
      set x : ℝ := s.re
      have hx_pos : 0 < x := hre_pos
      have hx_lt1 : x < 1 := by
        have h1 : |x| < 1 := by simpa [hs_eq, Complex.norm_real] using hs1
        exact (abs_lt.mp h1).2
      have hx_gt2 : 2 < x + x⁻¹ := by
        have hsq : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx_lt1.ne')
        have hmul : 2 * x < x ^ 2 + 1 := by nlinarith only [hsq]
        have hdiv : 2 < (x ^ 2 + 1) / x := (lt_div_iff₀ hx_pos).mpr hmul
        convert hdiv using 1
        field_simp [hx_pos.ne']
      have hreal_gt1 : 1 < x + x⁻¹ - Real.cos w := by
        linarith only [hx_gt2, Real.cos_le_one w]
      have hζ_real : ζ = ((x + x⁻¹ - Real.cos w : ℝ) : ℂ) := by
        dsimp only [ζ]
        rw [hs_eq, ← Complex.ofReal_cos]
        push_cast; rfl
      have hζ_slit : ζ ∈ isingSlitDomain := by
        rw [hζ_real]
        refine ⟨Or.inl ?_, Or.inr ?_⟩
        · rw [Complex.add_re, Complex.ofReal_re, Complex.one_re]; linarith only [hreal_gt1]
        · rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
          linarith only [hreal_gt1]
      refine ⟨hζ_slit, ?_⟩
      rw [hζ_real]
      exact (isingGamma_of_real_gt_one hreal_gt1).2
  set y : ℂ := isingDiskY (Real.cos w) s
  set y₀ : ℂ := Complex.exp (-isingDisp s (w : ℂ))
  have hy_lt1 : ‖y‖ < 1 := norm_isingDiskY_lt_one (Real.abs_cos_le_one w) hs1
  have hy_ne : y ≠ 0 :=
    mul_ne_zero hs0 (isingDiskYTilde_ne_zero (Real.abs_cos_le_one w) hs1)
  have hy₀_lt1 : ‖y₀‖ < 1 := by
    dsimp only [y₀, isingDisp]
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hζ_slit_and_re.2)
  have hy₀_ne : y₀ ≠ 0 := Complex.exp_ne_zero _
  have hy_quad : y + y⁻¹ = 2 * ζ := by
    dsimp only [y, ζ]
    rw [← Complex.ofReal_cos]
    exact isingDiskY_add_inv (Real.abs_cos_le_one w) hs0 hs1
  have hy₀_quad : y₀ + y₀⁻¹ = 2 * ζ := by
    dsimp only [y₀, isingDisp]
    change Complex.exp (-isingGamma ζ) + (Complex.exp (-isingGamma ζ))⁻¹ = 2 * ζ
    rw [← Complex.exp_neg, neg_neg]
    conv_rhs => rw [← cosh_isingGamma hζ_slit_and_re.1]
    rw [Complex.cosh]; ring
  have hsub : (y + y⁻¹) - (y₀ + y₀⁻¹) = 0 := by rw [hy_quad, hy₀_quad, sub_self]
  have hfac : (y - y₀) * (y * y₀ - 1) / (y * y₀) = 0 := by
    have hrew : (y + y⁻¹) - (y₀ + y₀⁻¹) = (y - y₀) * (y * y₀ - 1) / (y * y₀) := by
      field_simp [hy_ne, hy₀_ne]; ring
    rwa [← hrew]
  have hnum0 : (y - y₀) * (y * y₀ - 1) = 0 :=
    (div_eq_zero_iff.mp hfac).resolve_right (mul_ne_zero hy_ne hy₀_ne)
  have hprod_ne1 : y * y₀ - 1 ≠ 0 := by
    intro h1
    have hnorm1 : ‖y * y₀‖ = 1 := by rw [sub_eq_zero.mp h1, norm_one]
    have hnorm_lt1 : ‖y * y₀‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg y) hy₀_lt1.le).trans_lt hy_lt1
    linarith only [hnorm1, hnorm_lt1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hnum0).resolve_right hprod_ne1)

/-- **Exact Sector-Integral Equivalence (`isingDiskSectorIntegral n s = isingConstrainedSectorIntegral n s`)
Across the Entire Upper Half-Disk `{‖s‖ < 1 ∧ 0 < s.im}` (Covering Both Q1 and Q2!) and `(0, 1)`:** -/
public theorem isingDiskSectorIntegral_eq_isingConstrainedSectorIntegral
    {n : ℕ} (hn1 : 1 ≤ n) {s : ℂ} (hs1 : ‖s‖ < 1)
    (hdom : 0 < s.im ∨ (0 < s.re ∧ s.im = 0)) :
    isingDiskSectorIntegral n s = isingConstrainedSectorIntegral n s := by
  have hs0 : s ≠ 0 := by
    rcases hdom with him | ⟨hre, _⟩
    · intro h0; rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him
    · intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  unfold isingDiskSectorIntegral isingConstrainedSectorIntegral
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun w _ => ?_
  unfold isingDiskIntegrand isingConstrainedIntegrand
  let Z : Fin n → ℝ := liftTorus n w
  let ZC : Fin n → ℂ := liftTorusC n (fun a => (w a : ℂ))
  have hZC_eq : ∀ k : Fin n, ZC k = (Z k : ℂ) := fun k => by
    dsimp only [ZC, Z]; unfold liftTorusC liftTorus
    split_ifs <;> push_cast <;> rfl
  let Γ : Fin n → ℂ := fun k => isingDisp s (ZC k)
  let L : ℂ := ∑ k : Fin n, Γ k
  let yt : Fin n → ℂ := fun k => isingDiskYTilde (Real.cos (Z k)) s
  let y : Fin n → ℂ := fun k => isingDiskY (Real.cos (Z k)) s
  let Y : ℂ := ∏ k : Fin n, y k
  let P_lt := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  have hy_exp : ∀ k : Fin n, y k = Complex.exp (-Γ k) := fun k => by
    dsimp only [y, Γ]; rw [hZC_eq k]; exact isingDiskY_eq_exp_neg_isingDisp (Z k) hs1 hdom
  have hY_exp : Y = Complex.exp (-L) := by
    dsimp only [Y, L]
    simp_rw [hy_exp, ← Complex.exp_sum, Finset.sum_neg_distrib]
  have hcot_eq : (1 + Y) / (1 - Y) = Complex.cosh (L / 2) / Complex.sinh (L / 2) := by
    have hexp_half : Complex.exp (L / 2) ≠ 0 := Complex.exp_ne_zero _
    have hnum : (1 + Complex.exp (-L)) * Complex.exp (L / 2) =
        Complex.exp (L / 2) + Complex.exp (-(L / 2)) := by
      rw [add_mul, one_mul, ← Complex.exp_add]
      have : -L + L / 2 = -(L / 2) := by ring
      rw [this]
    have hden : (1 - Complex.exp (-L)) * Complex.exp (L / 2) =
        Complex.exp (L / 2) - Complex.exp (-(L / 2)) := by
      rw [sub_mul, one_mul, ← Complex.exp_add]
      have : -L + L / 2 = -(L / 2) := by ring
      rw [this]
    rw [hY_exp, Complex.cosh, Complex.sinh, div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0),
      ← mul_div_mul_right (1 + Complex.exp (-L)) (1 - Complex.exp (-L)) hexp_half, hnum, hden]
  have hsinh_k : ∀ k : Fin n, s * ((2 * yt k) / (1 - y k ^ 2)) = (Complex.sinh (Γ k))⁻¹ := fun k => by
    have hs_yt : s * (2 * yt k) = 2 * y k := by dsimp only [y, isingDiskY]; ring
    rw [← mul_div_assoc, hs_yt, hy_exp k, Complex.sinh, inv_div]
    have hexp_k : Complex.exp (Γ k) ≠ 0 := Complex.exp_ne_zero _
    have hnum : 2 * Complex.exp (-Γ k) * Complex.exp (Γ k) = 2 := by
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hden : (1 - Complex.exp (-Γ k) ^ 2) * Complex.exp (Γ k) =
        Complex.exp (Γ k) - Complex.exp (-Γ k) := by
      rw [sub_mul, one_mul, sq, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
        mul_one]
    rw [← mul_div_mul_right (2 * Complex.exp (-Γ k)) (1 - Complex.exp (-Γ k) ^ 2) hexp_k,
      hnum, hden]
  have hpair_eq : ∀ p ∈ P_lt,
      s ^ 2 * ((4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) /
        (1 - y p.1 * y p.2) ^ 2) =
      isingPairKernel (ZC p.1) (ZC p.2) (Γ p.1) (Γ p.2) ^ 2 := by
    intro p _
    have hs2_yt : s ^ 2 * (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) =
        4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * (y p.1 * y p.2) := by
      dsimp only [y, isingDiskY]; ring
    rw [← mul_div_assoc, hs2_yt, hy_exp p.1, hy_exp p.2, ← Complex.exp_add]
    unfold isingPairKernel
    rw [hZC_eq p.1, hZC_eq p.2]
    have hsin_c : Complex.sin (((Z p.1 : ℂ) - (Z p.2 : ℂ)) / 2) =
        (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) := by
      rw [Complex.ofReal_sin]; congr 1; push_cast; ring
    rw [hsin_c, div_pow, Complex.sinh, div_pow]
    set a : ℂ := (Γ p.1 + Γ p.2) / 2
    have ha2 : -Γ p.1 + -Γ p.2 = -(2 * a) := by dsimp only [a]; ring
    rw [ha2]
    have hexp_a : Complex.exp a ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero a)
    have h1 : Complex.exp (-(2 * a)) * Complex.exp a ^ 2 = 1 := by
      rw [sq, ← Complex.exp_add, ← Complex.exp_add,
        show -(2 * a) + (a + a) = 0 by ring, Complex.exp_zero]
    have h2 : (1 - Complex.exp (-(2 * a))) * Complex.exp a =
        Complex.exp a - Complex.exp (-a) := by
      rw [sub_mul, one_mul, ← Complex.exp_add, show -(2 * a) + a = -a by ring]
    have hden_mul : (1 - Complex.exp (-(2 * a))) ^ 2 * Complex.exp a ^ 2 =
        (Complex.exp a - Complex.exp (-a)) ^ 2 := by
      rw [← mul_pow, h2]
    rw [div_div_eq_mul_div, ← mul_div_mul_right
      (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * Complex.exp (-(2 * a)))
      ((1 - Complex.exp (-(2 * a))) ^ 2) hexp_a,
      mul_assoc (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2), h1, mul_one, hden_mul]
    norm_num [mul_comm]
  have hcard_pairs : 2 * P_lt.card + n = n ^ 2 := card_strictPairs_fin n
  have hs_pref : isingFourthRootPrefactor s * s ^ (n ^ 2 - 1) =
      isingPrefactorAt s * s ^ n * (s ^ 2) ^ P_lt.card := by
    have hs_pow : s ^ n * (s ^ 2) ^ P_lt.card = s ^ (n ^ 2 - 1) * s := by
      rw [← pow_mul, ← pow_add, ← pow_succ, show n + 2 * P_lt.card = (n ^ 2 - 1) + 1 by omega]
    unfold isingPrefactorAt isingFourthRootPrefactor
    rw [mul_assoc, hs_pow]
    field_simp [hs0]
  have hprod1_eq : s ^ n * (∏ k : Fin n, (2 * yt k) / (1 - y k ^ 2)) =
      ∏ k : Fin n, (Complex.sinh (Γ k))⁻¹ := by
    have hsn : s ^ n = ∏ _k : Fin n, s := by simp
    rw [hsn, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hsinh_k k
  have hprod2_eq : (s ^ 2) ^ P_lt.card *
      (∏ p ∈ P_lt, (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) /
        (1 - y p.1 * y p.2) ^ 2) =
      ∏ p ∈ P_lt, isingPairKernel (ZC p.1) (ZC p.2) (Γ p.1) (Γ p.2) ^ 2 := by
    have hsP : (s ^ 2) ^ P_lt.card = ∏ _p ∈ P_lt, s ^ 2 := by simp
    rw [hsP, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => hpair_eq p hp
  change ((isingFourthRootPrefactor s * s ^ (n ^ 2 - 1)) / (n.factorial : ℂ)) *
      ((2 * Real.pi : ℂ) ^ (-(n - 1 : ℕ) : ℤ)) *
      ((1 + Y) / (1 - Y)) *
      (∏ k : Fin n, (2 * yt k) / (1 - y k ^ 2)) *
      (∏ p ∈ P_lt, (4 * (Real.sin ((Z p.1 - Z p.2) / 2) : ℂ) ^ 2 * yt p.1 * yt p.2) /
        (1 - y p.1 * y p.2) ^ 2) =
    (isingPrefactorAt s / (n.factorial : ℂ)) *
      ((2 * Real.pi : ℂ) ^ (-(n - 1 : ℕ) : ℤ)) *
      (Complex.cosh (L / 2) / Complex.sinh (L / 2)) *
      (∏ k : Fin n, (Complex.sinh (Γ k))⁻¹) *
      (∏ p ∈ P_lt, isingPairKernel (ZC p.1) (ZC p.2) (Γ p.1) (Γ p.2) ^ 2)
  rw [hs_pref, hcot_eq, ← hprod1_eq, ← hprod2_eq]
  ring

/-- **Exact Sector-1 Closed Formula on `(0, 1)` (`isingDiskSectorIntegral 1 s = (1 - s^4)^(1/4) / (1 - s)^2`):** -/
public theorem isingDiskSectorIntegral_one_exact {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    isingDiskSectorIntegral 1 (s : ℂ) =
      (1 - (s : ℂ) ^ 4) ^ ((1 : ℂ) / 4) / (1 - (s : ℂ)) ^ 2 := by
  have hs_norm : ‖(s : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2
  rw [isingDiskSectorIntegral_eq_isingConstrainedSectorIntegral le_rfl hs_norm
    (Or.inr ⟨by simpa using hs.1, Complex.ofReal_im s⟩)]
  exact witness_sector1_exact_formula hs

/-- **Exact Odd-Cutoff `tsum` Splitting of `isingSusceptibilityX` on the Upper Half-Disk:**
Splits `isingSusceptibilityX s` at ANY odd cutoff `m` into the finite constrained sum
`∑_{1 ≤ n < m, n odd} isingConstrainedSectorIntegral n s` plus the tail `m ≤ n`. -/
public theorem isingSusceptibilityX_split_at_odd_cutoff (m : ℕ) {s : ℂ} (hs1 : ‖s‖ < 1)
    (hdom : 0 < s.im ∨ (0 < s.re ∧ s.im = 0)) :
    isingSusceptibilityX s =
      (∑ n ∈ (Finset.Ico 1 m).filter Odd, isingConstrainedSectorIntegral n s) +
        ∑' n : {n : ℕ // m ≤ n ∧ Odd n}, isingConstrainedSectorIntegral n.1 s := by
  let F : {n : ℕ // Odd n} → ℂ := fun n => isingDiskSectorIntegral n.1 s
  let r : ℝ := (‖s‖ + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith only [norm_nonneg s]
  have hr1 : r < 1 := by dsimp only [r]; linarith only [hs1]
  have hs_cl : s ∈ Metric.closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff]; dsimp only [r]; linarith only [hs1]
  obtain ⟨u, hu_sum, hu_bd⟩ := summable_isingDiskSectorIntegral_on_closedBall hr0 hr1
  let F_lo : {n : ℕ // Odd n} → ℂ := fun n => if n.1 < m then F n else 0
  let F_hi : {n : ℕ // Odd n} → ℂ := fun n => if m ≤ n.1 then F n else 0
  have hF_split : ∀ n, F n = F_lo n + F_hi n := fun n => by
    dsimp only [F_lo, F_hi]
    rcases lt_or_ge n.1 m with hlt | hge
    · have hnot : ¬ (m ≤ n.1) := not_le.mpr hlt
      simp [hlt, hnot]
    · have hnot : ¬ (n.1 < m) := not_lt.mpr hge
      simp [hge, hnot]
  let f_lo : {k : ℕ // k ∈ (Finset.Ico 1 m).filter Odd} → {n : ℕ // Odd n} :=
    fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
  let S_fin : Finset {n : ℕ // Odd n} := ((Finset.Ico 1 m).filter Odd).attach.image f_lo
  have hmem_S : ∀ n : {n : ℕ // Odd n}, n ∈ S_fin ↔ n.1 < m := fun n => by
    simp only [S_fin, f_lo, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨x, hx⟩
      have hmem := (Finset.mem_Ico.mp (Finset.mem_filter.mp x.2).1).2
      have hx1 : x.1 = n.1 := congrArg (fun z : {n : ℕ // Odd n} => z.1) hx
      rw [← hx1]; exact hmem
    · intro hlt
      refine ⟨⟨n.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨n.2.pos, hlt⟩, n.2⟩⟩, ?_⟩
      ext; rfl
  have hFlo_zero : ∀ n ∉ S_fin, F_lo n = 0 := fun n hn => by
    rw [hmem_S] at hn; simp [F_lo, hn]
  have hFlo_sum : Summable F_lo := summable_of_ne_finset_zero hFlo_zero
  have hFhi_sum : Summable F_hi :=
    Summable.of_norm_bounded hu_sum fun n => by
      dsimp only [F_hi]
      split_ifs
      · exact hu_bd n s hs_cl
      · rw [norm_zero]; exact (norm_nonneg (F n)).trans (hu_bd n s hs_cl)
  have htsum_lo : (∑' n, F_lo n) =
      ∑ n ∈ (Finset.Ico 1 m).filter Odd, isingConstrainedSectorIntegral n s := by
    rw [tsum_eq_sum hFlo_zero]
    refine Finset.sum_bij (fun (b : {n : ℕ // Odd n}) _ => b.1) ?_ ?_ ?_ ?_
    · intro b hb
      rw [hmem_S] at hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨b.2.pos, hb⟩, b.2⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro k hk
      exact ⟨⟨k, (Finset.mem_filter.mp hk).2⟩,
        (hmem_S _).mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2, rfl⟩
    · intro b hb
      rw [hmem_S] at hb
      change (if b.1 < m then isingDiskSectorIntegral b.1 s else 0) =
        isingConstrainedSectorIntegral b.1 s
      simp only [hb, ↓reduceIte]
      exact isingDiskSectorIntegral_eq_isingConstrainedSectorIntegral b.2.pos hs1 hdom
  let emb : {n : ℕ // m ≤ n ∧ Odd n} → {n : ℕ // Odd n} := fun x => ⟨x.1, x.2.2⟩
  have hemb_inj : Function.Injective emb :=
    fun a b h => Subtype.ext (congrArg (fun z : {n : ℕ // Odd n} => z.1) h)
  have htsum_hi : (∑' n, F_hi n) =
      ∑' x : {n : ℕ // m ≤ n ∧ Odd n}, isingConstrainedSectorIntegral x.1 s := by
    have hsupp : Function.support F_hi ⊆ Set.range emb := by
      intro n hn
      rw [Function.mem_support] at hn
      have hge : m ≤ n.1 := by
        by_contra hlt
        exact hn (by change (if m ≤ n.1 then F n else 0) = 0; simp only [hlt, ↓reduceIte])
      exact ⟨⟨n.1, hge, n.2⟩, rfl⟩
    rw [← hemb_inj.tsum_eq hsupp]
    refine tsum_congr fun x => ?_
    change (if m ≤ x.1 then isingDiskSectorIntegral x.1 s else 0) =
      isingConstrainedSectorIntegral x.1 s
    simp only [x.2.1, ↓reduceIte]
    exact isingDiskSectorIntegral_eq_isingConstrainedSectorIntegral x.2.2.pos hs1 hdom
  unfold isingSusceptibilityX
  change (∑' n, F n) = _
  simp_rw [hF_split]
  rw [hFlo_sum.tsum_add hFhi_sum, htsum_lo, htsum_hi]

/-- **CONCRETE `isingSusceptibilityX` FULL UNIT-CIRCLE & `F_DA` CAPSTONE (`Interface 1 + Interface 2 CLOSED`):**
Eliminates `{X}`, `hX_disk`, `hX_real`, AND `tsum` splitting completely! Given ONLY the single
termwise Fourier/Poisson lattice-sum identity (`Interface 3`) equating each odd constrained sector
`isingConstrainedSectorIntegral n s` with `isingPrefactorAt s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n q s`
on the open upper half-disk `{‖s‖ < 1 ∧ 0 < s.im ∧ s.re ≠ 0}`, the concrete function
`isingSusceptibilityX` satisfies the COMPLETE 7-part Full Unit Circle `|s| = 1` Natural Boundary +
Universal `F_DA(D)` Differential Transcendence + Physical `χ_+(β)` Differential Transcendence theorem! -/
public theorem isingSusceptibilityX_full_circle_natural_boundary_and_fda_dtrans
    (h_sector_eq_lattice : ∀ (n : ℕ), Odd n → ∀ s : ℂ, ‖s‖ < 1 → 0 < s.im → s.re ≠ 0 →
      isingConstrainedSectorIntegral n s =
        isingPrefactorAt s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n q s) :
    -- (I) Complete Unit-Circle Natural Boundary (`|s| = 1`, all 4 quadrants + `±1, ±i`):
    (∀ ζ : ℂ, ‖ζ‖ = 1 → ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ ζ ∈ V ∧ DifferentiableOn ℂ G V ∧
        ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, isingSusceptibilityX z = G z) ∧
    -- (II.a) Schwarz Real-Symmetry on the entire open unit disk:
    (∀ s ∈ Metric.ball (0 : ℂ) 1,
      isingSusceptibilityX (starRingEnd ℂ s) = starRingEnd ℂ (isingSusceptibilityX s)) ∧
    -- (II.b) Cyclotomic odd-sector non-collision for all primes `p` and odd `n < p`:
    (∀ p : ℕ, Nat.Prime p → ∀ n, Odd n → n < p → ∀ j k m : ℤ, ¬ ((p : ℤ) ∣ j) →
      Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) + Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) ≠
        2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ))) ∧
    -- (II.c) Exact order-`(p^2 - 1)/2` prime-sector radial blowup across BOTH Q1 `(0, π/2)` AND Q2 `(π/2, π)`:
    (∀ (p : ℕ), Nat.Prime p → 5 ≤ p → ∀ (j : ℤ), ¬ ((p : ℤ) ∣ j) →
      (2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (0 : ℝ) (Real.pi / 2) ∨
        2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi) →
      let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
      let L_p : ℂ := ((((p ^ 2 - 3) / 2).factorial : ℂ) * isingSaddleAmplitude p j) /
        (-ζ) ^ ((p ^ 2 - 1) / 2)
      0 < ‖L_p‖ ∧
      Tendsto (fun ε : ℝ =>
          (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) isingSusceptibilityX (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 L_p)) ∧
    -- (III.a) Concrete differential transcendence of `isingSusceptibilityX` over `ℂ[s]` on `Metric.ball 0 1`:
    (∀ P : MvPolynomial (Option ℕ) ℂ, P ≠ 0 →
      ¬ ∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet isingSusceptibilityX s P = 0) ∧
    -- (III.b) Universal differential transcendence of `isingSusceptibilityX` over `ℂ(s)` AND ALL `F_DA(D)`:
    (∀ (D : OpenConnDomain) (hD_sub : D.carrier ⊆ Metric.ball (0 : ℂ) 1),
      (letI := meroFieldDifferential D;
        IsDTransOver (ratFuncField D)
          (toMeroField D isingSusceptibilityX (differentiableOn_isingSusceptibilityX.mono hD_sub))) ∧
      (letI := meroFieldDifferential D;
        IsDTransOver (dAlgField D)
          (toMeroField D isingSusceptibilityX (differentiableOn_isingSusceptibilityX.mono hD_sub)))) ∧
    -- (IV) Physical inverse-temperature susceptibility `χ_+(β) = β * isingSusceptibilityX (sinh(2 J β))`
    --      differential transcendence over `ℂ[β]`, `ℂ(β)`, and `F_DA(0, β_c)`:
    (∀ {J : ℝ} (hJ : 0 < J),
      let Iβ : OpenInterval := isingHighTempInterval hJ
      let χ_plus : ℝ → ℂ := fun β => (β : ℂ) * isingSusceptibilityX ((Real.sinh (2 * J * β) : ℝ) : ℂ)
      ∃ (hχ_an : AnalyticOnNhd ℝ χ_plus (Ioo Iβ.lo Iβ.hi)),
        (letI := intervalMeroDifferential Iβ;
          IsDTransOver (intervalRatFunc Iβ) (toIntervalMero Iβ χ_plus hχ_an)) ∧
        (letI := intervalMeroDifferential Iβ;
          IsDTransOver (intervalDAlgField Iβ) (toIntervalMero Iβ χ_plus hχ_an)) ∧
        ¬ SatisfiesAnalyticADEOn (Ioo Iβ.lo Iβ.hi) χ_plus) := by
  refine ising_full_circle_natural_boundary_and_fda_dtrans_of_upper_disk_expansion
    differentiableOn_isingSusceptibilityX
    (fun s hs => isingSusceptibilityX_im_eq_zero_of_Ioo ⟨by linarith only [hs.1], hs.2⟩)
    (fun m _ s hs1 him hre_ne => ?_)
  rw [isingSusceptibilityX_split_at_odd_cutoff m hs1 (Or.inl him)]
  congr 1
  exact tsum_congr fun n => h_sector_eq_lattice n.1 n.2.2 s hs1 him hre_ne

end IsingEndToEnd.DiskDefinition

end

