module

public import PakPrimes.IsingEndToEnd
public import PakPrimes.IsingMorseAndHomotopyBridges
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # Unconditional Bridge 2 Closer & Unified 2D Ising Susceptibility Capstone

Closes the final analytic bridge (**Bridge 2**: exact order-`(p^2 - 1) / 2` Morse saddle
blowup of the physical constrained `p`-particle Ising sector integral
`isingConstrainedSectorIntegral p`) 100% unconditionally for EVERY odd prime `p ≥ 5` and EVERY
primitive root `ζ = exp(2π i j / p)` on the open first-quadrant arc `(0, π/2)`, and wires all
three unconditionally discharged bridges (Bridge 1 = Proposition 2.1 physical tail `C^k`
continuation, Bridge 2 = prime-sector logarithmic saddle blowup, Bridge 3 = lower-sector
holomorphicity & graded finite-sector `C^k` arcs) into the unified top-level theorem
`ising_susceptibility_natural_boundary_and_dtrans_unconditional`.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero `@[extern]`.
-/

set_option maxHeartbeats 1600000

public section

namespace IsingEndToEnd.FullUnconditional

open scoped BigOperators Matrix ComplexOrder Interval Topology
open Complex Real Matrix Filter MeasureTheory Set IsingProp21 IsingEndToEnd IsingEndToEnd.Bridges

/-! ## Section 1: Analytic Utilities (`complexSinc`, `cothReg`, Parametric Cauchy Derivative,
    Zero-Combinatorics Inductive Quotient Derivative & Iterated Integral Differentiation) -/

section AnalyticToolkit

/-- Manifestly entire complex sinc function `complexSinc z = ∫₀¹ cos(u z) du`, satisfying
`z * complexSinc z = sin z` for all `z : ℂ` and `complexSinc 0 = 1`. -/
@[expose] noncomputable def complexSinc (z : ℂ) : ℂ :=
  ∫ u : ℝ in (0 : ℝ)..1, Complex.cos ((u : ℂ) * z)

lemma complexSinc_zero : complexSinc 0 = 1 := by
  unfold complexSinc; simp

lemma mul_complexSinc (z : ℂ) : z * complexSinc z = Complex.sin z := by
  unfold complexSinc
  rw [← intervalIntegral.integral_const_mul]
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Complex.sin ((t : ℂ) * z)) (z * Complex.cos ((u : ℂ) * z)) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z u := by
      simpa using (hasDerivAt_id u).ofReal_comp.mul_const z
    have h1 := (Complex.hasDerivAt_sin ((u : ℂ) * z)).scomp u hlin
    exact h1.congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hint : IntervalIntegrable (fun u : ℝ => z * Complex.cos ((u : ℂ) * z)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

lemma complexSinc_differentiable : Differentiable ℂ complexSinc := by
  have hU : DifferentiableOn ℂ complexSinc Set.univ := by
    have heq : complexSinc = fun z => ∫ u : ℝ in Icc (0 : ℝ) 1, Complex.cos ((u : ℂ) * z) := by
      ext z; unfold complexSinc
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [heq]
    refine differentiableOn_setIntegral_of_compact_holomorphic isCompact_Icc measurableSet_Icc
      isCompact_Icc.measure_lt_top.ne isOpen_univ ?_ ?_
    · exact (Complex.continuous_cos.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)).continuousOn
    · intro u _
      exact (Complex.differentiable_cos.comp ((differentiable_const _).mul differentiable_id)).differentiableOn
  exact fun z => hU.differentiableAt Filter.univ_mem

/-- Entire numerator `cothRegNum z = ∫₀¹ u sinh(u z / 2) du` for the regular part of `coth(z/2)`. -/
@[expose] noncomputable def cothRegNum (z : ℂ) : ℂ :=
  ∫ u : ℝ in (0 : ℝ)..1, (u : ℂ) * Complex.sinh ((u : ℂ) * z / 2)

/-- Entire denominator `cothRegDen z = ∫₀¹ cosh(u z / 2) du = 2 sinh(z/2) / z` for `coth(z/2)`. -/
@[expose] noncomputable def cothRegDen (z : ℂ) : ℂ :=
  ∫ u : ℝ in (0 : ℝ)..1, Complex.cosh ((u : ℂ) * z / 2)

/-- Regular part of `coth(z/2) - 2/z`, manifestly holomorphic on `Metric.ball 0 (2 * π)`. -/
@[expose] noncomputable def cothReg (z : ℂ) : ℂ :=
  cothRegNum z / cothRegDen z

lemma cothRegDen_zero : cothRegDen 0 = 1 := by
  unfold cothRegDen; simp

lemma half_mul_cothRegDen (z : ℂ) : (z / 2) * cothRegDen z = Complex.sinh (z / 2) := by
  unfold cothRegDen
  rw [← intervalIntegral.integral_const_mul]
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Complex.sinh ((t : ℂ) * z / 2))
        ((z / 2) * Complex.cosh ((u : ℂ) * z / 2)) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * z / 2) (z / 2) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.mul_const z).div_const 2
    exact ((Complex.hasDerivAt_sinh _).scomp u hlin).congr_deriv
      (by simp [smul_eq_mul, mul_comm])
  have hint : IntervalIntegrable (fun u : ℝ => (z / 2) * Complex.cosh ((u : ℂ) * z / 2)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

lemma cothRegDen_add_half_mul_num (z : ℂ) :
    cothRegDen z + (z / 2) * cothRegNum z = Complex.cosh (z / 2) := by
  unfold cothRegDen cothRegNum
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.cosh ((t : ℂ) * z / 2))
        (Complex.cosh ((u : ℂ) * z / 2) + (z / 2) * ((u : ℂ) * Complex.sinh ((u : ℂ) * z / 2))) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := (hasDerivAt_id u).ofReal_comp
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * z / 2) (z / 2) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.mul_const z).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Complex.cosh ((t : ℂ) * z / 2))
        (Complex.sinh ((u : ℂ) * z / 2) * (z / 2)) u :=
      ((Complex.hasDerivAt_cosh _).scomp u hlin).congr_deriv (by simp [smul_eq_mul, mul_comm])
    exact (h1.mul h2).congr_deriv (by ring)
  have hint : IntervalIntegrable
      (fun u : ℝ => Complex.cosh ((u : ℂ) * z / 2) + (z / 2) * ((u : ℂ) * Complex.sinh ((u : ℂ) * z / 2)))
      volume 0 1 := (Continuous.intervalIntegrable (by fun_prop) 0 1)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

lemma cothRegDen_ne_zero_of_norm_lt {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) : cothRegDen z ≠ 0 := by
  by_cases h0 : z = 0
  · subst h0; rw [cothRegDen_zero]; exact one_ne_zero
  · intro hden
    have hsh : Complex.sinh (z / 2) = 0 := by rw [← half_mul_cothRegDen, hden, mul_zero]
    rw [Complex.sinh, div_eq_zero_iff] at hsh
    have hexp : Complex.exp (z / 2) = Complex.exp (-(z / 2)) :=
      sub_eq_zero.mp (hsh.resolve_right two_ne_zero)
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hz_eq : z = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have h1 : z / 2 - -(z / 2) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination hk
      linear_combination h1
    have hk_ne : k ≠ 0 := by
      intro hk0; subst hk0; simp at hz_eq; exact h0 hz_eq
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
      exact_mod_cast this
    have hnorm_z : ‖z‖ = 2 * Real.pi * |(k : ℝ)| := by
      rw [hz_eq, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      ring
    nlinarith [Real.pi_pos]

lemma coth_eq_two_div_add_cothReg {z : ℂ} (hz0 : z ≠ 0) (hsh : Complex.sinh (z / 2) ≠ 0) :
    Complex.cosh (z / 2) / Complex.sinh (z / 2) = 2 / z + cothReg z := by
  have hden_ne : cothRegDen z ≠ 0 := by
    intro h; rw [← half_mul_cothRegDen, h, mul_zero] at hsh; exact hsh rfl
  unfold cothReg
  rw [← cothRegDen_add_half_mul_num, ← half_mul_cothRegDen]
  field_simp [hz0, hden_ne]

lemma cothReg_differentiableOn : DifferentiableOn ℂ cothReg (Metric.ball (0 : ℂ) (2 * Real.pi)) := by
  have hnum_diff : Differentiable ℂ cothRegNum := by
    have hU : DifferentiableOn ℂ cothRegNum Set.univ := by
      have heq : cothRegNum = fun z => ∫ u : ℝ in Icc (0 : ℝ) 1, (u : ℂ) * Complex.sinh ((u : ℂ) * z / 2) := by
        ext z; unfold cothRegNum
        rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [heq]
      refine differentiableOn_setIntegral_of_compact_holomorphic isCompact_Icc measurableSet_Icc
        isCompact_Icc.measure_lt_top.ne isOpen_univ ?_ ?_
      · exact ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_sinh.comp
            (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).div_const 2))).continuousOn
      · intro u _
        exact ((differentiable_const _).mul
          (Complex.differentiable_sinh.comp (((differentiable_const _).mul differentiable_id).div_const 2))).differentiableOn
    exact fun z => hU.differentiableAt Filter.univ_mem
  have hden_diff : Differentiable ℂ cothRegDen := by
    have hU : DifferentiableOn ℂ cothRegDen Set.univ := by
      have heq : cothRegDen = fun z => ∫ u : ℝ in Icc (0 : ℝ) 1, Complex.cosh ((u : ℂ) * z / 2) := by
        ext z; unfold cothRegDen
        rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [heq]
      refine differentiableOn_setIntegral_of_compact_holomorphic isCompact_Icc measurableSet_Icc
        isCompact_Icc.measure_lt_top.ne isOpen_univ ?_ ?_
      · exact (Complex.continuous_cosh.comp
          (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).div_const 2)).continuousOn
      · intro u _
        exact (Complex.differentiable_cosh.comp
          (((differentiable_const _).mul differentiable_id).div_const 2)).differentiableOn
    exact fun z => hU.differentiableAt Filter.univ_mem
  exact hnum_diff.differentiableOn.div hden_diff.differentiableOn fun z hz =>
    cothRegDen_ne_zero_of_norm_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)

/-- **Parametric Cauchy Derivative Lemma:**
If `F : ℂ × P → ℂ` is jointly continuous on `U ×ˢ K` (`U ⊆ ℂ` open) and holomorphic in `z ∈ U`
for every `p ∈ K`, then `(z, p) ↦ deriv (fun u => F (u, p)) z` is ALSO jointly continuous on
`U ×ˢ K` and holomorphic in `z ∈ U` for every `p ∈ K`! -/
lemma continuousOn_deriv_of_joint_holomorphic {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P]
    {U : Set ℂ} (hU : IsOpen U) {K : Set P} (hK : IsCompact K) {F : ℂ × P → ℂ}
    (hF_cont : ContinuousOn F (U ×ˢ K))
    (hF_hol : ∀ p ∈ K, DifferentiableOn ℂ (fun z => F (z, p)) U) :
    ContinuousOn (fun zp : ℂ × P => deriv (fun u => F (u, zp.2)) zp.1) (U ×ˢ K) ∧
    (∀ p ∈ K, DifferentiableOn ℂ (fun z => deriv (fun u => F (u, p)) z) U) := by
  have hhol : ∀ p ∈ K, DifferentiableOn ℂ (fun z => deriv (fun u => F (u, p)) z) U := fun p hp =>
    fun z hz => ((hF_hol p hp).analyticOnNhd hU z hz).deriv.differentiableAt.differentiableWithinAt
  refine ⟨?_, hhol⟩
  rintro ⟨z₀, p₀⟩ ⟨hz₀, hp₀⟩
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set r : ℝ := R / 3
  have hr_pos : 0 < r := by positivity
  -- On `Metric.closedBall z₀ (r / 2) ×ˢ K`, `Metric.closedBall z r ⊆ Metric.ball z₀ R ⊆ U`!
  have hball_in : ∀ z ∈ Metric.closedBall z₀ (r / 2), Metric.closedBall z r ⊆ U := by
    intro z hz w hw
    refine hR_sub ?_
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hz hw
    have htri := dist_triangle w z z₀
    dsimp only [r] at *
    linarith
  have hcauchy : ∀ zp ∈ Metric.closedBall z₀ (r / 2) ×ˢ K,
      deriv (fun u => F (u, zp.2)) zp.1 =
        (2 * Real.pi * r : ℂ)⁻¹ *
          ∫ θ : ℝ in Icc (0 : ℝ) (2 * Real.pi),
            F (zp.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), zp.2) *
              Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rintro ⟨z, p⟩ ⟨hz, hp⟩
    have hc := ((hF_hol p hp).mono (hball_in z hz)).deriv_eq_smul_circleIntegral hr_pos
    have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hderiv_eq : deriv (fun u => F (u, p)) z =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ w in C(z, r), (1 / (w - z) ^ 2) • F (w, p) := by
      rw [hc, smul_eq_mul, inv_mul_cancel_left₀ h2piI_ne]
    rw [hderiv_eq]
    unfold circleIntegral
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
    simp only [circleMap, deriv_circleMap, smul_eq_mul, add_sub_cancel_left]
    have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    rw [Complex.exp_neg]
    field_simp [h2piI_ne, hr_ne, hexp_ne]
    simp [mul_comm]
  -- Continuity of the Cauchy integral on compact `Metric.closedBall z₀ (r / 2) ×ˢ K`!
  let G : ℝ → (ℂ × P) → ℂ := fun θ zp =>
    F (zp.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), zp.2) *
      Complex.exp (-((θ : ℂ) * Complex.I))
  have hG_cont : ContinuousOn (fun p : ℝ × (ℂ × P) => G p.1 p.2)
      (Icc (0 : ℝ) (2 * Real.pi) ×ˢ (Metric.closedBall z₀ (r / 2) ×ˢ K)) := by
    refine ContinuousOn.mul ?_ ?_
    · refine hF_cont.comp ?_ ?_
      · exact ((continuous_fst.comp continuous_snd).add
          (continuous_const.mul (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)))).prodMk
          (continuous_snd.comp continuous_snd) |>.continuousOn
      · rintro ⟨θ, ⟨z, p⟩⟩ ⟨_, ⟨hz, hp⟩⟩
        refine ⟨hball_in z hz ?_, hp⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    · exact (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).neg)).continuousOn
  have hball_cont : ContinuousOn (fun zp : ℂ × P => deriv (fun u => F (u, zp.2)) zp.1)
      (Metric.closedBall z₀ (r / 2) ×ˢ K) := by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod ((isCompact_closedBall z₀ (r / 2)).prod hK)).exists_bound_of_continuousOn hG_cont
    have hint_c : ContinuousOn (fun zp : ℂ × P => ∫ θ : ℝ in Icc (0 : ℝ) (2 * Real.pi), G θ zp)
        (Metric.closedBall z₀ (r / 2) ×ˢ K) := by
      refine MeasureTheory.continuousOn_of_dominated (bound := fun _ : ℝ => max M 0) ?_ ?_
        (integrable_const _) ?_
      · intro zp hzp
        exact (hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun θ hθ => ⟨hθ, hzp⟩).aestronglyMeasurable measurableSet_Icc
      · intro zp hzp
        filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
        exact (hM (θ, zp) ⟨hθ, hzp⟩).trans (le_max_left M 0)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
        exact hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun zp hzp => ⟨hθ, hzp⟩
    exact (continuousOn_const.mul hint_c).congr hcauchy
  have hnhd : Metric.closedBall z₀ (r / 2) ×ˢ K ∈ 𝓝[U ×ˢ K] (z₀, p₀) := by
    rw [mem_nhdsWithin]
    refine ⟨Metric.ball z₀ (r / 2) ×ˢ Set.univ, Metric.isOpen_ball.prod isOpen_univ,
      ⟨Metric.mem_ball_self (half_pos hr_pos), trivial⟩, ?_⟩
    rintro ⟨z, p⟩ ⟨⟨hz, _⟩, ⟨_, hp⟩⟩
    exact ⟨Metric.ball_subset_closedBall hz, hp⟩
  exact (hball_cont (z₀, p₀) ⟨Metric.mem_closedBall_self (half_pos hr_pos).le, hp₀⟩).mono_of_mem_nhdsWithin hnhd

/-- Zero-combinatorics recursive lower-order pole numerator `P_{m, k}` in the `m`-th derivative of
`A / L`:
`(A / L)^{(m)} = (-1)^m m! A (L')^m / L^{m+1} + ∑_{k < m} quotientRemNum A L m k / L^{k+1}`. -/
@[expose] noncomputable def quotientRemNum (A L : ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0, _, _ => 0
  | m + 1, k, z =>
      (if k = m then deriv (fun u => (-1 : ℂ) ^ m * (m.factorial : ℂ) * A u * deriv L u ^ m) z else 0) +
      (if k < m then deriv (quotientRemNum A L m k) z else 0) +
      (if 1 ≤ k ∧ k ≤ m then -((k : ℂ)) * quotientRemNum A L m (k - 1) z * deriv L z else 0)

/-- Joint continuity and holomorphicity of every `quotientRemNum A L m k` for any parametric
holomorphic family `(A, L)` on `U ×ˢ K` (`U ⊆ ℂ` open). -/
lemma quotientRemNum_joint_cont_and_hol {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P]
    {U : Set ℂ} (hU : IsOpen U) {K : Set P} (hK : IsCompact K) {A L : ℂ × P → ℂ}
    (hA_cont : ContinuousOn A (U ×ˢ K)) (hA_hol : ∀ p ∈ K, DifferentiableOn ℂ (fun z => A (z, p)) U)
    (hL_cont : ContinuousOn L (U ×ˢ K)) (hL_hol : ∀ p ∈ K, DifferentiableOn ℂ (fun z => L (z, p)) U) :
    ∀ (m k : ℕ),
      ContinuousOn (fun zp : ℂ × P => quotientRemNum (fun u => A (u, zp.2)) (fun u => L (u, zp.2)) m k zp.1)
        (U ×ˢ K) ∧
      (∀ p ∈ K, DifferentiableOn ℂ
        (fun z => quotientRemNum (fun u => A (u, p)) (fun u => L (u, p)) m k z) U) := by
  have hdL := continuousOn_deriv_of_joint_holomorphic hU hK hL_cont hL_hol
  intro m
  induction m with
  | zero =>
    intro k; simp only [quotientRemNum]
    exact ⟨continuousOn_const, fun _ _ => differentiableOn_const _⟩
  | succ m ih =>
    intro k
    have hlead_cont : ContinuousOn (fun zp : ℂ × P =>
        (-1 : ℂ) ^ m * (m.factorial : ℂ) * A zp * deriv (fun u => L (u, zp.2)) zp.1 ^ m) (U ×ˢ K) :=
      ((continuousOn_const.mul hA_cont).mul (hdL.1.pow m))
    have hlead_hol : ∀ p ∈ K, DifferentiableOn ℂ (fun z =>
        (-1 : ℂ) ^ m * (m.factorial : ℂ) * A (z, p) * deriv (fun u => L (u, p)) z ^ m) U := fun p hp =>
      ((differentiableOn_const _).mul (hA_hol p hp)).mul ((hdL.2 p hp).pow m)
    have ht1 := continuousOn_deriv_of_joint_holomorphic hU hK hlead_cont hlead_hol
    have ht2 := continuousOn_deriv_of_joint_holomorphic hU hK (ih k).1 (ih k).2
    have h1_c : ContinuousOn (fun zp : ℂ × P =>
        if k = m then deriv (fun u => (-1 : ℂ) ^ m * (m.factorial : ℂ) * A (u, zp.2) *
          deriv (fun v => L (v, zp.2)) u ^ m) zp.1 else 0) (U ×ˢ K) := by
      by_cases hkm : k = m
      · simp only [hkm, ↓reduceIte]; exact ht1.1
      · simp only [hkm, ↓reduceIte]; exact continuousOn_const
    have h1_h : ∀ p ∈ K, DifferentiableOn ℂ (fun z =>
        if k = m then deriv (fun u => (-1 : ℂ) ^ m * (m.factorial : ℂ) * A (u, p) *
          deriv (fun v => L (v, p)) u ^ m) z else 0) U := by
      intro p hp; by_cases hkm : k = m
      · simp only [hkm, ↓reduceIte]; exact ht1.2 p hp
      · simp only [hkm, ↓reduceIte]; exact differentiableOn_const _
    have h2_c : ContinuousOn (fun zp : ℂ × P =>
        if k < m then deriv (quotientRemNum (fun u => A (u, zp.2)) (fun u => L (u, zp.2)) m k) zp.1 else 0)
        (U ×ˢ K) := by
      by_cases hkm : k < m
      · simp only [hkm, ↓reduceIte]; exact ht2.1
      · simp only [hkm, ↓reduceIte]; exact continuousOn_const
    have h2_h : ∀ p ∈ K, DifferentiableOn ℂ (fun z =>
        if k < m then deriv (quotientRemNum (fun u => A (u, p)) (fun u => L (u, p)) m k) z else 0) U := by
      intro p hp; by_cases hkm : k < m
      · simp only [hkm, ↓reduceIte]; exact ht2.2 p hp
      · simp only [hkm, ↓reduceIte]; exact differentiableOn_const _
    have h3_c : ContinuousOn (fun zp : ℂ × P =>
        if 1 ≤ k ∧ k ≤ m then
          -((k : ℂ)) * quotientRemNum (fun u => A (u, zp.2)) (fun u => L (u, zp.2)) m (k - 1) zp.1 *
            deriv (fun u => L (u, zp.2)) zp.1 else 0) (U ×ˢ K) := by
      by_cases hkm : 1 ≤ k ∧ k ≤ m
      · simp only [hkm]; exact (continuousOn_const.mul (ih (k - 1)).1).mul hdL.1
      · simp only [hkm, ↓reduceIte]; exact continuousOn_const
    have h3_h : ∀ p ∈ K, DifferentiableOn ℂ (fun z =>
        if 1 ≤ k ∧ k ≤ m then
          -((k : ℂ)) * quotientRemNum (fun u => A (u, p)) (fun u => L (u, p)) m (k - 1) z *
            deriv (fun u => L (u, p)) z else 0) U := by
      intro p hp; by_cases hkm : 1 ≤ k ∧ k ≤ m
      · simp only [hkm]; exact ((differentiableOn_const _).mul ((ih (k - 1)).2 p hp)).mul (hdL.2 p hp)
      · simp only [hkm, ↓reduceIte]; exact differentiableOn_const _
    exact ⟨(h1_c.add h2_c).add h3_c, fun p hp => ((h1_h p hp).add (h2_h p hp)).add (h3_h p hp)⟩

/-- **Exact Inductive Quotient Derivative Decomposition (`iteratedDeriv_div_decomp`):**
For any holomorphic `A, L : ℂ → ℂ` on open `U ⊆ ℂ` with `L ≠ 0` on `U` and every `m : ℕ`, `z ∈ U`:
`iteratedDeriv m (A / L) z = ((-1)^m * m! * A z * (L' z)^m) / (L z)^(m+1) + ∑_{k < m} quotientRemNum A L m k z / (L z)^(k+1)`. -/
lemma iteratedDeriv_div_decomp {U : Set ℂ} (hU : IsOpen U) {A L : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A U) (hL : DifferentiableOn ℂ L U)
    (hL_ne : ∀ z ∈ U, L z ≠ 0) :
    ∀ (m : ℕ), ∀ z ∈ U,
      iteratedDeriv m (fun u => A u / L u) z =
        ((-1 : ℂ) ^ m * (m.factorial : ℂ) * A z * deriv L z ^ m) / L z ^ (m + 1) +
        ∑ k ∈ Finset.range m, quotientRemNum A L m k z / L z ^ (k + 1) := by
  have hdL : DifferentiableOn ℂ (deriv L) U := fun z hz =>
    (hL.analyticOnNhd hU z hz).deriv.differentiableAt.differentiableWithinAt
  have hP_diff : ∀ m k, DifferentiableOn ℂ (quotientRemNum A L m k) U := fun m k =>
    (quotientRemNum_joint_cont_and_hol (P := Unit) hU (K := Set.univ) isCompact_univ
      (A := fun p => A p.1) (L := fun p => L p.1)
      (hA.continuousOn.comp continuousOn_fst fun p hp => hp.1) (fun _ _ => hA)
      (hL.continuousOn.comp continuousOn_fst fun p hp => hp.1) (fun _ _ => hL) m k).2 () (Set.mem_univ ())
  intro m
  induction m with
  | zero =>
    intro z _; simp
  | succ m ih =>
    intro z hz
    have hev : iteratedDeriv m (fun u => A u / L u) =ᶠ[𝓝 z]
        fun u => ((-1 : ℂ) ^ m * (m.factorial : ℂ) * A u * deriv L u ^ m) / L u ^ (m + 1) +
          ∑ k ∈ Finset.range m, quotientRemNum A L m k u / L u ^ (k + 1) := by
      filter_upwards [hU.mem_nhds hz] with u hu
      exact ih u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hLz : L z ≠ 0 := hL_ne z hz
    have hd_Lz : HasDerivAt L (deriv L z) z := (hL.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    -- Derivative of a quotient `Q / L^(k+1)` at `z`:
    have hd_quot : ∀ (Q : ℂ → ℂ) (k : ℕ), DifferentiableAt ℂ Q z →
        HasDerivAt (fun u => Q u / L u ^ (k + 1))
          (deriv Q z / L z ^ (k + 1) + (-((k + 1 : ℕ) : ℂ) * Q z * deriv L z) / L z ^ (k + 2)) z := by
      intro Q k hQ
      have hpow : HasDerivAt (fun u => L u ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * L z ^ k * deriv L z) z := hd_Lz.pow (k + 1)
      refine (hQ.hasDerivAt.div hpow (pow_ne_zero (k + 1) hLz)).congr_deriv ?_
      field_simp [hLz]; ring
    have hQ_diff : DifferentiableAt ℂ
        (fun u => (-1 : ℂ) ^ m * (m.factorial : ℂ) * A u * deriv L u ^ m) z :=
      (((differentiableAt_const _).mul (hA.differentiableAt (hU.mem_nhds hz))).mul
        ((hdL.differentiableAt (hU.mem_nhds hz)).pow m))
    have hd_lead := hd_quot (fun u => (-1 : ℂ) ^ m * (m.factorial : ℂ) * A u * deriv L u ^ m) m hQ_diff
    have hd_sum : HasDerivAt
        (fun u => ∑ k ∈ Finset.range m, quotientRemNum A L m k u / L u ^ (k + 1))
        (∑ k ∈ Finset.range m,
          (deriv (quotientRemNum A L m k) z / L z ^ (k + 1) +
            (-((k + 1 : ℕ) : ℂ) * quotientRemNum A L m k z * deriv L z) / L z ^ (k + 2))) z :=
      HasDerivAt.fun_sum fun k _ =>
        hd_quot (quotientRemNum A L m k) k ((hP_diff m k).differentiableAt (hU.mem_nhds hz))
    rw [(hd_lead.fun_add hd_sum).deriv]
    -- Re-index the RHS sum over `Finset.range (m + 1)`!
    have hlead_eq :
        (-((m + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * A z * deriv L z ^ m) * deriv L z) /
          L z ^ (m + 2) =
        ((-1 : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ) * A z * deriv L z ^ (m + 1)) /
          L z ^ (m + 1 + 1) := by
      rw [Nat.factorial_succ, pow_succ, pow_succ]; push_cast; ring
    have hsum_split :
        (∑ k ∈ Finset.range (m + 1), quotientRemNum A L (m + 1) k z / L z ^ (k + 1)) =
        deriv (fun u => (-1 : ℂ) ^ m * (m.factorial : ℂ) * A u * deriv L u ^ m) z / L z ^ (m + 1) +
        (∑ k ∈ Finset.range m, deriv (quotientRemNum A L m k) z / L z ^ (k + 1)) +
        (∑ k ∈ Finset.range m,
          (-((k + 1 : ℕ) : ℂ) * quotientRemNum A L m k z * deriv L z) / L z ^ (k + 2)) := by
      simp only [quotientRemNum, add_div, Finset.sum_add_distrib]
      have h1 : (∑ k ∈ Finset.range (m + 1),
          (if k = m then deriv (fun u => (-1 : ℂ) ^ m * (m.factorial : ℂ) * A u * deriv L u ^ m) z else 0) /
            L z ^ (k + 1)) =
          deriv (fun u => (-1 : ℂ) ^ m * (m.factorial : ℂ) * A u * deriv L u ^ m) z / L z ^ (m + 1) := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; simp [hbm]
        · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
      have h2 : (∑ k ∈ Finset.range (m + 1),
          (if k < m then deriv (quotientRemNum A L m k) z else 0) / L z ^ (k + 1)) =
          ∑ k ∈ Finset.range m, deriv (quotientRemNum A L m k) z / L z ^ (k + 1) := by
        rw [Finset.sum_range_succ]; simp
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [Finset.mem_range.mp hk]
      have h3 : (∑ k ∈ Finset.range (m + 1),
          (if 1 ≤ k ∧ k ≤ m then -((k : ℂ)) * quotientRemNum A L m (k - 1) z * deriv L z else 0) /
            L z ^ (k + 1)) =
          ∑ k ∈ Finset.range m,
            (-((k + 1 : ℕ) : ℂ) * quotientRemNum A L m k z * deriv L z) / L z ^ (k + 2) := by
        rw [Finset.sum_range_succ']
        have h0 : ¬ (1 ≤ 0 ∧ 0 ≤ m) := by omega
        simp only [h0, ↓reduceIte, zero_div, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hcond : 1 ≤ k + 1 ∧ k + 1 ≤ m := ⟨by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel]
      rw [h1, h2, h3]
    rw [hsum_split, ← hlead_eq, Finset.sum_add_distrib]
    ring

/-- **Real-Slice Iterated Derivative Under the Integral Sign:**
If `K : Set P` is compact, `μ` is a finite measure supported on `K` (represented by `μ.restrict K`),
`U ⊆ ℂ` is open, `F : ℂ × P → ℂ` is jointly continuous on `U ×ˢ K` and holomorphic in `z ∈ U`
for every `p ∈ K`, then for EVERY `m : ℕ` and every real `t : ℝ` with `(t : ℂ) ∈ U`:
`iteratedDeriv m (fun s : ℝ => ∫ p in K, F ((s : ℂ), p) ∂μ) t = ∫ p in K, iteratedDeriv m (fun z : ℂ => F (z, p)) (t : ℂ) ∂μ`! -/
lemma iteratedDeriv_real_integral_of_compact_holomorphic {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P]
    [MeasurableSpace P] [OpensMeasurableSpace P] {μ : Measure P} {K : Set P}
    (hK : IsCompact K) (hKm : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ × P → ℂ}
    (hF_cont : ContinuousOn F (U ×ˢ K))
    (hF_hol : ∀ p ∈ K, DifferentiableOn ℂ (fun z => F (z, p)) U) :
    ∀ (m : ℕ) (t : ℝ), (t : ℂ) ∈ U →
      iteratedDeriv m (fun s : ℝ => ∫ p in K, F ((s : ℂ), p) ∂μ) t =
        ∫ p in K, iteratedDeriv m (fun z : ℂ => F (z, p)) (t : ℂ) ∂μ := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK_fin.lt_top⟩
  -- Step 1: 1-step derivative under the integral sign for ANY parametric holomorphic family `G`:
  have hstep : ∀ (G : ℂ × P → ℂ), ContinuousOn G (U ×ˢ K) →
      (∀ p ∈ K, DifferentiableOn ℂ (fun z => G (z, p)) U) →
      ∀ (t : ℝ), (t : ℂ) ∈ U →
        HasDerivAt (fun s : ℝ => ∫ p in K, G ((s : ℂ), p) ∂μ)
          (∫ p in K, deriv (fun z : ℂ => G (z, p)) (t : ℂ) ∂μ) t := by
    intro G hG_cont hG_hol t ht
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU (t : ℂ) ht
    have hdG := continuousOn_deriv_of_joint_holomorphic hU hK hG_cont hG_hol
    have hcl_sub : Metric.closedBall (t : ℂ) (δ / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (t : ℂ) (δ / 2)).prod hK).exists_bound_of_continuousOn
      (hdG.1.mono (Set.prod_mono hcl_sub Subset.rfl))
    have hball_real : ∀ s ∈ Metric.ball t (δ / 2), (s : ℂ) ∈ Metric.closedBall (t : ℂ) (δ / 2) := by
      intro s hs
      rw [Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
      exact (Metric.mem_ball.mp hs).le
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ.restrict K)
      (F := fun (s : ℝ) (p : P) => G ((s : ℂ), p))
      (F' := fun (s : ℝ) (p : P) => deriv (fun z : ℂ => G (z, p)) (s : ℂ))
      (x₀ := t) (s := Metric.ball t (δ / 2)) (bound := fun _ => max M 0)
      (Metric.ball_mem_nhds t (half_pos hδ_pos)) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
    · filter_upwards [Metric.ball_mem_nhds t (half_pos hδ_pos)] with s hs
      have hc : ContinuousOn (fun p : P => G ((s : ℂ), p)) K :=
        hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun p hp =>
          ⟨hcl_sub (hball_real s hs), hp⟩
      exact hc.aestronglyMeasurable hKm
    · have hc : ContinuousOn (fun p : P => G ((t : ℂ), p)) K :=
        hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨ht, hp⟩
      obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hc
      refine (integrable_const (max M₀ 0)).mono' (hc.aestronglyMeasurable hKm) ?_
      filter_upwards [ae_restrict_mem hKm] with p hp
      exact (hM₀ p hp).trans (le_max_left M₀ 0)
    · have hc : ContinuousOn (fun p : P => deriv (fun z : ℂ => G (z, p)) (t : ℂ)) K :=
        hdG.1.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨ht, hp⟩
      exact hc.aestronglyMeasurable hKm
    · filter_upwards [ae_restrict_mem hKm] with p hp s hs
      exact (hM ((s : ℂ), p) ⟨hball_real s hs, hp⟩).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem hKm] with p hp s hs
      have hsU : (s : ℂ) ∈ U := hcl_sub (hball_real s hs)
      have hdC := ((hG_hol p hp).differentiableAt (hU.mem_nhds hsU)).hasDerivAt
      simpa using hdC.comp_ofReal
  -- Step 2: Induct on `m` showing `iteratedDeriv m` preserves joint continuity & holomorphicity!
  have hiter_props : ∀ m : ℕ,
      ContinuousOn (fun zp : ℂ × P => iteratedDeriv m (fun z => F (z, zp.2)) zp.1) (U ×ˢ K) ∧
      (∀ p ∈ K, DifferentiableOn ℂ (fun z => iteratedDeriv m (fun u => F (u, p)) z) U) := by
    intro m
    induction m with
    | zero => simpa using ⟨hF_cont, hF_hol⟩
    | succ m ih =>
      have h := continuousOn_deriv_of_joint_holomorphic hU hK ih.1 ih.2
      simpa only [iteratedDeriv_succ] using h
  intro m
  induction m with
  | zero => intro t _; simp
  | succ m ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hU_real : IsOpen {s : ℝ | (s : ℂ) ∈ U} := hU.preimage Complex.continuous_ofReal
    have hev : iteratedDeriv m (fun s : ℝ => ∫ p in K, F ((s : ℂ), p) ∂μ) =ᶠ[𝓝 t]
        fun s : ℝ => ∫ p in K, iteratedDeriv m (fun z : ℂ => F (z, p)) (s : ℂ) ∂μ := by
      filter_upwards [hU_real.mem_nhds ht] with s hs
      exact ih s hs
    rw [hev.deriv_eq, (hstep _ (hiter_props m).1 (hiter_props m).2 t ht).deriv]
    simp only [iteratedDeriv_succ]

end AnalyticToolkit

/-! ## Section 2: Hyperplane Linear Jacobian `(√p)⁻¹`, Polar Coordinates on `S_+`,
    Even Involution Symmetry `F_p(s, -w) = F_p(s, w)` & Exact Local Saddle Decomposition -/

section HyperplanePolarAndSymmetry

/-- Exact linear equivalence `liftToZeroSum p hp : (Fin (p - 1) → ℝ) ≃ₗ[ℝ] zeroSumSubspace p`
lifting `v : Fin (p - 1) → ℝ` to `liftTorus p v ∈ V₀ ⊂ EuclideanSpace ℝ (Fin p)`. -/
@[expose] noncomputable def liftToZeroSum (p : ℕ) (hp : 1 ≤ p) :
    (Fin (p - 1) → ℝ) ≃ₗ[ℝ] zeroSumSubspace p where
  toFun v := ⟨WithLp.toLp 2 (liftTorus p v),
    (mem_zeroSumSubspace_iff p _).mpr (sum_liftTorus_eq_zero hp v)⟩
  map_add' u v := by
    ext k; change liftTorus p (u + v) k = liftTorus p u k + liftTorus p v k
    unfold liftTorus; split_ifs
    · rfl
    · simp only [Pi.add_apply, Finset.sum_add_distrib, neg_add]
  map_smul' c v := by
    ext k; change liftTorus p (c • v) k = c * liftTorus p v k
    unfold liftTorus; split_ifs
    · rfl
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_neg]
  invFun t := fun a => t.1.ofLp ⟨a.val, by omega⟩
  left_inv v := by ext a; simp [liftTorus, a.isLt]
  right_inv t := by
    ext k
    change liftTorus p (fun a : Fin (p - 1) => t.1.ofLp ⟨a.val, by omega⟩) k = t.1.ofLp k
    unfold liftTorus; split_ifs with h
    · rfl
    · have hsum : ∑ i : Fin p, t.1.ofLp i = 0 := (mem_zeroSumSubspace_iff p t.1).mp t.2
      let last : Fin p := ⟨p - 1, by omega⟩
      have hk : k = last := Fin.ext (by have := k.isLt; dsimp [last]; omega)
      rw [hk]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)] at hsum
      have hrest : (∑ i ∈ Finset.univ.erase last, t.1.ofLp i) =
          ∑ a : Fin (p - 1), t.1.ofLp ⟨a.val, by omega⟩ := by
        refine Finset.sum_bij (fun i hi => ⟨i.val, by
            have hne : i ≠ last := (Finset.mem_erase.mp hi).1
            have := i.isLt; have : i.val ≠ p - 1 := fun e => hne (Fin.ext e); omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun a _ => ⟨⟨a.val, by omega⟩, Finset.mem_erase.mpr
            ⟨fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩,
            by ext; rfl⟩)
          (fun _ _ => rfl)
      linarith

lemma liftToZeroSum_inner {p : ℕ} (hp : 1 ≤ p) (a b : Fin (p - 1)) :
    inner ℝ (liftToZeroSum p hp (Pi.single a 1)) (liftToZeroSum p hp (Pi.single b 1)) =
      isingConstrainedGram p a b := by
  change inner ℝ (WithLp.toLp 2 (liftTorus p (Pi.single a (1 : ℝ))))
    (WithLp.toLp 2 (liftTorus p (Pi.single b (1 : ℝ)))) = isingConstrainedGram p a b
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  let last : Fin p := ⟨p - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast : liftTorus p (Pi.single b (1 : ℝ)) last * liftTorus p (Pi.single a (1 : ℝ)) last = 1 := by
    simp [liftTorus, last]
  have hrest : (∑ i ∈ Finset.univ.erase last,
      liftTorus p (Pi.single b (1 : ℝ)) i * liftTorus p (Pi.single a (1 : ℝ)) i) =
      if a = b then (1 : ℝ) else 0 := by
    have hbij : (∑ i ∈ Finset.univ.erase last,
        liftTorus p (Pi.single b (1 : ℝ)) i * liftTorus p (Pi.single a (1 : ℝ)) i) =
        ∑ c : Fin (p - 1), (Pi.single b (1 : ℝ) c) * (Pi.single a (1 : ℝ) c) :=
      Finset.sum_bij (fun i hi => ⟨i.val, by
          have hne : i ≠ last := (Finset.mem_erase.mp hi).1
          have := i.isLt; have : i.val ≠ p - 1 := fun e => hne (Fin.ext e); omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun c _ => ⟨⟨c.val, by omega⟩, Finset.mem_erase.mpr
          ⟨fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩,
          by ext; rfl⟩)
        (fun i hi => by
          have hne : i ≠ last := (Finset.mem_erase.mp hi).1
          have hlt : i.val < p - 1 := by
            have := i.isLt; have : i.val ≠ p - 1 := fun e => hne (Fin.ext e); omega
          simp [liftTorus, hlt])
    rw [hbij, Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro c _ hca; simp [Pi.single_eq_of_ne hca]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hlast, hrest, isingConstrainedGram, Matrix.of_apply, add_comm]

/-- **Exact Hyperplane Measure Pushforward (`map_volume_liftToZeroSum`):**
Pushing forward Lebesgue measure on `Fin (p - 1) → ℝ` along `liftToZeroSum p hp` yields
`ENNReal.ofReal (Real.sqrt p)⁻¹ • volume` on `zeroSumSubspace p`! -/
lemma map_volume_liftToZeroSum {p : ℕ} (hp : 1 ≤ p) :
    Measure.map (liftToZeroSum p hp) (volume : Measure (Fin (p - 1) → ℝ)) =
      ENNReal.ofReal (Real.sqrt (p : ℝ))⁻¹ • (volume : Measure (zeroSumSubspace p)) := by
  let B := (stdOrthonormalBasis ℝ (zeroSumSubspace p)).reindex (finCongr (finrank_zeroSumSubspace hp))
  let U : zeroSumSubspace p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (p - 1)) := B.repr
  let E_lp : EuclideanSpace ℝ (Fin (p - 1)) ≃ₗ[ℝ] (Fin (p - 1) → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin (p - 1) → ℝ)
  let M : (Fin (p - 1) → ℝ) ≃ₗ[ℝ] (Fin (p - 1) → ℝ) :=
    (liftToZeroSum p hp).trans (U.toLinearEquiv.trans E_lp)
  -- Compute `Aᵀ * A = isingConstrainedGram p` where `A = toMatrix' M`!
  let A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ := LinearMap.toMatrix' (M : (Fin (p - 1) → ℝ) →ₗ[ℝ] _)
  have hAtA : Aᵀ * A = isingConstrainedGram p := by
    ext a b
    rw [Matrix.mul_apply]
    have hinner := liftToZeroSum_inner hp a b
    have hU_in : inner ℝ (U (liftToZeroSum p hp (Pi.single a 1)))
        (U (liftToZeroSum p hp (Pi.single b 1))) = isingConstrainedGram p a b := by
      rw [U.inner_map_map]; exact hinner
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hU_in
    simp only [dotProduct, star_trivial] at hU_in
    rw [← hU_in]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcol : ∀ d : Fin (p - 1), A c d = (U (liftToZeroSum p hp (Pi.single d 1))).ofLp c := fun d => by
      dsimp only [A]
      rw [LinearMap.toMatrix'_apply]
      rfl
    rw [Matrix.transpose_apply, hcol a, hcol b, mul_comm]
  have hdet_sq : (LinearMap.det (M : (Fin (p - 1) → ℝ) →ₗ[ℝ] _)) ^ 2 = (p : ℝ) := by
    rw [← LinearMap.det_toMatrix', show LinearMap.toMatrix' (M : (Fin (p - 1) → ℝ) →ₗ[ℝ] _) = A from rfl]
    calc A.det ^ 2 = Aᵀ.det * A.det := by rw [Matrix.det_transpose, sq]
      _ = (Aᵀ * A).det := (Matrix.det_mul Aᵀ A).symm
      _ = (isingConstrainedGram p).det := by rw [hAtA]
      _ = (p : ℝ) := det_isingConstrainedGram_eq hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdet_abs : |LinearMap.det (M : (Fin (p - 1) → ℝ) →ₗ[ℝ] _)| = Real.sqrt (p : ℝ) := by
    have h1 : |LinearMap.det (M : (Fin (p - 1) → ℝ) →ₗ[ℝ] _)| ^ 2 = Real.sqrt (p : ℝ) ^ 2 := by
      rw [sq_abs, hdet_sq, Real.sq_sqrt hp_pos.le]
    nlinarith [abs_nonneg (LinearMap.det (M : (Fin (p - 1) → ℝ) →ₗ[ℝ] _)), Real.sqrt_nonneg (p : ℝ)]
  have hdet_ne : LinearMap.det (M : (Fin (p - 1) → ℝ) →ₗ[ℝ] _) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet_abs
    linarith [Real.sqrt_pos.mpr hp_pos]
  have hmap_M : Measure.map M (volume : Measure (Fin (p - 1) → ℝ)) =
      ENNReal.ofReal (Real.sqrt (p : ℝ))⁻¹ • (volume : Measure (Fin (p - 1) → ℝ)) := by
    change Measure.map (M : (Fin (p - 1) → ℝ) →ₗ[ℝ] (Fin (p - 1) → ℝ)) volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, abs_inv, hdet_abs]
  -- Pull back along the measure-preserving equivalence `U.trans E_lp`!
  let Ψ : (Fin (p - 1) → ℝ) ≃ᵐ zeroSumSubspace p :=
    (MeasurableEquiv.toLp 2 (Fin (p - 1) → ℝ)).trans U.symm.toMeasurableEquiv
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (p - 1))).symm.trans
      U.symm.measurePreserving
  have hcomp : (Ψ ∘ M) = liftToZeroSum p hp := by
    ext v k
    change (U.symm (U (liftToZeroSum p hp v))).1.ofLp k = (liftToZeroSum p hp v).1.ofLp k
    simp
  have hM_meas : Measurable M := M.toContinuousLinearEquiv.continuous.measurable
  rw [← hcomp, ← Measure.map_map Ψ.measurable hM_meas,
    hmap_M, Measure.map_smul, hΨ_mp.map_eq]
  exact Ψ.measurable.aemeasurable

/-- **Exact Polar-Coordinate Integral on the Zero-Sum Ball `‖liftTorus p v‖₂ ≤ r₁`:**
For every `p ≥ 3`, `r₁ > 0`, and continuous function `f : zeroSumSubspace p → ℂ` on
`Metric.closedBall 0 r₁`,
`∫ v in {v | ‖liftToZeroSum p hp v‖ ≤ r₁}, f (liftToZeroSum p hp v) = (√p)⁻¹ * ∫ ω : ZeroSumSphere p, ∫ r in 0..r₁, (r : ℂ)^(p-2) * f (r • ω.1) ∂zeroSumSphereMeasure p`! -/
lemma integral_liftToZeroSum_ball_eq_polar {p : ℕ} (hp3 : 3 ≤ p) {r₁ : ℝ} (hr₁ : 0 < r₁)
    {f : zeroSumSubspace p → ℂ} (hf : ContinuousOn f (Metric.closedBall (0 : zeroSumSubspace p) r₁)) :
    let hp1 : 1 ≤ p := by omega
    (∫ v : Fin (p - 1) → ℝ in (liftToZeroSum p hp1) ⁻¹' Metric.closedBall (0 : zeroSumSubspace p) r₁,
      f (liftToZeroSum p hp1 v)) =
    ((Real.sqrt (p : ℝ) : ℂ)⁻¹) *
      ∫ ω : ZeroSumSphere p,
        (∫ r : ℝ in (0 : ℝ)..r₁, (r : ℂ) ^ (p - 2) * f (r • ω.1)) ∂zeroSumSphereMeasure p := by
  intro hp1
  have hdim : Module.finrank ℝ (zeroSumSubspace p) = p - 1 := finrank_zeroSumSubspace hp1
  have hdim_pos : 0 < Module.finrank ℝ (zeroSumSubspace p) := by rw [hdim]; omega
  have : Nontrivial (zeroSumSubspace p) := Module.finrank_pos_iff.mp hdim_pos
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  -- Step 1: Change variables from `Fin (p - 1) → ℝ` to `zeroSumSubspace p` using `map_volume_liftToZeroSum`!
  let L := liftToZeroSum p hp1
  have hL_emb : MeasurableEmbedding L :=
    L.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hL_meas : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
  have hstep1 :
      (∫ v in L ⁻¹' Metric.closedBall (0 : zeroSumSubspace p) r₁, f (L v)) =
      ((Real.sqrt (p : ℝ) : ℂ)⁻¹) *
        ∫ t in Metric.closedBall (0 : zeroSumSubspace p) r₁, f t := by
    rw [← MeasureTheory.integral_indicator (Metric.isClosed_closedBall.measurableSet.preimage hL_meas)]
    have hind : (L ⁻¹' Metric.closedBall (0 : zeroSumSubspace p) r₁).indicator (fun v => f (L v)) =
        fun v => (Metric.closedBall (0 : zeroSumSubspace p) r₁).indicator f (L v) := by
      ext v; by_cases hv : L v ∈ Metric.closedBall (0 : zeroSumSubspace p) r₁ <;> simp [hv]
    rw [hind, ← hL_emb.integral_map, show Measure.map (⇑L) volume = Measure.map (liftToZeroSum p hp1) volume from rfl,
      map_volume_liftToZeroSum hp1, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hsqrt_pos.le),
      MeasureTheory.integral_indicator Metric.isClosed_closedBall.measurableSet, Complex.real_smul]
    push_cast; rfl
  rw [hstep1]; congr 1
  -- Step 2: Polar coordinates on `zeroSumSubspace p` via `Measure.measurePreserving_homeomorphUnitSphereProd`!
  let B : Set (zeroSumSubspace p) := Metric.closedBall (0 : zeroSumSubspace p) r₁
  have hstep2 : (∫ t in B, f t) =
      ∫ t : ({(0 : zeroSumSubspace p)}ᶜ : Set (zeroSumSubspace p)), B.indicator f t.1
        ∂((volume : Measure (zeroSumSubspace p)).comap Subtype.val) := by
    rw [← MeasureTheory.integral_indicator Metric.isClosed_closedBall.measurableSet,
      MeasureTheory.integral_subtype_comap (measurableSet_singleton _).compl,
      MeasureTheory.restrict_compl_singleton]
  rw [hstep2]
  have hmpS := (volume : Measure (zeroSumSubspace p)).measurePreserving_homeomorphUnitSphereProd
  let g_pol : ZeroSumSphere p × Ioi (0 : ℝ) → ℂ := fun p' =>
    if p'.2.1 ≤ r₁ then f (p'.2.1 • p'.1.1) else 0
  have hcomp_eq : ∀ t : ({(0 : zeroSumSubspace p)}ᶜ : Set (zeroSumSubspace p)),
      g_pol (homeomorphUnitSphereProd (zeroSumSubspace p) t) = B.indicator f t.1 := by
    intro t
    have ht_ne : t.1 ≠ 0 := t.2
    have hnorm_pos : 0 < ‖t.1‖ := norm_pos_iff.mpr ht_ne
    have hmul : (homeomorphUnitSphereProd (zeroSumSubspace p) t).2.1 •
        (homeomorphUnitSphereProd (zeroSumSubspace p) t).1.1 = t.1 := by
      have hsymm := (homeomorphUnitSphereProd (zeroSumSubspace p)).symm_apply_apply t
      exact congrArg Subtype.val hsymm
    have hsnd : (homeomorphUnitSphereProd (zeroSumSubspace p) t).2.1 = ‖t.1‖ := by
      simp [homeomorphUnitSphereProd]
    dsimp only [g_pol]
    rw [hmul, hsnd, Set.indicator]
    by_cases hle : ‖t.1‖ ≤ r₁
    · have hmem : t.1 ∈ B := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hle
      simp only [hle, hmem, ↓reduceIte]
    · have hmem : t.1 ∉ B := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hle
      simp only [hle, hmem, ↓reduceIte]
  rw [show (fun t : ({(0 : zeroSumSubspace p)}ᶜ : Set (zeroSumSubspace p)) => B.indicator f t.1) =
      fun t => g_pol (homeomorphUnitSphereProd (zeroSumSubspace p) t) from funext fun t => (hcomp_eq t).symm]
  rw [hmpS.integral_comp (Homeomorph.measurableEmbedding _)]
  -- Apply Fubini (`MeasureTheory.integral_prod`) on `ZeroSumSphere p × Ioi 0`!
  have hg_int : Integrable g_pol
      ((zeroSumSphereMeasure p).prod (Measure.volumeIoiPow (Module.finrank ℝ (zeroSumSubspace p) - 1))) := by
    unfold zeroSumSphereMeasure
    rw [← hmpS.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have heq' : g_pol ∘ homeomorphUnitSphereProd (zeroSumSubspace p) = (B.indicator f) ∘ Subtype.val :=
      funext hcomp_eq
    rw [heq']
    have hemb_sub : MeasurableEmbedding (Subtype.val : ({(0 : zeroSumSubspace p)}ᶜ : Set (zeroSumSubspace p)) →
        zeroSumSubspace p) := MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl
    rw [← hemb_sub.integrable_map_iff, hemb_sub.map_comap, Subtype.range_coe,
      MeasureTheory.restrict_compl_singleton, MeasureTheory.integrable_indicator_iff
        Metric.isClosed_closedBall.measurableSet]
    exact hf.integrableOn_compact (isCompact_closedBall 0 r₁)
  rw [show (volume : Measure (zeroSumSubspace p)).toSphere = zeroSumSphereMeasure p from rfl]
  rw [MeasureTheory.integral_prod _ hg_int]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ω => ?_)
  -- Convert radial `volumeIoiPow (p - 2)` integral to `∫ r in 0..r₁, (r : ℂ)^(p - 2) * f (r • ω.1)`!
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const _).real_toNNReal),
    MeasureTheory.integral_subtype_comap measurableSet_Ioi
      (f := fun r : ℝ => (r ^ (Module.finrank ℝ (zeroSumSubspace p) - 1)).toNNReal •
        (if r ≤ r₁ then f (r • ω.1) else 0))]
  have hsplit_set :
      (∫ r : ℝ in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ (zeroSumSubspace p) - 1)).toNNReal •
        (if r ≤ r₁ then f (r • ω.1) else 0)) =
      ∫ r : ℝ in Ioc (0 : ℝ) r₁, (r : ℂ) ^ (p - 2) * f (r • ω.1) := by
    have hind : ∀ r ∈ Ioi (0 : ℝ),
        (r ^ (Module.finrank ℝ (zeroSumSubspace p) - 1)).toNNReal •
          (if r ≤ r₁ then f (r • ω.1) else 0) =
        (Iic r₁).indicator (fun r : ℝ => (r : ℂ) ^ (p - 2) * f (r • ω.1)) r := by
      intro r hr
      have hr0 : 0 ≤ r := hr.out.le
      by_cases hle : r ≤ r₁
      · simp only [hle, ↓reduceIte, Set.indicator_of_mem (Set.mem_Iic.mpr hle)]
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr0 _), Complex.real_smul,
          hdim, show p - 1 - 1 = p - 2 by omega]
        push_cast; rfl
      · simp only [hle, ↓reduceIte, smul_zero, Set.indicator_of_notMem (show r ∉ Iic r₁ from hle)]
    rw [setIntegral_congr_fun measurableSet_Ioi hind,
      MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
  rw [hsplit_set, ← intervalIntegral.integral_of_le hr₁.le]

/-- `liftTorusC` is odd: `liftTorusC n (-z) k = -liftTorusC n z k`. -/
lemma liftTorusC_neg (n : ℕ) (z : Fin (n - 1) → ℂ) (k : Fin n) :
    liftTorusC n (-z) k = -liftTorusC n z k := by
  unfold liftTorusC; split_ifs
  · rfl
  · simp [Finset.sum_neg_distrib]

/-- **Exact Even Involution Symmetry of the Physical Constrained Integrand (`G_p(-z; s) = G_p(z; s)`):**
For EVERY `n : ℕ`, `s : ℂ`, and `z : Fin (n - 1) → ℂ`,
`isingConstrainedIntegrand n s (-z) = isingConstrainedIntegrand n s z`! -/
public theorem isingConstrainedIntegrand_neg (n : ℕ) (s : ℂ) (z : Fin (n - 1) → ℂ) :
    isingConstrainedIntegrand n s (-z) = isingConstrainedIntegrand n s z := by
  have hdisp : ∀ k : Fin n, isingDisp s (liftTorusC n (-z) k) = isingDisp s (liftTorusC n z k) := by
    intro k; unfold isingDisp; rw [liftTorusC_neg, Complex.cos_neg]
  unfold isingConstrainedIntegrand
  dsimp only
  simp_rw [hdisp]
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  unfold isingPairKernel
  rw [liftTorusC_neg, liftTorusC_neg, div_pow, div_pow]
  have hsin : Complex.sin ((-liftTorusC n z q.1 - -liftTorusC n z q.2) / 2) ^ 2 =
      Complex.sin ((liftTorusC n z q.1 - liftTorusC n z q.2) / 2) ^ 2 := by
    rw [show (-liftTorusC n z q.1 - -liftTorusC n z q.2) / 2 =
        -((liftTorusC n z q.1 - liftTorusC n z q.2) / 2) by ring, Complex.sin_neg, neg_sq]
  rw [hsin]

/-- **Exact Two-Saddle Equality by Even Involution (`∫_{S_-} F_p = ∫_{S_+} F_p`):**
For any measurable set `S ⊆ (Fin (n - 1) → ℝ)`, the integral of `isingConstrainedIntegrand n s`
over `-S` equals its integral over `S` identically! -/
public theorem integral_neg_set_isingConstrainedIntegrand (n : ℕ) (s : ℂ)
    (S : Set (Fin (n - 1) → ℝ)) :
    (∫ w in ((Neg.neg : (Fin (n - 1) → ℝ) → _) ⁻¹' S),
        isingConstrainedIntegrand n s (fun a => (w a : ℂ))) =
      ∫ w in S, isingConstrainedIntegrand n s (fun a => (w a : ℂ)) := by
  have hmp : MeasurePreserving (Neg.neg : (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ)) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ)) :=
    (Homeomorph.neg (Fin (n - 1) → ℝ)).measurableEmbedding
  rw [← hmp.setIntegral_preimage_emb hemb (fun w : Fin (n - 1) → ℝ =>
      isingConstrainedIntegrand n s (fun a => (w a : ℂ))) S]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hcast : (fun a : Fin (n - 1) => (((-w) a : ℝ) : ℂ)) = -(fun a : Fin (n - 1) => (w a : ℂ)) := by
    ext a; simp
  dsimp only
  rw [hcast, isingConstrainedIntegrand_neg]

end HyperplanePolarAndSymmetry

/-! ## Section 3: Prime-Sector Cutoff Torus Homotopy & Outer Holomorphicity (`n = p`) -/

section PrimeSectorHomotopy

/-- **Strict Auxiliary-Function Mean Bound at `n = p`:**
For any odd prime `p ≥ 3`, primitive root `ζ = exp(2π i j / p)` (`p ∤ j`, `α = 2π j / p ∈ (0, π/2)`),
neither all-equal band-edge `(±d, ..., ±d)` lies on the constrained `p`-torus (excluded by
`IsingTorsion.odd_nickel_torsion` with `y = 1`!), hence `|g_bar(w)| ≤ 1 - c_*` uniformly on
`angleCube (p - 1)` for an explicit `c_* ∈ (0, 1]`! -/
lemma isingAuxG_mean_strict_bound_prime {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (j : ℤ) (_hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2)) :
    let q : ℝ := 2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1
    ∃ c_star : ℝ, 0 < c_star ∧ c_star ≤ 1 ∧ ∀ w ∈ angleCube (p - 1),
      |(∑ k : Fin p, isingAuxG q (liftTorus p w k)) / (p : ℝ)| ≤ 1 - c_star := by
  intro q
  set α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  have hp_pos : 0 < p := hp.pos
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hcos_lt1 : Real.cos α < 1 := by
    have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h1
  have hq : |q| < 1 := abs_lt.mpr ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have h1q : 0 < 1 - q ^ 2 := by nlinarith [abs_lt.mp hq]
  have hd_pos : 0 < Real.arccos q := Real.arccos_pos.mpr (abs_lt.mp hq).2
  have hd_lt_pi : Real.arccos q < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (by norm_num) (abs_lt.mp hq).1 (by linarith [(abs_lt.mp hq).2])
  have hpt_lt : ∀ w : Fin (p - 1) → ℝ,
      |(∑ k : Fin p, isingAuxG q (liftTorus p w k)) / (p : ℝ)| < 1 := by
    intro w
    have hle1 : |(∑ k : Fin p, isingAuxG q (liftTorus p w k)) / (p : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hp_r_pos, div_le_one hp_r_pos]
      calc |∑ k : Fin p, isingAuxG q (liftTorus p w k)|
          ≤ ∑ k : Fin p, |isingAuxG q (liftTorus p w k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin p, (1 : ℝ) := Finset.sum_le_sum fun k _ => isingAuxG_abs_le_one hq _
        _ = (p : ℝ) := by simp
    refine lt_of_le_of_ne hle1 fun heq => ?_
    have hcases : (∑ k : Fin p, isingAuxG q (liftTorus p w k)) / (p : ℝ) = 1 ∨
        (∑ k : Fin p, isingAuxG q (liftTorus p w k)) / (p : ℝ) = -1 := eq_or_eq_neg_of_abs_eq heq
    have hchar : ∀ x : ℝ, (isingAuxG q x = 1 → ∃ m : ℤ, x = Real.arccos q + 2 * Real.pi * m) ∧
        (isingAuxG q x = -1 → ∃ m : ℤ, x = -Real.arccos q + 2 * Real.pi * m) := by
      intro x
      have hden_pos : 0 < 1 - q * Real.cos x := one_sub_q_cos_pos hq x
      have hcos_eq : |isingAuxG q x| = 1 → Real.cos x = q := by
        intro habs
        have hsq : isingAuxG q x ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
        unfold isingAuxG at hsq
        rw [div_pow, mul_pow, Real.sq_sqrt h1q.le, div_eq_one_iff_eq (pow_ne_zero 2 hden_pos.ne')] at hsq
        have hsc : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
        rw [hsc] at hsq
        have hzero : (Real.cos x - q) ^ 2 = 0 := by nlinarith
        linarith [sq_eq_zero_iff.mp hzero]
      constructor
      · intro h1
        have hc : Real.cos x = q := hcos_eq (by rw [h1, abs_one])
        have hsin_pos : 0 < Real.sin x := by
          unfold isingAuxG at h1
          have hnum : Real.sqrt (1 - q ^ 2) * Real.sin x = 1 - q * Real.cos x :=
            (div_eq_one_iff_eq hden_pos.ne').mp h1
          nlinarith [Real.sqrt_pos.mpr h1q]
        have hcos_d : Real.cos x = Real.cos (Real.arccos q) := by
          rw [hc, Real.cos_arccos (abs_lt.mp hq).1.le (abs_lt.mp hq).2.le]
        rw [Real.cos_eq_cos_iff] at hcos_d
        obtain ⟨m, hm | hm⟩ := hcos_d
        · exact ⟨-m, by push_cast; linarith⟩
        · exfalso
          have hsin_neg : Real.sin x < 0 := by
            have hx_eq : x = 2 * (m : ℝ) * Real.pi - Real.arccos q := by linarith
            rw [hx_eq, sub_eq_add_neg, add_comm,
              show 2 * (m : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by ring,
              Real.sin_add_int_mul_two_pi, Real.sin_neg]
            linarith [Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt_pi]
          linarith
      · intro hm1
        have hc : Real.cos x = q := hcos_eq (by rw [hm1, abs_neg, abs_one])
        have hsin_neg : Real.sin x < 0 := by
          unfold isingAuxG at hm1
          have hnum : Real.sqrt (1 - q ^ 2) * Real.sin x = -(1 - q * Real.cos x) := by
            have := (div_eq_iff hden_pos.ne').mp hm1; linarith
          nlinarith [Real.sqrt_pos.mpr h1q]
        have hcos_d : Real.cos x = Real.cos (Real.arccos q) := by
          rw [hc, Real.cos_arccos (abs_lt.mp hq).1.le (abs_lt.mp hq).2.le]
        rw [Real.cos_eq_cos_iff] at hcos_d
        obtain ⟨m, hm | hm⟩ := hcos_d
        · exfalso
          have hsin_pos : 0 < Real.sin x := by
            have hx_eq : x = Real.arccos q - (m : ℝ) * (2 * Real.pi) := by linarith
            rw [hx_eq, sub_eq_add_neg,
              show -((m : ℝ) * (2 * Real.pi)) = ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
              Real.sin_add_int_mul_two_pi]
            exact Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt_pi
          linarith
        · exact ⟨m, by linarith⟩
    have hcontra : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        (∀ k : Fin p, isingAuxG q (liftTorus p w k) = sgn) → False := by
      intro sgn hsgn hall
      have hK : ∃ K : ℤ, (p : ℝ) * Real.arccos q = 2 * Real.pi * (K : ℝ) := by
        rcases hsgn with rfl | rfl
        · have hex : ∀ k : Fin p, ∃ m : ℤ, liftTorus p w k = Real.arccos q + 2 * Real.pi * (m : ℝ) :=
            fun k => (hchar _).1 (hall k)
          choose m hm using hex
          refine ⟨-(∑ k : Fin p, m k), ?_⟩
          have hsum := sum_liftTorus_eq_zero hp_pos w
          simp_rw [hm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum] at hsum
          push_cast; linarith
        · have hex : ∀ k : Fin p, ∃ m : ℤ, liftTorus p w k = -Real.arccos q + 2 * Real.pi * (m : ℝ) :=
            fun k => (hchar _).2 (hall k)
          choose m hm using hex
          refine ⟨∑ k : Fin p, m k, ?_⟩
          have hsum := sum_liftTorus_eq_zero hp_pos w
          simp_rw [hm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum] at hsum
          push_cast; linarith
      obtain ⟨K, hK⟩ := hK
      have hd_eq : Real.arccos q = 2 * Real.pi * (K : ℝ) / (p : ℝ) := by
        rw [eq_div_iff hp_r_pos.ne']; linarith
      have hcoll : Real.cos (2 * Real.pi * (K : ℝ) / (p : ℝ)) + 1 = 2 * Real.cos α := by
        rw [← hd_eq, Real.cos_arccos (abs_lt.mp hq).1.le (abs_lt.mp hq).2.le]
        dsimp [q, α]; ring
      -- Apply `IsingTorsion.odd_nickel_torsion` with `x = exp(i * 2π K / p)`, `y = 1`, `z = exp(i * α)`!
      let xC : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (K : ℝ) / (p : ℝ) : ℝ) : ℂ))
      let zC : ℂ := Complex.exp (Complex.I * (α : ℂ))
      have hx_pow : xC ^ p = 1 := by
        dsimp only [xC]; rw [← Complex.exp_nat_mul]
        have hmul : (p : ℂ) * (Complex.I * ((2 * Real.pi * (K : ℝ) / (p : ℝ) : ℝ) : ℂ)) =
            (K : ℂ) * (2 * Real.pi * Complex.I) := by
          have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
          push_cast; field_simp [hpc]
        rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
      have hz_pow : zC ^ p = 1 := by
        dsimp only [zC, α]; rw [← Complex.exp_nat_mul]
        have hmul : (p : ℂ) * (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)) =
            (j : ℂ) * (2 * Real.pi * Complex.I) := by
          have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
          push_cast; field_simp [hpc]
        rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
      have htrace : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) + (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
          2 * (Real.cos θ : ℂ) := fun θ => by
        rw [← Complex.exp_neg, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have heqn : 2 * (zC + zC⁻¹) = xC + xC⁻¹ + (1 : ℂ) + (1 : ℂ)⁻¹ := by
        rw [htrace α, htrace (2 * Real.pi * (K : ℝ) / (p : ℝ)), inv_one]
        have hC : ((Real.cos (2 * Real.pi * (K : ℝ) / (p : ℝ)) : ℂ) + 1) = 2 * (Real.cos α : ℂ) := by
          exact_mod_cast hcoll
        linear_combination -2 * hC
      have htors := IsingTorsion.odd_nickel_torsion hp_odd hp_pos hx_pow (one_pow p) hz_pow heqn
      have hx1 : xC = 1 := by rcases htors.1 with h | h <;> simpa using h
      have hz1 : zC = 1 := by
        rw [hx1] at htors
        rcases htors.2 with h | h <;> simpa using h
      have hsin_z : zC.im = Real.sin α := by
        dsimp only [zC]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      rw [hz1, Complex.one_im] at hsin_z
      linarith [Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])]
    rcases hcases with h1 | hm1
    · have hsum_eq : ∑ k : Fin p, isingAuxG q (liftTorus p w k) = (p : ℝ) :=
        (div_eq_one_iff_eq hp_r_pos.ne').mp h1
      have hall : ∀ k : Fin p, isingAuxG q (liftTorus p w k) = 1 := by
        intro k; by_contra hne
        have hlt : isingAuxG q (liftTorus p w k) < 1 :=
          lt_of_le_of_ne (le_trans (le_abs_self _) (isingAuxG_abs_le_one hq _)) hne
        have hsum_lt : ∑ i : Fin p, isingAuxG q (liftTorus p w i) < ∑ _i : Fin p, (1 : ℝ) :=
          Finset.sum_lt_sum (fun i _ => le_trans (le_abs_self _) (isingAuxG_abs_le_one hq _))
            ⟨k, Finset.mem_univ k, hlt⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_lt
        linarith
      exact hcontra 1 (Or.inl rfl) hall
    · have hsum_eq : ∑ k : Fin p, isingAuxG q (liftTorus p w k) = -(p : ℝ) := by
        have := (div_eq_iff hp_r_pos.ne').mp hm1; linarith
      have hall : ∀ k : Fin p, isingAuxG q (liftTorus p w k) = -1 := by
        intro k; by_contra hne
        have hgt : -1 < isingAuxG q (liftTorus p w k) :=
          lt_of_le_of_ne (neg_le_of_abs_le (isingAuxG_abs_le_one hq _)) (Ne.symm hne)
        have hsum_gt : ∑ _i : Fin p, (-1 : ℝ) < ∑ i : Fin p, isingAuxG q (liftTorus p w i) :=
          Finset.sum_lt_sum (fun i _ => neg_le_of_abs_le (isingAuxG_abs_le_one hq _))
            ⟨k, Finset.mem_univ k, hgt⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one, hsum_eq] at hsum_gt
        exact lt_irrefl _ hsum_gt
      exact hcontra (-1) (Or.inr rfl) hall
  have hcomp : IsCompact (angleCube (p - 1)) := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (angleCube (p - 1)).Nonempty :=
    ⟨fun _ => 0, fun _ _ => ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have hcont : Continuous (fun w : Fin (p - 1) → ℝ =>
      |(∑ k : Fin p, isingAuxG q (liftTorus p w k)) / (p : ℝ)|) := by
    refine continuous_abs.comp ((continuous_finsetSum _ fun k _ => ?_).div_const _)
    have hlift_c : Continuous (fun w : Fin (p - 1) → ℝ => liftTorus p w k) := by
      unfold liftTorus; split_ifs with h
      · exact continuous_apply (⟨k.val, h⟩ : Fin (p - 1))
      · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
    exact (isingAuxG_contDiff hq).continuous.comp hlift_c
  obtain ⟨w₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  set c_raw : ℝ := 1 - |(∑ k : Fin p, isingAuxG q (liftTorus p w₀ k)) / (p : ℝ)|
  refine ⟨min c_raw 1, lt_min (sub_pos.mpr (hpt_lt w₀)) one_pos, min_le_right _ _, fun w hw => ?_⟩
  have hm : |(∑ k : Fin p, isingAuxG q (liftTorus p w k)) / (p : ℝ)| ≤
      |(∑ k : Fin p, isingAuxG q (liftTorus p w₀ k)) / (p : ℝ)| := hmax hw
  linarith [min_le_left c_raw 1]

/-- Elementary quadratic sandwich `x^2 / 2 ≤ 2 (1 - cos x) ≤ x^2` for all `|x| ≤ 1`. -/
lemma two_mul_one_sub_cos_bounds {x : ℝ} (hx : |x| ≤ 1) :
    x ^ 2 / 2 ≤ 2 * (1 - Real.cos x) ∧ 2 * (1 - Real.cos x) ≤ x ^ 2 := by
  have hnonneg_bounds : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ^ 2 / 2 ≤ 2 * (1 - Real.cos u) ∧ 2 * (1 - Real.cos u) ≤ u ^ 2 := by
    intro u hu0 hu1
    -- Upper bound: `1 - cos u = ∫₀^u sin t dt ≤ ∫₀^u t dt = u^2 / 2`!
    have hsin_le : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
    have hftc_cos : 1 - Real.cos u = ∫ t : ℝ in (0 : ℝ)..u, Real.sin t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -Real.cos t) (f' := Real.sin)
        (fun t _ => by simpa using (Real.hasDerivAt_cos t).fun_neg)
        (Real.continuous_sin.intervalIntegrable 0 u)
      linarith [Real.cos_zero]
    have hup : 1 - Real.cos u ≤ u ^ 2 / 2 := by
      rw [hftc_cos]
      calc ∫ t : ℝ in (0 : ℝ)..u, Real.sin t
          ≤ ∫ t : ℝ in (0 : ℝ)..u, t :=
            intervalIntegral.integral_mono_on hu0 (Real.continuous_sin.intervalIntegrable 0 u)
              (continuous_id.intervalIntegrable 0 u) fun t ht => hsin_le t ht.1
        _ = u ^ 2 / 2 := by rw [integral_id]; ring
    have hcos_ge : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ Real.cos t := by
      intro t ht
      have ht_up : 1 - Real.cos t ≤ t ^ 2 / 2 := by
        have hftc_t : 1 - Real.cos t = ∫ v : ℝ in (0 : ℝ)..t, Real.sin v := by
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun v => -Real.cos v) (f' := Real.sin)
            (fun v _ => by simpa using (Real.hasDerivAt_cos v).fun_neg)
            (Real.continuous_sin.intervalIntegrable 0 t)
          linarith [Real.cos_zero]
        rw [hftc_t]
        calc ∫ v : ℝ in (0 : ℝ)..t, Real.sin v
            ≤ ∫ v : ℝ in (0 : ℝ)..t, v :=
              intervalIntegral.integral_mono_on ht.1 (Real.continuous_sin.intervalIntegrable 0 t)
                (continuous_id.intervalIntegrable 0 t) fun v hv => hsin_le v hv.1
          _ = t ^ 2 / 2 := by rw [integral_id]; ring
      nlinarith [ht.1, ht.2]
    have hsin_ge : ∀ t ∈ Icc (0 : ℝ) 1, t / 2 ≤ Real.sin t := by
      intro t ht
      have hftc_sin : Real.sin t = ∫ v : ℝ in (0 : ℝ)..t, Real.cos v := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := Real.sin) (f' := Real.cos) (fun v _ => Real.hasDerivAt_sin v)
          (Real.continuous_cos.intervalIntegrable 0 t)
        linarith [Real.sin_zero]
      rw [hftc_sin]
      calc t / 2 = ∫ _v : ℝ in (0 : ℝ)..t, (1 / 2 : ℝ) := by simp; ring
        _ ≤ ∫ v : ℝ in (0 : ℝ)..t, Real.cos v :=
          intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
            (Real.continuous_cos.intervalIntegrable 0 t) fun v hv =>
              hcos_ge v ⟨hv.1, hv.2.trans ht.2⟩
    have hlo : u ^ 2 / 4 ≤ 1 - Real.cos u := by
      rw [hftc_cos]
      calc u ^ 2 / 4 = ∫ t : ℝ in (0 : ℝ)..u, (t / 2) := by
            rw [intervalIntegral.integral_div, integral_id]; ring
        _ ≤ ∫ t : ℝ in (0 : ℝ)..u, Real.sin t :=
          intervalIntegral.integral_mono_on hu0 ((continuous_id.div_const 2).intervalIntegrable 0 u)
            (Real.continuous_sin.intervalIntegrable 0 u) fun t ht =>
              hsin_ge t ⟨ht.1, ht.2.trans hu1⟩
    exact ⟨by linarith, by linarith⟩
  have h := hnonneg_bounds |x| (abs_nonneg x) hx
  rw [sq_abs, Real.cos_abs] at h
  exact h

/-- Smooth `2π`-periodic squared torus distance to the equal-angle saddle `(α, ..., α)` on `𝕋^{p-1}`:
`saddleDistSq p α w = ∑_{k=1}^p 2 (1 - cos(liftTorus p w k - α))`. -/
@[expose] noncomputable def saddleDistSq (p : ℕ) (α : ℝ) (w : Fin (p - 1) → ℝ) : ℝ :=
  ∑ k : Fin p, 2 * (1 - Real.cos (liftTorus p w k - α))

lemma saddleDistSq_nonneg (p : ℕ) (α : ℝ) (w : Fin (p - 1) → ℝ) :
    0 ≤ saddleDistSq p α w :=
  Finset.sum_nonneg fun k _ => by linarith [Real.cos_le_one (liftTorus p w k - α)]

lemma saddleDistSq_contDiff (p : ℕ) (α : ℝ) : ContDiff ℝ ⊤ (saddleDistSq p α) := by
  unfold saddleDistSq
  refine ContDiff.sum fun k _ => contDiff_const.mul (contDiff_const.sub (Real.contDiff_cos.comp ?_))
  refine ContDiff.sub ?_ contDiff_const
  unfold liftTorus; split_ifs with h
  · exact contDiff_apply ℝ (fun _ : Fin (p - 1) => ℝ) (⟨k.val, h⟩ : Fin (p - 1))
  · exact (ContDiff.sum fun a _ => contDiff_apply ℝ (fun _ : Fin (p - 1) => ℝ) a).neg

lemma saddleDistSq_periodic (p : ℕ) (α : ℝ) (w : Fin (p - 1) → ℝ) (i : Fin (p - 1)) :
    saddleDistSq p α (Function.update w i (w i + 2 * Real.pi)) = saddleDistSq p α w := by
  unfold saddleDistSq
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [liftTorus_update_shift]
  split_ifs
  · rw [show liftTorus p w k + 2 * Real.pi - α = (liftTorus p w k - α) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · rfl
  · rw [show liftTorus p w k - 2 * Real.pi - α = (liftTorus p w k - α) - 2 * Real.pi by ring,
      Real.cos_sub_two_pi]

lemma saddleDistSq_neg (p : ℕ) (α : ℝ) (w : Fin (p - 1) → ℝ) :
    saddleDistSq p (-α) (-w) = saddleDistSq p α w := by
  unfold saddleDistSq
  refine Finset.sum_congr rfl fun k _ => ?_
  have hlift : liftTorus p (-w) k = -liftTorus p w k := by
    unfold liftTorus; split_ifs
    · rfl
    · simp [Finset.sum_neg_distrib]
  rw [hlift, show -liftTorus p w k - -α = -(liftTorus p w k - α) by ring, Real.cos_neg]

/-- Smooth 1D transition cutoff `0` on `(-∞, u₁]` and `1` on `[u₂, ∞)`. -/
@[expose] noncomputable def smoothCutoff1D (u₁ u₂ u : ℝ) : ℝ :=
  Real.smoothTransition ((u - u₁) / (u₂ - u₁))

lemma smoothCutoff1D_contDiff (u₁ u₂ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothCutoff1D u₁ u₂) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (((contDiff_id.sub contDiff_const).div_const _).of_le le_top)

lemma smoothCutoff1D_mem_Icc (u₁ u₂ u : ℝ) : smoothCutoff1D u₁ u₂ u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma smoothCutoff1D_eq_zero {u₁ u₂ u : ℝ} (h12 : u₁ < u₂) (hu : u ≤ u₁) :
    smoothCutoff1D u₁ u₂ u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma smoothCutoff1D_eq_one {u₁ u₂ u : ℝ} (h12 : u₁ < u₂) (hu : u₂ ≤ u) :
    smoothCutoff1D u₁ u₂ u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

/-- Even `2π`-periodic `C^∞` scalar cutoff `χ : 𝕋^{p-1} → [0, 1]` vanishing near BOTH physical
saddles `w_+^* = (α, ..., α)` and `w_-^* = (-α, ..., -α)` and equal to `1` outside
`{ρ_+ < ρ₂} ∪ {ρ_- < ρ₂}`. -/
@[expose] noncomputable def saddleCutoff (p : ℕ) (α ρ₁ ρ₂ : ℝ) (w : Fin (p - 1) → ℝ) : ℝ :=
  smoothCutoff1D ρ₁ ρ₂ (saddleDistSq p α w) * smoothCutoff1D ρ₁ ρ₂ (saddleDistSq p (-α) w)

lemma saddleCutoff_contDiff (p : ℕ) (α ρ₁ ρ₂ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (saddleCutoff p α ρ₁ ρ₂) :=
  ((smoothCutoff1D_contDiff ρ₁ ρ₂).comp ((saddleDistSq_contDiff p α).of_le le_top)).mul
    ((smoothCutoff1D_contDiff ρ₁ ρ₂).comp ((saddleDistSq_contDiff p (-α)).of_le le_top))

lemma saddleCutoff_mem_Icc (p : ℕ) (α ρ₁ ρ₂ : ℝ) (w : Fin (p - 1) → ℝ) :
    saddleCutoff p α ρ₁ ρ₂ w ∈ Icc (0 : ℝ) 1 := by
  have h1 := smoothCutoff1D_mem_Icc ρ₁ ρ₂ (saddleDistSq p α w)
  have h2 := smoothCutoff1D_mem_Icc ρ₁ ρ₂ (saddleDistSq p (-α) w)
  unfold saddleCutoff
  exact ⟨mul_nonneg h1.1 h2.1, by nlinarith only [h1.1, h1.2, h2.1, h2.2]⟩

lemma saddleCutoff_periodic (p : ℕ) (α ρ₁ ρ₂ : ℝ) (w : Fin (p - 1) → ℝ) (i : Fin (p - 1)) :
    saddleCutoff p α ρ₁ ρ₂ (Function.update w i (w i + 2 * Real.pi)) = saddleCutoff p α ρ₁ ρ₂ w := by
  unfold saddleCutoff
  rw [saddleDistSq_periodic, saddleDistSq_periodic]

lemma saddleCutoff_neg (p : ℕ) (α ρ₁ ρ₂ : ℝ) (w : Fin (p - 1) → ℝ) :
    saddleCutoff p α ρ₁ ρ₂ (-w) = saddleCutoff p α ρ₁ ρ₂ w := by
  unfold saddleCutoff
  rw [saddleDistSq_neg, show saddleDistSq p α (-w) = saddleDistSq p (-α) w by
    simpa [neg_neg] using (saddleDistSq_neg p (-α) w), mul_comm]

/-- Prime-sector cutoff torus homotopy `Φ_t(w) = w + i t δ χ(w) B(w)` on `𝕋^{p-1}`:
smooth, `2π`-equivariant, odd (`Φ_t(-w) = -Φ_t(w)`), tangent to the zero-sum hyperplane,
equal to `id` on an open neighborhood of both physical saddles `S_+ ∪ S_-`, and equal to
`isingTorusHomotopy p q t δ` outside `{ρ_+ < ρ₂} ∪ {ρ_- < ρ₂}`! -/
@[expose] noncomputable def primeTorusHomotopy (p : ℕ) (q α ρ₁ ρ₂ t δ : ℝ)
    (w : Fin (p - 1) → ℝ) : Fin (p - 1) → ℂ := fun a =>
  (w a : ℂ) + Complex.I * ((t * δ * saddleCutoff p α ρ₁ ρ₂ w : ℝ) : ℂ) *
    (torusDisplacementB p (isingAuxG q) (liftTorus p w) ⟨a.val, by omega⟩ : ℂ)

lemma primeTorusHomotopy_eq_unscaled (p : ℕ) (q α ρ₁ ρ₂ t δ : ℝ) (w : Fin (p - 1) → ℝ) :
    primeTorusHomotopy p q α ρ₁ ρ₂ t δ w =
      isingTorusHomotopy p q 1 (t * δ * saddleCutoff p α ρ₁ ρ₂ w) w := by
  ext a; simp [primeTorusHomotopy, isingTorusHomotopy]

lemma primeTorusHomotopy_eq_of_cutoff_one (p : ℕ) (q α ρ₁ ρ₂ t δ : ℝ) {w : Fin (p - 1) → ℝ}
    (hχ : saddleCutoff p α ρ₁ ρ₂ w = 1) :
    primeTorusHomotopy p q α ρ₁ ρ₂ t δ w = isingTorusHomotopy p q t δ w := by
  ext a; simp [primeTorusHomotopy, isingTorusHomotopy, hχ]

lemma primeTorusHomotopy_zero (p : ℕ) (q α ρ₁ ρ₂ δ : ℝ) (w : Fin (p - 1) → ℝ) :
    primeTorusHomotopy p q α ρ₁ ρ₂ 0 δ w = fun a => (w a : ℂ) := by
  ext a; simp [primeTorusHomotopy]

lemma primeTorusHomotopy_shift {p : ℕ} (hp : 1 ≤ p) (q α ρ₁ ρ₂ t δ : ℝ)
    (w : Fin (p - 1) → ℝ) (i : Fin (p - 1)) :
    primeTorusHomotopy p q α ρ₁ ρ₂ t δ (Function.update w i (w i + 2 * Real.pi)) =
      Function.update (primeTorusHomotopy p q α ρ₁ ρ₂ t δ w) i
        (primeTorusHomotopy p q α ρ₁ ρ₂ t δ w i + (2 * Real.pi : ℂ)) := by
  rw [primeTorusHomotopy_eq_unscaled, primeTorusHomotopy_eq_unscaled, saddleCutoff_periodic]
  exact isingTorusHomotopy_shift hp q 1 (t * δ * saddleCutoff p α ρ₁ ρ₂ w) w i

lemma primeTorusHomotopy_contDiff {p : ℕ} (hp : 1 ≤ p) {q : ℝ} (hq : |q| < 1)
    (α ρ₁ ρ₂ δ : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (fun t => primeTorusHomotopy p q α ρ₁ ρ₂ t δ)) := by
  rw [contDiff_pi]
  intro a
  have hlift_c : ∀ k : Fin p, ContDiff ℝ ⊤ (fun v : Fin (p - 1) → ℝ => liftTorus p v k) := by
    intro k; unfold liftTorus; split_ifs with h
    · exact contDiff_apply ℝ (fun _ : Fin (p - 1) => ℝ) (⟨k.val, h⟩ : Fin (p - 1))
    · exact (ContDiff.sum fun c _ => contDiff_apply ℝ (fun _ : Fin (p - 1) => ℝ) c).neg
  have hB_c : ContDiff ℝ ⊤ (fun v : Fin (p - 1) → ℝ =>
      torusDisplacementB p (isingAuxG q) (liftTorus p v) ⟨a.val, by omega⟩) := by
    unfold torusDisplacementB
    exact ((ContDiff.sum fun k _ => (isingAuxG_contDiff hq).comp (hlift_c k)).div_const _).sub
      ((isingAuxG_contDiff hq).comp (hlift_c ⟨a.val, by omega⟩))
  have h1 : ContDiff ℝ ⊤ (fun pr : ℝ × (Fin (p - 1) → ℝ) => (pr.2 a : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ (fun _ : Fin (p - 1) => ℝ) a).comp contDiff_snd)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun pr : ℝ × (Fin (p - 1) → ℝ) =>
      ((pr.1 * δ * saddleCutoff p α ρ₁ ρ₂ pr.2 : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp
      (((contDiff_fst.mul contDiff_const).of_le le_top).mul
        ((saddleCutoff_contDiff p α ρ₁ ρ₂).comp (contDiff_snd.of_le le_top)))
  have h3 : ContDiff ℝ ⊤ (fun pr : ℝ × (Fin (p - 1) → ℝ) =>
      (torusDisplacementB p (isingAuxG q) (liftTorus p pr.2) ⟨a.val, by omega⟩ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hB_c.comp contDiff_snd)
  exact ((h1.of_le le_top).add (((contDiff_const.of_le le_top).mul h2).mul (h3.of_le le_top))).of_le
    (by simp)

lemma primeTorusHomotopy_neg {p : ℕ} (q α ρ₁ ρ₂ t δ : ℝ) (w : Fin (p - 1) → ℝ) :
    primeTorusHomotopy p q α ρ₁ ρ₂ t δ (-w) = -primeTorusHomotopy p q α ρ₁ ρ₂ t δ w := by
  have hlift : ∀ k : Fin p, liftTorus p (-w) k = -liftTorus p w k := fun k => by
    unfold liftTorus; split_ifs
    · rfl
    · simp [Finset.sum_neg_distrib]
  have hB : ∀ k : Fin p,
      torusDisplacementB p (isingAuxG q) (liftTorus p (-w)) k =
        -torusDisplacementB p (isingAuxG q) (liftTorus p w) k := fun k => by
    unfold torusDisplacementB
    simp_rw [hlift, isingAuxG_neg, Finset.sum_neg_distrib]
    ring
  ext a
  simp only [primeTorusHomotopy, Pi.neg_apply, saddleCutoff_neg, hB, Complex.ofReal_neg]
  ring

lemma liftTorusC_primeTorusHomotopy {p : ℕ} (hp : 1 ≤ p) (q α ρ₁ ρ₂ t δ : ℝ)
    (w : Fin (p - 1) → ℝ) (k : Fin p) :
    liftTorusC p (primeTorusHomotopy p q α ρ₁ ρ₂ t δ w) k =
      (liftTorus p w k : ℂ) + Complex.I * ((t * δ * saddleCutoff p α ρ₁ ρ₂ w : ℝ) : ℂ) *
        (torusDisplacementB p (isingAuxG q) (liftTorus p w) k : ℂ) := by
  rw [primeTorusHomotopy_eq_unscaled, liftTorusC_isingTorusHomotopy hp]
  simp

lemma det_torusJac_of_eq_ofReal_nhd {m : ℕ} {ψ : (Fin m → ℝ) → (Fin m → ℂ)} {w : Fin m → ℝ}
    (hev : ψ =ᶠ[𝓝 w] fun v a => (v a : ℂ)) :
    Matrix.det (torusJac ψ w) = 1 := by
  have hJ : torusJac ψ w = 1 := by
    ext a b
    have hev_a : (fun v => ψ v a) =ᶠ[𝓝 w] (fun v => (v a : ℂ)) :=
      hev.mono fun v hv => congrFun hv a
    have hfd : fderiv ℝ (fun v => (v a : ℂ)) w (Pi.single b (1 : ℝ)) =
        if a = b then (1 : ℂ) else 0 := by
      have hlin : HasFDerivAt (fun v : Fin m → ℝ => (v a : ℂ))
          (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a)) w :=
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a)).hasFDerivAt
      rw [hlin.fderiv]
      change ((Pi.single (M := fun _ : Fin m => ℝ) b (1 : ℝ) a : ℝ) : ℂ) = if a = b then (1 : ℂ) else 0
      by_cases hab : a = b <;> simp [hab]
    change fderiv ℝ (fun v => ψ v a) w (Pi.single b 1) = (1 : Matrix (Fin m) (Fin m) ℂ) a b
    rw [hev_a.fderiv_eq, hfd, Matrix.one_apply]
  rw [hJ, Matrix.det_one]

/-- Exact coordinate shift identity near the physical saddle `w_+^* = (α, ..., α)` for `α = 2π j / p`:
`liftTorus p (w_+^* + v) k` equals `α + liftTorus p v k` for `k < p - 1`, and equals
`α + liftTorus p v (p - 1) - 2π j` for `k = p - 1`! -/
lemma liftTorus_add_const_saddle {p : ℕ} (hp1 : 1 ≤ p) (j : ℤ) (v : Fin (p - 1) → ℝ) (k : Fin p) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    liftTorus p ((fun _ : Fin (p - 1) => α) + v) k =
      if k.val < p - 1 then α + liftTorus p v k
      else α + liftTorus p v k - 2 * Real.pi * (j : ℝ) := by
  intro α
  unfold liftTorus
  split_ifs with h
  · simp [Pi.add_apply]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpa : (p : ℝ) * α = 2 * Real.pi * (j : ℝ) := by
      dsimp only [α]; field_simp [hp_ne]
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hsub]
    linarith

lemma cos_liftTorus_saddle_shift {p : ℕ} (hp1 : 1 ≤ p) (j : ℤ) (v : Fin (p - 1) → ℝ) (k : Fin p) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    Real.cos (liftTorus p ((fun _ : Fin (p - 1) => α) + v) k - α) = Real.cos (liftTorus p v k) := by
  intro α
  rw [liftTorus_add_const_saddle hp1 j v k]
  split_ifs
  · congr 1; ring
  · rw [show α + liftTorus p v k - 2 * Real.pi * (j : ℝ) - α =
        liftTorus p v k + ((-j : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]

/-- **Quantitative Equivalence Between Torus Distance `saddleDistSq` and Euclidean Distance `‖liftToZeroSum (w - w_*)‖`:**
Near `w_+^* = (α, ..., α)` on `angleCube (p - 1)`, `saddleDistSq p α w ≤ ρ_max` forces
`|liftTorus p (w - w_*) k| ≤ 1/2` for all `k : Fin p` and
`(1/2) ‖liftToZeroSum p hp1 (w - w_*)‖^2 ≤ saddleDistSq p α w ≤ ‖liftToZeroSum p hp1 (w - w_*)‖^2`! -/
lemma saddleDistSq_near_saddle {p : ℕ} (hp1 : 1 ≤ p) (j : ℤ)
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2)) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let w_star : Fin (p - 1) → ℝ := fun _ => α
    ∃ ρ_max > 0, ∀ w ∈ angleCube (p - 1), saddleDistSq p α w ≤ ρ_max →
      let t := liftToZeroSum p hp1 (w - w_star)
      (∀ k : Fin p, |t.1.ofLp k| ≤ 1 / 2) ∧
      (1 / 2) * ‖t‖ ^ 2 ≤ saddleDistSq p α w ∧
      saddleDistSq p α w ≤ ‖t‖ ^ 2 := by
  intro α w_star
  set δ_ang : ℝ := min (1 / 2) (min (α / 2) ((Real.pi / 2 - α) / 2))
  have hδ_pos : 0 < δ_ang := lt_min (by norm_num) (lt_min (half_pos hα.1) (half_pos (sub_pos.mpr hα.2)))
  have hδ_lt_pi2 : δ_ang < Real.pi / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith [hα.1, hα.2])
  have hδ_lt_1 : δ_ang < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hcos_δ_pos : 0 < Real.cos δ_ang :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ_lt_pi2⟩
  have hcos_δ_lt1 : Real.cos δ_ang < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hδ_pos.le, by linarith [hδ_lt_pi2, Real.pi_pos]⟩ hδ_pos
    simpa [Real.cos_zero] using h
  set ρ_max : ℝ := min (1 / (8 * (p : ℝ) ^ 2)) (2 * (1 - Real.cos δ_ang))
  have hρ_pos : 0 < ρ_max := lt_min (by positivity) (by linarith)
  refine ⟨ρ_max, hρ_pos, fun w hw hdist => ?_⟩
  intro t
  have hterm_le : ∀ k : Fin p, 2 * (1 - Real.cos (liftTorus p w k - α)) ≤ ρ_max := fun k =>
    (Finset.single_le_sum (fun i _ => by linarith [Real.cos_le_one (liftTorus p w i - α)])
      (Finset.mem_univ k)).trans hdist
  have hcoord_small : ∀ a : Fin (p - 1), |w a - α| ≤ 1 / (2 * (p : ℝ)) := by
    intro a
    have hta : 2 * (1 - Real.cos (w a - α)) ≤ ρ_max := by
      have hk := hterm_le ⟨a.val, by omega⟩
      simpa [liftTorus, a.isLt] using hk
    have hcos_ge : Real.cos δ_ang ≤ Real.cos (w a - α) := by
      have := hta.trans (min_le_right _ _); linarith
    have hwa_Icc : w a ∈ Icc (-Real.pi) Real.pi := hw a trivial
    have hge_neg_pi : -Real.pi ≤ w a - α := by
      by_contra hlt; push Not at hlt
      have hshift : w a - α + 2 * Real.pi ∈ Ioo (Real.pi / 2) Real.pi :=
        ⟨by linarith [hwa_Icc.1, hα.2], by linarith⟩
      have hcos_neg : Real.cos (w a - α) < 0 := by
        rw [← Real.cos_add_two_pi (w a - α)]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt hshift.1 (by linarith [hshift.2, Real.pi_pos])
      linarith
    have hle_pi : w a - α ≤ Real.pi := by linarith [hwa_Icc.2, hα.1]
    have habs_le_δ : |w a - α| ≤ δ_ang := by
      by_contra hgt; push Not at hgt
      have h1 := Real.strictAntiOn_cos
        ⟨hδ_pos.le, by linarith [hδ_lt_pi2, Real.pi_pos]⟩
        ⟨abs_nonneg _, abs_le.mpr ⟨hge_neg_pi, hle_pi⟩⟩ hgt
      rw [Real.cos_abs] at h1; linarith
    have h1 : (w a - α) ^ 2 / 2 ≤ 2 * (1 - Real.cos (w a - α)) :=
      (two_mul_one_sub_cos_bounds (habs_le_δ.trans hδ_lt_1.le)).1
    have h2 : (w a - α) ^ 2 ≤ 1 / (4 * (p : ℝ) ^ 2) := by
      have hle := hta.trans (min_le_left _ _)
      have h8 : 2 * (1 / (8 * (p : ℝ) ^ 2)) = 1 / (4 * (p : ℝ) ^ 2) := by ring
      linarith
    have h3 : (w a - α) ^ 2 ≤ (1 / (2 * (p : ℝ))) ^ 2 := by
      convert h2 using 1; ring
    have h4 : |w a - α| ^ 2 ≤ (1 / (2 * (p : ℝ))) ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (w a - α), show (0 : ℝ) ≤ 1 / (2 * (p : ℝ)) by positivity]
  have ht_le_half : ∀ k : Fin p, |t.1.ofLp k| ≤ 1 / 2 := by
    intro k
    change |liftTorus p (w - w_star) k| ≤ 1 / 2
    unfold liftTorus; split_ifs with h
    · have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp1
      calc |w ⟨k.val, h⟩ - α| ≤ 1 / (2 * (p : ℝ)) := hcoord_small ⟨k.val, h⟩
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    · rw [abs_neg]
      calc |∑ a : Fin (p - 1), (w a - α)|
          ≤ ∑ a : Fin (p - 1), |w a - α| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin (p - 1), (1 / (2 * (p : ℝ))) := Finset.sum_le_sum fun a _ => hcoord_small a
        _ = ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ)) := by simp [div_eq_mul_inv]
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) two_pos]
            have : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
            linarith
  have hw_eq : w = w_star + (w - w_star) := by ext a; simp
  have hcos_eq : ∀ k : Fin p, Real.cos (liftTorus p w k - α) = Real.cos (t.1.ofLp k) := fun k => by
    conv_lhs => rw [hw_eq]
    exact cos_liftTorus_saddle_shift hp1 j (w - w_star) k
  have hnorm_sq : ‖t‖ ^ 2 = ∑ k : Fin p, (t.1.ofLp k) ^ 2 := by
    change ‖t.1‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  refine ⟨ht_le_half, ?_, ?_⟩
  · rw [hnorm_sq, saddleDistSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hcos_eq k]
    have := (two_mul_one_sub_cos_bounds ((ht_le_half k).trans (by norm_num))).1
    linarith
  · rw [hnorm_sq, saddleDistSq]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hcos_eq k]
    exact (two_mul_one_sub_cos_bounds ((ht_le_half k).trans (by norm_num))).2

/-- **Region 4a (Non-Saddle Equal-Angle Tube at `n = p`):**
For every odd prime `p ≥ 3`, `j : ℤ` (`p ∤ j`), `α = 2π j / p ∈ (0, π/2)`, and ANY `ρ₂ > 0`,
constructs an open set `O_eq_ns` covering all non-saddle equal-angle points
`E_eq \ ({ρ_+ < ρ₂} ∪ {ρ_- < ρ₂})` and a radius `r_eq > 0` such that slit and collective-pole-free
bounds hold for ALL `s ∈ Metric.ball ζ r_eq`, `τ ∈ [0, r_eq)`, and `w ∈ O_eq_ns`! -/
lemma prime_region4a_nonsaddle_tube {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (j : ℤ) (_hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2))
    {c_star ρ₂ : ℝ} (hc_star_pos : 0 < c_star) (hρ₂_pos : 0 < ρ₂)
    (hgbar_bd : ∀ w ∈ angleCube (p - 1),
      |(∑ k : Fin p, isingAuxG (2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1)
        (liftTorus p w k)) / (p : ℝ)| ≤ 1 - c_star) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let q : ℝ := 2 * Real.cos α - 1
    ∃ (O_eq_ns : Set (Fin (p - 1) → ℝ)) (r_eq : ℝ),
      IsOpen O_eq_ns ∧ 0 < r_eq ∧
      (∀ w ∈ angleCube (p - 1),
        (∀ k : Fin p, q ≤ Real.cos (liftTorus p w k)) →
        (∀ i k : Fin p, Real.cos (liftTorus p w i) = Real.cos (liftTorus p w k) ∧
          Real.sin (liftTorus p w i) = Real.sin (liftTorus p w k)) →
        ρ₂ ≤ saddleDistSq p α w → ρ₂ ≤ saddleDistSq p (-α) w → w ∈ O_eq_ns) ∧
      (∀ s ∈ Metric.ball ζ r_eq, ∀ τ : ℝ, 0 ≤ τ → τ < r_eq → ∀ w ∈ O_eq_ns,
        (∀ k : Fin p, s + s⁻¹ - Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 τ w) k) ∈ isingSlitDomain) ∧
        Complex.sinh ((∑ k : Fin p,
          isingDisp s (liftTorusC p (isingTorusHomotopy p q 1 τ w) k)) / 2) ≠ 0) := by
  intro α ζ q
  set C₀ : ℝ := 2 * Real.cos α
  have hp_pos : 0 < p := hp.pos
  have hp1 : 1 ≤ p := hp_pos
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hcos_lt1 : Real.cos α < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h
  have hq : |q| < 1 := abs_lt.mpr ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hq_lo : -1 < q := (abs_lt.mp hq).1
  have hq_hi : q < 1 := (abs_lt.mp hq).2
  have hζ_eq : ζ = Complex.exp ((α : ℂ) * Complex.I) := by dsimp only [ζ]; congr 1; ring
  have hζ_ne0 : ζ ≠ 0 := by rw [hζ_eq]; exact Complex.exp_ne_zero _
  have hζ_sum : ζ + ζ⁻¹ = (C₀ : ℂ) := by
    rw [hζ_eq, ← Complex.exp_neg, show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    dsimp [C₀]; push_cast; ring
  have hlift_cont : ∀ k : Fin p, Continuous (fun w : Fin (p - 1) → ℝ => liftTorus p w k) := by
    intro k; unfold liftTorus; split_ifs with h
    · exact continuous_apply (⟨k.val, h⟩ : Fin (p - 1))
    · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
  have hliftC_cont : ∀ k : Fin p, Continuous (fun z : Fin (p - 1) → ℂ => liftTorusC p z k) := by
    intro k; unfold liftTorusC; split_ifs with h
    · exact continuous_apply (⟨k.val, h⟩ : Fin (p - 1))
    · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
  let E_eq_ns : Set (Fin (p - 1) → ℝ) :=
    {w ∈ angleCube (p - 1) |
      (∀ k : Fin p, q ≤ Real.cos (liftTorus p w k)) ∧
      (∀ i k : Fin p, Real.cos (liftTorus p w i) = Real.cos (liftTorus p w k) ∧
        Real.sin (liftTorus p w i) = Real.sin (liftTorus p w k)) ∧
      ρ₂ ≤ saddleDistSq p α w ∧ ρ₂ ≤ saddleDistSq p (-α) w}
  have hE_comp : IsCompact E_eq_ns := by
    have hcl1 : IsClosed {w : Fin (p - 1) → ℝ | ∀ k : Fin p, q ≤ Real.cos (liftTorus p w k)} := by
      have : {w : Fin (p - 1) → ℝ | ∀ k : Fin p, q ≤ Real.cos (liftTorus p w k)} =
          ⋂ k : Fin p, {w | q ≤ Real.cos (liftTorus p w k)} := by ext w; simp
      rw [this]
      exact isClosed_iInter fun k =>
        isClosed_le continuous_const (Real.continuous_cos.comp (hlift_cont k))
    have hcl2 : IsClosed {w : Fin (p - 1) → ℝ |
        ∀ i k : Fin p, Real.cos (liftTorus p w i) = Real.cos (liftTorus p w k) ∧
          Real.sin (liftTorus p w i) = Real.sin (liftTorus p w k)} := by
      have : {w : Fin (p - 1) → ℝ |
          ∀ i k : Fin p, Real.cos (liftTorus p w i) = Real.cos (liftTorus p w k) ∧
            Real.sin (liftTorus p w i) = Real.sin (liftTorus p w k)} =
          ⋂ i : Fin p, ⋂ k : Fin p,
            ({w | Real.cos (liftTorus p w i) = Real.cos (liftTorus p w k)} ∩
              {w | Real.sin (liftTorus p w i) = Real.sin (liftTorus p w k)}) := by ext w; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun k =>
        (isClosed_eq (Real.continuous_cos.comp (hlift_cont i))
          (Real.continuous_cos.comp (hlift_cont k))).inter
        (isClosed_eq (Real.continuous_sin.comp (hlift_cont i))
          (Real.continuous_sin.comp (hlift_cont k)))
    have hcl3 : IsClosed {w : Fin (p - 1) → ℝ | ρ₂ ≤ saddleDistSq p α w ∧ ρ₂ ≤ saddleDistSq p (-α) w} :=
      (isClosed_le continuous_const (saddleDistSq_contDiff p α).continuous).inter
        (isClosed_le continuous_const (saddleDistSq_contDiff p (-α)).continuous)
    have hE_eq : E_eq_ns = angleCube (p - 1) ∩
        ({w : Fin (p - 1) → ℝ | ∀ k : Fin p, q ≤ Real.cos (liftTorus p w k)} ∩
          {w : Fin (p - 1) → ℝ |
            ∀ i k : Fin p, Real.cos (liftTorus p w i) = Real.cos (liftTorus p w k) ∧
              Real.sin (liftTorus p w i) = Real.sin (liftTorus p w k)} ∩
          {w : Fin (p - 1) → ℝ | ρ₂ ≤ saddleDistSq p α w ∧ ρ₂ ≤ saddleDistSq p (-α) w}) := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E_eq_ns]; tauto
    rw [hE_eq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ((hcl1.inter hcl2).inter hcl3)
  let W_good : Set ((ℂ × ℝ) × (Fin (p - 1) → ℝ)) :=
    {pr | pr.1.1 ≠ 0 ∧
      (∀ k : Fin p, pr.1.1 + pr.1.1⁻¹ -
        Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 pr.1.2 pr.2) k) ∈ isingSlitDomain) ∧
      Complex.sinh ((∑ k : Fin p,
        isingDisp pr.1.1 (liftTorusC p (isingTorusHomotopy p q 1 pr.1.2 pr.2) k)) / 2) ≠ 0}
  have hΦ_joint_cont : Continuous (fun pr : (ℂ × ℝ) × (Fin (p - 1) → ℝ) =>
      isingTorusHomotopy p q 1 pr.1.2 pr.2) := by
    have h_eq : (fun pr : (ℂ × ℝ) × (Fin (p - 1) → ℝ) => isingTorusHomotopy p q 1 pr.1.2 pr.2) =
        fun pr => isingTorusHomotopy p q pr.1.2 1 pr.2 := by
      ext pr a; simp [isingTorusHomotopy]
    rw [h_eq]
    exact (isingTorusHomotopy_contDiff hp1 hq 1).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hW_good_open : IsOpen W_good := by
    let S0 : Set ((ℂ × ℝ) × (Fin (p - 1) → ℝ)) := {pr | pr.1.1 ≠ 0}
    have hS0 : IsOpen S0 := isOpen_ne.preimage (continuous_fst.comp continuous_fst)
    have hσ_cont : ContinuousOn (fun pr : (ℂ × ℝ) × (Fin (p - 1) → ℝ) => pr.1.1 + pr.1.1⁻¹) S0 :=
      (continuous_fst.comp continuous_fst).continuousOn.add
        ((continuous_fst.comp continuous_fst).continuousOn.inv₀ fun _ hpr => hpr)
    let S1 : Set ((ℂ × ℝ) × (Fin (p - 1) → ℝ)) :=
      S0 ∩ {pr | ∀ k : Fin p, pr.1.1 + pr.1.1⁻¹ -
        Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 pr.1.2 pr.2) k) ∈ isingSlitDomain}
    have hS1 : IsOpen S1 := by
      have heq : S1 = ⋂ k : Fin p, (S0 ∩ (fun pr : (ℂ × ℝ) × (Fin (p - 1) → ℝ) =>
          pr.1.1 + pr.1.1⁻¹ - Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 pr.1.2 pr.2) k)) ⁻¹'
          isingSlitDomain) := by
        ext pr; simp [S1]
        constructor
        · rintro ⟨h0, hk⟩ k; exact ⟨h0, hk k⟩
        · intro h; exact ⟨(h ⟨0, hp_pos⟩).1, fun k => (h k).2⟩
      rw [heq]
      exact isOpen_iInter_of_finite fun k =>
        (hσ_cont.sub (Complex.continuous_cos.comp ((hliftC_cont k).comp hΦ_joint_cont)).continuousOn).isOpen_inter_preimage
          hS0 isingSlitDomain_isOpen
    have hsinh_cont : ContinuousOn (fun pr : (ℂ × ℝ) × (Fin (p - 1) → ℝ) =>
        Complex.sinh ((∑ k : Fin p,
          isingDisp pr.1.1 (liftTorusC p (isingTorusHomotopy p q 1 pr.1.2 pr.2) k)) / 2)) S1 :=
      Complex.continuous_sinh.comp_continuousOn
        ((continuousOn_finsetSum _ fun k _ =>
          differentiableOn_isingGamma.continuousOn.comp
            ((hσ_cont.mono fun _ (hpr : _ ∈ S1) => hpr.1).sub
              (Complex.continuous_cos.comp ((hliftC_cont k).comp hΦ_joint_cont)).continuousOn)
            fun pr (hpr : pr ∈ S1) => hpr.2 k).div_const (2 : ℂ))
    have hW_eq : W_good = S1 ∩ (fun pr : (ℂ × ℝ) × (Fin (p - 1) → ℝ) =>
        Complex.sinh ((∑ k : Fin p,
          isingDisp pr.1.1 (liftTorusC p (isingTorusHomotopy p q 1 pr.1.2 pr.2) k)) / 2)) ⁻¹' {z | z ≠ 0} := by
      ext pr; simp [W_good, S1, S0, and_assoc]
    rw [hW_eq]
    exact hsinh_cont.isOpen_inter_preimage hS1 isOpen_ne
  have hE_in_W : ∀ w ∈ E_eq_ns, ((ζ, (0 : ℝ)), w) ∈ W_good := by
    intro w hw
    have hw_cube : w ∈ angleCube (p - 1) := hw.1
    have hcos_ge : ∀ k : Fin p, q ≤ Real.cos (liftTorus p w k) := hw.2.1
    have hall_cs : ∀ i k : Fin p, Real.cos (liftTorus p w i) = Real.cos (liftTorus p w k) ∧
        Real.sin (liftTorus p w i) = Real.sin (liftTorus p w k) := hw.2.2.1
    have hdist_pos : ρ₂ ≤ saddleDistSq p α w := hw.2.2.2.1
    have hdist_neg : ρ₂ ≤ saddleDistSq p (-α) w := hw.2.2.2.2
    have hΦ0 : ∀ k : Fin p, liftTorusC p (isingTorusHomotopy p q 1 0 w) k = (liftTorus p w k : ℂ) := by
      intro k; rw [liftTorusC_isingTorusHomotopy hp1]; simp
    have hcos_gt : ∀ k : Fin p, q < Real.cos (liftTorus p w k) := by
      intro k; refine lt_of_le_of_ne (hcos_ge k) fun heq => ?_
      have hg_all : ∀ i : Fin p, isingAuxG q (liftTorus p w i) = isingAuxG q (liftTorus p w k) := fun i => by
        unfold isingAuxG; rw [(hall_cs i k).1, (hall_cs i k).2]
      have hg_sq1 : isingAuxG q (liftTorus p w k) ^ 2 = 1 := by
        have h1q : 0 < 1 - q ^ 2 := by nlinarith [hq_lo, hq_hi]
        have hden : 0 < 1 - q * Real.cos (liftTorus p w k) := one_sub_q_cos_pos hq _
        unfold isingAuxG; rw [div_pow, mul_pow, Real.sq_sqrt h1q.le]
        have hsc : Real.sin (liftTorus p w k) ^ 2 = 1 - Real.cos (liftTorus p w k) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (liftTorus p w k)]
        rw [hsc, ← heq]; field_simp [hden.ne']
      have habs1 : |isingAuxG q (liftTorus p w k)| = 1 := by
        have : |isingAuxG q (liftTorus p w k)| ^ 2 = 1 := by rw [sq_abs, hg_sq1]
        nlinarith [abs_nonneg (isingAuxG q (liftTorus p w k))]
      have hmean : |(∑ i : Fin p, isingAuxG q (liftTorus p w i)) / (p : ℝ)| = 1 := by
        simp_rw [hg_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hp_r_pos.ne']
        exact habs1
      linarith [hgbar_bd w hw_cube]
    have hslit : ∀ k : Fin p, ζ + ζ⁻¹ -
        Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 0 w) k) ∈ isingSlitDomain := by
      intro k
      rw [hΦ0 k, hζ_sum, ← Complex.ofReal_cos, ← Complex.ofReal_sub]
      exact mem_isingSlitDomain_of_re_gt_neg_one
        (by rw [Complex.ofReal_re]; linarith [Real.cos_le_one (liftTorus p w k), hq_lo])
        (Or.inr (by rw [Complex.ofReal_re]; linarith [hcos_gt k]))
    refine ⟨hζ_ne0, hslit, ?_⟩
    set k₀ : Fin p := ⟨0, hp_pos⟩
    set x₀ : ℝ := liftTorus p w k₀
    set φ : ℝ := Real.arccos (C₀ - Real.cos x₀)
    have harg_Ioo : ∀ k : Fin p, -1 < C₀ - Real.cos (liftTorus p w k) ∧
        C₀ - Real.cos (liftTorus p w k) < 1 := fun k =>
      ⟨by linarith [Real.cos_le_one (liftTorus p w k), hq_lo], by linarith [hcos_gt k]⟩
    have hdisp_eq : ∀ k : Fin p,
        isingDisp ζ (liftTorusC p (isingTorusHomotopy p q 1 0 w) k) = -Complex.I * (φ : ℂ) := by
      intro k; unfold isingDisp
      rw [hΦ0 k, hζ_sum, ← Complex.ofReal_cos, ← Complex.ofReal_sub,
        isingGamma_of_real_Ioo (harg_Ioo k).1 (harg_Ioo k).2, (hall_cs k k₀).1]
    have hsum_eq : (∑ k : Fin p, isingDisp ζ (liftTorusC p (isingTorusHomotopy p q 1 0 w) k)) / 2 =
        -(((p : ℝ) * φ / 2 : ℝ) : ℂ) * Complex.I := by
      simp_rw [hdisp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum_eq, neg_mul, Complex.sinh_neg, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    intro hzero
    have hsin0 : Real.sin ((p : ℝ) * φ / 2) = 0 := by
      have h1 : ((Real.sin ((p : ℝ) * φ / 2) : ℝ) : ℂ) * Complex.I = 0 := neg_eq_zero.mp hzero
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right Complex.I_ne_zero)
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨m, hm⟩ := hsin0
    have hφ_eq : φ = 2 * Real.pi * (m : ℝ) / (p : ℝ) := by
      rw [eq_div_iff hp_r_pos.ne']; linarith
    have hex_shift : ∀ k : Fin p, ∃ r : ℤ, liftTorus p w k = x₀ + 2 * Real.pi * (r : ℝ) := by
      intro k
      have hcos_eq := (hall_cs k k₀).1
      have hsin_eq := (hall_cs k k₀).2
      rw [Real.cos_eq_cos_iff] at hcos_eq
      obtain ⟨r, hr | hr⟩ := hcos_eq
      · exact ⟨-r, by push_cast; linarith⟩
      · have hsin_neg : Real.sin (liftTorus p w k) = -Real.sin x₀ := by
          have hk_eq : liftTorus p w k = -x₀ + (r : ℝ) * (2 * Real.pi) := by linarith
          rw [hk_eq, Real.sin_add_int_mul_two_pi, Real.sin_neg]
        have hsin_x0_0 : Real.sin x₀ = 0 := by linarith
        rw [Real.sin_eq_zero_iff] at hsin_x0_0
        obtain ⟨u, hu⟩ := hsin_x0_0
        exact ⟨r - u, by push_cast; linarith⟩
    choose r hr using hex_shift
    have hsum_w := sum_liftTorus_eq_zero hp_pos w
    simp_rw [hr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum_w
    set K : ℤ := -(∑ k : Fin p, r k)
    have hx0_eq : x₀ = 2 * Real.pi * (K : ℝ) / (p : ℝ) := by
      rw [eq_div_iff hp_r_pos.ne']; dsimp [K]; push_cast; linarith
    have hcoll : Real.cos x₀ + Real.cos φ = 2 * Real.cos α := by
      dsimp only [φ]
      rw [Real.cos_arccos (harg_Ioo k₀).1.le (harg_Ioo k₀).2.le]
      dsimp only [C₀]; ring
    -- Apply `IsingTorsion.odd_nickel_torsion` to `x = exp(i x₀)`, `y = exp(i φ)`, `z = ζ`!
    let xC : ℂ := Complex.exp (Complex.I * (x₀ : ℂ))
    let yC : ℂ := Complex.exp (Complex.I * (φ : ℂ))
    have hpow : ∀ (a : ℤ) (θ : ℝ), θ = 2 * Real.pi * (a : ℝ) / (p : ℝ) →
        Complex.exp (Complex.I * (θ : ℂ)) ^ p = 1 := fun a θ hθ => by
      rw [← Complex.exp_nat_mul]
      have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
      have hmul : (p : ℂ) * (Complex.I * (θ : ℂ)) = (a : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hθ]; push_cast; field_simp [hpc]
      rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
    have htrace : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) + (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
        2 * (Real.cos θ : ℂ) := fun θ => by
      rw [← Complex.exp_neg, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have heqn : 2 * (ζ + ζ⁻¹) = xC + xC⁻¹ + yC + yC⁻¹ := by
      dsimp only [ζ, xC, yC]
      rw [htrace α, htrace x₀, add_assoc, htrace φ]
      have hC : ((Real.cos x₀ : ℂ) + (Real.cos φ : ℂ)) = 2 * (Real.cos α : ℂ) := by exact_mod_cast hcoll
      linear_combination -2 * hC
    have htors := IsingTorsion.odd_nickel_torsion hp_odd hp_pos
      (hpow K x₀ hx0_eq) (hpow m φ hφ_eq) (hpow j α rfl) heqn
    -- `ζ = xC ∨ ζ * xC = 1` forces `saddleDistSq p α w = 0` or `saddleDistSq p (-α) w = 0`!
    have hcs_x : ∀ k : Fin p,
        (Real.cos x₀ = Real.cos α ∧ Real.sin x₀ = Real.sin α → Real.cos (liftTorus p w k - α) = 1) ∧
        (Real.cos x₀ = Real.cos α ∧ Real.sin x₀ = -Real.sin α → Real.cos (liftTorus p w k - (-α)) = 1) := by
      intro k
      constructor
      · rintro ⟨hc, hs⟩
        rw [Real.cos_sub, (hall_cs k k₀).1, (hall_cs k k₀).2, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
      · rintro ⟨hc, hs⟩
        rw [sub_neg_eq_add, Real.cos_add, (hall_cs k k₀).1, (hall_cs k k₀).2, hc, hs]
        linarith [Real.sin_sq_add_cos_sq α]
    rcases htors.2 with hzx | hzx
    · have hre := congrArg Complex.re hzx
      have him := congrArg Complex.im hzx
      change (Complex.exp (Complex.I * (α : ℂ))).re = (Complex.exp (Complex.I * (x₀ : ℂ))).re at hre
      change (Complex.exp (Complex.I * (α : ℂ))).im = (Complex.exp (Complex.I * (x₀ : ℂ))).im at him
      rw [mul_comm Complex.I (α : ℂ), mul_comm Complex.I (x₀ : ℂ),
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hre
      rw [mul_comm Complex.I (α : ℂ), mul_comm Complex.I (x₀ : ℂ),
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at him
      have h0 : saddleDistSq p α w = 0 := by
        unfold saddleDistSq
        exact Finset.sum_eq_zero fun k _ => by rw [(hcs_x k).1 ⟨hre.symm, him.symm⟩]; ring
      linarith
    · have hx_inv : xC = ζ⁻¹ := by
        have := congrArg (ζ⁻¹ * ·) hzx
        rw [← mul_assoc, inv_mul_cancel₀ hζ_ne0, one_mul, mul_one] at this; exact this
      have hre := congrArg Complex.re hx_inv
      have him := congrArg Complex.im hx_inv
      have hinv_exp : ζ⁻¹ = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
        rw [hζ_eq, ← Complex.exp_neg]; congr 1; push_cast; ring
      rw [hinv_exp] at hre him
      dsimp only [xC] at hre him
      rw [mul_comm Complex.I (x₀ : ℂ), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg] at hre
      rw [mul_comm Complex.I (x₀ : ℂ), Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg] at him
      have h0 : saddleDistSq p (-α) w = 0 := by
        unfold saddleDistSq
        exact Finset.sum_eq_zero fun k _ => by rw [(hcs_x k).2 ⟨hre, him⟩]; ring
      linarith
  obtain ⟨U_eq, hU_eq_open, hζ0_Ueq, O_eq_ns, hO_open, hE_sub, hUO_sub⟩ :=
    compact_tube_open hW_good_open hE_comp hE_in_W
  obtain ⟨r_eq, hr_eq_pos, hr_eq_ball⟩ := Metric.isOpen_iff.mp hU_eq_open (ζ, (0 : ℝ)) hζ0_Ueq
  refine ⟨O_eq_ns, r_eq, hO_open, hr_eq_pos,
    fun w hw h1 h2 h3 h4 => hE_sub ⟨hw, h1, h2, h3, h4⟩, fun s hs τ hτ0 hτ_lt w hw => ?_⟩
  have hmem : ((s, τ), w) ∈ W_good := by
    refine hUO_sub ⟨hr_eq_ball ?_, hw⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hs) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ0]; exact hτ_lt)
  exact ⟨hmem.2.1, hmem.2.2⟩

/-- Helper (Part 2 of Region 4b): slit containment and strict positivity `Re ∑ γ > 0` along the
radial ray `s = (1 - ε) ζ` (`ε ∈ (0, ε_max)`) for every homotopy parameter `τ ∈ [0, δ_max]`
inside the physical saddle ball `‖liftToZeroSum (w - w_*)‖ ≤ r₂`. -/
private lemma prime_region4b_ray_core {p : ℕ} (hp1 : 1 ≤ p) (j : ℤ)
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2))
    {ρ_ε ρ_w r_e r_w r_de r₂ g₀ v₀ L_g a_loc b_loc margin_loc M2_loc L_inv_loc m_sqrt_loc
      C_err δ_max ε_max : ℝ}
    (hρε_pos : 0 < ρ_ε) (hρw_pos : 0 < ρ_w) (hr_e : r_e = ρ_ε / 2) (hr_w : r_w = ρ_w / 2)
    (hrde_pos : 0 < r_de) (hr₂_rw : r₂ ≤ r_w / 2) (hr₂_rde : r₂ ≤ r_de / 2)
    (hg₀_pos : 0 < g₀) (hv₀_pos : 0 < v₀) (hLg_pos : 0 < L_g)
    (hmargin_pos : 0 < margin_loc) (hM2_nn : 0 ≤ M2_loc) (hLinv_pos : 0 < L_inv_loc)
    (hm_pos : 0 < m_sqrt_loc)
    (hCerr_eq : C_err = (p : ℝ) * (4 * L_g ^ 2) * (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc))
    (hδ_rw8 : δ_max ≤ r_w / 8) (hδ_rde8 : δ_max ≤ r_de / 8) (hδ_quarter : δ_max ≤ 1 / 4)
    (hδ_margin : δ_max ≤ Real.sqrt (margin_loc / 8)) (hδ_cov : δ_max ≤ v₀ * g₀ / (2 * (C_err + 1)))
    (hε_re : ε_max ≤ r_e) (hε_rde2 : ε_max ≤ r_de / 2)
    (hslit_poly : ∀ {ε z : ℂ}, ‖ε‖ ≤ ρ_ε → ‖z‖ ≤ ρ_w →
      let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
      let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
      (1 - ε) * ζ ≠ 0 ∧
      (((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z)) ∈ isingSlitDomain)
    (hdEps_cont :
      let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
      let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
      ContinuousOn (fun pr : ℂ × ℂ =>
        (-ζ + ((1 - pr.1) ^ 2)⁻¹ * ζ⁻¹) / Complex.sinh (isingDispRay ζ pr.1 ((α : ℂ) + pr.2)))
        (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w))
    (hrde_sub :
      let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
      let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
      ∀ pr ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) r_de,
        1 < ((-ζ + ((1 - pr.1) ^ 2)⁻¹ * ζ⁻¹) /
          Complex.sinh (isingDispRay ζ pr.1 ((α : ℂ) + pr.2))).re)
    (hg_mono_lip :
      let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
      let C₀ : ℝ := 2 * Real.cos α
      let q : ℝ := C₀ - 1
      let V_fn : ℝ → ℝ := fun x => Real.sin x / Real.sqrt (1 - (C₀ - Real.cos x) ^ 2)
      ∀ x ∈ Icc (α - r₂) (α + r₂), ∀ y ∈ Icc (α - r₂) (α + r₂),
        (y ≤ x → g₀ * (x - y) ≤ isingAuxG q x - isingAuxG q y ∧
          v₀ * (x - y) ≤ V_fn x - V_fn y) ∧
        |isingAuxG q x - isingAuxG q y| ≤ L_g * |x - y|)
    (hmargin_lo : ∀ x ∈ Icc (2 * Real.pi * (j : ℝ) / (p : ℝ) - r₂)
      (2 * Real.pi * (j : ℝ) / (p : ℝ) + r₂),
      a_loc + margin_loc ≤ 2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - Real.cos x)
    (hmargin_hi : ∀ x ∈ Icc (2 * Real.pi * (j : ℝ) / (p : ℝ) - r₂)
      (2 * Real.pi * (j : ℝ) / (p : ℝ) + r₂),
      2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - Real.cos x + margin_loc ≤ b_loc)
    (hvt_loc : ∀ X ∈ Icc a_loc b_loc, ∀ Y : ℝ, |Y| ≤ 1 →
      |(isingGamma ((X : ℂ) + (Y : ℂ) * Complex.I)).re + Y / Real.sqrt (1 - X ^ 2)| ≤
        M2_loc * Y ^ 2)
    (hLinv_loc : ∀ X ∈ Icc a_loc b_loc, ∀ Y ∈ Icc a_loc b_loc,
      |1 / Real.sqrt (1 - X ^ 2) - 1 / Real.sqrt (1 - Y ^ 2)| ≤ L_inv_loc * |X - Y|)
    (hm_lb : ∀ X ∈ Icc a_loc b_loc, m_sqrt_loc ≤ Real.sqrt (1 - X ^ 2))
    {w : Fin (p - 1) → ℝ}
    (hr_le : ‖liftToZeroSum p hp1 (w - fun _ => 2 * Real.pi * (j : ℝ) / (p : ℝ))‖ ≤ r₂)
    {ε τ : ℝ} (hε : ε ∈ Ioo (0 : ℝ) ε_max) (hτ : τ ∈ Icc (0 : ℝ) δ_max) :
    (∀ k : Fin p,
      (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ))) +
      (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)))⁻¹ -
      Complex.cos (liftTorusC p (isingTorusHomotopy p (2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1) 1 τ w) k)
      ∈ isingSlitDomain) ∧
    Complex.sinh ((∑ k : Fin p,
      isingDisp (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)))
        (liftTorusC p (isingTorusHomotopy p (2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1) 1 τ w) k)) / 2) ≠ 0 := by
  let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  let q : ℝ := 2 * Real.cos α - 1
  change (∀ k : Fin p, (((1 - ε : ℝ) : ℂ) * ζ) + (((1 - ε : ℝ) : ℂ) * ζ)⁻¹ -
      Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 τ w) k) ∈ isingSlitDomain) ∧
    Complex.sinh ((∑ k : Fin p,
      isingDisp (((1 - ε : ℝ) : ℂ) * ζ)
        (liftTorusC p (isingTorusHomotopy p q 1 τ w) k)) / 2) ≠ 0
  set C₀ : ℝ := 2 * Real.cos α
  let w_star : Fin (p - 1) → ℝ := fun _ => α
  let V_fn : ℝ → ℝ := fun x => Real.sin x / Real.sqrt (1 - (C₀ - Real.cos x) ^ 2)
  let dEpsG : ℂ × ℂ → ℂ := fun pr =>
    (-ζ + ((1 - pr.1) ^ 2)⁻¹ * ζ⁻¹) / Complex.sinh (isingDispRay ζ pr.1 ((α : ℂ) + pr.2))
  have hp_pos : 0 < p := hp1
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hc_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hα.1, Real.pi_pos], hα.2⟩
  have hc_lt1 : Real.cos α < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith only [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h
  have hq : |q| < 1 := abs_lt.mpr ⟨by dsimp [q]; linarith only [hc_pos], by dsimp [q]; linarith only [hc_lt1]⟩
  have hζ_eq : ζ = Complex.exp ((α : ℂ) * Complex.I) := by dsimp only [ζ]; congr 1; ring
  have hζ_ne0 : ζ ≠ 0 := by rw [hζ_eq]; exact Complex.exp_ne_zero _
  have hζ_sum : ζ + ζ⁻¹ = (C₀ : ℂ) := by
    rw [hζ_eq, ← Complex.exp_neg, show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    dsimp [C₀]; push_cast; ring
  let t : Fin p → ℝ := fun k => liftTorus p (w - w_star) k
  let r : ℝ := ‖liftToZeroSum p hp1 (w - w_star)‖
  have ht_le : ∀ k : Fin p, |t k| ≤ r := fun k => by
    calc |t k| = ‖(liftToZeroSum p hp1 (w - w_star)).1.ofLp k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(liftToZeroSum p hp1 (w - w_star)).1‖ := PiLp.norm_apply_le _ k
      _ = r := rfl
  have hsum_t : ∑ k : Fin p, t k = 0 := sum_liftTorus_eq_zero hp1 (w - w_star)
  have hsum_t2 : ∑ k : Fin p, (t k) ^ 2 = r ^ 2 := by
    dsimp only [r]; change _ = ‖(liftToZeroSum p hp1 (w - w_star)).1‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
  let y : Fin p → ℝ := fun k => τ * torusDisplacementB p (isingAuxG q) (liftTorus p w) k
  let z : Fin p → ℂ := fun k => (t k : ℂ) + Complex.I * (y k : ℂ)
  have hcos_shift : ∀ k : Fin p,
      Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 τ w) k) =
      Complex.cos ((α : ℂ) + z k) := by
    intro k
    rw [liftTorusC_isingTorusHomotopy hp1, one_mul]
    have hw_eq : w = w_star + (w - w_star) := by ext a; simp
    conv_lhs => rw [hw_eq, liftTorus_add_const_saddle hp1 j (w - w_star) k]
    split_ifs
    · congr 1; rw [← hw_eq]; dsimp only [α, z, y, t]; push_cast; ring
    · rw [show ((α + liftTorus p (w - w_star) k - 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) +
            Complex.I * (τ : ℂ) * (torusDisplacementB p (isingAuxG q) (liftTorus p (w_star + (w - w_star))) k : ℂ) =
            ((α : ℂ) + z k) + ((-j : ℤ) : ℂ) * (2 * Real.pi : ℂ) by
          rw [← hw_eq]; dsimp only [α, z, y, t]; push_cast; ring,
        Complex.cos_add_int_mul_two_pi]
  have hB_le2 : ∀ k : Fin p, |torusDisplacementB p (isingAuxG q) (liftTorus p w) k| ≤ 2 := fun k => by
    unfold torusDisplacementB
    have hm : |(∑ i : Fin p, isingAuxG q (liftTorus p w i)) / (p : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hp_r_pos, div_le_one hp_r_pos]
      calc |∑ i : Fin p, isingAuxG q (liftTorus p w i)|
          ≤ ∑ i : Fin p, |isingAuxG q (liftTorus p w i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ => isingAuxG_abs_le_one hq _
        _ = (p : ℝ) := by simp
    calc |(∑ i : Fin p, isingAuxG q (liftTorus p w i)) / (p : ℝ) - isingAuxG q (liftTorus p w k)|
        ≤ _ + _ := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hm (isingAuxG_abs_le_one hq _)
      _ = 2 := by norm_num
  have hy_2τ : ∀ k : Fin p, |y k| ≤ 2 * τ := fun k => by
    dsimp only [y]; rw [abs_mul, abs_of_nonneg hτ.1]
    have h1 := mul_le_mul_of_nonneg_left (hB_le2 k) hτ.1
    linarith only [h1]
  have hτ_le_rw8 : τ ≤ r_w / 8 := hτ.2.trans hδ_rw8
  have hτ_le_rde8 : τ ≤ r_de / 8 := hτ.2.trans hδ_rde8
  have hz_norm_rw : ∀ k : Fin p, ‖z k‖ ≤ r_w := fun k => by
    calc ‖(t k : ℂ) + Complex.I * (y k : ℂ)‖
        ≤ ‖(t k : ℂ)‖ + ‖Complex.I * (y k : ℂ)‖ := norm_add_le _ _
      _ = |t k| + |y k| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ r₂ + 2 * τ := add_le_add ((ht_le k).trans hr_le) (hy_2τ k)
      _ ≤ r_w := by linarith only [hr₂_rw, hτ_le_rw8, hτ.1]
  have hz_norm_rde : ∀ k : Fin p, ‖z k‖ < r_de := fun k => by
    calc ‖(t k : ℂ) + Complex.I * (y k : ℂ)‖
        ≤ ‖(t k : ℂ)‖ + ‖Complex.I * (y k : ℂ)‖ := norm_add_le _ _
      _ = |t k| + |y k| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ r₂ + 2 * τ := add_le_add ((ht_le k).trans hr_le) (hy_2τ k)
      _ < r_de := by linarith only [hr₂_rde, hτ_le_rde8, hrde_pos]
  have hε_le_re : ε ≤ r_e := hε.2.le.trans hε_re
  have hε_lt_rde : ε < r_de := hε.2.trans_le (by linarith only [hε_rde2, hrde_pos])
  have hslit_k : ∀ k : Fin p,
      (((1 - ε : ℝ) : ℂ) * ζ) + (((1 - ε : ℝ) : ℂ) * ζ)⁻¹ -
        Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 τ w) k) ∈ isingSlitDomain := by
    intro k
    rw [hcos_shift k]
    have h1 : ‖(ε : ℂ)‖ ≤ ρ_ε := by
      rw [Complex.norm_real, Real.norm_of_nonneg hε.1.le]; linarith only [hε_le_re, hr_e, hρε_pos]
    have h2 : ‖z k‖ ≤ ρ_w := by linarith only [hz_norm_rw k, hr_w, hρw_pos]
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using (hslit_poly h1 h2).2
  refine ⟨hslit_k, sinh_ne_zero_of_re_pos ?_⟩
  rw [Complex.div_ofNat_re, Complex.re_sum]
  refine half_pos ?_
  have hdisp_eq : ∀ k : Fin p,
      isingDisp (((1 - ε : ℝ) : ℂ) * ζ) (liftTorusC p (isingTorusHomotopy p q 1 τ w) k) =
        isingDispRay ζ (ε : ℂ) ((α : ℂ) + z k) := fun k => by
    unfold isingDispRay isingDisp; rw [hcos_shift k]; simp
  simp_rw [hdisp_eq]
  -- Term I: `Re (γ(ε, α + z_k) - γ(0, α + z_k)) ≥ ε` via 1D FTC (`Re dEpsG ≥ 1`)!
  have hTermI : ∀ k : Fin p, ε ≤ (isingDispRay ζ (ε : ℂ) ((α : ℂ) + z k) -
      isingDispRay ζ 0 ((α : ℂ) + z k)).re := by
    intro k
    have hcont_k : ContinuousOn (fun s : ℝ => dEpsG ((s : ℂ), z k)) (Icc 0 ε) :=
      hdEps_cont.comp (Complex.continuous_ofReal.continuousOn.prodMk continuousOn_const)
        fun s hs => ⟨by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg hs.1]; exact hs.2.trans hε_le_re,
          by rw [Metric.mem_closedBall, dist_zero_right]; exact hz_norm_rw k⟩
    have hftc : isingDispRay ζ (ε : ℂ) ((α : ℂ) + z k) - isingDispRay ζ 0 ((α : ℂ) + z k) =
        ∫ s : ℝ in (0 : ℝ)..ε, dEpsG ((s : ℂ), z k) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) ε,
          HasDerivAt (fun v : ℝ => isingDispRay ζ (v : ℂ) ((α : ℂ) + z k)) (dEpsG ((s : ℂ), z k)) s := by
        intro s hs
        rw [uIcc_of_le hε.1.le] at hs
        have hs_le : ‖(s : ℂ)‖ ≤ ρ_ε := by
          rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; linarith only [hs.2, hε_le_re, hr_e, hρε_pos]
        have hsp := hslit_poly hs_le (by linarith only [hz_norm_rw k, hr_w, hρw_pos])
        have h1m : 1 - (s : ℂ) ≠ 0 := left_ne_zero_of_mul hsp.1
        have h1 : HasDerivAt (fun v : ℝ => (1 - (v : ℂ)) * ζ) (-ζ) s := by
          simpa using (((hasDerivAt_id s).ofReal_comp.const_sub (1 : ℂ)).mul_const ζ)
        have h2 : HasDerivAt (fun v : ℝ => ((1 - (v : ℂ)) * ζ)⁻¹) (((1 - (s : ℂ)) ^ 2)⁻¹ * ζ⁻¹) s := by
          refine (h1.inv hsp.1).congr_deriv ?_; field_simp [h1m, hζ_ne0]
        have harg := (h1.add h2).sub_const (Complex.cos ((α : ℂ) + z k))
        refine ((hasDerivAt_isingGamma hsp.2).scomp s harg).congr_deriv ?_
        dsimp only [dEpsG, isingDispRay, isingDisp, ζ, α]; simp only [smul_eq_mul, div_eq_mul_inv, one_mul]
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont_k.intervalIntegrable_of_Icc hε.1.le)).symm
    have hre_int : (∫ s : ℝ in (0 : ℝ)..ε, dEpsG ((s : ℂ), z k)).re =
        ∫ s : ℝ in (0 : ℝ)..ε, (dEpsG ((s : ℂ), z k)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hcont_k.intervalIntegrable_of_Icc hε.1.le)).symm
    rw [hftc, hre_int]
    calc ε = ∫ _s : ℝ in (0 : ℝ)..ε, (1 : ℝ) := by simp
      _ ≤ ∫ s : ℝ in (0 : ℝ)..ε, (dEpsG ((s : ℂ), z k)).re :=
        intervalIntegral.integral_mono_on hε.1.le intervalIntegrable_const
          ((Complex.continuous_re.comp_continuousOn hcont_k).intervalIntegrable_of_Icc hε.1.le)
          fun s hs => (hrde_sub ((s : ℂ), z k) (by
            rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right,
              Complex.norm_real, Real.norm_of_nonneg hs.1]
            exact max_lt (hs.2.trans_lt hε_lt_rde) (hz_norm_rde k))).le
  -- Term II: `∑_k Re (γ(0, α + z_k)) ≥ 0` via Chebyshev covariance + `isingGamma_vertical_taylor`!
  have hTermII : 0 ≤ ∑ k : Fin p, (isingDispRay ζ 0 ((α : ℂ) + z k)).re := by
    let x : Fin p → ℝ := fun k => α + t k
    have hx_in : ∀ k : Fin p, x k ∈ Icc (α - r₂) (α + r₂) := fun k =>
      ⟨by dsimp [x]; linarith only [(abs_le.mp ((ht_le k).trans hr_le)).1],
       by dsimp [x]; linarith only [(abs_le.mp ((ht_le k).trans hr_le)).2]⟩
    have hg_shift : ∀ k : Fin p, isingAuxG q (liftTorus p w k) = isingAuxG q (x k) := fun k => by
      have hw_eq : w = w_star + (w - w_star) := by ext a; simp
      conv_lhs => rw [hw_eq, liftTorus_add_const_saddle hp1 j (w - w_star) k]
      split_ifs
      · rfl
      · rw [show α + liftTorus p (w - w_star) k - 2 * Real.pi * (j : ℝ) =
            x k + ((-j : ℤ) : ℝ) * (2 * Real.pi) by push_cast; dsimp [x, t]; ring]
        unfold isingAuxG; rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    have hB_eq : ∀ k : Fin p,
        torusDisplacementB p (isingAuxG q) (liftTorus p w) k = torusDisplacementB p (isingAuxG q) x k := fun k => by
      unfold torusDisplacementB; simp_rw [hg_shift]
    have hB_lip : ∀ k : Fin p, |torusDisplacementB p (isingAuxG q) x k| ≤ 2 * L_g * r := fun k => by
      unfold torusDisplacementB
      have hrew : (∑ i : Fin p, isingAuxG q (x i)) / (p : ℝ) - isingAuxG q (x k) =
          (∑ i : Fin p, (isingAuxG q (x i) - isingAuxG q (x k))) / (p : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hp_r_pos.ne']
      rw [hrew, abs_div, abs_of_pos hp_r_pos, div_le_iff₀ hp_r_pos]
      calc |∑ i : Fin p, (isingAuxG q (x i) - isingAuxG q (x k))|
          ≤ ∑ i : Fin p, |isingAuxG q (x i) - isingAuxG q (x k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin p, (L_g * |x i - x k|) :=
          Finset.sum_le_sum fun i _ => (hg_mono_lip (x i) (hx_in i) (x k) (hx_in k)).2
        _ ≤ ∑ _i : Fin p, (L_g * (2 * r)) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by
            have : x i - x k = t i - t k := by dsimp [x]; ring
            rw [this]; calc |t i - t k| ≤ |t i| + |t k| := abs_sub _ _
              _ ≤ r + r := add_le_add (ht_le i) (ht_le k)
              _ = 2 * r := by ring) hLg_pos.le
        _ = 2 * L_g * r * (p : ℝ) := by simp; ring
    have hy_lip : ∀ k : Fin p, |y k| ≤ 2 * L_g * τ * r := fun k => by
      dsimp only [y]; rw [hB_eq k, abs_mul, abs_of_nonneg hτ.1]
      have h1 := mul_le_mul_of_nonneg_left (hB_lip k) hτ.1; linarith only [h1]
    have hy_le1 : ∀ k : Fin p, |y k| ≤ 1 := fun k => by
      have hτ4 : τ ≤ 1 / 4 := hτ.2.trans hδ_quarter
      linarith only [hy_2τ k, hτ4]
    have hcov_lb : v₀ * g₀ * r ^ 2 ≤ -(∑ k : Fin p, V_fn (x k) * torusDisplacementB p (isingAuxG q) x k) := by
      rw [chebyshev_velocity_covariance_identity hp_pos]
      have hpair_lb : ∀ i k : Fin p,
          v₀ * g₀ * (t i - t k) ^ 2 ≤ (V_fn (x i) - V_fn (x k)) * (isingAuxG q (x i) - isingAuxG q (x k)) := by
        intro i k
        have htx : x i - x k = t i - t k := by dsimp [x]; ring
        rcases le_total (x k) (x i) with hle | hle
        · have hm := (hg_mono_lip (x i) (hx_in i) (x k) (hx_in k)).1 hle
          rw [← htx]
          calc v₀ * g₀ * (x i - x k) ^ 2
              = (v₀ * (x i - x k)) * (g₀ * (x i - x k)) := by ring
            _ ≤ (V_fn (x i) - V_fn (x k)) * (isingAuxG q (x i) - isingAuxG q (x k)) :=
              mul_le_mul hm.2 hm.1 (mul_nonneg hg₀_pos.le (sub_nonneg.mpr hle))
                (le_trans (mul_nonneg hv₀_pos.le (sub_nonneg.mpr hle)) hm.2)
        · have hm := (hg_mono_lip (x k) (hx_in k) (x i) (hx_in i)).1 hle
          have hrew : (V_fn (x i) - V_fn (x k)) * (isingAuxG q (x i) - isingAuxG q (x k)) =
              (V_fn (x k) - V_fn (x i)) * (isingAuxG q (x k) - isingAuxG q (x i)) := by ring
          have hsq : (t i - t k) ^ 2 = (x k - x i) ^ 2 := by rw [← htx]; ring
          rw [hrew, hsq]
          calc v₀ * g₀ * (x k - x i) ^ 2
              = (v₀ * (x k - x i)) * (g₀ * (x k - x i)) := by ring
            _ ≤ (V_fn (x k) - V_fn (x i)) * (isingAuxG q (x k) - isingAuxG q (x i)) :=
              mul_le_mul hm.2 hm.1 (mul_nonneg hg₀_pos.le (sub_nonneg.mpr hle))
                (le_trans (mul_nonneg hv₀_pos.le (sub_nonneg.mpr hle)) hm.2)
      have hlagrange : ∑ i : Fin p, ∑ k : Fin p, (t i - t k) ^ 2 = 2 * (p : ℝ) * r ^ 2 := by
        have h1 : ∀ i k : Fin p, (t i - t k) ^ 2 = (t i) ^ 2 + (t k) ^ 2 - 2 * t i * t k := fun i k => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_t, mul_zero,
          Finset.sum_const_zero, sub_zero, hsum_t2]
        ring
      have hsum_ge : 2 * (p : ℝ) * (v₀ * g₀ * r ^ 2) ≤
          ∑ i : Fin p, ∑ k : Fin p, (V_fn (x i) - V_fn (x k)) * (isingAuxG q (x i) - isingAuxG q (x k)) := by
        calc 2 * (p : ℝ) * (v₀ * g₀ * r ^ 2)
            = v₀ * g₀ * (2 * (p : ℝ) * r ^ 2) := by ring
          _ = v₀ * g₀ * ∑ i : Fin p, ∑ k : Fin p, (t i - t k) ^ 2 := by rw [hlagrange]
          _ = ∑ i : Fin p, ∑ k : Fin p, v₀ * g₀ * (t i - t k) ^ 2 := by simp_rw [Finset.mul_sum]
          _ ≤ ∑ i : Fin p, ∑ k : Fin p, (V_fn (x i) - V_fn (x k)) * (isingAuxG q (x i) - isingAuxG q (x k)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpair_lb i k
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
      linarith only [hsum_ge]
    have hpt_err : ∀ k : Fin p,
        -(V_fn (x k) * y k) - (4 * L_g ^ 2) * (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc) * (τ ^ 2 * r ^ 2) ≤
          (isingDispRay ζ 0 ((α : ℂ) + z k)).re := by
      intro k
      have harg : (1 - (0 : ℂ)) * ζ + ((1 - (0 : ℂ)) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z k) =
          ((C₀ - Real.cos (x k) * Real.cosh (y k) : ℝ) : ℂ) +
            ((Real.sin (x k) * Real.sinh (y k) : ℝ) : ℂ) * Complex.I := by
        simp only [sub_zero, one_mul, hζ_sum]
        have hcos_p := cos_ofReal_add_I_mul_parts (x k) (y k)
        have hz_eq : (α : ℂ) + z k = (x k : ℂ) + Complex.I * (y k : ℂ) := by
          dsimp only [x, z]; push_cast; ring
        rw [hz_eq]
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.I_re, Complex.I_im, hcos_p.1]; ring
        · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_im, Complex.I_re, Complex.I_im, hcos_p.2]; ring
      unfold isingDispRay isingDisp
      rw [harg]
      set Xk : ℝ := C₀ - Real.cos (x k) * Real.cosh (y k)
      set Xk0 : ℝ := C₀ - Real.cos (x k)
      set Yk : ℝ := Real.sin (x k) * Real.sinh (y k)
      have hshc := real_sinh_cosh_unit_bounds (hy_le1 k)
      have hXk_diff : |Xk - Xk0| ≤ 2 * y k ^ 2 := by
        have hrew : Xk - Xk0 = -Real.cos (x k) * (Real.cosh (y k) - 1) := by dsimp [Xk, Xk0]; ring
        rw [hrew, abs_mul, abs_neg, abs_of_nonneg hshc.2.1]
        have h1 := mul_le_mul (Real.abs_cos_le_one (x k)) hshc.2.2.1 hshc.2.1 zero_le_one
        linarith only [h1]
      have hy_sq_m : 2 * y k ^ 2 ≤ margin_loc := by
        have hτ_m : τ ≤ Real.sqrt (margin_loc / 8) := hτ.2.trans hδ_margin
        have hτ2 : τ ^ 2 ≤ margin_loc / 8 := by
          calc τ ^ 2 ≤ Real.sqrt (margin_loc / 8) ^ 2 := pow_le_pow_left₀ hτ.1 hτ_m 2
            _ = margin_loc / 8 := Real.sq_sqrt (by positivity)
        have hy2 : y k ^ 2 ≤ 4 * τ ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hy_2τ k) 2
          rw [sq_abs] at h1; linarith only [h1]
        linarith only [hτ2, hy2]
      have hlo := hmargin_lo (x k) (hx_in k)
      have hhi := hmargin_hi (x k) (hx_in k)
      have hXk0_in : Xk0 ∈ Icc a_loc b_loc :=
        ⟨by dsimp [Xk0, C₀]; linarith only [hlo, hmargin_pos],
         by dsimp [Xk0, C₀]; linarith only [hhi, hmargin_pos]⟩
      have hXk_in : Xk ∈ Icc a_loc b_loc := by
        have h1 := (abs_le.mp hXk_diff).1; have h2 := (abs_le.mp hXk_diff).2
        exact ⟨by dsimp [Xk0, C₀] at *; linarith only [h1, hy_sq_m, hlo],
               by dsimp [Xk0, C₀] at *; linarith only [h2, hy_sq_m, hhi]⟩
      have hYk_abs : |Yk| ≤ 2 * |y k| := by
        dsimp [Yk]; rw [abs_mul]
        have h1 := mul_le_mul (Real.abs_sin_le_one (x k)) hshc.1 (abs_nonneg _) zero_le_one
        linarith only [h1]
      have hYk_le1 : |Yk| ≤ 1 := by
        have hτ4 : τ ≤ 1 / 4 := hτ.2.trans hδ_quarter
        linarith only [hYk_abs, hy_2τ k, hτ4]
      have hvt := hvt_loc Xk hXk_in Yk hYk_le1
      have hA : |Yk / Real.sqrt (1 - Xk ^ 2) - Yk / Real.sqrt (1 - Xk0 ^ 2)| ≤ 2 * L_inv_loc * y k ^ 2 := by
        have hrew : Yk / Real.sqrt (1 - Xk ^ 2) - Yk / Real.sqrt (1 - Xk0 ^ 2) =
            Yk * (1 / Real.sqrt (1 - Xk ^ 2) - 1 / Real.sqrt (1 - Xk0 ^ 2)) := by ring
        rw [hrew, abs_mul]
        calc |Yk| * |1 / Real.sqrt (1 - Xk ^ 2) - 1 / Real.sqrt (1 - Xk0 ^ 2)|
            ≤ 1 * (L_inv_loc * |Xk - Xk0|) :=
              mul_le_mul hYk_le1 (hLinv_loc Xk hXk_in Xk0 hXk0_in) (abs_nonneg _) zero_le_one
          _ ≤ L_inv_loc * (2 * y k ^ 2) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hXk_diff hLinv_pos.le
          _ = 2 * L_inv_loc * y k ^ 2 := by ring
      have hB : |Yk / Real.sqrt (1 - Xk0 ^ 2) - V_fn (x k) * y k| ≤ (2 / m_sqrt_loc) * y k ^ 2 := by
        have hrew : Yk / Real.sqrt (1 - Xk0 ^ 2) - V_fn (x k) * y k =
            (Real.sin (x k) / Real.sqrt (1 - Xk0 ^ 2)) * (Real.sinh (y k) - y k) := by
          dsimp [Yk, V_fn, Xk0]; ring
        have hsq_lb : m_sqrt_loc ≤ Real.sqrt (1 - Xk0 ^ 2) := hm_lb Xk0 hXk0_in
        have hsin_div : |Real.sin (x k) / Real.sqrt (1 - Xk0 ^ 2)| ≤ 1 / m_sqrt_loc := by
          rw [abs_div, abs_of_pos (lt_of_lt_of_le hm_pos hsq_lb)]
          exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hm_pos hsq_lb
        have hsh_sub : |Real.sinh (y k) - y k| ≤ 2 * y k ^ 2 := by
          have h3 : |y k| ^ 3 ≤ y k ^ 2 := by
            rw [pow_succ, sq_abs]
            exact mul_le_of_le_one_right (sq_nonneg _) (hy_le1 k)
          linarith only [hshc.2.2.2, h3]
        rw [hrew, abs_mul]
        calc |Real.sin (x k) / Real.sqrt (1 - Xk0 ^ 2)| * |Real.sinh (y k) - y k|
            ≤ (1 / m_sqrt_loc) * (2 * y k ^ 2) :=
              mul_le_mul hsin_div hsh_sub (abs_nonneg _) (by positivity)
          _ = (2 / m_sqrt_loc) * y k ^ 2 := by ring
      have hM2_Y : M2_loc * Yk ^ 2 ≤ 4 * M2_loc * y k ^ 2 := by
        have hsqY : Yk ^ 2 ≤ 4 * y k ^ 2 := by
          calc Yk ^ 2 = |Yk| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * |y k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hYk_abs 2
            _ = 4 * y k ^ 2 := by rw [mul_pow, sq_abs]; ring
        nlinarith only [hM2_nn, hsqY]
      have hy_sq_lip : y k ^ 2 ≤ 4 * L_g ^ 2 * (τ ^ 2 * r ^ 2) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hy_lip k) 2; rw [sq_abs] at h1; linarith only [h1]
      have htot_y : (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc) * y k ^ 2 ≤
          (4 * L_g ^ 2) * (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc) * (τ ^ 2 * r ^ 2) := by
        have hpos_c : 0 ≤ 4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc := by positivity
        have h1 := mul_le_mul_of_nonneg_left hy_sq_lip hpos_c; linarith only [h1]
      linarith only [(abs_le.mp hvt).1, (abs_le.mp hA).2, (abs_le.mp hB).2, hM2_Y, htot_y]
    have hsum_err := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt_err k
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_err
    have hlin_sum : -(∑ k : Fin p, V_fn (x k) * y k) =
        τ * (-(∑ k : Fin p, V_fn (x k) * torusDisplacementB p (isingAuxG q) x k)) := by
      dsimp only [y]; simp_rw [hB_eq, ← mul_assoc, mul_comm (V_fn _) τ, mul_assoc, ← Finset.mul_sum]; ring
    have hCerr_nn : 0 ≤ C_err := by rw [hCerr_eq]; positivity
    have hδ_small : C_err * τ ≤ v₀ * g₀ / 2 := by
      have h1 : τ ≤ v₀ * g₀ / (2 * (C_err + 1)) := hτ.2.trans hδ_cov
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C_err + 1))).mp h1
      nlinarith only [hτ.1, h2]
    have hcov_τ : τ * (v₀ * g₀ * r ^ 2) ≤ -(∑ k : Fin p, V_fn (x k) * y k) := by
      rw [hlin_sum]; exact mul_le_mul_of_nonneg_left hcov_lb hτ.1
    have hcerr_eq' : (p : ℝ) * (4 * L_g ^ 2 * (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc) * (τ ^ 2 * r ^ 2)) =
        (C_err * τ) * (τ * r ^ 2) := by rw [hCerr_eq]; ring
    have hmul : (C_err * τ) * (τ * r ^ 2) ≤ (v₀ * g₀ / 2) * (τ * r ^ 2) :=
      mul_le_mul_of_nonneg_right hδ_small (mul_nonneg hτ.1 (sq_nonneg r))
    have hhalf : (v₀ * g₀ / 2) * (τ * r ^ 2) ≤ τ * (v₀ * g₀ * r ^ 2) := by
      have hnn : 0 ≤ v₀ * g₀ * (τ * r ^ 2) :=
        mul_nonneg (mul_nonneg hv₀_pos.le hg₀_pos.le) (mul_nonneg hτ.1 (sq_nonneg r))
      linarith only [hnn]
    linarith only [hsum_err, hcov_τ, hcerr_eq', hmul, hhalf]
  have hsum_I := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hTermI k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Complex.sub_re, Finset.sum_sub_distrib] at hsum_I
  linarith only [hsum_I, hTermII, mul_pos hp_r_pos hε.1]

/-- Helper (Part 3 of Region 4b): at `s = ζ` (`ε = 0`) on the cutoff annulus `r₁ ≤ r ≤ r₂` and
every homotopy parameter `τ ∈ [0, δ_max]`, every coordinate stays in `isingSlitDomain` and
`0 < Im L_hom < 2π`, hence `sinh ((∑_k γ_k) / 2) ≠ 0`. -/
private lemma prime_region4b_annulus_core {p : ℕ} (hp1 : 1 ≤ p) (j : ℤ)
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2))
    {ρ_ε ρ_w r_w M_w ε₀_m r₁_m C_R r₁ r₂ δ_max : ℝ}
    (hρε_pos : 0 < ρ_ε) (hρw_pos : 0 < ρ_w) (hr_w : r_w = ρ_w / 2)
    (hMw_nn : 0 ≤ M_w) (hε₀m_pos : 0 < ε₀_m) (hCR_nn : 0 ≤ C_R)
    (hr₁_pos : 0 < r₁) (hr₂_rw : r₂ ≤ r_w / 2) (hr₂_r1m : r₂ ≤ r₁_m)
    (hr₂_pi : 4 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) * r₂ ^ 2 ≤
      Real.pi * Real.sin (2 * Real.pi * (j : ℝ) / (p : ℝ)))
    (hr₂_CR : C_R * r₂ ≤ Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) /
      (4 * Real.sin (2 * Real.pi * (j : ℝ) / (p : ℝ))))
    (hδ_rw8 : δ_max ≤ r_w / 8)
    (hδ_ann : δ_max ≤ Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) * r₁ ^ 2 /
      (8 * (p : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) / (p : ℝ)) * (M_w + 1)))
    (hslit_poly : ∀ {ε z : ℂ}, ‖ε‖ ≤ ρ_ε → ‖z‖ ≤ ρ_w →
      let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
      let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
      (1 - ε) * ζ ≠ 0 ∧
      (((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z)) ∈ isingSlitDomain)
    (hdW_cont :
      let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
      let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
      ContinuousOn (fun z : ℂ =>
        Complex.sin ((α : ℂ) + z) / Complex.sinh (isingDispRay ζ 0 ((α : ℂ) + z)))
        (Metric.closedBall (0 : ℂ) r_w))
    (hMw_bd :
      let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
      let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
      ∀ z ∈ Metric.closedBall (0 : ℂ) r_w,
        ‖Complex.sin ((α : ℂ) + z) / Complex.sinh (isingDispRay ζ 0 ((α : ℂ) + z))‖ ≤ M_w)
    (hR_m_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀_m, ∀ r ∈ Icc (0 : ℝ) r₁_m, ∀ ω : ZeroSumSphere p,
      ‖isingMorseRem p j ε r ω‖ ≤ C_R * (ε ^ 2 + ε * r + r ^ 3))
    {w : Fin (p - 1) → ℝ}
    (hr_ge : r₁ ≤ ‖liftToZeroSum p hp1 (w - fun _ => 2 * Real.pi * (j : ℝ) / (p : ℝ))‖)
    (hr_le : ‖liftToZeroSum p hp1 (w - fun _ => 2 * Real.pi * (j : ℝ) / (p : ℝ))‖ ≤ r₂)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) δ_max) :
    (∀ k : Fin p,
      Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)) +
      (Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)))⁻¹ -
      Complex.cos (liftTorusC p (isingTorusHomotopy p (2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1) 1 τ w) k)
      ∈ isingSlitDomain) ∧
    Complex.sinh ((∑ k : Fin p,
      isingDisp (Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)))
        (liftTorusC p (isingTorusHomotopy p (2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1) 1 τ w) k)) / 2) ≠ 0 := by
  let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  let q : ℝ := 2 * Real.cos α - 1
  change (∀ k : Fin p, ζ + ζ⁻¹ -
      Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 τ w) k) ∈ isingSlitDomain) ∧
    Complex.sinh ((∑ k : Fin p,
      isingDisp ζ (liftTorusC p (isingTorusHomotopy p q 1 τ w) k)) / 2) ≠ 0
  set c : ℝ := Real.cos α
  set u : ℝ := Real.sin α
  set D : ℂ := Complex.I * (c : ℂ) / (u : ℂ)
  let w_star : Fin (p - 1) → ℝ := fun _ => α
  let dWG : ℂ → ℂ := fun z =>
    Complex.sin ((α : ℂ) + z) / Complex.sinh (isingDispRay ζ 0 ((α : ℂ) + z))
  have hp_pos : 0 < p := hp1
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hα.1, Real.pi_pos], hα.2⟩
  have hu_pos : 0 < u := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith only [hα.2, Real.pi_pos])
  have hc_lt1 : c < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith only [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h
  have hq : |q| < 1 := abs_lt.mpr ⟨by dsimp [q, c]; linarith only [hc_pos], by dsimp [q, c]; linarith only [hc_lt1]⟩
  have hζ_eq : ζ = Complex.exp ((α : ℂ) * Complex.I) := by dsimp only [ζ]; congr 1; ring
  have hζ_ne0 : ζ ≠ 0 := by rw [hζ_eq]; exact Complex.exp_ne_zero _
  let t : Fin p → ℝ := fun k => liftTorus p (w - w_star) k
  let r : ℝ := ‖liftToZeroSum p hp1 (w - w_star)‖
  have hr_pos : 0 < r := lt_of_lt_of_le hr₁_pos hr_ge
  have ht_le : ∀ k : Fin p, |t k| ≤ r := fun k => by
    calc |t k| = ‖(liftToZeroSum p hp1 (w - w_star)).1.ofLp k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(liftToZeroSum p hp1 (w - w_star)).1‖ := PiLp.norm_apply_le _ k
      _ = r := rfl
  have hB_le2 : ∀ k : Fin p, |torusDisplacementB p (isingAuxG q) (liftTorus p w) k| ≤ 2 := fun k => by
    unfold torusDisplacementB
    have hm : |(∑ i : Fin p, isingAuxG q (liftTorus p w i)) / (p : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hp_r_pos, div_le_one hp_r_pos]
      calc |∑ i : Fin p, isingAuxG q (liftTorus p w i)|
          ≤ ∑ i : Fin p, |isingAuxG q (liftTorus p w i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ => isingAuxG_abs_le_one hq _
        _ = (p : ℝ) := by simp
    calc |(∑ i : Fin p, isingAuxG q (liftTorus p w i)) / (p : ℝ) - isingAuxG q (liftTorus p w k)|
        ≤ _ + _ := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hm (isingAuxG_abs_le_one hq _)
      _ = 2 := by norm_num
  let y : Fin p → ℝ := fun k => τ * torusDisplacementB p (isingAuxG q) (liftTorus p w) k
  let z : Fin p → ℂ := fun k => (t k : ℂ) + Complex.I * (y k : ℂ)
  have hy_2τ : ∀ k : Fin p, |y k| ≤ 2 * τ := fun k => by
    dsimp only [y]; rw [abs_mul, abs_of_nonneg hτ.1]
    have h1 := mul_le_mul_of_nonneg_left (hB_le2 k) hτ.1; linarith only [h1]
  have hτ_le_rw8 : τ ≤ r_w / 8 := hτ.2.trans hδ_rw8
  have hcos_shift : ∀ k : Fin p,
      Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 τ w) k) =
      Complex.cos ((α : ℂ) + z k) := by
    intro k
    rw [liftTorusC_isingTorusHomotopy hp1, one_mul]
    have hw_eq : w = w_star + (w - w_star) := by ext a; simp
    conv_lhs => rw [hw_eq, liftTorus_add_const_saddle hp1 j (w - w_star) k]
    split_ifs
    · congr 1; rw [← hw_eq]; dsimp only [α, z, y, t]; push_cast; ring
    · rw [show ((α + liftTorus p (w - w_star) k - 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) +
            Complex.I * (τ : ℂ) * (torusDisplacementB p (isingAuxG q) (liftTorus p (w_star + (w - w_star))) k : ℂ) =
            ((α : ℂ) + z k) + ((-j : ℤ) : ℂ) * (2 * Real.pi : ℂ) by
          rw [← hw_eq]; dsimp only [α, z, y, t]; push_cast; ring,
        Complex.cos_add_int_mul_two_pi]
  have hz_norm_rw : ∀ k : Fin p, ∀ s ∈ Icc (0 : ℝ) 1, ‖(t k : ℂ) + Complex.I * ((s * y k : ℝ) : ℂ)‖ ≤ r_w := by
    intro k s hs
    calc ‖(t k : ℂ) + Complex.I * ((s * y k : ℝ) : ℂ)‖
        ≤ ‖(t k : ℂ)‖ + ‖Complex.I * ((s * y k : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |t k| + |s * y k| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ r₂ + 2 * τ := add_le_add ((ht_le k).trans hr_le) (by
          rw [abs_mul, abs_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hy_2τ k))
      _ ≤ r_w := by linarith only [hr₂_rw, hτ_le_rw8, hτ.1]
  have hslit_k : ∀ k : Fin p, ζ + ζ⁻¹ -
      Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 τ w) k) ∈ isingSlitDomain := by
    intro k
    rw [hcos_shift k]
    have h := (hslit_poly (by rw [norm_zero]; exact hρε_pos.le)
      (by linarith only [hz_norm_rw k 1 ⟨zero_le_one, le_rfl⟩, hr_w, hρw_pos])).2
    simpa only [sub_zero, one_mul, z] using h
  refine ⟨hslit_k, ?_⟩
  let L_hom : ℂ := (∑ k : Fin p, isingDispRay ζ 0 ((α : ℂ) + z k)) + Complex.I * (p : ℂ) * (α : ℂ)
  let L_0 : ℂ := (∑ k : Fin p, isingDispRay ζ 0 ((α : ℂ) + (t k : ℂ))) + Complex.I * (p : ℂ) * (α : ℂ)
  let ω : ZeroSumSphere p :=
    ⟨r⁻¹ • liftToZeroSum p hp1 (w - w_star), by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      exact inv_mul_cancel₀ hr_pos.ne'⟩
  have hL0_eq : L_0 = isingMorseDenom p j 0 r ω := by
    unfold isingMorseDenom; dsimp only [L_0, ω, α, ζ]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    have hcoord : (r : ℂ) * ((r⁻¹ • liftToZeroSum p hp1 (w - w_star)).1.ofLp k : ℂ) = (t k : ℂ) := by
      change (r : ℂ) * ((r⁻¹ * t k : ℝ) : ℂ) = (t k : ℂ)
      rw [Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
        Complex.ofReal_one, one_mul]
    congr 1; congr 1; exact hcoord.symm
  have hR0_bd : ‖L_0 - D * (r : ℂ) ^ 2‖ ≤ C_R * r ^ 3 := by
    have hcont_R : ContinuousAt (fun e : ℝ => ‖isingMorseRem p j e r ω‖) 0 := by
      refine continuous_norm.continuousAt.comp ?_
      unfold isingMorseRem isingMorseDenom
      refine (ContinuousAt.add (tendsto_finsetSum Finset.univ fun k _ => ?_) continuousAt_const).sub
        ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).add continuousAt_const)
      have htk : ‖(r : ℂ) * (ω.1.1 k : ℂ)‖ ≤ ρ_w := by
        have h1 : (r : ℂ) * (ω.1.1 k : ℂ) = (t k : ℂ) := by
          change (r : ℂ) * ((r⁻¹ * t k : ℝ) : ℂ) = (t k : ℂ)
          rw [Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
            Complex.ofReal_one, one_mul]
        rw [h1, Complex.norm_real, Real.norm_eq_abs]; linarith only [ht_le k, hr_le, hr₂_rw, hr_w, hρw_pos]
      have harg_c : ContinuousAt (fun e : ℝ => ((1 - (e : ℂ)) * ζ) + ((1 - (e : ℂ)) * ζ)⁻¹ -
          Complex.cos ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ))) 0 := by
        have h1 : ContinuousAt (fun e : ℝ => (1 - (e : ℂ)) * ζ) 0 := by fun_prop
        exact (h1.add (h1.inv₀ (by simpa using hζ_ne0))).sub continuousAt_const
      have h0_slit : ((1 - ((0 : ℝ) : ℂ)) * ζ) + ((1 - ((0 : ℝ) : ℂ)) * ζ)⁻¹ -
          Complex.cos ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ)) ∈ isingSlitDomain := by
        simpa only [Complex.ofReal_zero] using (hslit_poly (by rw [norm_zero]; exact hρε_pos.le) htk).2
      exact ContinuousAt.comp
        (g := isingGamma)
        (f := fun e : ℝ => ((1 - (e : ℂ)) * ζ) + ((1 - (e : ℂ)) * ζ)⁻¹ -
          Complex.cos ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ)))
        (differentiableOn_isingGamma.continuousOn.continuousAt
          (isingSlitDomain_isOpen.mem_nhds h0_slit)) harg_c
    have hlim_L : Tendsto (fun e : ℝ => ‖isingMorseRem p j e r ω‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖L_0 - D * (r : ℂ) ^ 2‖) := by
      have h0 : ‖isingMorseRem p j 0 r ω‖ = ‖L_0 - D * (r : ℂ) ^ 2‖ := by
        unfold isingMorseRem; rw [← hL0_eq]; simp [D, c, u, α]
      rw [← h0]; exact hcont_R.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_R : Tendsto (fun e : ℝ => C_R * (e ^ 2 + e * r + r ^ 3)) (𝓝[>] (0 : ℝ))
        (𝓝 (C_R * r ^ 3)) := by
      have hc : Continuous (fun e : ℝ => C_R * (e ^ 2 + e * r + r ^ 3)) := by fun_prop
      have h0 : C_R * ((0 : ℝ) ^ 2 + 0 * r + r ^ 3) = C_R * r ^ 3 := by ring
      rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlim_L hlim_R ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀m_pos] with e he
    exact hR_m_bd e he r ⟨hr_pos.le, hr_le.trans hr₂_r1m⟩ ω
  have hdiff_hom : ‖L_hom - L_0‖ ≤ 2 * (p : ℝ) * M_w * τ := by
    have hrew : L_hom - L_0 = ∑ k : Fin p,
        (isingDispRay ζ 0 ((α : ℂ) + z k) - isingDispRay ζ 0 ((α : ℂ) + (t k : ℂ))) := by
      dsimp only [L_hom, L_0]; rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    rw [hrew]
    calc ‖∑ k : Fin p, _‖ ≤ ∑ k : Fin p, ‖isingDispRay ζ 0 ((α : ℂ) + z k) -
            isingDispRay ζ 0 ((α : ℂ) + (t k : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin p, (M_w * (2 * τ)) := Finset.sum_le_sum fun k _ => ?_
      _ = 2 * (p : ℝ) * M_w * τ := by simp; ring
    have hftc : isingDispRay ζ 0 ((α : ℂ) + z k) - isingDispRay ζ 0 ((α : ℂ) + (t k : ℂ)) =
        ∫ s : ℝ in (0 : ℝ)..1, dWG ((t k : ℂ) + Complex.I * ((s * y k : ℝ) : ℂ)) * (Complex.I * (y k : ℂ)) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun v : ℝ => isingDispRay ζ 0 ((α : ℂ) + ((t k : ℂ) + Complex.I * ((v * y k : ℝ) : ℂ))))
            (dWG ((t k : ℂ) + Complex.I * ((s * y k : ℝ) : ℂ)) * (Complex.I * (y k : ℂ))) s := by
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        have hsp := (hslit_poly (by rw [norm_zero]; exact hρε_pos.le)
          (by linarith only [hz_norm_rw k s hs, hr_w, hρw_pos])).2
        have hlin : HasDerivAt (fun v : ℝ => (α : ℂ) + ((t k : ℂ) + Complex.I * ((v * y k : ℝ) : ℂ)))
            (Complex.I * (y k : ℂ)) s := by
          have h1 : HasDerivAt (fun v : ℝ => ((v * y k : ℝ) : ℂ)) (y k : ℂ) s := by
            simpa using ((hasDerivAt_id s).mul_const (y k)).ofReal_comp
          simpa using ((h1.const_mul Complex.I).const_add (t k : ℂ)).const_add (α : ℂ)
        have hcos_d : HasDerivAt (fun v : ℝ => (1 - (0 : ℂ)) * ζ + ((1 - (0 : ℂ)) * ζ)⁻¹ -
            Complex.cos ((α : ℂ) + ((t k : ℂ) + Complex.I * ((v * y k : ℝ) : ℂ))))
            (Complex.sin ((α : ℂ) + ((t k : ℂ) + Complex.I * ((s * y k : ℝ) : ℂ))) *
              (Complex.I * (y k : ℂ))) s := by
          have hc := ((Complex.hasDerivAt_cos _).scomp s hlin).const_sub
            ((1 - (0 : ℂ)) * ζ + ((1 - (0 : ℂ)) * ζ)⁻¹)
          exact hc.congr_deriv (by simp [smul_eq_mul]; ring)
        refine ((hasDerivAt_isingGamma hsp).scomp s hcos_d).congr_deriv ?_
        dsimp only [dWG, isingDispRay, isingDisp]
        simp only [smul_eq_mul, div_eq_mul_inv, one_mul]
        exact mul_right_comm _ _ _
      have hint : IntervalIntegrable (fun s : ℝ =>
          dWG ((t k : ℂ) + Complex.I * ((s * y k : ℝ) : ℂ)) * (Complex.I * (y k : ℂ))) volume 0 1 :=
        ContinuousOn.intervalIntegrable_of_Icc zero_le_one
          ((hdW_cont.comp (by fun_prop) fun s hs => by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hz_norm_rw k s hs).mul continuousOn_const)
      simpa [z] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
    rw [hftc]
    have hbd : ∀ s ∈ uIoc (0 : ℝ) 1,
        ‖dWG ((t k : ℂ) + Complex.I * ((s * y k : ℝ) : ℂ)) * (Complex.I * (y k : ℂ))‖ ≤ M_w * (2 * τ) := by
      intro s hs
      rw [uIoc_of_le zero_le_one] at hs
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hMw_bd _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz_norm_rw k s ⟨hs.1.le, hs.2⟩))
        (hy_2τ k) (abs_nonneg _) hMw_nn
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hIm_D : (D * (r : ℂ) ^ 2).im = (c / u) * r ^ 2 := by
    have hD_rew : D = Complex.I * ((c / u : ℝ) : ℂ) := by dsimp [D]; push_cast; ring
    rw [hD_rew]; simp [Complex.mul_im, sq]
  have hdiff_τ : 2 * (p : ℝ) * M_w * τ ≤ (c / (4 * u)) * r₁ ^ 2 := by
    have h1 : τ ≤ c * r₁ ^ 2 / (8 * (p : ℝ) * u * (M_w + 1)) := hτ.2.trans hδ_ann
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (p : ℝ) * u * (M_w + 1))).mp h1
    have hpu : 0 ≤ 8 * (p : ℝ) * u * τ :=
      mul_nonneg (mul_nonneg (by positivity) hu_pos.le) hτ.1
    have h3 : 8 * (p : ℝ) * u * M_w * τ ≤ c * r₁ ^ 2 := by linarith only [h2, hpu]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * u)]; linarith only [h3]
  have hR0_im : |(L_0 - D * (r : ℂ) ^ 2).im| ≤ (c / (4 * u)) * r ^ 2 := by
    calc |(L_0 - D * (r : ℂ) ^ 2).im| ≤ ‖L_0 - D * (r : ℂ) ^ 2‖ := Complex.abs_im_le_norm _
      _ ≤ C_R * r ^ 3 := hR0_bd
      _ = (C_R * r) * r ^ 2 := by ring
      _ ≤ (c / (4 * u)) * r ^ 2 := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hr_le hCR_nn).trans hr₂_CR) (sq_nonneg r)
  have hhom_im : |(L_hom - L_0).im| ≤ (c / (4 * u)) * r ^ 2 := by
    calc |(L_hom - L_0).im| ≤ ‖L_hom - L_0‖ := Complex.abs_im_le_norm _
      _ ≤ 2 * (p : ℝ) * M_w * τ := hdiff_hom
      _ ≤ (c / (4 * u)) * r₁ ^ 2 := hdiff_τ
      _ ≤ (c / (4 * u)) * r ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr₁_pos.le hr_ge 2) (by positivity)
  have hLhom_im_pos : 0 < L_hom.im := by
    have h1 : L_hom.im = (D * (r : ℂ) ^ 2).im + (L_0 - D * (r : ℂ) ^ 2).im + (L_hom - L_0).im := by
      simp only [Complex.sub_im]; ring
    rw [h1, hIm_D]
    have hcu : (c / u) * r ^ 2 = 4 * ((c / (4 * u)) * r ^ 2) := by field_simp [hu_pos.ne']
    have hpos : 0 < (c / (4 * u)) * r ^ 2 := by positivity
    linarith only [hcu, hpos, (abs_le.mp hR0_im).1, (abs_le.mp hhom_im).1]
  have hLhom_im_lt : L_hom.im < 2 * Real.pi := by
    have h1 : L_hom.im = (D * (r : ℂ) ^ 2).im + (L_0 - D * (r : ℂ) ^ 2).im + (L_hom - L_0).im := by
      simp only [Complex.sub_im]; ring
    rw [h1, hIm_D]
    have h2 : (c / u) * r ^ 2 + (c / (4 * u)) * r ^ 2 + (c / (4 * u)) * r ^ 2 = (3 / 2) * (c / u) * r ^ 2 := by
      ring
    have h3 : (3 / 2) * (c / u) * r ^ 2 ≤ (3 / 8) * Real.pi := by
      have hr_sq : r ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le 2
      have h4 : 4 * c * r ^ 2 ≤ Real.pi * u := le_trans (mul_le_mul_of_nonneg_left hr_sq (by positivity)) hr₂_pi
      rw [show (3 / 2) * (c / u) * r ^ 2 = (3 * (4 * c * r ^ 2)) / (8 * u) by ring,
        div_le_iff₀ (by positivity : (0 : ℝ) < 8 * u)]
      linarith only [h4]
    linarith only [h2, h3, (abs_le.mp hR0_im).2, (abs_le.mp hhom_im).2, Real.pi_pos]
  have hsum_eq : (∑ k : Fin p, isingDisp ζ (liftTorusC p (isingTorusHomotopy p q 1 τ w) k)) =
      L_hom - (j : ℂ) * (2 * Real.pi * Complex.I) := by
    have hdisp_z : ∀ k : Fin p,
        isingDisp ζ (liftTorusC p (isingTorusHomotopy p q 1 τ w) k) = isingDispRay ζ 0 ((α : ℂ) + z k) := fun k => by
      unfold isingDispRay isingDisp; rw [hcos_shift k]; simp
    simp_rw [hdisp_z]
    dsimp only [L_hom]
    have hpa : (p : ℂ) * (α : ℂ) = 2 * Real.pi * (j : ℂ) := by
      dsimp only [α]; push_cast; field_simp [Nat.cast_ne_zero.mpr hp_pos.ne']
    linear_combination -(Complex.I * hpa)
  rw [hsum_eq]
  intro hsh0
  rw [Complex.sinh, div_eq_zero_iff] at hsh0
  have hexp := sub_eq_zero.mp (hsh0.resolve_right two_ne_zero)
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have hL_eq : L_hom = ((m + j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; linear_combination hm
  have him := congrArg Complex.im hL_eq
  simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat] at him
  have him' : L_hom.im = ((m + j : ℤ) : ℝ) * (2 * Real.pi) := by linarith only [him]
  have hk_pos : (0 : ℝ) < ((m + j : ℤ) : ℝ) := by nlinarith only [him', hLhom_im_pos, Real.pi_pos]
  have hk_lt1 : ((m + j : ℤ) : ℝ) < 1 := by nlinarith only [him', hLhom_im_lt, Real.pi_pos]
  have h1 : (0 : ℤ) < m + j := by exact_mod_cast hk_pos
  have h2 : m + j < 1 := by exact_mod_cast hk_lt1
  omega

/-- **Region 4b (Physical Saddle Ball Coercivity + Cutoff Annulus Separation at `n = p`):**
Constructs explicit radii `0 < r₁ < r₂`, `ρ₁ = r₂^2 / 8`, `ρ₂ = r₂^2 / 2`, `δ_max > 0`, and
`ε_max > 0` around the physical saddle `w_+^* = (α, ..., α)` (transferring identically to
`w_-^* = (-α, ..., -α)` by even symmetry!) such that:
1. On `{w ∈ angleCube (p - 1) | saddleDistSq p α w ≤ ρ₂}`:
   - For ALL `ε ∈ Ioo 0 ε_max` and ALL `τ ∈ Icc 0 δ_max`, EVERY coordinate stays in `isingSlitDomain`
     AND `0 < Re (∑_k isingDisp ((1 - ε) ζ) (z_k))`, hence `sinh ((∑_k γ_k) / 2) ≠ 0`!
2. On the cutoff annulus `{w ∈ angleCube (p - 1) | saddleDistSq p α w ≤ ρ₂ ∧ r₁ ≤ ‖liftToZeroSum (w - w_*)‖}`:
   - At `s = ζ` (`ε = 0`) and ALL `τ ∈ Icc 0 δ_max`, EVERY coordinate stays in `isingSlitDomain`
     AND `sinh ((∑_k isingDisp ζ (z_k)) / 2) ≠ 0`! -/
lemma prime_region4b_saddle_ball {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ)
    (hj : ¬ ((p : ℤ) ∣ j)) (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2))
    {r_req : ℝ} (hr_req : 0 < r_req) :
    let hp1 : 1 ≤ p := by omega
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let q : ℝ := 2 * Real.cos α - 1
    let w_star : Fin (p - 1) → ℝ := fun _ => α
    ∃ (r₁ r₂ ρ₁ ρ₂ δ_max ε_max : ℝ),
      0 < r₁ ∧ r₁ = r₂ / 4 ∧ ρ₁ = r₂ ^ 2 / 8 ∧ ρ₂ = r₂ ^ 2 / 2 ∧
      r₁ ≤ r_req ∧ 0 < δ_max ∧ 0 < ε_max ∧
      (∀ w ∈ angleCube (p - 1), saddleDistSq p α w ≤ ρ₂ →
        ‖liftToZeroSum p hp1 (w - w_star)‖ ≤ r₂ ∧
        ∀ k : Fin p, |liftTorus p (w - w_star) k| ≤ 1 / 2) ∧
      (∀ v : Fin (p - 1) → ℝ, ‖liftToZeroSum p hp1 v‖ ≤ r₁ →
        w_star + v ∈ angleCube (p - 1) ∧
        saddleDistSq p α (w_star + v) < ρ₁ ∧
        ρ₂ < saddleDistSq p (-α) (w_star + v) ∧
        ∀ a : Fin (p - 1), 0 < (w_star + v) a) ∧
      (∀ w ∈ angleCube (p - 1), saddleDistSq p α w ≤ ρ₂ →
        ∀ ε ∈ Ioo (0 : ℝ) ε_max, ∀ τ ∈ Icc (0 : ℝ) δ_max,
          (∀ k : Fin p, (((1 - ε : ℝ) : ℂ) * ζ) + (((1 - ε : ℝ) : ℂ) * ζ)⁻¹ -
            Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 τ w) k) ∈ isingSlitDomain) ∧
          Complex.sinh ((∑ k : Fin p,
            isingDisp (((1 - ε : ℝ) : ℂ) * ζ)
              (liftTorusC p (isingTorusHomotopy p q 1 τ w) k)) / 2) ≠ 0) ∧
      (∀ w ∈ angleCube (p - 1), saddleDistSq p α w ≤ ρ₂ →
        r₁ ≤ ‖liftToZeroSum p hp1 (w - w_star)‖ →
        ∀ τ ∈ Icc (0 : ℝ) δ_max,
          (∀ k : Fin p, ζ + ζ⁻¹ -
            Complex.cos (liftTorusC p (isingTorusHomotopy p q 1 τ w) k) ∈ isingSlitDomain) ∧
          Complex.sinh ((∑ k : Fin p,
            isingDisp ζ (liftTorusC p (isingTorusHomotopy p q 1 τ w) k)) / 2) ≠ 0) := by
  intro hp1 α ζ q w_star
  set C₀ : ℝ := 2 * Real.cos α
  set c : ℝ := Real.cos α
  set u : ℝ := Real.sin α
  have hp_pos : 0 < p := hp.pos
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hα.1, Real.pi_pos], hα.2⟩
  have hu_pos : 0 < u := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith only [hα.2, Real.pi_pos])
  have hc_lt1 : c < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith only [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h
  have hq : |q| < 1 := abs_lt.mpr ⟨by dsimp [q, c]; linarith only [hc_pos], by dsimp [q, c]; linarith only [hc_lt1]⟩
  have hq_lt_c : q < c := by dsimp [q, c]; linarith only [hc_lt1]
  have hζ_eq : ζ = Complex.exp ((α : ℂ) * Complex.I) := by dsimp only [ζ]; congr 1; ring
  -- Step 1: Polydisk radii `ρ_ε, ρ_w` from `isingPolydisk_mem_slitDomain` + derivative bounds on half-polydisk!
  obtain ⟨ρ_ε, hρε_pos, hρε_half, hρε_c⟩ : ∃ ρ_ε : ℝ, 0 < ρ_ε ∧ ρ_ε ≤ 1 / 2 ∧ ρ_ε ≤ (1 - c) / 16 :=
    ⟨min (1 / 2) ((1 - c) / 16), lt_min (by norm_num) (by linarith only [hc_lt1]),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ρ_w, hρw_pos, hρw_one, hρw_c⟩ : ∃ ρ_w : ℝ, 0 < ρ_w ∧ ρ_w ≤ 1 ∧ ρ_w ≤ (1 - c) / 16 :=
    ⟨min 1 ((1 - c) / 16), lt_min one_pos (by linarith only [hc_lt1]),
      min_le_left _ _, min_le_right _ _⟩
  have hpolydisk : 3 * ρ_ε + Real.exp ρ_w * ρ_w < (1 - c) / 2 := by
    have he1 : Real.exp ρ_w < 3 :=
      (Real.exp_le_exp.mpr hρw_one).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))
    nlinarith only [hρε_pos, hρw_pos, hρε_c, hρw_c, he1, hc_lt1]
  have hslit_poly : ∀ {ε z : ℂ}, ‖ε‖ ≤ ρ_ε → ‖z‖ ≤ ρ_w →
      (1 - ε) * ζ ≠ 0 ∧
      (((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z)) ∈ isingSlitDomain := fun hε hz =>
    let h := isingPolydisk_mem_slitDomain hα hρε_pos.le hρε_half hρw_pos.le hpolydisk hε hz
    ⟨h.1, h.2.2⟩
  set r_e : ℝ := ρ_ε / 2
  set r_w : ℝ := ρ_w / 2
  have hre_pos : 0 < r_e := half_pos hρε_pos
  have hrw_pos : 0 < r_w := half_pos hρw_pos
  -- Step 1b: Continuous `∂_ε γ` near `(0, 0)` equals `2` → `Re (∂_ε γ) ≥ 1` on small sub-polydisk!
  let dEpsG : ℂ × ℂ → ℂ := fun pr =>
    (-ζ + ((1 - pr.1) ^ 2)⁻¹ * ζ⁻¹) / Complex.sinh (isingDispRay ζ pr.1 ((α : ℂ) + pr.2))
  have hdEps_cont : ContinuousOn dEpsG (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by
    have hcl : ∀ {x : ℂ} {r : ℝ}, x ∈ Metric.closedBall (0 : ℂ) r → ‖x‖ ≤ r := fun h => by
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hdisp_c : ContinuousOn (fun pr : ℂ × ℂ => isingDispRay ζ pr.1 ((α : ℂ) + pr.2))
        (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by
      refine differentiableOn_isingGamma.continuousOn.comp ?_ fun pr hpr =>
        (hslit_poly ((hcl hpr.1).trans (half_le_self hρε_pos.le))
          ((hcl hpr.2).trans (half_le_self hρw_pos.le))).2
      have h1 : ContinuousOn (fun pr : ℂ × ℂ => (1 - pr.1) * ζ)
          (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by fun_prop
      exact (h1.add (h1.inv₀ fun pr hpr =>
        (hslit_poly ((hcl hpr.1).trans (half_le_self hρε_pos.le))
          ((hcl hpr.2).trans (half_le_self hρw_pos.le))).1)).sub
        (Complex.continuous_cos.comp (continuous_const.add continuous_snd)).continuousOn
    have hnum_c : ContinuousOn (fun pr : ℂ × ℂ => -ζ + ((1 - pr.1) ^ 2)⁻¹ * ζ⁻¹)
        (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) :=
      continuousOn_const.add (((((continuousOn_const.sub continuous_fst.continuousOn).pow 2).inv₀
        fun pr (hpr : pr ∈ Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) =>
          pow_ne_zero 2 (left_ne_zero_of_mul
            (hslit_poly ((hcl hpr.1).trans (half_le_self hρε_pos.le))
              ((hcl hpr.2).trans (half_le_self hρw_pos.le))).1)).mul continuousOn_const))
    exact hnum_c.div (Complex.continuous_sinh.comp_continuousOn hdisp_c)
      fun pr (hpr : pr ∈ Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) =>
        sinh_isingGamma_ne_zero (hslit_poly ((hcl hpr.1).trans (half_le_self hρε_pos.le))
          ((hcl hpr.2).trans (half_le_self hρw_pos.le))).2
  have hdEps_at0 : dEpsG (0, 0) = 2 := by
    have hsix := isingDisp_saddle_six_derivatives hα
    have hval0 : isingDispRay ζ 0 (α : ℂ) = -Complex.I * (α : ℂ) := hsix.1
    have hsh0 : Complex.sinh (isingDispRay ζ 0 ((α : ℂ) + 0)) = -Complex.I * (u : ℂ) := by
      rw [add_zero, hval0, show -Complex.I * (α : ℂ) = -((α : ℂ) * Complex.I) by ring,
        Complex.sinh_neg, Complex.sinh_mul_I, ← Complex.ofReal_sin]; ring
    have hdiff : -ζ + ζ⁻¹ = -2 * Complex.I * (u : ℂ) := by
      rw [hζ_eq, ← Complex.exp_neg, show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      dsimp [u]; push_cast; ring
    dsimp only [dEpsG]
    rw [hsh0]; simp only [sub_zero, one_pow, inv_one, one_mul, hdiff]
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    field_simp [hu_ne]
  have hdEps_re_at0 : 1 < (dEpsG (0, 0)).re := by rw [hdEps_at0]; norm_num
  have hcont_at0 : ContinuousAt dEpsG (0, 0) :=
    hdEps_cont.continuousAt (by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.closedBall_mem_nhds (0 : ℂ) hre_pos)
        (Metric.closedBall_mem_nhds (0 : ℂ) hrw_pos))
  have hopen_re1 : {pr : ℂ × ℂ | 1 < (dEpsG pr).re} ∈ 𝓝 ((0 : ℂ), (0 : ℂ)) :=
    (Complex.continuous_re.continuousAt.comp hcont_at0).eventually (Ioi_mem_nhds hdEps_re_at0)
  obtain ⟨r_de, hrde_pos, hrde_sub⟩ := Metric.mem_nhds_iff.mp hopen_re1
  -- Step 1c: Uniform bound `M_w` on `∂_w γ(0, α + z)` on `closedBall 0 r_w`!
  let dWG : ℂ → ℂ := fun z =>
    Complex.sin ((α : ℂ) + z) / Complex.sinh (isingDispRay ζ 0 ((α : ℂ) + z))
  have hdW_cont : ContinuousOn dWG (Metric.closedBall (0 : ℂ) r_w) := by
    have hcl : ∀ {x : ℂ} {r : ℝ}, x ∈ Metric.closedBall (0 : ℂ) r → ‖x‖ ≤ r := fun h => by
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hdisp_c : ContinuousOn (fun z : ℂ => isingDispRay ζ 0 ((α : ℂ) + z))
        (Metric.closedBall (0 : ℂ) r_w) :=
      differentiableOn_isingGamma.continuousOn.comp
        (continuousOn_const.sub (Complex.continuous_cos.comp (continuous_const.add continuous_id)).continuousOn)
        fun z hz => (hslit_poly (by rw [norm_zero]; exact hρε_pos.le)
          ((hcl hz).trans (half_le_self hρw_pos.le))).2
    exact (Complex.continuous_sin.comp (continuous_const.add continuous_id)).continuousOn.div
      (Complex.continuous_sinh.comp_continuousOn hdisp_c) fun z hz =>
        sinh_isingGamma_ne_zero (hslit_poly (by rw [norm_zero]; exact hρε_pos.le)
          ((hcl hz).trans (half_le_self hρw_pos.le))).2
  obtain ⟨M_w_raw, hMw_raw⟩ := (isCompact_closedBall (0 : ℂ) r_w).exists_bound_of_continuousOn hdW_cont
  set M_w : ℝ := max M_w_raw 0
  have hMw_nn : 0 ≤ M_w := le_max_right _ _
  have hMw_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) r_w, ‖dWG z‖ ≤ M_w := fun z hz =>
    (hMw_raw z hz).trans (le_max_left _ _)
  -- Step 1d: Pull `r₁_m, C_R` from `isingMorse_denom_and_angular_data`!
  obtain ⟨ε₀_m, r₁_m, C_R, hε₀m_pos, hr₁m_pos, hCR_nn, _, _, hR_m_bd, _, _, _⟩ :=
    isingMorse_denom_and_angular_data hp hp5 j hj hα
  -- Step 1e: Strict local monotonicity constants `g₀, v₀ > 0`!
  have hg'_at_α : 0 < isingAuxGDeriv q α := by
    unfold isingAuxGDeriv
    have h1q : 0 < 1 - q ^ 2 := by nlinarith only [abs_lt.mp hq]
    have hden : 0 < 1 - q * Real.cos α := one_sub_q_cos_pos hq α
    exact div_pos (mul_pos (Real.sqrt_pos.mpr h1q) (sub_pos.mpr hq_lt_c)) (sq_pos_of_pos hden)
  have hg'_cont : Continuous (isingAuxGDeriv q) := by
    unfold isingAuxGDeriv
    exact (continuous_const.mul (Real.continuous_cos.sub continuous_const)).div
      ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).pow 2)
      fun x => pow_ne_zero 2 (one_sub_q_cos_pos hq x).ne'
  set g₀ : ℝ := isingAuxGDeriv q α / 2
  have hg₀_pos : 0 < g₀ := half_pos hg'_at_α
  obtain ⟨r_g, hrg_pos, hrg_sub⟩ := Metric.mem_nhds_iff.mp
    (hg'_cont.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hg'_at_α)))
  let V_fn : ℝ → ℝ := fun x => Real.sin x / Real.sqrt (1 - (C₀ - Real.cos x) ^ 2)
  let V'_fn : ℝ → ℝ := fun x =>
    C₀ * (1 - Real.cos x * (C₀ - Real.cos x)) / (Real.sqrt (1 - (C₀ - Real.cos x) ^ 2)) ^ 3
  have hV'_at_α : 0 < V'_fn α := by
    dsimp only [V'_fn]
    have h1 : C₀ - Real.cos α = c := by dsimp [C₀, c]; ring
    rw [h1]
    exact div_pos (mul_pos (by dsimp [C₀]; linarith only [hc_pos]) (by nlinarith only [hc_pos, hc_lt1]))
      (pow_pos (Real.sqrt_pos.mpr (by nlinarith only [hc_pos, hc_lt1])) 3)
  set v₀ : ℝ := V'_fn α / 2
  have hv₀_pos : 0 < v₀ := half_pos hV'_at_α
  have hopen_band : IsOpen {x : ℝ | -1 < C₀ - Real.cos x ∧ C₀ - Real.cos x < 1 ∧ v₀ < V'_fn x} := by
    have h1 : IsOpen {x : ℝ | -1 < C₀ - Real.cos x ∧ C₀ - Real.cos x < 1} :=
      (isOpen_lt continuous_const (continuous_const.sub Real.continuous_cos)).inter
        (isOpen_lt (continuous_const.sub Real.continuous_cos) continuous_const)
    have hV'_cont : ContinuousOn V'_fn {x : ℝ | -1 < C₀ - Real.cos x ∧ C₀ - Real.cos x < 1} := by
      refine ContinuousOn.div ?_ ?_ fun x hx => pow_ne_zero 3 (Real.sqrt_pos.mpr (by nlinarith only [hx.1, hx.2])).ne'
      · exact (continuous_const.mul (continuous_const.sub
          (Real.continuous_cos.mul (continuous_const.sub Real.continuous_cos)))).continuousOn
      · exact (Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_const.sub Real.continuous_cos).pow 2))).continuousOn.pow 3
    have hband_eq : {x : ℝ | -1 < C₀ - Real.cos x ∧ C₀ - Real.cos x < 1 ∧ v₀ < V'_fn x} =
        {x : ℝ | -1 < C₀ - Real.cos x ∧ C₀ - Real.cos x < 1} ∩ V'_fn ⁻¹' Ioi v₀ := by
      ext x; simp [and_assoc]
    rw [hband_eq]
    exact hV'_cont.isOpen_inter_preimage h1 isOpen_Ioi
  have hα_in_band : α ∈ {x : ℝ | -1 < C₀ - Real.cos x ∧ C₀ - Real.cos x < 1 ∧ v₀ < V'_fn x} := by
    have h1 : C₀ - Real.cos α = c := by dsimp [C₀, c]; ring
    exact ⟨by rw [h1]; linarith only [hc_pos], by rw [h1]; exact hc_lt1, half_lt_self hV'_at_α⟩
  obtain ⟨r_v, hrv_pos, hrv_sub⟩ := Metric.isOpen_iff.mp hopen_band α hα_in_band
  -- Step 2: Choose opaque `r₂ > 0`!
  obtain ⟨ρ_max, hρmax_pos, hnear⟩ := saddleDistSq_near_saddle hp1 j hα
  obtain ⟨r₂, hr₂_pos, hr₂_le_4req, hr₂_le_ρmax, hr₂_le_rw2, hr₂_le_rde2, hr₂_le_r1m,
      hr₂_le_rg2, hr₂_le_rv2, hr₂_le_α2, hr₂_le_piα2, hr₂_le_half, hr₂_le_pi, hr₂_le_CR,
      hr₂_le_sep⟩ :
      ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ 4 * r_req ∧ r₂ ≤ Real.sqrt (2 * ρ_max) ∧
        r₂ ≤ r_w / 2 ∧ r₂ ≤ r_de / 2 ∧ r₂ ≤ r₁_m ∧ r₂ ≤ r_g / 2 ∧ r₂ ≤ r_v / 2 ∧
        r₂ ≤ α / 2 ∧ r₂ ≤ (Real.pi / 2 - α) / 2 ∧ r₂ ≤ 1 / 2 ∧
        r₂ ≤ Real.sqrt (Real.pi * u / (4 * c)) ∧ r₂ ≤ c / (4 * u * (C_R + 1)) ∧
        r₂ ≤ Real.sqrt (1 - Real.cos α) := by
    refine ⟨min (min (min (4 * r_req) (Real.sqrt (2 * ρ_max))) (min (r_w / 2) (r_de / 2)))
        (min (min (min r₁_m (r_g / 2)) (min (r_v / 2) (min (α / 2) ((Real.pi / 2 - α) / 2))))
          (min (min (1 / 2) (Real.sqrt (Real.pi * u / (4 * c))))
            (min (c / (4 * u * (C_R + 1))) (Real.sqrt (1 - Real.cos α))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine lt_min (lt_min (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
        (lt_min (half_pos hrw_pos) (half_pos hrde_pos)))
        (lt_min (lt_min (lt_min hr₁m_pos (half_pos hrg_pos))
          (lt_min (half_pos hrv_pos) (lt_min (half_pos hα.1) (half_pos (sub_pos.mpr hα.2)))))
        (lt_min (lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
          (lt_min (by positivity) (Real.sqrt_pos.mpr (by linarith only [hc_lt1])))))
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    · exact (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    · exact (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    · exact (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    · exact ((((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    · exact ((((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    · exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    · exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    · exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    · exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  set r₁ : ℝ := r₂ / 4
  set ρ₁ : ℝ := r₂ ^ 2 / 8
  set ρ₂ : ℝ := r₂ ^ 2 / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_le_req : r₁ ≤ r_req := by dsimp [r₁]; linarith only [hr₂_le_4req]
  have hρ₂_le_ρmax : ρ₂ ≤ ρ_max := by
    have h2 : r₂ ^ 2 ≤ 2 * ρ_max := by
      calc r₂ ^ 2 ≤ (Real.sqrt (2 * ρ_max)) ^ 2 := pow_le_pow_left₀ hr₂_pos.le hr₂_le_ρmax 2
        _ = 2 * ρ_max := Real.sq_sqrt (by positivity)
    dsimp [ρ₂]; linarith only [h2]
  have hr₂_pi : 4 * c * r₂ ^ 2 ≤ Real.pi * u := by
    have h2 : r₂ ^ 2 ≤ Real.pi * u / (4 * c) := by
      calc r₂ ^ 2 ≤ (Real.sqrt (Real.pi * u / (4 * c))) ^ 2 := pow_le_pow_left₀ hr₂_pos.le hr₂_le_pi 2
        _ = Real.pi * u / (4 * c) := Real.sq_sqrt (by positivity)
    have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * c)).mp h2
    linarith only [h3]
  have hr₂_CR : C_R * r₂ ≤ c / (4 * u) := by
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * u * (C_R + 1))).mp hr₂_le_CR
    have h3 : 4 * u * C_R * r₂ ≤ c := by nlinarith only [hr₂_pos, hu_pos, h2]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * u)]; linarith only [h3]
  have hr₂_sep : r₂ ^ 2 ≤ 1 - Real.cos α := by
    calc r₂ ^ 2 ≤ (Real.sqrt (1 - Real.cos α)) ^ 2 := pow_le_pow_left₀ hr₂_pos.le hr₂_le_sep 2
      _ = 1 - Real.cos α := Real.sq_sqrt (by linarith only [hc_lt1])
  -- Step 3: Compact bounds `L_g`, `a_loc`, `b_loc`, `margin_loc`, `M2_loc`, `L_inv_loc`, `m_sqrt_loc`!
  obtain ⟨Lg_raw, hLg_raw⟩ := (isCompact_Icc (a := α - r₂) (b := α + r₂)).exists_bound_of_continuousOn hg'_cont.continuousOn
  set L_g : ℝ := max Lg_raw 1
  have hLg_pos : 0 < L_g := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hIcc_in_band : ∀ x ∈ Icc (α - r₂) (α + r₂), -1 < C₀ - Real.cos x ∧ C₀ - Real.cos x < 1 ∧ v₀ < V'_fn x := by
    intro x hx
    refine hrv_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hx.1, hr₂_le_rv2, hrv_pos], by linarith only [hx.2, hr₂_le_rv2, hrv_pos]⟩
  have hIcc_in_rg : ∀ x ∈ Icc (α - r₂) (α + r₂), g₀ < isingAuxGDeriv q x := by
    intro x hx
    refine hrg_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hx.1, hr₂_le_rg2, hrg_pos], by linarith only [hx.2, hr₂_le_rg2, hrg_pos]⟩
  have hne_loc : (Icc (α - r₂) (α + r₂)).Nonempty := ⟨α, by linarith only [hr₂_pos], by linarith only [hr₂_pos]⟩
  obtain ⟨x_lo, hx_lo, hmin_loc⟩ := (isCompact_Icc (a := α - r₂) (b := α + r₂)).exists_isMinOn hne_loc
    (continuous_const.sub Real.continuous_cos).continuousOn
  obtain ⟨x_hi, hx_hi, hmax_loc⟩ := (isCompact_Icc (a := α - r₂) (b := α + r₂)).exists_isMaxOn hne_loc
    (continuous_const.sub Real.continuous_cos).continuousOn
  set a_loc : ℝ := (C₀ - Real.cos x_lo - 1) / 2
  set b_loc : ℝ := (C₀ - Real.cos x_hi + 1) / 2
  have ha_loc_gt : -1 < a_loc := by
    have h := (hIcc_in_band x_lo hx_lo).1; dsimp only [a_loc]; linarith only [h]
  have hb_loc_lt : b_loc < 1 := by
    have h := (hIcc_in_band x_hi hx_hi).2.1; dsimp only [b_loc]; linarith only [h]
  have hab_loc : a_loc ≤ b_loc := by
    have h : C₀ - Real.cos x_lo ≤ C₀ - Real.cos x_hi := hmin_loc hx_hi
    dsimp only [a_loc, b_loc]; linarith only [h]
  obtain ⟨margin_loc, hmargin_pos, hm_lo_le, hm_hi_le⟩ :
      ∃ margin_loc : ℝ, 0 < margin_loc ∧
        margin_loc ≤ (C₀ - Real.cos x_lo + 1) / 2 ∧
        margin_loc ≤ (1 - (C₀ - Real.cos x_hi)) / 2 :=
    ⟨min ((C₀ - Real.cos x_lo + 1) / 2) ((1 - (C₀ - Real.cos x_hi)) / 2),
      lt_min (by linarith only [(hIcc_in_band x_lo hx_lo).1]) (by linarith only [(hIcc_in_band x_hi hx_hi).2.1]),
      min_le_left _ _, min_le_right _ _⟩
  have hmargin_lo : ∀ x ∈ Icc (α - r₂) (α + r₂), a_loc + margin_loc ≤ C₀ - Real.cos x := fun x hx => by
    have hmin : C₀ - Real.cos x_lo ≤ C₀ - Real.cos x := hmin_loc hx
    dsimp only [a_loc]; linarith only [hmin, hm_lo_le]
  have hmargin_hi : ∀ x ∈ Icc (α - r₂) (α + r₂), C₀ - Real.cos x + margin_loc ≤ b_loc := fun x hx => by
    have hmax : C₀ - Real.cos x ≤ C₀ - Real.cos x_hi := hmax_loc hx
    dsimp only [b_loc]; linarith only [hmax, hm_hi_le]
  obtain ⟨_, _, M2_loc, hM2_loc_nn, hvt_loc⟩ := isingGamma_vertical_taylor ha_loc_gt hab_loc hb_loc_lt
  obtain ⟨L_inv_loc, hLinv_pos, hLinv_loc⟩ := inv_sqrt_one_sub_sq_lipschitz ha_loc_gt hab_loc hb_loc_lt
  set m_sqrt_loc : ℝ := Real.sqrt (min (1 - a_loc ^ 2) (1 - b_loc ^ 2))
  have hm_sqrt_pos : 0 < m_sqrt_loc := Real.sqrt_pos.mpr
    (lt_min (by nlinarith only [ha_loc_gt, hab_loc, hb_loc_lt])
      (by nlinarith only [ha_loc_gt, hab_loc, hb_loc_lt]))
  have hm_lb : ∀ X ∈ Icc a_loc b_loc, m_sqrt_loc ≤ Real.sqrt (1 - X ^ 2) := fun X hX => by
    dsimp only [m_sqrt_loc]; refine Real.sqrt_le_sqrt ?_
    rcases le_total X 0 with h0 | h0
    · exact (min_le_left _ _).trans (by nlinarith only [h0, hX.1])
    · exact (min_le_right _ _).trans (by nlinarith only [h0, hX.2])
  -- Step 4: Choose opaque `δ_max > 0` and `ε_max > 0`!
  set C_err : ℝ := (p : ℝ) * (4 * L_g ^ 2) * (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc)
  have hCerr_nn : 0 ≤ C_err := by positivity
  obtain ⟨δ_max, hδmax_pos, hδ_rw8, hδ_rde8, hδ_quarter, hδ_margin, hδ_cov, hδ_ann⟩ :
      ∃ δ_max : ℝ, 0 < δ_max ∧ δ_max ≤ r_w / 8 ∧ δ_max ≤ r_de / 8 ∧ δ_max ≤ 1 / 4 ∧
        δ_max ≤ Real.sqrt (margin_loc / 8) ∧ δ_max ≤ v₀ * g₀ / (2 * (C_err + 1)) ∧
        δ_max ≤ c * r₁ ^ 2 / (8 * (p : ℝ) * u * (M_w + 1)) := by
    refine ⟨min (min (r_w / 8) (r_de / 8))
        (min (min (1 / 4) (Real.sqrt (margin_loc / 8)))
          (min (v₀ * g₀ / (2 * (C_err + 1))) (c * r₁ ^ 2 / (8 * (p : ℝ) * u * (M_w + 1))))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by positivity) (by positivity))
        (lt_min (lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
          (lt_min (by positivity) (by positivity)))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨ε_max, hεmax_pos, hε_re, hε_rde2⟩ :
      ∃ ε_max : ℝ, 0 < ε_max ∧ ε_max ≤ r_e ∧ ε_max ≤ r_de / 2 :=
    ⟨min r_e (r_de / 2), lt_min hre_pos (half_pos hrde_pos), min_le_left _ _, min_le_right _ _⟩
  have hnear_ρ₂ : ∀ w ∈ angleCube (p - 1), saddleDistSq p α w ≤ ρ₂ →
      ‖liftToZeroSum p hp1 (w - w_star)‖ ≤ r₂ ∧
      ∀ k : Fin p, |liftTorus p (w - w_star) k| ≤ 1 / 2 := by
    intro w hw hdist
    have hn := hnear w hw (hdist.trans hρ₂_le_ρmax)
    refine ⟨?_, hn.1⟩
    have hsq : ‖liftToZeroSum p hp1 (w - w_star)‖ ^ 2 ≤ r₂ ^ 2 := by
      have h21 : (1 / 2) * ‖liftToZeroSum p hp1 (w - w_star)‖ ^ 2 ≤ saddleDistSq p α w := hn.2.1
      dsimp only [ρ₂] at hdist; linarith only [h21, hdist]
    nlinarith only [norm_nonneg (liftToZeroSum p hp1 (w - w_star)), hr₂_pos, hsq]
  have hV_hasDeriv : ∀ x ∈ Icc (α - r₂) (α + r₂), HasDerivAt V_fn (V'_fn x) x := by
    intro x hx
    have hbd := hIcc_in_band x hx
    have hf_pos : 0 < 1 - (C₀ - Real.cos x) ^ 2 := by nlinarith only [hbd.1, hbd.2.1]
    have hf_deriv : HasDerivAt (fun t => 1 - (C₀ - Real.cos t) ^ 2)
        (-2 * (C₀ - Real.cos x) * Real.sin x) x := by
      have h1 : HasDerivAt (fun t => C₀ - Real.cos t) (Real.sin x) x := by
        simpa using (Real.hasDerivAt_cos x).const_sub C₀
      exact ((h1.pow 2).const_sub 1).congr_deriv (by ring)
    have hsqrt_d : HasDerivAt (fun t => Real.sqrt (1 - (C₀ - Real.cos t) ^ 2))
        ((-(C₀ - Real.cos x) * Real.sin x) / Real.sqrt (1 - (C₀ - Real.cos x) ^ 2)) x := by
      refine (hf_deriv.sqrt hf_pos.ne').congr_deriv ?_; ring
    refine ((Real.hasDerivAt_sin x).div hsqrt_d (Real.sqrt_pos.mpr hf_pos).ne').congr_deriv ?_
    dsimp only [V'_fn]
    have hsq : Real.sqrt (1 - (C₀ - Real.cos x) ^ 2) ^ 2 = 1 - (C₀ - Real.cos x) ^ 2 :=
      Real.sq_sqrt hf_pos.le
    have hne : Real.sqrt (1 - (C₀ - Real.cos x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
    have hsc : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith only [Real.sin_sq_add_cos_sq x]
    field_simp [hne]
    rw [show Real.sqrt (1 - (C₀ - Real.cos x) ^ 2) ^ 2 = 1 - (C₀ - Real.cos x) ^ 2 from hsq]
    rw [hsc]; ring
  have hg_mono_lip : ∀ x ∈ Icc (α - r₂) (α + r₂), ∀ y ∈ Icc (α - r₂) (α + r₂),
      (y ≤ x → g₀ * (x - y) ≤ isingAuxG q x - isingAuxG q y ∧
        v₀ * (x - y) ≤ V_fn x - V_fn y) ∧
      |isingAuxG q x - isingAuxG q y| ≤ L_g * |x - y| := by
    intro x hx y hy
    have hg_ftc : ∀ a b : ℝ, a ∈ Icc (α - r₂) (α + r₂) → b ∈ Icc (α - r₂) (α + r₂) →
        isingAuxG q b - isingAuxG q a = ∫ t : ℝ in a..b, isingAuxGDeriv q t := fun a b _ _ =>
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => isingAuxG_hasDerivAt hq t)
        (hg'_cont.intervalIntegrable a b)).symm
    constructor
    · intro hyx
      have hsub : Icc y x ⊆ Icc (α - r₂) (α + r₂) := fun t ht => ⟨hy.1.trans ht.1, ht.2.trans hx.2⟩
      constructor
      · rw [hg_ftc y x hy hx]
        calc g₀ * (x - y) = ∫ _t : ℝ in y..x, g₀ := by simp [mul_comm]
          _ ≤ ∫ t : ℝ in y..x, isingAuxGDeriv q t :=
            intervalIntegral.integral_mono_on hyx intervalIntegrable_const
              (hg'_cont.intervalIntegrable y x) fun t ht => (hIcc_in_rg t (hsub ht)).le
      · have hV'_c : ContinuousOn V'_fn (Icc (α - r₂) (α + r₂)) := by
          refine ContinuousOn.div ?_ ?_ fun t ht =>
            pow_ne_zero 3 (Real.sqrt_pos.mpr (by nlinarith only [(hIcc_in_band t ht).1, (hIcc_in_band t ht).2.1])).ne'
          · exact (continuous_const.mul (continuous_const.sub
              (Real.continuous_cos.mul (continuous_const.sub Real.continuous_cos)))).continuousOn
          · exact (Real.continuous_sqrt.comp (continuous_const.sub
              ((continuous_const.sub Real.continuous_cos).pow 2))).continuousOn.pow 3
        have hV_ftc : V_fn x - V_fn y = ∫ t : ℝ in y..x, V'_fn t :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht => hV_hasDeriv t (hsub (by rwa [uIcc_of_le hyx] at ht)))
            ((hV'_c.mono hsub).intervalIntegrable_of_Icc hyx)).symm
        rw [hV_ftc]
        calc v₀ * (x - y) = ∫ _t : ℝ in y..x, v₀ := by simp [mul_comm]
          _ ≤ ∫ t : ℝ in y..x, V'_fn t :=
            intervalIntegral.integral_mono_on hyx intervalIntegrable_const
              ((hV'_c.mono hsub).intervalIntegrable_of_Icc hyx) fun t ht => (hIcc_in_band t (hsub ht)).2.2.le
    · rw [hg_ftc y x hy hx]
      have hbd : ∀ t ∈ uIoc y x, ‖isingAuxGDeriv q t‖ ≤ L_g := fun t ht => by
        have ht_in : t ∈ Icc (α - r₂) (α + r₂) := by
          rw [Set.mem_uIoc] at ht
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hy.1.trans h1.le, h2.trans hx.2⟩
          · exact ⟨hx.1.trans h1.le, h2.trans hy.2⟩
        exact (hLg_raw t ht_in).trans (le_max_left _ _)
      simpa [Real.norm_eq_abs, mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  refine ⟨r₁, r₂, ρ₁, ρ₂, δ_max, ε_max, hr₁_pos, rfl, rfl, rfl, hr₁_le_req, hδmax_pos, hεmax_pos,
    hnear_ρ₂, ?_, ?_, ?_⟩
  · -- (1) Small ball `‖liftToZeroSum v‖ ≤ r₁` lies in `angleCube (p-1)`, has `ρ_+ < ρ₁`, `ρ₂ < ρ_-`, and `w a > 0`!
    intro v hv
    have hv_k : ∀ k : Fin p, |liftTorus p v k| ≤ r₁ := fun k => by
      calc |liftTorus p v k| = ‖(liftToZeroSum p hp1 v).1.ofLp k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(liftToZeroSum p hp1 v).1‖ := PiLp.norm_apply_le _ k
        _ = ‖liftToZeroSum p hp1 v‖ := rfl
        _ ≤ r₁ := hv
    have hr₁_le_α2 : r₁ ≤ α / 2 := by dsimp [r₁]; linarith only [hr₂_le_α2, hα.1]
    have hr₁_le_piα2 : r₁ ≤ (Real.pi / 2 - α) / 2 := by dsimp [r₁]; linarith only [hr₂_le_piα2, hα.2]
    have hw_pos : ∀ a : Fin (p - 1), 0 < (w_star + v) a := fun a => by
      have ha : |v a| ≤ r₁ := by simpa [liftTorus, a.isLt] using hv_k ⟨a.val, by omega⟩
      simp only [Pi.add_apply, w_star]; linarith only [(abs_le.mp ha).1, hr₁_le_α2, hα.1]
    have hw_cube : w_star + v ∈ angleCube (p - 1) := fun a _ => by
      have ha : |v a| ≤ r₁ := by simpa [liftTorus, a.isLt] using hv_k ⟨a.val, by omega⟩
      simp only [Pi.add_apply, w_star]
      exact ⟨by linarith only [(abs_le.mp ha).1, hr₁_le_α2, hα.1, Real.pi_pos],
        by linarith only [(abs_le.mp ha).2, hr₁_le_piα2, hα.2, Real.pi_pos]⟩
    have hρ1_lt : saddleDistSq p α (w_star + v) < ρ₁ := by
      have hsum : saddleDistSq p α (w_star + v) ≤ ‖liftToZeroSum p hp1 v‖ ^ 2 := by
        have hnsq : ‖liftToZeroSum p hp1 v‖ ^ 2 = ∑ k : Fin p, (liftTorus p v k) ^ 2 := by
          change ‖(liftToZeroSum p hp1 v).1‖ ^ 2 = _
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
        rw [hnsq, saddleDistSq]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [cos_liftTorus_saddle_shift hp1 j v k]
        exact (two_mul_one_sub_cos_bounds ((hv_k k).trans (by dsimp [r₁]; linarith only [hr₂_le_half, hr₂_pos]))).2
      have hsq1 : ‖liftToZeroSum p hp1 v‖ ^ 2 ≤ r₁ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv 2
      have hlt : r₁ ^ 2 < ρ₁ := by dsimp [r₁, ρ₁]; nlinarith only [hr₂_pos]
      linarith only [hsum, hsq1, hlt]
    have hρ2_neg : ρ₂ < saddleDistSq p (-α) (w_star + v) := by
      have hk0 : 2 * (1 - Real.cos ((w_star + v) ⟨0, by omega⟩ - -α)) ≤ saddleDistSq p (-α) (w_star + v) := by
        have h := Finset.single_le_sum
          (f := fun k : Fin p => 2 * (1 - Real.cos (liftTorus p (w_star + v) k - -α)))
          (fun k _ => by linarith only [Real.cos_le_one (liftTorus p (w_star + v) k - -α)])
          (Finset.mem_univ (⟨0, by omega⟩ : Fin p))
        have hl0 : liftTorus p (w_star + v) ⟨0, by omega⟩ = (w_star + v) ⟨0, by omega⟩ := by
          unfold liftTorus; simp [show (0 : ℕ) < p - 1 by omega]
        rwa [hl0] at h
      have ha0 : |v ⟨0, by omega⟩| ≤ r₁ := by
        simpa [liftTorus, show (0 : ℕ) < p - 1 by omega] using hv_k ⟨0, by omega⟩
      have hang_lo : α < (w_star + v) ⟨0, by omega⟩ + α := by
        simp only [Pi.add_apply, w_star]; linarith only [(abs_le.mp ha0).1, hr₁_le_α2, hα.1]
      have hang_hi : (w_star + v) ⟨0, by omega⟩ + α < Real.pi := by
        simp only [Pi.add_apply, w_star]; linarith only [(abs_le.mp ha0).2, hr₁_le_piα2, hα.2]
      have hcos_lt : Real.cos ((w_star + v) ⟨0, by omega⟩ - -α) < Real.cos α := by
        rw [sub_neg_eq_add]
        exact Real.strictAntiOn_cos ⟨hα.1.le, by linarith only [hα.2, Real.pi_pos]⟩
          ⟨by linarith only [hα.1, hang_lo], hang_hi.le⟩ hang_lo
      have hρ2_le : ρ₂ < 2 * (1 - Real.cos α) := by dsimp [ρ₂]; nlinarith only [hr₂_sep, hr₂_pos]
      linarith only [hk0, hcos_lt, hρ2_le]
    exact ⟨hw_cube, hρ1_lt, hρ2_neg, hw_pos⟩
  · -- (2) Ray coercivity via `prime_region4b_ray_core`!
    intro w hw hdist ε hε τ hτ
    exact prime_region4b_ray_core hp1 j hα hρε_pos hρw_pos rfl rfl hrde_pos
      hr₂_le_rw2 hr₂_le_rde2 hg₀_pos hv₀_pos hLg_pos hmargin_pos hM2_loc_nn hLinv_pos hm_sqrt_pos
      rfl hδ_rw8 hδ_rde8 hδ_quarter hδ_margin hδ_cov hε_re hε_rde2
      hslit_poly hdEps_cont hrde_sub hg_mono_lip hmargin_lo hmargin_hi
      (fun X hX Y hY => (hvt_loc X hX Y hY).2.2) hLinv_loc hm_lb
      (hnear_ρ₂ w hw hdist).1 hε hτ
  · -- (3) Annulus separation at `s = ζ` via `prime_region4b_annulus_core`!
    intro w hw hdist hr_ge τ hτ
    exact prime_region4b_annulus_core hp1 j hα hρε_pos hρw_pos rfl hMw_nn hε₀m_pos hCR_nn
      hr₁_pos hr₂_le_rw2 hr₂_le_r1m hr₂_pi hr₂_CR hδ_rw8 hδ_ann
      hslit_poly hdW_cont hMw_bd hR_m_bd hr_ge (hnear_ρ₂ w hw hdist).1 hτ

/-- **Unconditional Prime-Sector Homotopy Split (`prime_sector_homotopy_split_unconditional`):**
For EVERY odd prime `p ≥ 5`, primitive root `ζ = exp(2π i j / p)` (`p ∤ j`, `α = 2π j / p ∈ (0, π/2)`),
and any requested saddle radius `r_req > 0`, constructs `0 < r₁ ≤ r_req`, `0 < r_out`, `0 < ε₀`,
and a holomorphic function `X_out : ℂ → ℂ` on `Metric.ball ζ r_out` such that for EVERY
`ε ∈ Ioo 0 ε₀`:
`isingConstrainedSectorIntegral p ((1 - ε) * ζ) = 2 * (∫ v in L⁻¹(closedBall 0 r₁), isingConstrainedIntegrand p ((1 - ε) * ζ) (w_* + v)) + X_out ((1 - ε) * ζ)`! -/
public theorem prime_sector_homotopy_split_unconditional
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2))
    {r_req : ℝ} (hr_req : 0 < r_req) :
    let hp1 : 1 ≤ p := by omega
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let w_star : Fin (p - 1) → ℝ := fun _ => α
    ∃ (r₁ r_out ε₀ : ℝ) (X_out : ℂ → ℂ),
      0 < r₁ ∧ r₁ ≤ r_req ∧ 0 < r_out ∧ 0 < ε₀ ∧
      DifferentiableOn ℂ X_out (Metric.ball ζ r_out) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, (((1 - ε : ℝ) : ℂ) * ζ) ∈ Metric.ball ζ r_out) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀,
        isingConstrainedSectorIntegral p (((1 - ε : ℝ) : ℂ) * ζ) =
          2 * (∫ v : Fin (p - 1) → ℝ in
                (liftToZeroSum p hp1) ⁻¹' Metric.closedBall (0 : zeroSumSubspace p) r₁,
              isingConstrainedIntegrand p (((1 - ε : ℝ) : ℂ) * ζ)
                (fun a => ((w_star + v) a : ℂ))) +
            X_out (((1 - ε : ℝ) : ℂ) * ζ)) := by
  intro hp1 α ζ w_star
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_pos : 0 < p := hp.pos
  set C₀ : ℝ := 2 * Real.cos α
  set q : ℝ := 2 * Real.cos α - 1
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hcos_lt1 : Real.cos α < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h
  have hC0_pos : 0 < C₀ := by dsimp [C₀]; linarith
  have hC0_lt2 : C₀ < 2 := by dsimp [C₀]; linarith
  have hq : |q| < 1 := abs_lt.mpr ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hζ_eq : ζ = Complex.exp ((α : ℂ) * Complex.I) := by dsimp [ζ]; congr 1; ring
  have hζ_norm : ‖ζ‖ = 1 := by rw [hζ_eq]; exact Complex.norm_exp_ofReal_mul_I α
  have hζ_ne0 : ζ ≠ 0 := by rw [hζ_eq]; exact Complex.exp_ne_zero _
  have hζ_im : 0 < ζ.im := by rw [hζ_eq, Complex.exp_ofReal_mul_I_im]; exact hsin_pos
  have hζ_sum : ζ + ζ⁻¹ = (C₀ : ℂ) := by
    rw [hζ_eq, ← Complex.exp_neg, show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    dsimp [C₀]; push_cast; ring
  have hζ_slit4 : 1 - ζ ^ 4 ∈ Complex.slitPlane := one_sub_pow4_mem_slitPlane_of_Ioo hα
  -- Step 1: Auxiliary mean bound `c_*` at `n = p`!
  obtain ⟨c_star, hc_star_pos, hc_star_le1, hgbar_bd⟩ :=
    isingAuxG_mean_strict_bound_prime hp hp_odd j hj hα
  -- Step 2: Region 4b (saddle ball radii `r₁, r₂, ρ₁, ρ₂, δ_4b, ε_4b`)!
  obtain ⟨r₁, r₂, ρ₁, ρ₂, δ_4b, ε_4b, hr₁_pos, hr₁_eq, hρ₁_eq, hρ₂_eq, hr₁_le_req, hδ4b_pos, hε4b_pos,
      hnear_ρ₂, hball_in, h4b_ray, h4b_ann⟩ :=
    prime_region4b_saddle_ball hp hp5 j hj hα hr_req
  have hr₂_pos : 0 < r₂ := by linarith
  have hρ₁_pos : 0 < ρ₁ := by rw [hρ₁_eq]; positivity
  have hρ₂_pos : 0 < ρ₂ := by rw [hρ₂_eq]; positivity
  have hρ₁_lt_ρ₂ : ρ₁ < ρ₂ := by rw [hρ₁_eq, hρ₂_eq]; nlinarith [hr₂_pos]
  -- Step 3: Region 4a (non-saddle equal-angle tube `O_eq_ns, r_eq`)!
  obtain ⟨O_eq_ns, r_eq, hO_ns_open, hr_eq_pos, hE_ns_sub, hO_ns_good⟩ :=
    prime_region4a_nonsaddle_tube hp hp_odd j hj hα hc_star_pos hρ₂_pos hgbar_bd
  -- Step 4: Regions 1–3 via ONE call to `bridge3_regions123_outside` with
  -- `O_eq = O_eq_ns ∪ {ρ_+ < ρ₂} ∪ {ρ_- < ρ₂}` and `δ_max = min δ_4b r_eq`!
  let O_sad_pos : Set (Fin (p - 1) → ℝ) := {w | saddleDistSq p α w < ρ₂}
  let O_sad_neg : Set (Fin (p - 1) → ℝ) := {w | saddleDistSq p (-α) w < ρ₂}
  let O_all : Set (Fin (p - 1) → ℝ) := O_eq_ns ∪ (O_sad_pos ∪ O_sad_neg)
  have hO_all_open : IsOpen O_all :=
    hO_ns_open.union ((isOpen_lt (saddleDistSq_contDiff p α).continuous continuous_const).union
      (isOpen_lt (saddleDistSq_contDiff p (-α)).continuous continuous_const))
  have hE_all_sub : ∀ w ∈ angleCube (p - 1),
      (∀ k : Fin p, q ≤ Real.cos (liftTorus p w k)) →
      (∀ i k : Fin p, Real.cos (liftTorus p w i) = Real.cos (liftTorus p w k) ∧
        Real.sin (liftTorus p w i) = Real.sin (liftTorus p w k)) → w ∈ O_all := by
    intro w hw h1 h2
    by_cases hpos : saddleDistSq p α w < ρ₂
    · exact Or.inr (Or.inl hpos)
    · by_cases hneg : saddleDistSq p (-α) w < ρ₂
      · exact Or.inr (Or.inr hneg)
      · exact Or.inl (hE_ns_sub w hw h1 h2 (not_lt.mp hpos) (not_lt.mp hneg))
  obtain ⟨δ, r_C, r_E, hδ_pos, hδ_lt_max, hrC_pos, hrE_pos, hreg123⟩ :=
    bridge3_regions123_outside (n := p) hp1 hC0_pos hC0_lt2 rfl hq hc_star_pos hc_star_le1
      (lt_min hδ4b_pos hr_eq_pos) hgbar_bd hO_all_open hE_all_sub
  have hδ_le_4b : δ ≤ δ_4b := hδ_lt_max.le.trans (min_le_left _ _)
  have hδ_lt_req : δ < r_eq := hδ_lt_max.trans_le (min_le_right _ _)
  -- Step 5: Define the saddle sets `S_+`, `S_-`, open interiors `S_+°`, `S_-°`, and compact `K_out_bar`!
  let L := liftToZeroSum p hp1
  let S_pos : Set (Fin (p - 1) → ℝ) := (fun w => w - w_star) ⁻¹' (L ⁻¹' Metric.closedBall 0 r₁)
  let S_neg : Set (Fin (p - 1) → ℝ) := (Neg.neg : (Fin (p - 1) → ℝ) → _) ⁻¹' S_pos
  let S_pos_open : Set (Fin (p - 1) → ℝ) := (fun w => w - w_star) ⁻¹' (L ⁻¹' Metric.ball 0 r₁)
  let S_neg_open : Set (Fin (p - 1) → ℝ) := (Neg.neg : (Fin (p - 1) → ℝ) → _) ⁻¹' S_pos_open
  let K_out_bar : Set (Fin (p - 1) → ℝ) := angleCube (p - 1) \ (S_pos_open ∪ S_neg_open)
  have hL_cont : Continuous L := L.toContinuousLinearEquiv.continuous
  have hSpos_closed : IsClosed S_pos :=
    Metric.isClosed_closedBall.preimage (hL_cont.comp (continuous_id.sub continuous_const))
  have hSneg_closed : IsClosed S_neg := hSpos_closed.preimage continuous_neg
  have hSpos_open : IsOpen S_pos_open :=
    Metric.isOpen_ball.preimage (hL_cont.comp (continuous_id.sub continuous_const))
  have hSneg_open : IsOpen S_neg_open := hSpos_open.preimage continuous_neg
  have hKout_comp : IsCompact K_out_bar :=
    (isCompact_univ_pi fun _ => isCompact_Icc).diff (hSpos_open.union hSneg_open)
  have hSpos_sub_cube : S_pos ⊆ angleCube (p - 1) := by
    intro w hw
    have hw_eq : w = w_star + (w - w_star) := by ext a; simp
    rw [hw_eq]
    exact (hball_in (w - w_star) (by simpa [S_pos, Metric.mem_closedBall, dist_zero_right] using hw)).1
  have hSneg_sub_cube : S_neg ⊆ angleCube (p - 1) := by
    intro w hw a _
    have h1 := hSpos_sub_cube hw a trivial
    simp only [Pi.neg_apply] at h1
    exact ⟨by linarith only [h1.2], by linarith only [h1.1]⟩
  have hS_disj : Disjoint S_pos S_neg := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    have hw1_eq : w = w_star + (w - w_star) := by ext a; simp
    have hpos1 : 0 < w ⟨0, by omega⟩ := by
      have := (hball_in (w - w_star) (by simpa [S_pos, Metric.mem_closedBall, dist_zero_right] using hw1)).2.2.2 ⟨0, by omega⟩
      rwa [← hw1_eq] at this
    have hw2_eq : -w = w_star + (-w - w_star) := by ext a; simp
    have hpos2 : 0 < (-w) ⟨0, by omega⟩ := by
      have := (hball_in (-w - w_star) (by simpa [S_neg, S_pos, Metric.mem_closedBall, dist_zero_right] using hw2)).2.2.2 ⟨0, by omega⟩
      rwa [← hw2_eq] at this
    simp only [Pi.neg_apply] at hpos2; linarith
  -- Step 6: Verify the homotopy `Φ t w := primeTorusHomotopy p q α ρ₁ ρ₂ t δ w` is slit- & pole-free:
  -- (6a) At `s = ζ, t = 1` on ALL of compact `K_out_bar`!
  let Φ : ℝ → (Fin (p - 1) → ℝ) → (Fin (p - 1) → ℂ) :=
    fun t => primeTorusHomotopy p q α ρ₁ ρ₂ t δ
  have hΦ_neg_slit_pole : ∀ (s : ℂ) (t : ℝ) (w : Fin (p - 1) → ℝ),
      ((∀ k : Fin p, s + s⁻¹ - Complex.cos (liftTorusC p (Φ t (-w)) k) ∈ isingSlitDomain) ∧
        Complex.sinh ((∑ k : Fin p, isingDisp s (liftTorusC p (Φ t (-w)) k)) / 2) ≠ 0) ↔
      ((∀ k : Fin p, s + s⁻¹ - Complex.cos (liftTorusC p (Φ t w) k) ∈ isingSlitDomain) ∧
        Complex.sinh ((∑ k : Fin p, isingDisp s (liftTorusC p (Φ t w) k)) / 2) ≠ 0) := by
    intro s t w
    have hcos : ∀ k : Fin p, Complex.cos (liftTorusC p (Φ t (-w)) k) = Complex.cos (liftTorusC p (Φ t w) k) := by
      intro k; dsimp only [Φ]; rw [primeTorusHomotopy_neg, liftTorusC_neg, Complex.cos_neg]
    simp_rw [isingDisp, hcos]
  have hneg_cube : ∀ w ∈ angleCube (p - 1), -w ∈ angleCube (p - 1) := fun w hw a _ => by
    simp only [Pi.neg_apply]
    exact ⟨by linarith only [(hw a trivial).2], by linarith only [(hw a trivial).1]⟩
  have hKout_good_at_ζ : ∀ w ∈ K_out_bar,
      (∀ k : Fin p, ζ + ζ⁻¹ - Complex.cos (liftTorusC p (Φ 1 w) k) ∈ isingSlitDomain) ∧
      Complex.sinh ((∑ k : Fin p, isingDisp ζ (liftTorusC p (Φ 1 w) k)) / 2) ≠ 0 := by
    intro w hw
    have hw_cube : w ∈ angleCube (p - 1) := hw.1
    have hnot_open : w ∉ S_pos_open ∧ w ∉ S_neg_open := by
      have := hw.2; rw [Set.mem_union, not_or] at this; exact this
    by_cases hpos : saddleDistSq p α w ≤ ρ₂
    · have hr_ge : r₁ ≤ ‖L (w - w_star)‖ := not_lt.mp fun hlt => hnot_open.1 (by
        simpa [S_pos_open, Metric.mem_ball, dist_zero_right] using hlt)
      have hχ := saddleCutoff_mem_Icc p α ρ₁ ρ₂ w
      have hτ : 1 * δ * saddleCutoff p α ρ₁ ρ₂ w ∈ Icc (0 : ℝ) δ_4b :=
        ⟨by nlinarith [hδ_pos, hχ.1], by nlinarith [hδ_pos, hδ_le_4b, hχ.2]⟩
      have h := h4b_ann w hw_cube hpos hr_ge (1 * δ * saddleCutoff p α ρ₁ ρ₂ w) hτ
      simpa only [Φ, primeTorusHomotopy_eq_unscaled] using h
    · by_cases hneg : saddleDistSq p (-α) w ≤ ρ₂
      · rw [← hΦ_neg_slit_pole]
        have hpos' : saddleDistSq p α (-w) ≤ ρ₂ := by
          have : saddleDistSq p α (-w) = saddleDistSq p (-α) w := by
            simpa [neg_neg] using saddleDistSq_neg p (-α) w
          rwa [this]
        have hr_ge' : r₁ ≤ ‖L (-w - w_star)‖ := not_lt.mp fun hlt => hnot_open.2 (by
          simpa [S_neg_open, S_pos_open, Metric.mem_ball, dist_zero_right] using hlt)
        have hχ := saddleCutoff_mem_Icc p α ρ₁ ρ₂ (-w)
        have hτ : 1 * δ * saddleCutoff p α ρ₁ ρ₂ (-w) ∈ Icc (0 : ℝ) δ_4b :=
          ⟨by nlinarith [hδ_pos, hχ.1], by nlinarith [hδ_pos, hδ_le_4b, hχ.2]⟩
        have h := h4b_ann (-w) (hneg_cube w hw_cube) hpos' hr_ge' (1 * δ * saddleCutoff p α ρ₁ ρ₂ (-w)) hτ
        simpa only [Φ, primeTorusHomotopy_eq_unscaled] using h
      · push Not at hpos hneg
        by_cases hns : w ∈ O_eq_ns
        · have hχ := saddleCutoff_mem_Icc p α ρ₁ ρ₂ w
          have h := hO_ns_good ζ (Metric.mem_ball_self hr_eq_pos) (1 * δ * saddleCutoff p α ρ₁ ρ₂ w)
            (by nlinarith [hδ_pos, hχ.1]) (by nlinarith [hδ_pos, hδ_lt_req, hχ.2]) w hns
          simpa only [Φ, primeTorusHomotopy_eq_unscaled] using h
        · have hχ1 : saddleCutoff p α ρ₁ ρ₂ w = 1 := by
            unfold saddleCutoff
            rw [smoothCutoff1D_eq_one hρ₁_lt_ρ₂ hpos.le, smoothCutoff1D_eq_one hρ₁_lt_ρ₂ hneg.le, mul_one]
          have hw_not_all : w ∉ O_all := by
            rintro (h1 | h2 | h3)
            · exact hns h1
            · exact not_lt.mpr hpos.le h2
            · exact not_lt.mpr hneg.le h3
          have h := hreg123 ζ 1 ⟨zero_le_one, le_rfl⟩
            (by rw [hζ_sum, Complex.ofReal_re, sub_self, abs_zero]; exact hrC_pos.le)
            (by rw [hζ_sum, Complex.ofReal_im, neg_zero])
            (by rw [hζ_sum, Complex.ofReal_im, neg_zero]; exact hrE_pos.le)
            (by rw [hζ_sum, Complex.ofReal_im, neg_zero, zero_add, one_mul]; exact hδ_pos)
            w hw_cube hw_not_all
          simpa only [Φ, primeTorusHomotopy_eq_of_cutoff_one _ _ _ _ _ _ _ hχ1] using h
  -- Step 6b: Tube lemma on compact `K_out_bar` at `s = ζ` → open ball `Metric.ball ζ r_out`!
  have hliftC_cont : ∀ k : Fin p, Continuous (fun z : Fin (p - 1) → ℂ => liftTorusC p z k) := by
    intro k; unfold liftTorusC; split_ifs with h
    · exact continuous_apply (⟨k.val, h⟩ : Fin (p - 1))
    · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
  have hΦ1_cont : Continuous (Φ 1) :=
    ((primeTorusHomotopy_contDiff hp1 hq α ρ₁ ρ₂ δ).comp (contDiff_const.prodMk contDiff_id)).continuous
  let W_out : Set (ℂ × (Fin (p - 1) → ℝ)) :=
    {pr | pr.1 ≠ 0 ∧ 1 - pr.1 ^ 4 ∈ Complex.slitPlane ∧
      (∀ k : Fin p, pr.1 + pr.1⁻¹ - Complex.cos (liftTorusC p (Φ 1 pr.2) k) ∈ isingSlitDomain) ∧
      Complex.sinh ((∑ k : Fin p, isingDisp pr.1 (liftTorusC p (Φ 1 pr.2) k)) / 2) ≠ 0}
  have hWout_open : IsOpen W_out := by
    let S0 : Set (ℂ × (Fin (p - 1) → ℝ)) := {pr | pr.1 ≠ 0} ∩ {pr | 1 - pr.1 ^ 4 ∈ Complex.slitPlane}
    have hS0 : IsOpen S0 := (isOpen_ne.preimage continuous_fst).inter
      (Complex.isOpen_slitPlane.preimage (continuous_const.sub (continuous_fst.pow 4)))
    have hσ_c : ContinuousOn (fun pr : ℂ × (Fin (p - 1) → ℝ) => pr.1 + pr.1⁻¹) S0 :=
      continuous_fst.continuousOn.add (continuous_fst.continuousOn.inv₀ fun _ h => h.1)
    let S1 : Set (ℂ × (Fin (p - 1) → ℝ)) := S0 ∩ {pr | ∀ k : Fin p,
      pr.1 + pr.1⁻¹ - Complex.cos (liftTorusC p (Φ 1 pr.2) k) ∈ isingSlitDomain}
    have hS1 : IsOpen S1 := by
      have heq : S1 = ⋂ k : Fin p, (S0 ∩ (fun pr : ℂ × (Fin (p - 1) → ℝ) =>
          pr.1 + pr.1⁻¹ - Complex.cos (liftTorusC p (Φ 1 pr.2) k)) ⁻¹' isingSlitDomain) := by
        ext pr; simp [S1]
        constructor
        · rintro ⟨h0, hk⟩ k; exact ⟨h0, hk k⟩
        · intro h; exact ⟨(h ⟨0, hp_pos⟩).1, fun k => (h k).2⟩
      rw [heq]
      exact isOpen_iInter_of_finite fun k =>
        (hσ_c.sub (Complex.continuous_cos.comp ((hliftC_cont k).comp (hΦ1_cont.comp continuous_snd))).continuousOn).isOpen_inter_preimage
          hS0 isingSlitDomain_isOpen
    have hsh_c : ContinuousOn (fun pr : ℂ × (Fin (p - 1) → ℝ) =>
        Complex.sinh ((∑ k : Fin p, isingDisp pr.1 (liftTorusC p (Φ 1 pr.2) k)) / 2)) S1 :=
      Complex.continuous_sinh.comp_continuousOn
        ((continuousOn_finsetSum _ fun k _ =>
          differentiableOn_isingGamma.continuousOn.comp
            ((hσ_c.mono fun _ (h : _ ∈ S1) => h.1).sub
              (Complex.continuous_cos.comp ((hliftC_cont k).comp (hΦ1_cont.comp continuous_snd))).continuousOn)
            fun pr (h : pr ∈ S1) => h.2 k).div_const (2 : ℂ))
    have hWeq : W_out = S1 ∩ (fun pr : ℂ × (Fin (p - 1) → ℝ) =>
        Complex.sinh ((∑ k : Fin p, isingDisp pr.1 (liftTorusC p (Φ 1 pr.2) k)) / 2)) ⁻¹' {z | z ≠ 0} := by
      ext pr; simp [W_out, S1, S0, and_assoc]
    rw [hWeq]
    exact hsh_c.isOpen_inter_preimage hS1 isOpen_ne
  obtain ⟨U_out, hUout_open, hζ_Uout, O_out, _, hK_Oout, hUO_out_sub⟩ :=
    compact_tube_open hWout_open hKout_comp fun w hw =>
      ⟨hζ_ne0, hζ_slit4, (hKout_good_at_ζ w hw).1, (hKout_good_at_ζ w hw).2⟩
  obtain ⟨r_out, hr_out_pos, hr_out_sub⟩ := Metric.isOpen_iff.mp hUout_open ζ hζ_Uout
  -- Step 7: Define `X_out s := ∫ w in K_out_bar, isingConstrainedIntegrand p s (Φ 1 w) * det (torusJac (Φ 1) w)`
  -- and prove it is holomorphic on `Metric.ball ζ r_out`!
  let X_out : ℂ → ℂ := fun s =>
    ∫ w in K_out_bar, isingConstrainedIntegrand p s (Φ 1 w) * Matrix.det (torusJac (Φ 1) w)
  have hdet_J1_cont : Continuous (fun w : Fin (p - 1) → ℝ => Matrix.det (torusJac (Φ 1) w)) := by
    have hJ_c : ∀ a b : Fin (p - 1), Continuous (fun w : Fin (p - 1) → ℝ => torusJac (Φ 1) w a b) := fun a b => by
      have hφa : ContDiff ℝ 2 (fun w => Φ 1 w a) :=
        (contDiff_apply ℝ (fun _ : Fin (p - 1) => ℂ) a).comp
          ((primeTorusHomotopy_contDiff hp1 hq α ρ₁ ρ₂ δ).comp (contDiff_const.prodMk contDiff_id))
      exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single b (1 : ℝ))).continuous.comp
        (hφa.continuous_fderiv (by norm_num))
    have heq : (fun w => Matrix.det (torusJac (Φ 1) w)) = fun w =>
        ∑ σ : Equiv.Perm (Fin (p - 1)), (Equiv.Perm.sign σ : ℂ) * ∏ a : Fin (p - 1), torusJac (Φ 1) w a (σ a) := by
      ext w; rw [← Matrix.det_transpose, Matrix.det_apply']; simp [Matrix.transpose_apply]
    rw [heq]
    exact continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (continuous_finsetProd _ fun a _ => hJ_c a (σ a))
  have hXout_diff : DifferentiableOn ℂ X_out (Metric.ball ζ r_out) := by
    have hW_mem : ∀ s ∈ Metric.ball ζ r_out, ∀ w ∈ K_out_bar, (s, w) ∈ W_out := fun s hs w hw =>
      hUO_out_sub ⟨hr_out_sub hs, hK_Oout hw⟩
    refine differentiableOn_setIntegral_of_compact_holomorphic hKout_comp hKout_comp.measurableSet
      hKout_comp.measure_lt_top.ne Metric.isOpen_ball ?_ ?_
    · -- Joint continuity on `K_out_bar ×ˢ Metric.ball ζ r_out`
      have hdisp_c : ∀ k : Fin p, ContinuousOn (fun pr : (Fin (p - 1) → ℝ) × ℂ =>
          isingDisp pr.2 (liftTorusC p (Φ 1 pr.1) k)) (K_out_bar ×ˢ Metric.ball ζ r_out) := fun k =>
        differentiableOn_isingGamma.continuousOn.comp
          ((continuous_snd.continuousOn.add
            (continuous_snd.continuousOn.inv₀ fun pr (hpr : pr ∈ K_out_bar ×ˢ Metric.ball ζ r_out) =>
              (hW_mem pr.2 hpr.2 pr.1 hpr.1).1)).sub
            (Complex.continuous_cos.comp ((hliftC_cont k).comp (hΦ1_cont.comp continuous_fst))).continuousOn)
          fun pr (hpr : pr ∈ K_out_bar ×ˢ Metric.ball ζ r_out) => (hW_mem pr.2 hpr.2 pr.1 hpr.1).2.2.1 k
      have hpref_c : ContinuousOn (fun pr : (Fin (p - 1) → ℝ) × ℂ =>
          isingPrefactorAt pr.2 / (p.factorial : ℂ)) (K_out_bar ×ˢ Metric.ball ζ r_out) := by
        unfold isingPrefactorAt
        exact (((continuousOn_const.sub (continuous_snd.continuousOn.pow 4)).cpow_const
          fun pr (hpr : pr ∈ K_out_bar ×ˢ Metric.ball ζ r_out) => (hW_mem pr.2 hpr.2 pr.1 hpr.1).2.1).div
          continuous_snd.continuousOn
          fun pr (hpr : pr ∈ K_out_bar ×ˢ Metric.ball ζ r_out) => (hW_mem pr.2 hpr.2 pr.1 hpr.1).1).div_const _
      have hcoth_c : ContinuousOn (fun pr : (Fin (p - 1) → ℝ) × ℂ =>
          Complex.cosh ((∑ k : Fin p, isingDisp pr.2 (liftTorusC p (Φ 1 pr.1) k)) / 2) /
          Complex.sinh ((∑ k : Fin p, isingDisp pr.2 (liftTorusC p (Φ 1 pr.1) k)) / 2))
          (K_out_bar ×ˢ Metric.ball ζ r_out) :=
        (Complex.continuous_cosh.comp_continuousOn ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const 2)).div
          (Complex.continuous_sinh.comp_continuousOn ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const 2))
          fun pr hpr => (hW_mem pr.2 hpr.2 pr.1 hpr.1).2.2.2
      have h1b_c : ContinuousOn (fun pr : (Fin (p - 1) → ℝ) × ℂ =>
          ∏ k : Fin p, (Complex.sinh (isingDisp pr.2 (liftTorusC p (Φ 1 pr.1) k)))⁻¹)
          (K_out_bar ×ˢ Metric.ball ζ r_out) :=
        continuousOn_finsetProd _ fun k _ =>
          (Complex.continuous_sinh.comp_continuousOn (hdisp_c k)).inv₀ fun pr hpr =>
            sinh_isingGamma_ne_zero ((hW_mem pr.2 hpr.2 pr.1 hpr.1).2.2.1 k)
      have hpair_c : ContinuousOn (fun pr : (Fin (p - 1) → ℝ) × ℂ =>
          ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
            isingPairKernel (liftTorusC p (Φ 1 pr.1) q'.1) (liftTorusC p (Φ 1 pr.1) q'.2)
              (isingDisp pr.2 (liftTorusC p (Φ 1 pr.1) q'.1))
              (isingDisp pr.2 (liftTorusC p (Φ 1 pr.1) q'.2)) ^ 2)
          (K_out_bar ×ˢ Metric.ball ζ r_out) :=
        continuousOn_finsetProd _ fun q' _ => ContinuousOn.pow (by
          unfold isingPairKernel
          refine ContinuousOn.div ?_ ?_ fun pr hpr =>
            ising_pair_sinh_ne_zero_on_slitDomain
              ((hW_mem pr.2 hpr.2 pr.1 hpr.1).2.2.1 q'.1) ((hW_mem pr.2 hpr.2 pr.1 hpr.1).2.2.1 q'.2)
          · exact (Complex.continuous_sin.comp
              ((((hliftC_cont q'.1).comp (hΦ1_cont.comp continuous_fst)).sub
                ((hliftC_cont q'.2).comp (hΦ1_cont.comp continuous_fst))).div_const 2)).continuousOn
          · exact Complex.continuous_sinh.comp_continuousOn (((hdisp_c q'.1).add (hdisp_c q'.2)).div_const 2)) 2
      exact ((((hpref_c.mul continuousOn_const).mul hcoth_c).mul h1b_c).mul hpair_c).mul
        (hdet_J1_cont.comp continuous_fst).continuousOn
    · -- Holomorphicity in `s ∈ Metric.ball ζ r_out` for each `w ∈ K_out_bar`
      intro w hw
      have hdisp_d : ∀ k : Fin p, DifferentiableOn ℂ (fun s =>
          isingDisp s (liftTorusC p (Φ 1 w) k)) (Metric.ball ζ r_out) := fun k =>
        differentiableOn_isingGamma.comp
          ((differentiableOn_id.add (differentiableOn_id.inv fun s hs => (hW_mem s hs w hw).1)).sub
            (differentiableOn_const _))
          fun s hs => (hW_mem s hs w hw).2.2.1 k
      have hpref_d : DifferentiableOn ℂ (fun s => isingPrefactorAt s / (p.factorial : ℂ)) (Metric.ball ζ r_out) := by
        unfold isingPrefactorAt
        exact ((((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 4)).cpow_const
          fun s hs => (hW_mem s hs w hw).2.1).div differentiableOn_id
          fun s hs => (hW_mem s hs w hw).1).div_const _
      have hsum_d : DifferentiableOn ℂ (fun s =>
          (∑ k : Fin p, isingDisp s (liftTorusC p (Φ 1 w) k)) / 2) (Metric.ball ζ r_out) :=
        (DifferentiableOn.fun_sum fun k _ => hdisp_d k).div_const 2
      have hcoth_d : DifferentiableOn ℂ (fun s =>
          Complex.cosh ((∑ k : Fin p, isingDisp s (liftTorusC p (Φ 1 w) k)) / 2) /
          Complex.sinh ((∑ k : Fin p, isingDisp s (liftTorusC p (Φ 1 w) k)) / 2)) (Metric.ball ζ r_out) :=
        hsum_d.ccosh.div hsum_d.csinh fun s hs => (hW_mem s hs w hw).2.2.2
      have h1b_d : DifferentiableOn ℂ (fun s =>
          ∏ k : Fin p, (Complex.sinh (isingDisp s (liftTorusC p (Φ 1 w) k)))⁻¹) (Metric.ball ζ r_out) :=
        differentiableOn_finsetProd' Finset.univ fun k _ =>
          (hdisp_d k).csinh.inv fun s hs => sinh_isingGamma_ne_zero ((hW_mem s hs w hw).2.2.1 k)
      have hpair_d : DifferentiableOn ℂ (fun s =>
          ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
            isingPairKernel (liftTorusC p (Φ 1 w) q'.1) (liftTorusC p (Φ 1 w) q'.2)
              (isingDisp s (liftTorusC p (Φ 1 w) q'.1))
              (isingDisp s (liftTorusC p (Φ 1 w) q'.2)) ^ 2) (Metric.ball ζ r_out) :=
        differentiableOn_finsetProd' _ fun q' _ => (by
          unfold isingPairKernel
          exact (differentiableOn_const _).div (((hdisp_d q'.1).add (hdisp_d q'.2)).div_const 2).csinh
            fun s hs => ising_pair_sinh_ne_zero_on_slitDomain
              ((hW_mem s hs w hw).2.2.1 q'.1) ((hW_mem s hs w hw).2.2.1 q'.2) : DifferentiableOn ℂ _ _).pow 2
      exact ((((hpref_d.mul (differentiableOn_const _)).mul hcoth_d).mul h1b_d).mul hpair_d).mul
        (differentiableOn_const _)
  -- Step 8: Choose `ε₀ > 0` small enough for the homotopy on `[0, 1] × angleCube (p - 1)`!
  let U_ray : Set ℂ := {s | 0 < s.im} ∩ ({s | s ≠ 0} ∩
      (fun s : ℂ => |(s + s⁻¹).re - C₀|) ⁻¹' Iio r_C ∩
      (fun s : ℂ => |(s + s⁻¹).im|) ⁻¹' Iio r_E)
  have hUray_open : IsOpen U_ray := by
    have h0 : IsOpen {s : ℂ | s ≠ 0} := isOpen_ne
    have hσ : ContinuousOn (fun s : ℂ => s + s⁻¹) {s : ℂ | s ≠ 0} :=
      continuousOn_id.add (continuousOn_id.inv₀ fun _ h => h)
    have h1 : IsOpen ({s : ℂ | s ≠ 0} ∩ (fun s : ℂ => |(s + s⁻¹).re - C₀|) ⁻¹' Iio r_C) :=
      (continuous_abs.comp_continuousOn
        ((Complex.continuous_re.comp_continuousOn hσ).sub continuousOn_const)).isOpen_inter_preimage h0 isOpen_Iio
    have h2 : IsOpen ({s : ℂ | s ≠ 0} ∩ (fun s : ℂ => |(s + s⁻¹).im|) ⁻¹' Iio r_E) :=
      (continuous_abs.comp_continuousOn
        (Complex.continuous_im.comp_continuousOn hσ)).isOpen_inter_preimage h0 isOpen_Iio
    have heq : U_ray = {s | 0 < s.im} ∩ (({s | s ≠ 0} ∩ (fun s : ℂ => |(s + s⁻¹).re - C₀|) ⁻¹' Iio r_C) ∩
        ({s | s ≠ 0} ∩ (fun s : ℂ => |(s + s⁻¹).im|) ⁻¹' Iio r_E)) := by ext s; simp [U_ray]; tauto
    rw [heq]; exact (isOpen_lt continuous_const Complex.continuous_im).inter (h1.inter h2)
  have hζ_Uray : ζ ∈ U_ray := ⟨hζ_im, ⟨⟨hζ_ne0, by show |(ζ + ζ⁻¹).re - C₀| < r_C; rw [hζ_sum, Complex.ofReal_re, sub_self, abs_zero]; exact hrC_pos⟩,
    by show |(ζ + ζ⁻¹).im| < r_E; rw [hζ_sum, Complex.ofReal_im, abs_zero]; exact hrE_pos⟩⟩
  obtain ⟨r_ray, hr_ray_pos, hr_ray_sub⟩ := Metric.isOpen_iff.mp hUray_open ζ hζ_Uray
  set ε₀ : ℝ := min (min r_out r_ray) (min r_eq (min ε_4b (1 / 2)))
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hr_out_pos hr_ray_pos) (lt_min hr_eq_pos (lt_min hε4b_pos (by norm_num)))
  have hray_dist : ∀ ε : ℝ, dist (((1 - ε : ℝ) : ℂ) * ζ) ζ = |ε| := fun ε => by
    rw [Complex.dist_eq, show (((1 - ε : ℝ) : ℂ) * ζ) - ζ = -((ε : ℂ) * ζ) by push_cast; ring,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ_norm, mul_one]
  refine ⟨r₁, r_out, ε₀, X_out, hr₁_pos, hr₁_le_req, hr_out_pos, hε₀_pos, hXout_diff,
    fun ε hε => by rw [Metric.mem_ball, hray_dist, abs_of_pos hε.1]; exact hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
    ?_⟩
  -- Step 9: Apply `torus_homotopy_integral_eq_of_piola` at `s = (1 - ε) * ζ`, then split `angleCube (p - 1)`!
  intro ε hε
  set s : ℂ := ((1 - ε : ℝ) : ℂ) * ζ
  have hs_norm : ‖s‖ < 1 := by
    dsimp only [s]; rw [norm_mul, Complex.norm_real, hζ_norm, mul_one, Real.norm_of_nonneg (by
      have := hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))); linarith)]
    linarith [hε.1]
  have hs_ray : s ∈ U_ray := hr_ray_sub (by
    rw [Metric.mem_ball, hray_dist, abs_of_pos hε.1]; exact hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hs_req : s ∈ Metric.ball ζ r_eq := by
    rw [Metric.mem_ball, hray_dist, abs_of_pos hε.1]; exact hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs_E_pos : 0 < -(s + s⁻¹).im := neg_pos.mpr (im_add_inv_neg_of_norm_lt_one_im_pos hs_ray.1 hs_norm)
  have hhom_good : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ angleCube (p - 1),
      (∀ k : Fin p, s + s⁻¹ - Complex.cos (liftTorusC p (Φ t w) k) ∈ isingSlitDomain) ∧
      Complex.sinh ((∑ k : Fin p, isingDisp s (liftTorusC p (Φ t w) k)) / 2) ≠ 0 := by
    intro t ht w hw_cube
    have hε4b : ε ∈ Ioo (0 : ℝ) ε_4b :=
      ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
    by_cases hpos : saddleDistSq p α w ≤ ρ₂
    · have hχ := saddleCutoff_mem_Icc p α ρ₁ ρ₂ w
      have hτ : t * δ * saddleCutoff p α ρ₁ ρ₂ w ∈ Icc (0 : ℝ) δ_4b :=
        ⟨mul_nonneg (mul_nonneg ht.1 hδ_pos.le) hχ.1,
         by have h1 : t * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le ht.2
            nlinarith [hδ_le_4b, hχ.2, mul_nonneg ht.1 hδ_pos.le]⟩
      have h := h4b_ray w hw_cube hpos ε hε4b (t * δ * saddleCutoff p α ρ₁ ρ₂ w) hτ
      simpa only [Φ, primeTorusHomotopy_eq_unscaled, s] using h
    · by_cases hneg : saddleDistSq p (-α) w ≤ ρ₂
      · rw [← hΦ_neg_slit_pole]
        have hpos' : saddleDistSq p α (-w) ≤ ρ₂ := by
          have : saddleDistSq p α (-w) = saddleDistSq p (-α) w := by
            simpa [neg_neg] using saddleDistSq_neg p (-α) w
          rwa [this]
        have hχ := saddleCutoff_mem_Icc p α ρ₁ ρ₂ (-w)
        have hτ : t * δ * saddleCutoff p α ρ₁ ρ₂ (-w) ∈ Icc (0 : ℝ) δ_4b :=
          ⟨mul_nonneg (mul_nonneg ht.1 hδ_pos.le) hχ.1,
           by have h1 : t * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le ht.2
              nlinarith [hδ_le_4b, hχ.2, mul_nonneg ht.1 hδ_pos.le]⟩
        have h := h4b_ray (-w) (hneg_cube w hw_cube) hpos' ε hε4b (t * δ * saddleCutoff p α ρ₁ ρ₂ (-w)) hτ
        simpa only [Φ, primeTorusHomotopy_eq_unscaled, s] using h
      · push Not at hpos hneg
        by_cases hns : w ∈ O_eq_ns
        · have hχ := saddleCutoff_mem_Icc p α ρ₁ ρ₂ w
          have h1 : t * δ * saddleCutoff p α ρ₁ ρ₂ w ≤ δ := by
            have htd : t * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le ht.2
            nlinarith [hχ.2, mul_nonneg ht.1 hδ_pos.le]
          have h := hO_ns_good s hs_req (t * δ * saddleCutoff p α ρ₁ ρ₂ w)
            (mul_nonneg (mul_nonneg ht.1 hδ_pos.le) hχ.1) (h1.trans_lt hδ_lt_req) w hns
          simpa only [Φ, primeTorusHomotopy_eq_unscaled] using h
        · have hχ1 : saddleCutoff p α ρ₁ ρ₂ w = 1 := by
            unfold saddleCutoff
            rw [smoothCutoff1D_eq_one hρ₁_lt_ρ₂ hpos.le, smoothCutoff1D_eq_one hρ₁_lt_ρ₂ hneg.le, mul_one]
          have hw_not_all : w ∉ O_all := by
            rintro (h1 | h2 | h3)
            · exact hns h1
            · exact not_lt.mpr hpos.le h2
            · exact not_lt.mpr hneg.le h3
          have h := hreg123 s t ht hs_ray.2.1.2.le hs_E_pos.le
            (by have := hs_ray.2.2; linarith [(abs_lt.mp this).1])
            (add_pos_of_pos_of_nonneg hs_E_pos (mul_nonneg ht.1 hδ_pos.le)) w hw_cube hw_not_all
          simpa only [Φ, primeTorusHomotopy_eq_of_cutoff_one _ _ _ _ _ _ _ hχ1] using h
  -- Apply `torus_homotopy_integral_eq_of_piola` on `U_s`!
  let U_s : Set (Fin (p - 1) → ℂ) :=
    {z | (∀ k : Fin p, s + s⁻¹ - Complex.cos (liftTorusC p z k) ∈ isingSlitDomain) ∧
      Complex.sinh ((∑ k : Fin p, isingDisp s (liftTorusC p z k)) / 2) ≠ 0}
  have hUs_open : IsOpen U_s := by
    let S1 : Set (Fin (p - 1) → ℂ) :=
      {z | ∀ k : Fin p, s + s⁻¹ - Complex.cos (liftTorusC p z k) ∈ isingSlitDomain}
    have h1 : IsOpen S1 := by
      have heq : S1 = ⋂ k : Fin p, {z | s + s⁻¹ - Complex.cos (liftTorusC p z k) ∈ isingSlitDomain} := by
        ext z; simp [S1]
      rw [heq]
      exact isOpen_iInter_of_finite fun k =>
        isingSlitDomain_isOpen.preimage (continuous_const.sub (Complex.continuous_cos.comp (hliftC_cont k)))
    have h2_c : ContinuousOn (fun z : Fin (p - 1) → ℂ =>
        Complex.sinh ((∑ k : Fin p, isingDisp s (liftTorusC p z k)) / 2)) S1 :=
      Complex.continuous_sinh.comp_continuousOn
        ((continuousOn_finsetSum _ fun k _ =>
          differentiableOn_isingGamma.continuousOn.comp
            (continuous_const.sub (Complex.continuous_cos.comp (hliftC_cont k))).continuousOn
            fun z (hz : z ∈ S1) => hz k).div_const 2)
    exact h2_c.isOpen_inter_preimage h1 isOpen_ne
  have hF_c1 : ContDiffOn ℂ 1 (isingConstrainedIntegrand p s) U_s := by
    have hlift_c1 : ∀ k : Fin p, ContDiff ℂ 1 (fun z : Fin (p - 1) → ℂ => liftTorusC p z k) := by
      intro k; unfold liftTorusC; split_ifs with h
      · exact contDiff_apply ℂ (fun _ : Fin (p - 1) => ℂ) (⟨k.val, h⟩ : Fin (p - 1))
      · exact (ContDiff.sum fun a _ => contDiff_apply ℂ (fun _ : Fin (p - 1) => ℂ) a).neg
    have hgam_c1 : ContDiffOn ℂ 1 isingGamma isingSlitDomain :=
      ((differentiableOn_isingGamma.analyticOnNhd isingSlitDomain_isOpen).contDiffOn
        isingSlitDomain_isOpen.uniqueDiffOn).of_le le_top
    have hdisp_c1 : ∀ k : Fin p, ContDiffOn ℂ 1 (fun z => isingDisp s (liftTorusC p z k)) U_s := fun k =>
      hgam_c1.comp ((contDiff_const.sub ((Complex.contDiff_cos.of_le le_top).comp (hlift_c1 k))).contDiffOn)
        fun z hz => hz.1 k
    have hsum_c1 : ContDiffOn ℂ 1 (fun z => (∑ k : Fin p, isingDisp s (liftTorusC p z k)) / 2) U_s :=
      (ContDiffOn.sum fun k _ => hdisp_c1 k).div contDiffOn_const fun _ _ => two_ne_zero
    have hcoth_c1 : ContDiffOn ℂ 1 (fun z =>
        Complex.cosh ((∑ k : Fin p, isingDisp s (liftTorusC p z k)) / 2) /
        Complex.sinh ((∑ k : Fin p, isingDisp s (liftTorusC p z k)) / 2)) U_s :=
      ((Complex.contDiff_cosh.of_le le_top).comp_contDiffOn hsum_c1).div
        ((Complex.contDiff_sinh.of_le le_top).comp_contDiffOn hsum_c1) fun z hz => hz.2
    have h1b_c1 : ContDiffOn ℂ 1 (fun z =>
        ∏ k : Fin p, (Complex.sinh (isingDisp s (liftTorusC p z k)))⁻¹) U_s :=
      contDiffOn_finsetProd Finset.univ fun k _ =>
        ((Complex.contDiff_sinh.of_le le_top).comp_contDiffOn (hdisp_c1 k)).inv
          fun z hz => sinh_isingGamma_ne_zero (hz.1 k)
    have hpair_c1 : ContDiffOn ℂ 1 (fun z =>
        ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
          isingPairKernel (liftTorusC p z q'.1) (liftTorusC p z q'.2)
            (isingDisp s (liftTorusC p z q'.1)) (isingDisp s (liftTorusC p z q'.2)) ^ 2) U_s :=
      contDiffOn_finsetProd _ fun q' _ => (by
        unfold isingPairKernel
        exact ((Complex.contDiff_sin.of_le le_top).comp_contDiffOn
          ((((hlift_c1 q'.1).sub (hlift_c1 q'.2)).contDiffOn).div contDiffOn_const fun _ _ => two_ne_zero)).div
          ((Complex.contDiff_sinh.of_le le_top).comp_contDiffOn
            (((hdisp_c1 q'.1).add (hdisp_c1 q'.2)).div contDiffOn_const fun _ _ => two_ne_zero))
          fun z hz => ising_pair_sinh_ne_zero_on_slitDomain (hz.1 q'.1) (hz.1 q'.2) : ContDiffOn ℂ 1 _ U_s).pow 2
    exact (((contDiffOn_const.mul hcoth_c1).mul h1b_c1).mul hpair_c1)
  have hpiola := torus_homotopy_integral_eq_of_piola hUs_open hF_c1
    (fun z i => isingConstrainedIntegrand_periodic p s z i)
    (primeTorusHomotopy_contDiff hp1 hq α ρ₁ ρ₂ δ)
    (fun t w i => primeTorusHomotopy_shift hp1 q α ρ₁ ρ₂ t δ w i)
    (fun t ht w hw => hhom_good t ht w hw)
  have hX_eq_def : isingConstrainedSectorIntegral p s =
      ∫ w in angleCube (p - 1), isingConstrainedIntegrand p s (Φ 1 w) * Matrix.det (torusJac (Φ 1) w) := by
    unfold isingConstrainedSectorIntegral
    calc ∫ w in angleCube (p - 1), isingConstrainedIntegrand p s (fun a => (w a : ℂ))
        = ∫ w in angleCube (p - 1), isingConstrainedIntegrand p s (Φ 0 w) * Matrix.det (torusJac (Φ 0) w) :=
          setIntegral_congr_fun (measurableSet_angleCube _) fun w _ => by
            have h0 : Φ 0 = fun v a => (v a : ℂ) := funext fun v => primeTorusHomotopy_zero p q α ρ₁ ρ₂ δ v
            rw [h0, det_torusJac_of_eq_ofReal_nhd EventuallyEq.rfl, mul_one]
      _ = ∫ w in angleCube (p - 1), isingConstrainedIntegrand p s (Φ 1 w) * Matrix.det (torusJac (Φ 1) w) := hpiola
  rw [hX_eq_def]
  -- Split `angleCube (p - 1) = (S_pos ∪ S_neg) ∪ (angleCube (p - 1) \ (S_pos ∪ S_neg))`!
  let G_def : (Fin (p - 1) → ℝ) → ℂ := fun w =>
    isingConstrainedIntegrand p s (Φ 1 w) * Matrix.det (torusJac (Φ 1) w)
  have hG_int : IntegrableOn G_def (angleCube (p - 1)) volume := by
    have hcont : ContinuousOn G_def (angleCube (p - 1)) :=
      (hF_c1.continuousOn.comp hΦ1_cont.continuousOn fun w hw => hhom_good 1 ⟨zero_le_one, le_rfl⟩ w hw).mul
        hdet_J1_cont.continuousOn
    exact hcont.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hU_sub : S_pos ∪ S_neg ⊆ angleCube (p - 1) := Set.union_subset hSpos_sub_cube hSneg_sub_cube
  have hsplit1 : (∫ w in angleCube (p - 1), G_def w) =
      (∫ w in S_pos ∪ S_neg, G_def w) + (∫ w in angleCube (p - 1) \ (S_pos ∪ S_neg), G_def w) := by
    have hunion : (S_pos ∪ S_neg) ∪ (angleCube (p - 1) \ (S_pos ∪ S_neg)) = angleCube (p - 1) :=
      Set.union_sdiff_cancel hU_sub
    conv_lhs => rw [← hunion]
    exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      ((measurableSet_angleCube _).diff (hSpos_closed.measurableSet.union hSneg_closed.measurableSet))
      (hG_int.mono_set hU_sub) (hG_int.mono_set Set.sdiff_subset)
  have hsplit2 : (∫ w in S_pos ∪ S_neg, G_def w) = (∫ w in S_pos, G_def w) + (∫ w in S_neg, G_def w) :=
    MeasureTheory.setIntegral_union hS_disj hSneg_closed.measurableSet
      (hG_int.mono_set hSpos_sub_cube) (hG_int.mono_set hSneg_sub_cube)
  -- On `S_pos ∪ S_neg`, `Φ 1 = ofReal` on an open neighborhood, so `G_def w = isingConstrainedIntegrand p s w`!
  have hG_eq_id_pos : ∀ w ∈ S_pos, G_def w = isingConstrainedIntegrand p s (fun a => (w a : ℂ)) := by
    intro w hw
    have hw_eq : w = w_star + (w - w_star) := by ext a; simp
    have hlt : saddleDistSq p α w < ρ₁ := by
      rw [hw_eq]
      exact (hball_in (w - w_star) (by simpa [S_pos, Metric.mem_closedBall, dist_zero_right] using hw)).2.1
    have hnhd : {v : Fin (p - 1) → ℝ | saddleDistSq p α v < ρ₁} ∈ 𝓝 w :=
      (isOpen_lt (saddleDistSq_contDiff p α).continuous continuous_const).mem_nhds hlt
    have hev : Φ 1 =ᶠ[𝓝 w] fun v a => (v a : ℂ) := by
      filter_upwards [hnhd] with v hv
      have hχ0 : saddleCutoff p α ρ₁ ρ₂ v = 0 := by
        unfold saddleCutoff; rw [smoothCutoff1D_eq_zero hρ₁_lt_ρ₂ hv.le, zero_mul]
      ext a; simp [Φ, primeTorusHomotopy, hχ0]
    dsimp only [G_def]
    rw [hev.self_of_nhds, det_torusJac_of_eq_ofReal_nhd hev, mul_one]
  have hG_eq_id_neg : ∀ w ∈ S_neg, G_def w = isingConstrainedIntegrand p s (fun a => (w a : ℂ)) := by
    intro w hw
    have hw_eq : -w = w_star + (-w - w_star) := by ext a; simp
    have hlt : saddleDistSq p (-α) w < ρ₁ := by
      have : saddleDistSq p (-α) w = saddleDistSq p α (-w) := by
        simpa [neg_neg] using (saddleDistSq_neg p (-α) w).symm
      rw [this, hw_eq]
      exact (hball_in (-w - w_star) (by simpa [S_neg, S_pos, Metric.mem_closedBall, dist_zero_right] using hw)).2.1
    have hnhd : {v : Fin (p - 1) → ℝ | saddleDistSq p (-α) v < ρ₁} ∈ 𝓝 w :=
      (isOpen_lt (saddleDistSq_contDiff p (-α)).continuous continuous_const).mem_nhds hlt
    have hev : Φ 1 =ᶠ[𝓝 w] fun v a => (v a : ℂ) := by
      filter_upwards [hnhd] with v hv
      have hχ0 : saddleCutoff p α ρ₁ ρ₂ v = 0 := by
        unfold saddleCutoff; rw [smoothCutoff1D_eq_zero hρ₁_lt_ρ₂ hv.le, mul_zero]
      ext a; simp [Φ, primeTorusHomotopy, hχ0]
    dsimp only [G_def]
    rw [hev.self_of_nhds, det_torusJac_of_eq_ofReal_nhd hev, mul_one]
  -- Measure-zero sphere boundary: `∫_{angleCube \ (S_+ ∪ S_-)} G_def = ∫_{K_out_bar} G_def = X_out s`!
  have hKout_ae : (angleCube (p - 1) \ (S_pos ∪ S_neg) : Set (Fin (p - 1) → ℝ)) =ᵐ[volume] K_out_bar := by
    have hsub : angleCube (p - 1) \ (S_pos ∪ S_neg) ⊆ K_out_bar := fun w ⟨h1, h2⟩ =>
      ⟨h1, fun hu => h2 (by rcases hu with ha | hb
                            · exact Or.inl (Metric.ball_subset_closedBall ha)
                            · exact Or.inr (Metric.ball_subset_closedBall hb))⟩
    let Sph : Set (Fin (p - 1) → ℝ) :=
      (fun w => w - w_star) ⁻¹' (L ⁻¹' Metric.sphere (0 : zeroSumSubspace p) r₁)
    have hdiff_sub : K_out_bar \ (angleCube (p - 1) \ (S_pos ∪ S_neg)) ⊆
        Sph ∪ ((Neg.neg : (Fin (p - 1) → ℝ) → _) ⁻¹' Sph) := by
      rintro w ⟨⟨hcub, hnot_o⟩, hnot_c⟩
      have hin : w ∈ S_pos ∪ S_neg := by
        by_contra hno; exact hnot_c ⟨hcub, hno⟩
      rcases hin with hp_in | hn_in
      · left
        have hnot_b : L (w - w_star) ∉ Metric.ball (0 : zeroSumSubspace p) r₁ := fun hb => hnot_o (Or.inl hb)
        have hmem : L (w - w_star) ∈ Metric.closedBall (0 : zeroSumSubspace p) r₁ \
            Metric.ball (0 : zeroSumSubspace p) r₁ := ⟨hp_in, hnot_b⟩
        rwa [Metric.closedBall_sdiff_ball] at hmem
      · right
        have hnot_b : L (-w - w_star) ∉ Metric.ball (0 : zeroSumSubspace p) r₁ := fun hb => hnot_o (Or.inr hb)
        have hmem : L (-w - w_star) ∈ Metric.closedBall (0 : zeroSumSubspace p) r₁ \
            Metric.ball (0 : zeroSumSubspace p) r₁ := ⟨hn_in, hnot_b⟩
        rwa [Metric.closedBall_sdiff_ball] at hmem
    have hSph_zero : volume Sph = 0 := by
      have hdim : Module.finrank ℝ (zeroSumSubspace p) = p - 1 := finrank_zeroSumSubspace hp1
      have : Nontrivial (zeroSumSubspace p) := Module.finrank_pos_iff.mp (by rw [hdim]; omega)
      have htr := MeasureTheory.measurePreserving_sub_right (volume : Measure (Fin (p - 1) → ℝ)) w_star
      have hL_meas : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
      have hSph_V0 : (volume : Measure (zeroSumSubspace p)) (Metric.sphere 0 r₁) = 0 :=
        Measure.addHaar_sphere volume 0 r₁
      have hL_pre : volume (L ⁻¹' Metric.sphere (0 : zeroSumSubspace p) r₁) = 0 := by
        have hmap := map_volume_liftToZeroSum hp1
        have h1 : (Measure.map L volume) (Metric.sphere (0 : zeroSumSubspace p) r₁) =
            volume (L ⁻¹' Metric.sphere (0 : zeroSumSubspace p) r₁) :=
          Measure.map_apply hL_meas Metric.isClosed_sphere.measurableSet
        rw [← h1, show Measure.map (⇑L) volume = Measure.map (liftToZeroSum p hp1) volume from rfl,
          hmap, smul_apply, hSph_V0, smul_zero]
      dsimp only [Sph]
      rw [htr.measure_preimage (Metric.isClosed_sphere.measurableSet.preimage hL_meas).nullMeasurableSet, hL_pre]
    have hNegSph_zero : volume ((Neg.neg : (Fin (p - 1) → ℝ) → _) ⁻¹' Sph) = 0 := by
      have hneg := Measure.measurePreserving_neg (volume : Measure (Fin (p - 1) → ℝ))
      have hSph_m : MeasurableSet Sph :=
        (Metric.isClosed_sphere.measurableSet.preimage L.toContinuousLinearEquiv.continuous.measurable).preimage
          (continuous_id.sub continuous_const).measurable
      rw [hneg.measure_preimage hSph_m.nullMeasurableSet, hSph_zero]
    have hdiff_zero : volume (K_out_bar \ (angleCube (p - 1) \ (S_pos ∪ S_neg))) = 0 :=
      measure_mono_null hdiff_sub (measure_union_null hSph_zero hNegSph_zero)
    exact (ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hdiff_zero⟩)
  have hSpos_trans : (∫ w in S_pos, isingConstrainedIntegrand p s (fun a => (w a : ℂ))) =
      ∫ v in L ⁻¹' Metric.closedBall (0 : zeroSumSubspace p) r₁,
        isingConstrainedIntegrand p s (fun a => ((w_star + v) a : ℂ)) := by
    have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure (Fin (p - 1) → ℝ)) w_star
    have hemb : MeasurableEmbedding (fun v : Fin (p - 1) → ℝ => w_star + v) :=
      (Homeomorph.addLeft w_star).measurableEmbedding
    have hpre : (fun v : Fin (p - 1) → ℝ => w_star + v) ⁻¹' S_pos =
        L ⁻¹' Metric.closedBall (0 : zeroSumSubspace p) r₁ := by
      ext v; simp [S_pos]
    rw [← hmp.setIntegral_preimage_emb hemb (fun w => isingConstrainedIntegrand p s (fun a => (w a : ℂ))) S_pos, hpre]
  rw [hsplit1, hsplit2,
    setIntegral_congr_fun hSpos_closed.measurableSet hG_eq_id_pos,
    setIntegral_congr_fun hSneg_closed.measurableSet hG_eq_id_neg,
    integral_neg_set_isingConstrainedIntegrand p s S_pos,
    MeasureTheory.setIntegral_congr_set hKout_ae, hSpos_trans]
  dsimp only [X_out, G_def]
  ring

end PrimeSectorHomotopy

/-! ## Section 4: Unconditional Bridge 2 — Local Polar Saddle Decomposition,
    Zero-Combinatorics `(h + 1)`-th Derivative Bounds & Prime-Sector Blowup -/

section UnconditionalBridge2

private lemma isCompact_zeroSumSphere (p : ℕ) : IsCompact (Set.univ : Set (ZeroSumSphere p)) := by
  have : CompactSpace (ZeroSumSphere p) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : zeroSumSubspace p) 1)
  exact isCompact_univ

private lemma differentiableOn_iteratedDeriv_of_isOpen {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) U := by
  intro m
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    exact ih.deriv hU z hz

/-- Iterated real derivative of the real-axis restriction `t ↦ f (t : ℂ)` of a holomorphic
function `f : ℂ → ℂ` agrees with its complex iterated derivative `iteratedDeriv m f (t : ℂ)`. -/
lemma iteratedDeriv_comp_ofReal_eq {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    ∀ (m : ℕ) (t : ℝ), (t : ℂ) ∈ U →
      iteratedDeriv m (fun s : ℝ => f (s : ℂ)) t = iteratedDeriv m f (t : ℂ) := by
  have hdiff : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) U :=
    differentiableOn_iteratedDeriv_of_isOpen hU hf
  have hU_real : IsOpen {s : ℝ | (s : ℂ) ∈ U} := hU.preimage Complex.continuous_ofReal
  intro m
  induction m with
  | zero => intro t _; simp
  | succ m ih =>
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun s : ℝ => f (s : ℂ)) =ᶠ[𝓝 t]
        fun s : ℝ => iteratedDeriv m f (s : ℂ) := by
      filter_upwards [hU_real.mem_nhds ht] with s hs
      exact ih s hs
    rw [hev.deriv_eq]
    have hd : HasDerivAt (iteratedDeriv m f) (deriv (iteratedDeriv m f) (t : ℂ)) (t : ℂ) :=
      ((hdiff m).differentiableAt (hU.mem_nhds ht)).hasDerivAt
    exact hd.comp_ofReal.deriv

/-- `coth(z/2)` is `2π i`-periodic: shifting by `k * (π i)` leaves `cosh / sinh` invariant. -/
lemma cosh_div_sinh_add_int_mul_pi_mul_I (z : ℂ) (k : ℤ) :
    Complex.cosh (z + (k : ℂ) * (Real.pi * Complex.I)) /
      Complex.sinh (z + (k : ℂ) * (Real.pi * Complex.I)) =
    Complex.cosh z / Complex.sinh z := by
  have hcast : (k : ℂ) * (Real.pi : ℂ) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have hsin0 : Complex.sin ((k : ℂ) * Real.pi) = 0 := by
    rw [hcast, ← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]
  have hcos_eq : Complex.cos ((k : ℂ) * Real.pi) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
    rw [hcast, ← Complex.ofReal_cos, Real.cos_int_mul_pi]
  have hsh0 : Complex.sinh ((k : ℂ) * (Real.pi * Complex.I)) = 0 := by
    rw [show (k : ℂ) * (Real.pi * Complex.I) = ((k : ℂ) * Real.pi) * Complex.I by ring,
      Complex.sinh_mul_I, hsin0, zero_mul]
  have hch_ne : Complex.cosh ((k : ℂ) * (Real.pi * Complex.I)) ≠ 0 := by
    rw [show (k : ℂ) * (Real.pi * Complex.I) = ((k : ℂ) * Real.pi) * Complex.I by ring,
      Complex.cosh_mul_I, hcos_eq]
    exact Complex.ofReal_ne_zero.mpr (zpow_ne_zero k (by norm_num))
  rw [Complex.cosh_add, Complex.sinh_add, hsh0, mul_zero, mul_zero, add_zero, add_zero,
    mul_div_mul_right _ _ hch_ne]

lemma sinh_add_int_mul_pi_mul_I_ne_zero {z : ℂ} (hz : Complex.sinh z ≠ 0) (k : ℤ) :
    Complex.sinh (z + (k : ℂ) * (Real.pi * Complex.I)) ≠ 0 := by
  have hcast : (k : ℂ) * (Real.pi : ℂ) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have hsin0 : Complex.sin ((k : ℂ) * Real.pi) = 0 := by
    rw [hcast, ← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]
  have hcos_eq : Complex.cos ((k : ℂ) * Real.pi) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
    rw [hcast, ← Complex.ofReal_cos, Real.cos_int_mul_pi]
  have hsh0 : Complex.sinh ((k : ℂ) * (Real.pi * Complex.I)) = 0 := by
    rw [show (k : ℂ) * (Real.pi * Complex.I) = ((k : ℂ) * Real.pi) * Complex.I by ring,
      Complex.sinh_mul_I, hsin0, zero_mul]
  have hch_ne : Complex.cosh ((k : ℂ) * (Real.pi * Complex.I)) ≠ 0 := by
    rw [show (k : ℂ) * (Real.pi * Complex.I) = ((k : ℂ) * Real.pi) * Complex.I by ring,
      Complex.cosh_mul_I, hcos_eq]
    exact Complex.ofReal_ne_zero.mpr (zpow_ne_zero k (by norm_num))
  rw [Complex.sinh_add, hsh0, mul_zero, add_zero]
  exact mul_ne_zero hz hch_ne

/-- `sin(z + k π)^2 = sin(z)^2` for every `z : ℂ` and `k : ℤ`. -/
lemma sin_add_int_mul_pi_sq (z : ℂ) (k : ℤ) :
    Complex.sin (z + (k : ℂ) * Real.pi) ^ 2 = Complex.sin z ^ 2 := by
  have hcast : (k : ℂ) * (Real.pi : ℂ) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have hsin0 : Complex.sin ((k : ℂ) * Real.pi) = 0 := by
    rw [hcast, ← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]
  have hcos_sq : Complex.cos ((k : ℂ) * Real.pi) ^ 2 = 1 := by
    rw [hcast, ← Complex.ofReal_cos, Real.cos_int_mul_pi, ← Complex.ofReal_pow]
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]
      norm_num
    rw [hsq, Complex.ofReal_one]
  rw [Complex.sin_add, hsin0, mul_zero, add_zero, mul_pow, hcos_sq, mul_one]

/-- Complexified Morse denominator `L_C(ε, r, ω) = ∑_k γ((1 - ε) ζ, α + r ω_k) + i p α`
as a holomorphic function of `(ε, r) ∈ ℂ × ℂ`. -/
@[expose] noncomputable def isingMorseDenomC (p : ℕ) (j : ℤ) (ε r : ℂ)
    (ω : ZeroSumSphere p) : ℂ :=
  let α : ℝ := 2 * Real.pi * j / p
  let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  (∑ k : Fin p, isingDispRay ζ ε ((α : ℂ) + r * (ω.1.1 k : ℂ))) +
    Complex.I * (p : ℂ) * (α : ℂ)

lemma isingMorseDenomC_real (p : ℕ) (j : ℤ) (ε r : ℝ) (ω : ZeroSumSphere p) :
    isingMorseDenomC p j (ε : ℂ) (r : ℂ) ω = isingMorseDenom p j ε r ω := rfl

/-- Analytic local saddle amplitude `A(ε, r, ω)` in polar zero-sum coordinates `(r, ω)`:
holomorphic in `(ε, r)` near `(0, 0)` (zero removable singularities thanks to `complexSinc`),
and satisfying `A(0, 0, ω) * vandermondeSq p ω = isingMorseAngularPrefactor p j ω` bit-for-bit! -/
@[expose] noncomputable def isingSaddleLocalAmp (p : ℕ) (j : ℤ) (ε r : ℂ)
    (ω : ZeroSumSphere p) : ℂ :=
  let α : ℝ := 2 * Real.pi * j / p
  let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  let Γ : Fin p → ℂ := fun k => isingDispRay ζ ε ((α : ℂ) + r * (ω.1.1 k : ℂ))
  (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ((1 - ε) * ζ) / (p.factorial : ℂ)) *
    (((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) / (Real.sqrt p : ℂ)) *
    (∏ k : Fin p, (Complex.sinh (Γ k))⁻¹) *
    (∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
      (complexSinc (r * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
        (2 * Complex.sinh ((Γ q'.1 + Γ q'.2) / 2))) ^ 2)

/-- Number of strictly ordered pairs `{(i, k) ∈ Fin p × Fin p | i < k}` equals `p * (p - 1) / 2`. -/
lemma card_strictPairs_fin (p : ℕ) :
    (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2)).card = p * (p - 1) / 2 := by
  have h1 : (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2)).card * 2 =
      p * (p - 1) := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2))
        (Finset.univ.filter (fun q' : Fin p × Fin p => q'.2 < q'.1)) := by
      rw [Finset.disjoint_left]
      intro q' h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hswap_card :
        (Finset.univ.filter (fun q' : Fin p × Fin p => q'.2 < q'.1)).card =
        (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2)).card :=
      Finset.card_bij (fun q' _ => (q'.2, q'.1))
        (fun q' hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
        (fun a _ b _ h => by cases a; cases b; simp at h; exact Prod.ext h.2 h.1)
        (fun q' hq => ⟨(q'.2, q'.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
    have hunion :
        (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2)) ∪
        (Finset.univ.filter (fun q' : Fin p × Fin p => q'.2 < q'.1)) =
        Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 ≠ q'.2) := by
      ext q'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt.symm
    have hdiag_disj : Disjoint
        (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 ≠ q'.2))
        (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 = q'.2)) := by
      rw [Finset.disjoint_left]; intro q' h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hdiag_card : (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 = q'.2)).card = p := by
      refine (Finset.card_bij (fun q' _ => q'.1) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Prod.ext hab (by rw [← ha', ← hb', hab]))
        (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans (by simp)
    have hall :
        (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 ≠ q'.2)) ∪
        (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 = q'.2)) = Finset.univ := by
      ext q'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq q'.1 q'.2
    have htot := Finset.card_union_of_disjoint hdiag_disj
    rw [hall, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag_card] at htot
    have h2 := Finset.card_union_of_disjoint hdisj
    rw [hunion, hswap_card] at h2
    have hmul : p * (p - 1) + p = p * p := by
      cases p with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  omega

/-- Exact value of `isingSaddleLocalAmp` at `(ε, r) = (0, 0)` reproduces `isingMorseAngularPrefactor`
bit-for-bit! -/
lemma isingSaddleLocalAmp_at_zero {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ)
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2)) (ω : ZeroSumSphere p) :
    isingSaddleLocalAmp p j 0 0 ω * (vandermondeSq p (fun k => ω.1.1 k) : ℂ) =
      isingMorseAngularPrefactor p j ω := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  set ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  set u : ℂ := (Real.sin α : ℂ)
  have hsix := isingDisp_saddle_six_derivatives hα
  have hval0 : isingDispRay ζ 0 (α : ℂ) = -Complex.I * (α : ℂ) := hsix.1
  have hsh0 : Complex.sinh (isingDispRay ζ 0 (α : ℂ)) = -Complex.I * u := by
    rw [hval0, show -Complex.I * (α : ℂ) = -((α : ℂ) * Complex.I) by ring,
      Complex.sinh_neg, Complex.sinh_mul_I, ← Complex.ofReal_sin]; dsimp [u]; ring
  have h2pairs : 2 * (p * (p - 1) / 2) = p * (p - 1) := by
    obtain ⟨k, rfl⟩ := hp_odd
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have h2p : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
    rw [hsub, h2p, Nat.mul_div_cancel_left _ two_pos]
  have hsh_half : Complex.sinh ((-Complex.I * (α : ℂ) + -Complex.I * (α : ℂ)) / 2) = -Complex.I * u := by
    rw [show (-Complex.I * (α : ℂ) + -Complex.I * (α : ℂ)) / 2 = -((α : ℂ) * Complex.I) by ring,
      Complex.sinh_neg, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    dsimp [u]; ring
  unfold isingSaddleLocalAmp isingMorseAngularPrefactor
  dsimp only
  simp only [sub_zero, one_mul, zero_mul, add_zero, zero_div, complexSinc_zero]
  change (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ζ / (p.factorial : ℂ)) *
      (((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) / (Real.sqrt p : ℂ)) *
      (∏ _k : Fin p, (Complex.sinh (isingDispRay ζ 0 (α : ℂ)))⁻¹) *
      (∏ _q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
        ((1 : ℂ) / (2 * Complex.sinh ((isingDispRay ζ 0 (α : ℂ) + isingDispRay ζ 0 (α : ℂ)) / 2))) ^ 2) *
      (vandermondeSq p (fun k => ω.1.1 k) : ℂ) =
    (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ζ / (p.factorial : ℂ)) *
      ((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ) / (Real.sqrt p : ℂ)) *
      (((-Complex.I * u) ^ p)⁻¹ * ((-2 * Complex.I * u) ^ (p * (p - 1)))⁻¹) *
      (vandermondeSq p (fun k => ω.1.1 k) : ℂ)
  rw [hsh0, hval0, hsh_half]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_strictPairs_fin,
    one_div, inv_pow, ← pow_mul, h2pairs]
  have h2u : (2 : ℂ) * (-Complex.I * u) = -2 * Complex.I * u := by ring
  rw [h2u]
  ring

/-- Exact `ε`-derivative of `isingMorseDenomC` at `(0, 0)` equals `2 * p`. -/
lemma deriv_isingMorseDenomC_at_zero {p : ℕ} (j : ℤ)
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2)) (ω : ZeroSumSphere p) :
    deriv (fun e : ℂ => isingMorseDenomC p j e 0 ω) 0 = 2 * (p : ℂ) := by
  set α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  set ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hsix := isingDisp_saddle_six_derivatives hα
  have hd_eps : HasDerivAt (fun e : ℂ => isingDispRay ζ e (α : ℂ)) 2 0 := hsix.2.1
  have hsum : HasDerivAt (fun e : ℂ => isingMorseDenomC p j e 0 ω) (∑ _k : Fin p, (2 : ℂ)) 0 := by
    unfold isingMorseDenomC
    simp only [zero_mul, add_zero]
    exact (HasDerivAt.fun_sum fun _ _ => hd_eps).add_const _
  rw [hsum.deriv]
  simp [mul_comm]

/-- **Exact Pointwise Polar Decomposition of the Constrained `p`-Particle Integrand:**
Splits `2 * (√p)⁻¹ * r^(p-2) * isingConstrainedIntegrand p ((1 - ε) ζ) (w_* + v)` at
`v = L⁻¹(r • ω)` into the exact `1 / isingMorseDenom` pole term + the manifestly regular
`cothReg` term! -/
lemma isingConstrainedIntegrand_polar_decomp {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (j : ℤ) (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2))
    {ε r : ℝ} (ω : ZeroSumSphere p)
    (hL_ne : isingMorseDenom p j ε r ω ≠ 0)
    (hsh_ne : Complex.sinh (isingMorseDenom p j ε r ω / 2) ≠ 0) :
    let hp1 : 1 ≤ p := by omega
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let w_star : Fin (p - 1) → ℝ := fun _ => α
    let v : Fin (p - 1) → ℝ := (liftToZeroSum p hp1).symm (r • ω.1)
    let h : ℕ := (p ^ 2 - 3) / 2
    (2 : ℂ) * ((Real.sqrt p : ℂ)⁻¹ * ((r : ℂ) ^ (p - 2) *
        isingConstrainedIntegrand p (((1 - ε : ℝ) : ℂ) * ζ) (fun a => ((w_star + v) a : ℂ)))) =
      (isingSaddleLocalAmp p j (ε : ℂ) (r : ℂ) ω * (vandermondeSq p (fun k => ω.1.1 k) : ℂ) *
        (r : ℂ) ^ (2 * h + 1)) / isingMorseDenom p j ε r ω +
      (cothReg (isingMorseDenom p j ε r ω) / 2) * isingSaddleLocalAmp p j (ε : ℂ) (r : ℂ) ω *
        (vandermondeSq p (fun k => ω.1.1 k) : ℂ) * (r : ℂ) ^ (2 * h + 1) := by
  intro hp1 α ζ w_star v h
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_pos : 0 < p := hp.pos
  have hv_lift : ∀ k : Fin p, liftTorus p v k = r * ω.1.1 k := fun k => by
    have happly : liftToZeroSum p hp1 v = r • ω.1 := (liftToZeroSum p hp1).apply_symm_apply _
    exact congrArg (fun x : zeroSumSubspace p => x.1.ofLp k) happly
  have hZ_eq : ∀ k : Fin p,
      liftTorusC p (fun a => ((w_star + v) a : ℂ)) k =
        if k.val < p - 1 then (α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ)
        else (α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ) - (2 * Real.pi * (j : ℝ) : ℂ) := by
    intro k
    have hreal : liftTorusC p (fun a => ((w_star + v) a : ℂ)) k = (liftTorus p (w_star + v) k : ℂ) := by
      unfold liftTorusC liftTorus; split_ifs <;> simp
    rw [hreal, liftTorus_add_const_saddle hp1 j v k, hv_lift k]
    split_ifs <;> (dsimp only [α]; push_cast; ring)
  have hΓ_eq : ∀ k : Fin p,
      isingDisp (((1 - ε : ℝ) : ℂ) * ζ) (liftTorusC p (fun a => ((w_star + v) a : ℂ)) k) =
        isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ)) := by
    intro k
    unfold isingDispRay isingDisp
    rw [hZ_eq k]
    have hcos : Complex.cos (if k.val < p - 1 then (α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ)
        else (α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ) - (2 * Real.pi * (j : ℝ) : ℂ)) =
        Complex.cos ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ)) := by
      split_ifs
      · rfl
      · rw [show (α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ) - (2 * Real.pi * (j : ℝ) : ℂ) =
            ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ)) + ((-j : ℤ) : ℂ) * (2 * Real.pi : ℂ) by
              push_cast; ring,
          Complex.cos_add_int_mul_two_pi]
    rw [hcos]; simp
  have hcoth_eq :
      let L_sum := ∑ k : Fin p, isingDisp (((1 - ε : ℝ) : ℂ) * ζ)
        (liftTorusC p (fun a => ((w_star + v) a : ℂ)) k)
      Complex.cosh (L_sum / 2) / Complex.sinh (L_sum / 2) =
        2 / isingMorseDenom p j ε r ω + cothReg (isingMorseDenom p j ε r ω) := by
    dsimp only
    simp_rw [hΓ_eq]
    have hL_shift : (∑ k : Fin p, isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ))) / 2 =
        isingMorseDenom p j ε r ω / 2 + ((-j : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      have hLdef : isingMorseDenom p j ε r ω =
          (∑ k : Fin p, isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ))) +
            Complex.I * (p : ℂ) * (α : ℂ) := rfl
      rw [hLdef]
      have hpa : (p : ℂ) * (α : ℂ) = 2 * Real.pi * (j : ℂ) := by
        dsimp only [α]; push_cast; field_simp [Nat.cast_ne_zero.mpr hp_pos.ne']
      push_cast; linear_combination -(Complex.I * hpa / 2)
    rw [hL_shift, cosh_div_sinh_add_int_mul_pi_mul_I, coth_eq_two_div_add_cothReg hL_ne hsh_ne]
  -- Pair-kernel product with `complexSinc` + `vandermondeSq` + `r^(p*(p-1))`!
  have hpair_prod :
      (∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
        isingPairKernel
          (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.1)
          (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.2)
          (isingDisp (((1 - ε : ℝ) : ℂ) * ζ) (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.1))
          (isingDisp (((1 - ε : ℝ) : ℂ) * ζ) (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.2)) ^ 2) =
      (r : ℂ) ^ (p * (p - 1)) * (vandermondeSq p (fun k => ω.1.1 k) : ℂ) *
      (∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
        (complexSinc ((r : ℂ) * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
          (2 * Complex.sinh ((isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.1 : ℂ)) +
            isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.2 : ℂ))) / 2))) ^ 2) := by
    have hfactor : ∀ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
        isingPairKernel
          (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.1)
          (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.2)
          (isingDisp (((1 - ε : ℝ) : ℂ) * ζ) (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.1))
          (isingDisp (((1 - ε : ℝ) : ℂ) * ζ) (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.2)) ^ 2 =
        ((r : ℂ) ^ 2 * (((ω.1.1 q'.2 : ℂ) - (ω.1.1 q'.1 : ℂ)) ^ 2)) *
        (complexSinc ((r : ℂ) * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
          (2 * Complex.sinh ((isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.1 : ℂ)) +
            isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.2 : ℂ))) / 2))) ^ 2 := by
      intro q' hq'
      have hlt : q'.1.val < q'.2.val := (Finset.mem_filter.mp hq').2
      have h1lt : q'.1.val < p - 1 := by omega
      unfold isingPairKernel
      rw [hΓ_eq q'.1, hΓ_eq q'.2, div_pow, div_pow]
      have hsin_sq :
          Complex.sin ((liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.1 -
            liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.2) / 2) ^ 2 =
          Complex.sin ((r : ℂ) * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) ^ 2 := by
        rw [hZ_eq q'.1, hZ_eq q'.2]
        simp only [h1lt, ↓reduceIte]
        split_ifs
        · congr 2; ring
        · rw [show (((α : ℂ) + (r : ℂ) * (ω.1.1 q'.1 : ℂ)) -
                ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.2 : ℂ) - (2 * Real.pi * (j : ℝ) : ℂ))) / 2 =
              (r : ℂ) * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2 + (j : ℂ) * Real.pi by
                push_cast; ring,
            sin_add_int_mul_pi_sq]
      rw [hsin_sq, ← mul_complexSinc]
      ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have h2pairs : 2 * (p * (p - 1) / 2) = p * (p - 1) := by
      obtain ⟨k, rfl⟩ := hp_odd
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      have h2p : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
      rw [hsub, h2p, Nat.mul_div_cancel_left _ two_pos]
    have hrpow : (∏ _q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2), (r : ℂ) ^ 2) =
        (r : ℂ) ^ (p * (p - 1)) := by
      rw [Finset.prod_const, card_strictPairs_fin, ← pow_mul, h2pairs]
    have hvand : (∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
        ((ω.1.1 q'.2 : ℂ) - (ω.1.1 q'.1 : ℂ)) ^ 2) = (vandermondeSq p (fun k => ω.1.1 k) : ℂ) := by
      unfold vandermondeSq
      rw [Complex.ofReal_pow, Complex.ofReal_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun q' _ => by push_cast; rfl
    rw [hrpow, hvand]
  have hexp_eq : (p - 2) + p * (p - 1) = 2 * h + 1 := by
    obtain ⟨k, rfl⟩ := hp_odd
    have hk2 : 2 ≤ k := by omega
    dsimp only [h]
    have hsq : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
    have hksq : 1 ≤ 2 * k ^ 2 + 2 * k := by nlinarith
    have h1 : (2 * k + 1) ^ 2 - 3 = 2 * (2 * k ^ 2 + 2 * k - 1) := by omega
    rw [h1, Nat.mul_div_cancel_left _ two_pos]
    have hsub1 : 2 * k + 1 - 1 = 2 * k := by omega
    have hsub2 : 2 * k + 1 - 2 = 2 * k - 1 := by omega
    have h2 : (2 * k + 1) * (2 * k) = 4 * k ^ 2 + 2 * k := by ring
    rw [hsub1, hsub2, h2]
    omega
  unfold isingConstrainedIntegrand isingSaddleLocalAmp
  dsimp only
  rw [hcoth_eq, hpair_prod]
  simp_rw [hΓ_eq]
  have h1m : ((1 - ε : ℝ) : ℂ) = 1 - (ε : ℂ) := by push_cast; rfl
  rw [h1m]
  have hr_comb : (r : ℂ) ^ (p - 2) * (r : ℂ) ^ (p * (p - 1)) = (r : ℂ) ^ (2 * h + 1) := by
    rw [← pow_add, hexp_eq]
  calc (2 : ℂ) * ((Real.sqrt p : ℂ)⁻¹ * ((r : ℂ) ^ (p - 2) *
        (isingPrefactorAt ((1 - (ε : ℂ)) * ζ) / (p.factorial : ℂ) *
          (2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ) *
          (2 / isingMorseDenom p j ε r ω + cothReg (isingMorseDenom p j ε r ω)) *
          (∏ k : Fin p, (Complex.sinh (isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ))))⁻¹) *
          ((r : ℂ) ^ (p * (p - 1)) * (vandermondeSq p (fun k => ω.1.1 k) : ℂ) *
            ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
              (complexSinc ((r : ℂ) * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
                (2 * Complex.sinh ((isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.1 : ℂ)) +
                  isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.2 : ℂ))) / 2))) ^ 2))))
      = ((r : ℂ) ^ (p - 2) * (r : ℂ) ^ (p * (p - 1))) *
        ((2 : ℂ) * (Real.sqrt p : ℂ)⁻¹ *
          (isingPrefactorAt ((1 - (ε : ℂ)) * ζ) / (p.factorial : ℂ)) *
          ((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) *
          (∏ k : Fin p, (Complex.sinh (isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ))))⁻¹) *
          (∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
            (complexSinc ((r : ℂ) * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
              (2 * Complex.sinh ((isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.1 : ℂ)) +
                isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.2 : ℂ))) / 2))) ^ 2) *
          (vandermondeSq p (fun k => ω.1.1 k) : ℂ) *
          (2 / isingMorseDenom p j ε r ω + cothReg (isingMorseDenom p j ε r ω))) := by ring
    _ = _ := by rw [hr_comb]; ring

/-- **Polydisk Holomorphicity & Regularity of `isingSaddleLocalAmp` and `isingMorseDenomC`:**
Constructs explicit radii `ρ_e, ρ_r > 0` such that on `Metric.ball 0 ρ_e ×ˢ Metric.ball 0 ρ_r ×ˢ Set.univ`:
- `(1 - ε) * ζ ≠ 0`, `1 - ((1 - ε) * ζ)^4 ∈ Complex.slitPlane`, all dispersion coordinates lie in
  `isingSlitDomain`, AND `‖isingMorseDenomC p j ε r ω‖ < 2 * π` (so `cothReg (L_C)` is holomorphic!);
- Both `isingSaddleLocalAmp` and `isingMorseDenomC` are jointly continuous on
  `Metric.ball 0 ρ_e ×ˢ Metric.ball 0 ρ_r ×ˢ Set.univ` and holomorphic in EACH complex variable
  `ε ∈ Metric.ball 0 ρ_e` and `r ∈ Metric.ball 0 ρ_r`! -/
private lemma isingSaddle_polydisk_holomorphic {p : ℕ} (hp : Nat.Prime p) (_hp5 : 5 ≤ p) (j : ℤ)
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2)) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    ∃ ρ_e ρ_r : ℝ, 0 < ρ_e ∧ 0 < ρ_r ∧
      (∀ ε ∈ Metric.ball (0 : ℂ) ρ_e, ∀ r ∈ Metric.ball (0 : ℂ) ρ_r, ∀ ω : ZeroSumSphere p,
        (1 - ε) * ζ ≠ 0 ∧ 1 - ((1 - ε) * ζ) ^ 4 ∈ Complex.slitPlane ∧
        (∀ k : Fin p, ((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ -
          Complex.cos ((α : ℂ) + r * (ω.1.1 k : ℂ)) ∈ isingSlitDomain) ∧
        ‖isingMorseDenomC p j ε r ω‖ < 2 * Real.pi) ∧
      ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p => isingSaddleLocalAmp p j t.1 t.2.1 t.2.2)
        (Metric.ball (0 : ℂ) ρ_e ×ˢ (Metric.ball (0 : ℂ) ρ_r ×ˢ Set.univ)) ∧
      ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p => isingMorseDenomC p j t.1 t.2.1 t.2.2)
        (Metric.ball (0 : ℂ) ρ_e ×ˢ (Metric.ball (0 : ℂ) ρ_r ×ˢ Set.univ)) ∧
      (∀ r ∈ Metric.ball (0 : ℂ) ρ_r, ∀ ω : ZeroSumSphere p,
        DifferentiableOn ℂ (fun e => isingSaddleLocalAmp p j e r ω) (Metric.ball (0 : ℂ) ρ_e) ∧
        DifferentiableOn ℂ (fun e => isingMorseDenomC p j e r ω) (Metric.ball (0 : ℂ) ρ_e)) ∧
      (∀ e ∈ Metric.ball (0 : ℂ) ρ_e, ∀ ω : ZeroSumSphere p,
        DifferentiableOn ℂ (fun r => isingSaddleLocalAmp p j e r ω) (Metric.ball (0 : ℂ) ρ_r) ∧
        DifferentiableOn ℂ (fun r => isingMorseDenomC p j e r ω) (Metric.ball (0 : ℂ) ρ_r)) := by
  intro α ζ
  have hc_lt1 : Real.cos α < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith only [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h
  -- Step 1: Slit polydisk radii `ρ_ε0, ρ_w0` from `isingPolydisk_mem_slitDomain` + `1 - s^4 ∈ slitPlane`!
  obtain ⟨ρ_ε0, hρε0_pos, hρε0_half, hρε0_c⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ρ ≤ (1 - Real.cos α) / 16 :=
    ⟨min (1 / 2) ((1 - Real.cos α) / 16), lt_min (by norm_num) (by linarith only [hc_lt1]),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ρ_w0, hρw0_pos, hρw0_one, hρw0_c⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ (1 - Real.cos α) / 16 :=
    ⟨min 1 ((1 - Real.cos α) / 16), lt_min one_pos (by linarith only [hc_lt1]),
      min_le_left _ _, min_le_right _ _⟩
  have hpolydisk : 3 * ρ_ε0 + Real.exp ρ_w0 * ρ_w0 < (1 - Real.cos α) / 2 := by
    have he1 : Real.exp ρ_w0 < 3 :=
      (Real.exp_le_exp.mpr hρw0_one).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))
    nlinarith only [hρε0_pos, hρw0_pos, hρε0_c, hρw0_c, he1, hc_lt1]
  have hslit0 : ∀ {ε z : ℂ}, ‖ε‖ ≤ ρ_ε0 → ‖z‖ ≤ ρ_w0 →
      (1 - ε) * ζ ≠ 0 ∧
      (((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z)) ∈ isingSlitDomain := fun hε hz =>
    let h := isingPolydisk_mem_slitDomain hα hρε0_pos.le hρε0_half hρw0_pos.le hpolydisk hε hz
    ⟨h.1, h.2.2⟩
  have hslit4_open : IsOpen {e : ℂ | 1 - ((1 - e) * ζ) ^ 4 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  have h0_slit4 : (0 : ℂ) ∈ {e : ℂ | 1 - ((1 - e) * ζ) ^ 4 ∈ Complex.slitPlane} := by
    simpa only [Set.mem_ofPred_eq, sub_zero, one_mul, ζ, α] using one_sub_pow4_mem_slitPlane_of_Ioo hα
  obtain ⟨r_s4, hrs4_pos, hrs4_sub⟩ := Metric.isOpen_iff.mp hslit4_open 0 h0_slit4
  -- Step 2: Continuity of `isingMorseDenomC` at `(0, 0, ω)` on compact `ZeroSumSphere p` → `‖L_C‖ < 2π`!
  have hω_le1 : ∀ (ω : ZeroSumSphere p) (k : Fin p), ‖(ω.1.1 k : ℂ)‖ ≤ 1 := fun ω k => by
    rw [Complex.norm_real]
    calc ‖ω.1.1.ofLp k‖ ≤ ‖ω.1.1‖ := PiLp.norm_apply_le _ k
      _ = ‖ω.1‖ := rfl
      _ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hω_cont : ∀ k : Fin p, Continuous (fun ω : ZeroSumSphere p => (ω.1.1 k : ℂ)) := fun k =>
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) k).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hdisp_cont0 : ∀ k : Fin p,
      ContinuousOn (fun t : (ℂ × ℂ) × ZeroSumSphere p =>
        isingDispRay ζ t.1.1 ((α : ℂ) + t.1.2 * (t.2.1.1 k : ℂ)))
        ((Metric.ball (0 : ℂ) ρ_ε0 ×ˢ Metric.ball (0 : ℂ) ρ_w0) ×ˢ Set.univ) := by
    intro k
    unfold isingDispRay isingDisp
    have h1 : ContinuousOn (fun t : (ℂ × ℂ) × ZeroSumSphere p => (1 - t.1.1) * ζ)
        ((Metric.ball (0 : ℂ) ρ_ε0 ×ˢ Metric.ball (0 : ℂ) ρ_w0) ×ˢ Set.univ) :=
      ((continuous_const.sub (continuous_fst.comp continuous_fst)).mul continuous_const).continuousOn
    have harg : ContinuousOn (fun t : (ℂ × ℂ) × ZeroSumSphere p =>
        (1 - t.1.1) * ζ + ((1 - t.1.1) * ζ)⁻¹ - Complex.cos ((α : ℂ) + t.1.2 * (t.2.1.1 k : ℂ)))
        ((Metric.ball (0 : ℂ) ρ_ε0 ×ˢ Metric.ball (0 : ℂ) ρ_w0) ×ˢ Set.univ) :=
      (h1.add (h1.inv₀ fun t ht => (hslit0 (mem_ball_zero_iff.mp ht.1.1).le
        (by rw [norm_zero]; exact hρw0_pos.le)).1)).sub
      (Complex.continuous_cos.comp (continuous_const.add
        ((continuous_snd.comp continuous_fst).mul ((hω_cont k).comp continuous_snd)))).continuousOn
    exact ContinuousOn.comp (g := isingGamma)
      (f := fun t : (ℂ × ℂ) × ZeroSumSphere p =>
        (1 - t.1.1) * ζ + ((1 - t.1.1) * ζ)⁻¹ - Complex.cos ((α : ℂ) + t.1.2 * (t.2.1.1 k : ℂ)))
      differentiableOn_isingGamma.continuousOn harg fun t ht => by
      have hz_le : ‖t.1.2 * (t.2.1.1 k : ℂ)‖ ≤ ρ_w0 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hω_le1 t.2 k)).trans
          (mem_ball_zero_iff.mp ht.1.2).le
      exact (hslit0 (mem_ball_zero_iff.mp ht.1.1).le hz_le).2
  have hL_cont0 : ContinuousOn (fun t : (ℂ × ℂ) × ZeroSumSphere p =>
      isingMorseDenomC p j t.1.1 t.1.2 t.2)
      ((Metric.ball (0 : ℂ) ρ_ε0 ×ˢ Metric.ball (0 : ℂ) ρ_w0) ×ˢ Set.univ) :=
    (continuousOn_finsetSum _ fun k _ => hdisp_cont0 k).add continuousOn_const
  let W_lt : Set ((ℂ × ℂ) × ZeroSumSphere p) :=
    ((Metric.ball (0 : ℂ) ρ_ε0 ×ˢ Metric.ball (0 : ℂ) ρ_w0) ×ˢ Set.univ) ∩
    (fun t : (ℂ × ℂ) × ZeroSumSphere p => ‖isingMorseDenomC p j t.1.1 t.1.2 t.2‖) ⁻¹' Iio (2 * Real.pi)
  have hWlt_open : IsOpen W_lt :=
    (continuous_norm.comp_continuousOn hL_cont0).isOpen_inter_preimage
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).prod isOpen_univ) isOpen_Iio
  have hL_at0 : ∀ ω : ZeroSumSphere p, isingMorseDenomC p j 0 0 ω = 0 := fun ω => by
    unfold isingMorseDenomC
    simp only [zero_mul, add_zero, (isingDisp_saddle_six_derivatives hα).1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcomp_S : IsCompact (Set.univ : Set (ZeroSumSphere p)) := isCompact_zeroSumSphere p
  obtain ⟨U_lt, hUlt_open, h00_Ult, O_lt, _, huniv_Olt, hUO_lt⟩ :=
    compact_tube_open (p₀ := ((0 : ℂ), (0 : ℂ))) hWlt_open hcomp_S fun ω _ =>
      ⟨⟨⟨Metric.mem_ball_self hρε0_pos, Metric.mem_ball_self hρw0_pos⟩, trivial⟩,
        by
          show ‖isingMorseDenomC p j 0 0 ω‖ < 2 * Real.pi
          rw [hL_at0 ω, norm_zero]
          positivity⟩
  obtain ⟨r_lt, hrlt_pos, hrlt_sub⟩ := Metric.isOpen_iff.mp hUlt_open ((0 : ℂ), (0 : ℂ)) h00_Ult
  -- Step 3: Choose `ρ_e := min (min ρ_ε0 r_s4) r_lt`, `ρ_r := min ρ_w0 r_lt`!
  obtain ⟨ρ_e, hρe_pos, hρe_ε0, hρe_s4, hρe_lt⟩ :
      ∃ ρ_e : ℝ, 0 < ρ_e ∧ ρ_e ≤ ρ_ε0 ∧ ρ_e ≤ r_s4 ∧ ρ_e ≤ r_lt :=
    ⟨min (min ρ_ε0 r_s4) r_lt, lt_min (lt_min hρε0_pos hrs4_pos) hrlt_pos,
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨ρ_r, hρr_pos, hρr_w0, hρr_lt⟩ :
      ∃ ρ_r : ℝ, 0 < ρ_r ∧ ρ_r ≤ ρ_w0 ∧ ρ_r ≤ r_lt :=
    ⟨min ρ_w0 r_lt, lt_min hρw0_pos hrlt_pos, min_le_left _ _, min_le_right _ _⟩
  have hmem_all : ∀ ε ∈ Metric.ball (0 : ℂ) ρ_e, ∀ r ∈ Metric.ball (0 : ℂ) ρ_r, ∀ ω : ZeroSumSphere p,
      (1 - ε) * ζ ≠ 0 ∧ 1 - ((1 - ε) * ζ) ^ 4 ∈ Complex.slitPlane ∧
      (∀ k : Fin p, ((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ -
        Complex.cos ((α : ℂ) + r * (ω.1.1 k : ℂ)) ∈ isingSlitDomain) ∧
      ‖isingMorseDenomC p j ε r ω‖ < 2 * Real.pi := by
    intro ε hε r hr ω
    have hε_lt : ‖ε‖ < ρ_e := mem_ball_zero_iff.mp hε
    have hr_lt : ‖r‖ < ρ_r := mem_ball_zero_iff.mp hr
    have hsl : ∀ k : Fin p, (1 - ε) * ζ ≠ 0 ∧
        ((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + r * (ω.1.1 k : ℂ)) ∈ isingSlitDomain :=
      fun k => hslit0 (hε_lt.le.trans hρe_ε0)
        (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hω_le1 ω k)).trans (hr_lt.le.trans hρr_w0))
    have hlt_in : ((ε, r), ω) ∈ W_lt := hUO_lt ⟨hrlt_sub (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (hε_lt.trans_le hρe_lt) (hr_lt.trans_le hρr_lt)), huniv_Olt trivial⟩
    exact ⟨(hsl ⟨0, hp.pos⟩).1, hrs4_sub (Metric.ball_subset_ball hρe_s4 hε),
      fun k => (hsl k).2, hlt_in.2⟩
  -- Step 4: Joint continuity & separate holomorphicity of `isingSaddleLocalAmp` and `isingMorseDenomC`!
  let B_dom : Set (ℂ × ℂ × ZeroSumSphere p) :=
    Metric.ball (0 : ℂ) ρ_e ×ˢ (Metric.ball (0 : ℂ) ρ_r ×ˢ Set.univ)
  have hdisp_B : ∀ k : Fin p, ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p =>
      isingDispRay ζ t.1 ((α : ℂ) + t.2.1 * (t.2.2.1.1 k : ℂ))) B_dom := fun k =>
    ContinuousOn.comp
      (g := fun t : (ℂ × ℂ) × ZeroSumSphere p =>
        isingDispRay ζ t.1.1 ((α : ℂ) + t.1.2 * (t.2.1.1 k : ℂ)))
      (f := fun t : ℂ × ℂ × ZeroSumSphere p => ((t.1, t.2.1), t.2.2))
      (hdisp_cont0 k)
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun t ht => ⟨⟨Metric.ball_subset_ball hρe_ε0 ht.1, Metric.ball_subset_ball hρr_w0 ht.2.1⟩, trivial⟩
  have hL_B : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p => isingMorseDenomC p j t.1 t.2.1 t.2.2) B_dom :=
    (continuousOn_finsetSum _ fun k _ => hdisp_B k).add continuousOn_const
  have hA_B : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p => isingSaddleLocalAmp p j t.1 t.2.1 t.2.2) B_dom := by
    unfold isingSaddleLocalAmp
    have hpref : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p =>
        isingPrefactorAt ((1 - t.1) * ζ) / (p.factorial : ℂ)) B_dom := by
      unfold isingPrefactorAt
      have hs : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p => (1 - t.1) * ζ) B_dom := by fun_prop
      exact (((continuousOn_const.sub (hs.pow 4)).cpow_const
        fun t (ht : t ∈ B_dom) => (hmem_all t.1 ht.1 t.2.1 ht.2.1 t.2.2).2.1).div hs
        fun t (ht : t ∈ B_dom) => (hmem_all t.1 ht.1 t.2.1 ht.2.1 t.2.2).1).div_const _
    have h1b : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p =>
        ∏ k : Fin p, (Complex.sinh (isingDispRay ζ t.1 ((α : ℂ) + t.2.1 * (t.2.2.1.1 k : ℂ))))⁻¹) B_dom :=
      continuousOn_finsetProd _ fun k _ =>
        (Complex.continuous_sinh.comp_continuousOn (hdisp_B k)).inv₀ fun t (ht : t ∈ B_dom) =>
          sinh_isingGamma_ne_zero ((hmem_all t.1 ht.1 t.2.1 ht.2.1 t.2.2).2.2.1 k)
    have hpair : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p =>
        ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
          (complexSinc (t.2.1 * ((t.2.2.1.1 q'.1 : ℂ) - (t.2.2.1.1 q'.2 : ℂ)) / 2) /
            (2 * Complex.sinh ((isingDispRay ζ t.1 ((α : ℂ) + t.2.1 * (t.2.2.1.1 q'.1 : ℂ)) +
              isingDispRay ζ t.1 ((α : ℂ) + t.2.1 * (t.2.2.1.1 q'.2 : ℂ))) / 2))) ^ 2) B_dom :=
      continuousOn_finsetProd _ fun q' _ => ContinuousOn.pow (ContinuousOn.div
        (complexSinc_differentiable.continuous.comp_continuousOn
          ((((continuous_fst.comp continuous_snd).mul (((hω_cont q'.1).comp (continuous_snd.comp continuous_snd)).sub
            ((hω_cont q'.2).comp (continuous_snd.comp continuous_snd)))).div_const 2).continuousOn))
        (continuousOn_const.mul (Complex.continuous_sinh.comp_continuousOn
          (((hdisp_B q'.1).add (hdisp_B q'.2)).div_const 2)))
        fun t (ht : t ∈ B_dom) => mul_ne_zero two_ne_zero
          (ising_pair_sinh_ne_zero_on_slitDomain
            ((hmem_all t.1 ht.1 t.2.1 ht.2.1 t.2.2).2.2.1 q'.1)
            ((hmem_all t.1 ht.1 t.2.1 ht.2.1 t.2.2).2.2.1 q'.2))) 2
    exact (((((continuousOn_const.mul continuousOn_const).mul hpref).mul continuousOn_const).mul h1b).mul hpair)
  refine ⟨ρ_e, ρ_r, hρe_pos, hρr_pos, hmem_all, hA_B, hL_B, ?_, ?_⟩
  · -- Holomorphic in `ε ∈ Metric.ball 0 ρ_e` for fixed `(r, ω)`!
    intro r hr ω
    have hdisp_e : ∀ k : Fin p,
        DifferentiableOn ℂ (fun e => isingDispRay ζ e ((α : ℂ) + r * (ω.1.1 k : ℂ))) (Metric.ball 0 ρ_e) := fun k => by
      unfold isingDispRay isingDisp
      exact DifferentiableOn.comp (g := isingGamma)
        (f := fun e => (1 - e) * ζ + ((1 - e) * ζ)⁻¹ - Complex.cos ((α : ℂ) + r * (ω.1.1 k : ℂ)))
        differentiableOn_isingGamma
        ((((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).mul (differentiableOn_const ζ)).add
          ((((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).mul (differentiableOn_const ζ)).inv
            fun e he => (hmem_all e he r hr ω).1) |>.sub (differentiableOn_const _))
        fun e he => (hmem_all e he r hr ω).2.2.1 k
    have hL_e : DifferentiableOn ℂ (fun e => isingMorseDenomC p j e r ω) (Metric.ball 0 ρ_e) :=
      (DifferentiableOn.fun_sum fun k _ => hdisp_e k).add (differentiableOn_const _)
    have hA_e : DifferentiableOn ℂ (fun e => isingSaddleLocalAmp p j e r ω) (Metric.ball 0 ρ_e) := by
      unfold isingSaddleLocalAmp
      have hs : DifferentiableOn ℂ (fun e => (1 - e) * ζ) (Metric.ball 0 ρ_e) :=
        ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).mul (differentiableOn_const ζ)
      have hpref : DifferentiableOn ℂ (fun e => isingPrefactorAt ((1 - e) * ζ) / (p.factorial : ℂ))
          (Metric.ball 0 ρ_e) := by
        unfold isingPrefactorAt
        exact ((((differentiableOn_const (1 : ℂ)).sub (hs.pow 4)).cpow_const
          fun e he => (hmem_all e he r hr ω).2.1).div hs
          fun e he => (hmem_all e he r hr ω).1).div_const _
      have h1b : DifferentiableOn ℂ (fun e =>
          ∏ k : Fin p, (Complex.sinh (isingDispRay ζ e ((α : ℂ) + r * (ω.1.1 k : ℂ))))⁻¹)
          (Metric.ball 0 ρ_e) :=
        differentiableOn_finsetProd' Finset.univ fun k _ =>
          (hdisp_e k).csinh.inv fun e he => sinh_isingGamma_ne_zero ((hmem_all e he r hr ω).2.2.1 k)
      have hpair : DifferentiableOn ℂ (fun e =>
          ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
            (complexSinc (r * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
              (2 * Complex.sinh ((isingDispRay ζ e ((α : ℂ) + r * (ω.1.1 q'.1 : ℂ)) +
                isingDispRay ζ e ((α : ℂ) + r * (ω.1.1 q'.2 : ℂ))) / 2))) ^ 2)
          (Metric.ball 0 ρ_e) :=
        differentiableOn_finsetProd' _ fun q' _ =>
          ((differentiableOn_const _).div
            ((differentiableOn_const (2 : ℂ)).mul (((hdisp_e q'.1).add (hdisp_e q'.2)).div_const 2).csinh)
            fun e he => mul_ne_zero two_ne_zero
              (ising_pair_sinh_ne_zero_on_slitDomain
                ((hmem_all e he r hr ω).2.2.1 q'.1) ((hmem_all e he r hr ω).2.2.1 q'.2))).pow 2
      exact (((((differentiableOn_const _).mul (differentiableOn_const _)).mul hpref).mul
        (differentiableOn_const _)).mul h1b).mul hpair
    exact ⟨hA_e, hL_e⟩
  · -- Holomorphic in `r ∈ Metric.ball 0 ρ_r` for fixed `(e, ω)`!
    intro e he ω
    have hdisp_r : ∀ k : Fin p,
        DifferentiableOn ℂ (fun r => isingDispRay ζ e ((α : ℂ) + r * (ω.1.1 k : ℂ))) (Metric.ball 0 ρ_r) := fun k => by
      unfold isingDispRay isingDisp
      exact DifferentiableOn.comp (g := isingGamma)
        (f := fun r => (1 - e) * ζ + ((1 - e) * ζ)⁻¹ - Complex.cos ((α : ℂ) + r * (ω.1.1 k : ℂ)))
        differentiableOn_isingGamma
        ((differentiableOn_const _).sub
          (((differentiableOn_const (α : ℂ)).add (differentiableOn_id.mul (differentiableOn_const _))).ccos))
        fun r hr => (hmem_all e he r hr ω).2.2.1 k
    have hL_r : DifferentiableOn ℂ (fun r => isingMorseDenomC p j e r ω) (Metric.ball 0 ρ_r) :=
      (DifferentiableOn.fun_sum fun k _ => hdisp_r k).add (differentiableOn_const _)
    have hA_r : DifferentiableOn ℂ (fun r => isingSaddleLocalAmp p j e r ω) (Metric.ball 0 ρ_r) := by
      unfold isingSaddleLocalAmp
      have h1b : DifferentiableOn ℂ (fun r =>
          ∏ k : Fin p, (Complex.sinh (isingDispRay ζ e ((α : ℂ) + r * (ω.1.1 k : ℂ))))⁻¹)
          (Metric.ball 0 ρ_r) :=
        differentiableOn_finsetProd' Finset.univ fun k _ =>
          (hdisp_r k).csinh.inv fun r hr => sinh_isingGamma_ne_zero ((hmem_all e he r hr ω).2.2.1 k)
      have hpair : DifferentiableOn ℂ (fun r =>
          ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
            (complexSinc (r * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
              (2 * Complex.sinh ((isingDispRay ζ e ((α : ℂ) + r * (ω.1.1 q'.1 : ℂ)) +
                isingDispRay ζ e ((α : ℂ) + r * (ω.1.1 q'.2 : ℂ))) / 2))) ^ 2)
          (Metric.ball 0 ρ_r) :=
        differentiableOn_finsetProd' _ fun q' _ =>
          ((complexSinc_differentiable.comp_differentiableOn
              ((differentiableOn_id.mul (differentiableOn_const _)).div_const 2)).div
            ((differentiableOn_const (2 : ℂ)).mul (((hdisp_r q'.1).add (hdisp_r q'.2)).div_const 2).csinh)
            fun r hr => mul_ne_zero two_ne_zero
              (ising_pair_sinh_ne_zero_on_slitDomain
                ((hmem_all e he r hr ω).2.2.1 q'.1) ((hmem_all e he r hr ω).2.2.1 q'.2))).pow 2
      exact (((((differentiableOn_const _).mul (differentiableOn_const _)).mul (differentiableOn_const _)).mul
        (differentiableOn_const _)).mul h1b).mul hpair
    exact ⟨hA_r, hL_r⟩

/-- **First-Order Lipschitz Bound on the Leading Numerator `F_lead(ε, r, ω)`:**
For abstract holomorphic `A, L : ℂ → ℂ → ZeroSumSphere p → ℂ` with `∂_e L(0, 0, ω) = 2 p`,
defines `F_lead e r ω := A(e, r, ω) * (∂_e L(e, r, ω))^(h+1) / (2p)^(h+1)` and proves
`‖F_lead ε r ω - A(0, 0, ω)‖ ≤ C_F * (ε + r)` uniformly on `[0, ε_lim] × [0, r_lim] × S_0^{p-2}`
using 1D FTC in `ε` + 1D FTC in `r` with compact bounds from `continuousOn_deriv_of_joint_holomorphic`! -/
private lemma isingSaddle_lead_lipschitz {p : ℕ} (hp : Nat.Prime p)
    (A L : ℂ → ℂ → ZeroSumSphere p → ℂ)
    (hdL0 : ∀ ω : ZeroSumSphere p, deriv (fun u => L u 0 ω) 0 = 2 * (p : ℂ))
    {ρ_e ρ_r : ℝ} (hρe_pos : 0 < ρ_e) (_hρr_pos : 0 < ρ_r)
    (hA_cont : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p => A t.1 t.2.1 t.2.2)
      (Metric.ball (0 : ℂ) ρ_e ×ˢ (Metric.ball (0 : ℂ) ρ_r ×ˢ Set.univ)))
    (hL_cont : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p => L t.1 t.2.1 t.2.2)
      (Metric.ball (0 : ℂ) ρ_e ×ˢ (Metric.ball (0 : ℂ) ρ_r ×ˢ Set.univ)))
    (hAL_e : ∀ r ∈ Metric.ball (0 : ℂ) ρ_r, ∀ ω : ZeroSumSphere p,
      DifferentiableOn ℂ (fun e => A e r ω) (Metric.ball (0 : ℂ) ρ_e) ∧
      DifferentiableOn ℂ (fun e => L e r ω) (Metric.ball (0 : ℂ) ρ_e))
    (hAL_r : ∀ e ∈ Metric.ball (0 : ℂ) ρ_e, ∀ ω : ZeroSumSphere p,
      DifferentiableOn ℂ (fun r => A e r ω) (Metric.ball (0 : ℂ) ρ_r) ∧
      DifferentiableOn ℂ (fun r => L e r ω) (Metric.ball (0 : ℂ) ρ_r))
    {ε_lim r_lim : ℝ} (hε_lim_pos : 0 < ε_lim) (hε_lim_lt : ε_lim < ρ_e)
    (_hr_lim_pos : 0 < r_lim) (hr_lim_lt : r_lim < ρ_r) :
    let h : ℕ := (p ^ 2 - 3) / 2
    let F_lead : ℂ → ℂ → ZeroSumSphere p → ℂ := fun e r ω =>
      A e r ω * (deriv (fun u => L u r ω) e) ^ (h + 1) / (2 * (p : ℂ)) ^ (h + 1)
    ∃ C_F ≥ 0, ∀ ε ∈ Icc (0 : ℝ) ε_lim, ∀ r ∈ Icc (0 : ℝ) r_lim, ∀ ω : ZeroSumSphere p,
      ‖F_lead (ε : ℂ) (r : ℂ) ω - A 0 0 ω‖ ≤ C_F * (ε + r) := by
  intro h F_lead
  have hp_ne : (2 * (p : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hp.pos.ne')
  -- Step 1: Compact sub-radius `r_mid ∈ (r_lim, ρ_r)` so `closedBall 0 r_mid ×ˢ univ` is compact inside `ball 0 ρ_r ×ˢ univ`!
  set r_mid : ℝ := (r_lim + ρ_r) / 2
  have hrmid_gt : r_lim < r_mid := by dsimp [r_mid]; linarith only [hr_lim_lt]
  have hrmid_lt : r_mid < ρ_r := by dsimp [r_mid]; linarith only [hr_lim_lt]
  set ε_mid : ℝ := (ε_lim + ρ_e) / 2
  have hεmid_gt : ε_lim < ε_mid := by dsimp [ε_mid]; linarith only [hε_lim_lt]
  have hεmid_lt : ε_mid < ρ_e := by dsimp [ε_mid]; linarith only [hε_lim_lt]
  -- Step 2: `∂_e L` is jointly continuous & holomorphic in `e ∈ ball 0 ρ_e` on `closedBall 0 r_mid ×ˢ univ`!
  have hdL_e := continuousOn_deriv_of_joint_holomorphic Metric.isOpen_ball
    ((isCompact_closedBall (0 : ℂ) r_mid).prod (isCompact_zeroSumSphere p))
    (F := fun t : ℂ × (ℂ × ZeroSumSphere p) => L t.1 t.2.1 t.2.2)
    (hL_cont.mono (Set.prod_mono Subset.rfl (Set.prod_mono (Metric.closedBall_subset_ball hrmid_lt) Subset.rfl)))
    (fun pr hpr => (hAL_e pr.1 (Metric.closedBall_subset_ball hrmid_lt hpr.1) pr.2).2)
  -- Also `∂_e L (0, r, ω)` is holomorphic in `r ∈ ball 0 r_mid` (via Cauchy circle integral in `e` of radius `ε_mid`!)
  have hdL_e0_hol_r : ∀ ω : ZeroSumSphere p,
      DifferentiableOn ℂ (fun r => deriv (fun u => L u r ω) 0) (Metric.ball (0 : ℂ) r_mid) := by
    intro ω
    have hεm_pos : 0 < ε_mid := lt_trans hε_lim_pos hεmid_gt
    have heq : ∀ r ∈ Metric.ball (0 : ℂ) r_mid,
        deriv (fun u => L u r ω) 0 =
          (2 * Real.pi * ε_mid : ℂ)⁻¹ *
            ∫ θ : ℝ in Icc (0 : ℝ) (2 * Real.pi),
              L ((ε_mid : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) r ω *
                Complex.exp (-((θ : ℂ) * Complex.I)) := by
      intro r hr
      have hc := ((hAL_e r (Metric.ball_subset_ball hrmid_lt.le hr) ω).2.mono
        (Metric.closedBall_subset_ball hεmid_lt)).deriv_eq_smul_circleIntegral hεm_pos
      have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hεm_ne : (ε_mid : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hεm_pos.ne'
      have hd_eq : deriv (fun u => L u r ω) 0 =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ w in C((0 : ℂ), ε_mid), (1 / (w - 0) ^ 2) • L w r ω := by
        rw [hc, smul_eq_mul, inv_mul_cancel_left₀ h2piI_ne]
      rw [hd_eq]
      unfold circleIntegral
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
      simp only [circleMap, deriv_circleMap, smul_eq_mul, zero_add, sub_zero]
      have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      rw [Complex.exp_neg]
      field_simp [h2piI_ne, hεm_ne, hexp_ne]
    refine DifferentiableOn.congr ?_ heq
    refine (differentiableOn_const _).mul
      (differentiableOn_setIntegral_of_compact_holomorphic
        (G := fun (θ : ℝ) (r : ℂ) =>
          L ((ε_mid : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) r ω *
            Complex.exp (-((θ : ℂ) * Complex.I)))
        isCompact_Icc measurableSet_Icc
        isCompact_Icc.measure_lt_top.ne Metric.isOpen_ball ?_ ?_)
    · have hmap_c : Continuous (fun pr : ℝ × ℂ =>
          ((ε_mid : ℂ) * Complex.exp ((pr.1 : ℂ) * Complex.I), pr.2, ω)) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))).prodMk
          (continuous_snd.prodMk continuous_const)
      have hL_map : ContinuousOn (fun pr : ℝ × ℂ =>
          L ((ε_mid : ℂ) * Complex.exp ((pr.1 : ℂ) * Complex.I)) pr.2 ω)
          (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Metric.ball (0 : ℂ) r_mid) :=
        hL_cont.comp hmap_c.continuousOn fun pr hpr =>
          ⟨by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hεm_pos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hεmid_lt,
           Metric.ball_subset_ball hrmid_lt.le hpr.2, trivial⟩
      exact hL_map.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).neg).continuousOn
    · intro θ _
      have he_mem : (ε_mid : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) ρ_e := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hεm_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hεmid_lt
      exact ((hAL_r _ he_mem ω).2.mono (Metric.ball_subset_ball hrmid_lt.le)).mul (differentiableOn_const _)
  -- Step 3: Joint continuity & separate holomorphicity of `F_lead` → uniform bounds `M_e` on `∂_e F_lead` and `M_r` on `∂_r (F_lead 0)`!
  have hF_cont_e : ContinuousOn (fun t : ℂ × (ℂ × ZeroSumSphere p) => F_lead t.1 t.2.1 t.2.2)
      (Metric.ball (0 : ℂ) ρ_e ×ˢ (Metric.closedBall (0 : ℂ) r_mid ×ˢ Set.univ)) :=
    ((hA_cont.mono (Set.prod_mono Subset.rfl (Set.prod_mono (Metric.closedBall_subset_ball hrmid_lt) Subset.rfl))).mul
      (hdL_e.1.pow (h + 1))).div_const _
  have hF_hol_e : ∀ pr ∈ Metric.closedBall (0 : ℂ) r_mid ×ˢ (Set.univ : Set (ZeroSumSphere p)),
      DifferentiableOn ℂ (fun e => F_lead e pr.1 pr.2) (Metric.ball (0 : ℂ) ρ_e) := fun pr hpr =>
    (((hAL_e pr.1 (Metric.closedBall_subset_ball hrmid_lt hpr.1) pr.2).1).mul
      ((hdL_e.2 pr hpr).pow (h + 1))).div_const _
  have hdFe := continuousOn_deriv_of_joint_holomorphic Metric.isOpen_ball
    ((isCompact_closedBall (0 : ℂ) r_mid).prod (isCompact_zeroSumSphere p)) hF_cont_e hF_hol_e
  obtain ⟨M_e_raw, hMe_raw⟩ :=
    ((isCompact_closedBall (0 : ℂ) ε_lim).prod ((isCompact_closedBall (0 : ℂ) r_lim).prod (isCompact_zeroSumSphere p))).exists_bound_of_continuousOn
      (hdFe.1.mono (Set.prod_mono (Metric.closedBall_subset_ball hε_lim_lt)
        (Set.prod_mono (Metric.closedBall_subset_closedBall hrmid_gt.le) Subset.rfl)))
  set M_e : ℝ := max M_e_raw 0
  have hF0_cont_r : ContinuousOn (fun t : ℂ × ZeroSumSphere p => F_lead 0 t.1 t.2)
      (Metric.ball (0 : ℂ) r_mid ×ˢ Set.univ) :=
    hF_cont_e.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht => ⟨Metric.mem_ball_self hρe_pos, Metric.ball_subset_closedBall ht.1, trivial⟩
  have hF0_hol_r : ∀ ω ∈ (Set.univ : Set (ZeroSumSphere p)),
      DifferentiableOn ℂ (fun r => F_lead 0 r ω) (Metric.ball (0 : ℂ) r_mid) := fun ω _ =>
    (((hAL_r 0 (Metric.mem_ball_self hρe_pos) ω).1.mono (Metric.ball_subset_ball hrmid_lt.le)).mul
      ((hdL_e0_hol_r ω).pow (h + 1))).div_const _
  have hdFr := continuousOn_deriv_of_joint_holomorphic Metric.isOpen_ball (isCompact_zeroSumSphere p) hF0_cont_r hF0_hol_r
  obtain ⟨M_r_raw, hMr_raw⟩ :=
    ((isCompact_closedBall (0 : ℂ) r_lim).prod (isCompact_zeroSumSphere p)).exists_bound_of_continuousOn
      (hdFr.1.mono (Set.prod_mono (Metric.closedBall_subset_ball hrmid_gt) Subset.rfl))
  set M_r : ℝ := max M_r_raw 0
  -- Step 4: Combine 1D FTC in `ε` and 1D FTC in `r`!
  refine ⟨max M_e M_r, le_trans (le_max_right M_e_raw 0) (le_max_left M_e M_r), fun ε hε r hr ω => ?_⟩
  have hF00 : F_lead 0 0 ω = A 0 0 ω := by
    dsimp only [F_lead]
    rw [hdL0 ω, mul_div_cancel_right₀ _ (pow_ne_zero (h + 1) hp_ne)]
  have h1 : ‖F_lead (ε : ℂ) (r : ℂ) ω - F_lead 0 (r : ℂ) ω‖ ≤ M_e * ε := by
    have hr_cl : (r : ℂ) ∈ Metric.closedBall (0 : ℂ) r_lim := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2
    have hftc : F_lead (ε : ℂ) (r : ℂ) ω - F_lead 0 (r : ℂ) ω =
        ∫ s : ℝ in (0 : ℝ)..ε, deriv (fun u => F_lead u (r : ℂ) ω) (s : ℂ) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) ε,
          HasDerivAt (fun v : ℝ => F_lead (v : ℂ) (r : ℂ) ω)
            (deriv (fun u => F_lead u (r : ℂ) ω) (s : ℂ)) s := by
        intro s hs; rw [uIcc_of_le hε.1] at hs
        have hs_mem : (s : ℂ) ∈ Metric.ball (0 : ℂ) ρ_e := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs.1]
          exact hs.2.trans_lt (hε.2.trans_lt hε_lim_lt)
        exact (((hF_hol_e ((r : ℂ), ω) ⟨Metric.closedBall_subset_closedBall hrmid_gt.le hr_cl, trivial⟩).differentiableAt
          (Metric.isOpen_ball.mem_nhds hs_mem)).hasDerivAt).comp_ofReal
      have hint : IntervalIntegrable (fun s : ℝ => deriv (fun u => F_lead u (r : ℂ) ω) (s : ℂ)) volume 0 ε :=
        ContinuousOn.intervalIntegrable_of_Icc hε.1
          (ContinuousOn.comp (f := fun s : ℝ => ((s : ℂ), ((r : ℂ), ω))) (s := Icc (0 : ℝ) ε)
            hdFe.1 (Complex.continuous_ofReal.continuousOn.prodMk continuousOn_const) fun s hs =>
            ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs.1]
                exact hs.2.trans_lt (hε.2.trans_lt hε_lim_lt),
              Metric.closedBall_subset_closedBall hrmid_gt.le hr_cl, trivial⟩)
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
    rw [hftc]
    have hbd : ∀ s ∈ uIoc (0 : ℝ) ε, ‖deriv (fun u => F_lead u (r : ℂ) ω) (s : ℂ)‖ ≤ M_e := fun s hs => by
      rw [uIoc_of_le hε.1] at hs
      exact (hMe_raw ((s : ℂ), (r : ℂ), ω) ⟨by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        exact hs.2.trans hε.2, hr_cl, trivial⟩).trans (le_max_left _ _)
    simpa [abs_of_nonneg hε.1, mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have h2 : ‖F_lead 0 (r : ℂ) ω - F_lead 0 0 ω‖ ≤ M_r * r := by
    have hftc : F_lead 0 (r : ℂ) ω - F_lead 0 0 ω =
        ∫ s : ℝ in (0 : ℝ)..r, deriv (fun u => F_lead 0 u ω) (s : ℂ) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) r,
          HasDerivAt (fun v : ℝ => F_lead 0 (v : ℂ) ω) (deriv (fun u => F_lead 0 u ω) (s : ℂ)) s := by
        intro s hs; rw [uIcc_of_le hr.1] at hs
        have hs_mem : (s : ℂ) ∈ Metric.ball (0 : ℂ) r_mid := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs.1]
          exact hs.2.trans_lt (hr.2.trans_lt hrmid_gt)
        exact (((hF0_hol_r ω trivial).differentiableAt (Metric.isOpen_ball.mem_nhds hs_mem)).hasDerivAt).comp_ofReal
      have hint : IntervalIntegrable (fun s : ℝ => deriv (fun u => F_lead 0 u ω) (s : ℂ)) volume 0 r :=
        ContinuousOn.intervalIntegrable_of_Icc hr.1
          (ContinuousOn.comp (f := fun s : ℝ => ((s : ℂ), ω)) (s := Icc (0 : ℝ) r)
            hdFr.1 (Complex.continuous_ofReal.continuousOn.prodMk continuousOn_const) fun s hs =>
            ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs.1]
                exact hs.2.trans_lt (hr.2.trans_lt hrmid_gt), trivial⟩)
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
    rw [hftc]
    have hbd : ∀ s ∈ uIoc (0 : ℝ) r, ‖deriv (fun u => F_lead 0 u ω) (s : ℂ)‖ ≤ M_r := fun s hs => by
      rw [uIoc_of_le hr.1] at hs
      exact (hMr_raw ((s : ℂ), ω) ⟨by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        exact hs.2.trans hr.2, trivial⟩).trans (le_max_left _ _)
    simpa [abs_of_nonneg hr.1, mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [← hF00]
  calc ‖F_lead (ε : ℂ) (r : ℂ) ω - F_lead 0 0 ω‖
      = ‖(F_lead (ε : ℂ) (r : ℂ) ω - F_lead 0 (r : ℂ) ω) + (F_lead 0 (r : ℂ) ω - F_lead 0 0 ω)‖ := by
        congr 1; ring
    _ ≤ ‖F_lead (ε : ℂ) (r : ℂ) ω - F_lead 0 (r : ℂ) ω‖ + ‖F_lead 0 (r : ℂ) ω - F_lead 0 0 ω‖ :=
        norm_add_le _ _
    _ ≤ M_e * ε + M_r * r := add_le_add h1 h2
    _ ≤ max M_e M_r * (ε + r) := by
        have hMe_le : M_e ≤ max M_e M_r := le_max_left _ _
        have hMr_le : M_r ≤ max M_e M_r := le_max_right _ _
        nlinarith only [hε.1, hr.1, hMe_le, hMr_le]

/-- **UNCONDITIONAL BRIDGE 2 MORSE-CHART BUNDLE (`bridge2_prime_sector_morse_bundle_unconditional`):**
For EVERY odd prime `p ≥ 5` and EVERY primitive root `ζ = exp(2π i j / p)` (`p ∤ j`,
`α = 2π j / p ∈ (0, π / 2)`), unconditionally constructs ALL data required by
`IsingEndToEnd.nonlinear_morse_saddle_blowup` AND `IsingEndToEnd.ising_collar_prime_non_cancellation_from_physical_tail`
for the ACTUAL physical `p`-particle sector integral `isingConstrainedSectorIntegral p`! -/
public theorem bridge2_prime_sector_morse_bundle_unconditional
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2)) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let h : ℕ := (p ^ 2 - 3) / 2
    let r_sing : ℕ := (p ^ 2 - 1) / 2
    ∃ (ε₀ r₁ : ℝ) (N_rem G_low : ℝ → ℝ → ZeroSumSphere p → ℂ) (G_out : ℝ → ℂ)
      (C_R C_N C_low M_out : ℝ),
      0 < ε₀ ∧ 0 < r₁ ∧ 0 ≤ C_R ∧ 0 ≤ C_N ∧ 0 ≤ C_low ∧ 0 ≤ M_out ∧
      Integrable (isingMorseAngularPrefactor p j) (zeroSumSphereMeasure p) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        isingMorseDenom p j ε r ω = 2 * (p : ℂ) * (ε : ℂ) +
          (Complex.I * (Real.cos α : ℂ) / (Real.sin α : ℂ)) * (r : ℂ) ^ 2 +
          isingMorseRem p j ε r ω) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        ‖isingMorseRem p j ε r ω‖ ≤ C_R * (ε ^ 2 + ε * r + r ^ 3)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        ‖N_rem ε r ω‖ ≤ C_N * (ε + r) * r ^ (2 * h + 1)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        ‖G_low ε r ω‖ ≤ C_low * ∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ‖G_out ε‖ ≤ M_out) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        isingMorseDenom p j ε r ω ≠ 0) ∧
      (∀ r_s ∈ Ioo (0 : ℝ) r₁, ∃ c_away > 0,
        ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc r_s r₁, ∀ ω : ZeroSumSphere p,
          c_away ≤ ‖isingMorseDenom p j ε r ω‖) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀,
        Integrable (Function.uncurry fun (ω : ZeroSumSphere p) (r : ℝ) =>
          isingSaddleRadialPrefactor p *
            ((isingMorseAngularPrefactor p j ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) /
              isingMorseDenom p j ε r ω ^ (h + 2)) + G_low ε r ω)
          ((zeroSumSphereMeasure p).prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) r₁)))) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀,
        Integrable (Function.uncurry fun (ω : ZeroSumSphere p) (r : ℝ) =>
          isingSaddleRadialPrefactor p *
            (isingMorseAngularPrefactor p j ω * (r : ℂ) ^ (2 * h + 1) /
              (2 * (p : ℂ) * (ε : ℂ) +
                (Complex.I * (Real.cos α : ℂ) / (Real.sin α : ℂ)) * (r : ℂ) ^ 2) ^ (h + 2)))
          ((zeroSumSphereMeasure p).prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) r₁)))) ∧
      (∫ ω : ZeroSumSphere p, isingMorseAngularPrefactor p j ω ∂zeroSumSphereMeasure p) =
        isingSaddleAngConst p j ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀,
        iteratedDeriv r_sing (fun t : ℝ => isingConstrainedSectorIntegral p (((1 - t : ℝ) : ℂ) * ζ)) ε =
          (∫ ω : ZeroSumSphere p, (∫ r : ℝ in (0 : ℝ)..r₁,
            isingSaddleRadialPrefactor p *
              ((isingMorseAngularPrefactor p j ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) /
                isingMorseDenom p j ε r ω ^ (h + 2)) +
            G_low ε r ω) ∂zeroSumSphereMeasure p) + G_out ε) := by
  intro α ζ h r_sing
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp1 : 1 ≤ p := by omega
  have hp3 : 3 ≤ p := by omega
  have hr_sing_eq : r_sing = h + 1 := by
    obtain ⟨k, rfl⟩ := hp_odd
    dsimp only [r_sing, h]
    have h1 : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
    omega
  set D : ℂ := Complex.I * (Real.cos α : ℂ) / (Real.sin α : ℂ)
  have hc_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hα.1, Real.pi_pos], hα.2⟩
  have hu_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith only [hα.2, Real.pi_pos])
  set d_im : ℝ := Real.cos α / Real.sin α
  have hdim_pos : 0 < d_im := div_pos hc_pos hu_pos
  set c_L : ℝ := min (2 * (p : ℝ)) d_im / 2
  have hcL_pos : 0 < c_L := half_pos (lt_min (by positivity) hdim_pos)
  -- Step 1: Pull `isingMorse_denom_and_angular_data` & `isingSaddle_polydisk_holomorphic`!
  obtain ⟨ε₀_m, r₁_m, C_R, hε₀m_pos, hr₁m_pos, hCR_nn, hc0_int, hL_m_decomp, hR_m_bd,
      hL_m_ne, hL_m_away, hL0_m_int⟩ := isingMorse_denom_and_angular_data hp hp5 j hj hα
  obtain ⟨ρ_e, ρ_r, hρe_pos, hρr_pos, hpoly_all, hA_cont, hL_cont, hAL_e, hAL_r⟩ :=
    isingSaddle_polydisk_holomorphic hp hp5 j hα
  have hA_comp : ∀ {X : Type} [TopologicalSpace X] {s : Set X}
      (f₁ : X → ℂ) (f₂ : X → ℂ) (f₃ : X → ZeroSumSphere p),
      ContinuousOn f₁ s → ContinuousOn f₂ s → ContinuousOn f₃ s →
      (∀ x ∈ s, f₁ x ∈ Metric.ball (0 : ℂ) ρ_e ∧ f₂ x ∈ Metric.ball (0 : ℂ) ρ_r) →
      ContinuousOn (fun x => isingSaddleLocalAmp p j (f₁ x) (f₂ x) (f₃ x)) s :=
    fun f₁ f₂ f₃ h1 h2 h3 hm =>
      ContinuousOn.comp
        (g := fun t : ℂ × ℂ × ZeroSumSphere p => isingSaddleLocalAmp p j t.1 t.2.1 t.2.2)
        (f := fun x => (f₁ x, f₂ x, f₃ x))
        hA_cont (h1.prodMk (h2.prodMk h3)) fun x hx => ⟨(hm x hx).1, (hm x hx).2, trivial⟩
  have hL_comp : ∀ {X : Type} [TopologicalSpace X] {s : Set X}
      (f₁ : X → ℂ) (f₂ : X → ℂ) (f₃ : X → ZeroSumSphere p),
      ContinuousOn f₁ s → ContinuousOn f₂ s → ContinuousOn f₃ s →
      (∀ x ∈ s, f₁ x ∈ Metric.ball (0 : ℂ) ρ_e ∧ f₂ x ∈ Metric.ball (0 : ℂ) ρ_r) →
      ContinuousOn (fun x => isingMorseDenomC p j (f₁ x) (f₂ x) (f₃ x)) s :=
    fun f₁ f₂ f₃ h1 h2 h3 hm =>
      ContinuousOn.comp
        (g := fun t : ℂ × ℂ × ZeroSumSphere p => isingMorseDenomC p j t.1 t.2.1 t.2.2)
        (f := fun x => (f₁ x, f₂ x, f₃ x))
        hL_cont (h1.prodMk (h2.prodMk h3)) fun x hx => ⟨(hm x hx).1, (hm x hx).2, trivial⟩
  -- Step 2: Request saddle ball radius `r_req := min (min r₁_m (ρ_r / 2)) (c_L / (8 * (C_R + 1)))`
  -- from `prime_sector_homotopy_split_unconditional`!
  obtain ⟨r_req, hr_req_pos, hr_req_m, hr_req_ρr, hr_req_cL⟩ :
      ∃ r_req : ℝ, 0 < r_req ∧ r_req ≤ r₁_m ∧ r_req ≤ ρ_r / 2 ∧ r_req ≤ c_L / (8 * (C_R + 1)) :=
    ⟨min (min r₁_m (ρ_r / 2)) (c_L / (8 * (C_R + 1))),
      lt_min (lt_min hr₁m_pos (half_pos hρr_pos)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨r₁, r_out, ε_hom, X_out, hr₁_pos, hr₁_le_req, hrout_pos, hεhom_pos, hXout_diff,
      hray_out, hsplit_hom⟩ := prime_sector_homotopy_split_unconditional hp hp5 j hj hα hr_req_pos
  have hr₁_le_m : r₁ ≤ r₁_m := hr₁_le_req.trans hr_req_m
  have hr₁_lt_ρr : r₁ < ρ_r := (hr₁_le_req.trans hr_req_ρr).trans_lt (half_lt_self hρr_pos)
  have hr₁_le_cL : r₁ ≤ c_L / (8 * (C_R + 1)) := hr₁_le_req.trans hr_req_cL
  -- Step 3: Choose opaque `ε₀ > 0` strictly smaller than `ε₀_m, ρ_e / 2, ε_hom, r_out / 2, c_L / (8 * (C_R + 1))`!
  obtain ⟨ε₀, hε₀_pos, hε₀_m, hε₀_ρe2, hε₀_hom, hε₀_out2, hε₀_cL⟩ :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₀_m ∧ ε₀ ≤ ρ_e / 2 ∧ ε₀ ≤ ε_hom ∧ ε₀ ≤ r_out / 2 ∧
        ε₀ ≤ c_L / (8 * (C_R + 1)) :=
    ⟨min (min ε₀_m (ρ_e / 2)) (min ε_hom (min (r_out / 2) (c_L / (8 * (C_R + 1))))),
      lt_min (lt_min hε₀m_pos (half_pos hρe_pos)) (lt_min hεhom_pos (lt_min (half_pos hrout_pos) (by positivity))),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  have hε₀_lt_ρe : ε₀ < ρ_e := hε₀_ρe2.trans_lt (half_lt_self hρe_pos)
  have hε₀_lt_out : ε₀ < r_out := hε₀_out2.trans_lt (half_lt_self hrout_pos)
  -- Step 4: Uniform lower bound `(c_L / 2) * (ε + r^2) ≤ ‖isingMorseDenom p j ε r ω‖` on `(0, ε₀) × [0, r₁] × S`!
  have hL_lb : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
      (c_L / 2) * (ε + r ^ 2) ≤ ‖isingMorseDenom p j ε r ω‖ := by
    intro ε hε r hr ω
    have hεm : ε ∈ Ioo (0 : ℝ) ε₀_m := ⟨hε.1, hε.2.trans_le hε₀_m⟩
    have hrm : r ∈ Icc (0 : ℝ) r₁_m := ⟨hr.1, hr.2.trans hr₁_le_m⟩
    rw [hL_m_decomp ε hεm r hrm ω]
    have hL0_lb : c_L * (ε + r ^ 2) ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
      have hD_eq : D = Complex.I * (d_im : ℂ) := by dsimp only [D, d_im]; push_cast; ring
      have hre : (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2).re = 2 * (p : ℝ) * ε := by
        rw [hD_eq]; simp [Complex.mul_re, Complex.mul_im, sq]
      have him : (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2).im = d_im * r ^ 2 := by
        rw [hD_eq]; simp [Complex.mul_re, Complex.mul_im, sq]
      have h1 : 2 * (p : ℝ) * ε ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
        rw [← abs_of_pos (mul_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ)) hε.1), ← hre]
        exact Complex.abs_re_le_norm _
      have h2 : d_im * r ^ 2 ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
        rw [← abs_of_nonneg (mul_nonneg hdim_pos.le (sq_nonneg r)), ← him]
        exact Complex.abs_im_le_norm _
      have hm1 : min (2 * (p : ℝ)) d_im ≤ 2 * (p : ℝ) := min_le_left _ _
      have hm2 : min (2 * (p : ℝ)) d_im ≤ d_im := min_le_right _ _
      dsimp only [c_L]; nlinarith only [h1, h2, hm1, hm2, hε.1, sq_nonneg r]
    have hCR_ε : C_R * ε ≤ c_L / 8 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C_R + 1))).mp (hε.2.le.trans hε₀_cL)
      nlinarith only [hε.1, h1]
    have hCR_r : C_R * r ≤ c_L / 8 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C_R + 1))).mp (hr.2.trans hr₁_le_cL)
      nlinarith only [hr.1, h1]
    have hR_small : ‖isingMorseRem p j ε r ω‖ ≤ (c_L / 2) * (ε + r ^ 2) := by
      refine (hR_m_bd ε hεm r hrm ω).trans ?_
      have h_e2 : C_R * ε ^ 2 ≤ (c_L / 8) * ε := by nlinarith only [hε.1, hCR_ε]
      have h_er : C_R * (ε * r) ≤ (c_L / 8) * ε := by nlinarith only [hε.1, hCR_r]
      have h_r3 : C_R * r ^ 3 ≤ (c_L / 8) * r ^ 2 := by nlinarith only [sq_nonneg r, hCR_r]
      nlinarith only [h_e2, h_er, h_r3, hε.1, sq_nonneg r, hcL_pos]
    have htri := norm_sub_le (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 + isingMorseRem p j ε r ω)
      (isingMorseRem p j ε r ω)
    rw [add_sub_cancel_right] at htri
    linarith only [hL0_lb, hR_small, htri]
  -- Step 5: Uniform bound `M_V ≥ 0` on `|vandermondeSq p ω|` on compact `ZeroSumSphere p`!
  have hvand_cont : Continuous (fun ω : ZeroSumSphere p => (vandermondeSq p (fun k => ω.1.1 k) : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    unfold vandermondeSq
    refine (continuous_finsetProd _ fun q' _ => ?_).pow 2
    have hc : ∀ k : Fin p, Continuous (fun ω : ZeroSumSphere p => ω.1.1.ofLp k) := fun k =>
      (PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) k).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact (hc q'.2).sub (hc q'.1)
  obtain ⟨M_V_raw, hMV_raw⟩ := (isCompact_zeroSumSphere p).exists_bound_of_continuousOn hvand_cont.continuousOn
  set M_V : ℝ := max M_V_raw 0
  have hMV_nn : 0 ≤ M_V := le_max_right _ _
  have hMV_bd : ∀ ω : ZeroSumSphere p, ‖(vandermondeSq p (fun k => ω.1.1 k) : ℂ)‖ ≤ M_V := fun ω =>
    (hMV_raw ω trivial).trans (le_max_left _ _)
  -- Step 6: Define `N_rem`, `G_low`, `I_reg`, `G_out` and prove their uniform bounds!
  let F_lead : ℂ → ℂ → ZeroSumSphere p → ℂ := fun e r ω =>
    isingSaddleLocalAmp p j e r ω *
      (deriv (fun u => isingMorseDenomC p j u r ω) e) ^ (h + 1) / (2 * (p : ℂ)) ^ (h + 1)
  let N_rem : ℝ → ℝ → ZeroSumSphere p → ℂ := fun ε r ω =>
    (F_lead (ε : ℂ) (r : ℂ) ω - isingSaddleLocalAmp p j 0 0 ω) *
      (vandermondeSq p (fun k => ω.1.1 k) : ℂ) * (r : ℂ) ^ (2 * h + 1)
  let G_low : ℝ → ℝ → ZeroSumSphere p → ℂ := fun ε r ω =>
    (vandermondeSq p (fun k => ω.1.1 k) : ℂ) * (r : ℂ) ^ (2 * h + 1) *
      ∑ k ∈ Finset.range (h + 1),
        quotientRemNum (fun u => isingSaddleLocalAmp p j u (r : ℂ) ω)
          (fun u => isingMorseDenomC p j u (r : ℂ) ω) (h + 1) k (ε : ℂ) /
          isingMorseDenom p j ε r ω ^ (k + 1)
  -- (6a) Bound on `N_rem` from `isingSaddle_lead_lipschitz`!
  obtain ⟨C_F, hCF_nn, hCF_bd⟩ := isingSaddle_lead_lipschitz hp
    (isingSaddleLocalAmp p j) (isingMorseDenomC p j) (deriv_isingMorseDenomC_at_zero j hα)
    hρe_pos hρr_pos hA_cont hL_cont hAL_e hAL_r hε₀_pos hε₀_lt_ρe hr₁_pos hr₁_lt_ρr
  set C_N : ℝ := C_F * M_V
  have hCN_nn : 0 ≤ C_N := mul_nonneg hCF_nn hMV_nn
  have hN_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
      ‖N_rem ε r ω‖ ≤ C_N * (ε + r) * r ^ (2 * h + 1) := by
    intro ε hε r hr ω
    dsimp only [N_rem]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hr.1]
    have h1 := hCF_bd ε ⟨hε.1.le, hε.2.le⟩ r hr ω
    have h2 := hMV_bd ω
    calc ‖F_lead (ε : ℂ) (r : ℂ) ω - isingSaddleLocalAmp p j 0 0 ω‖ *
          ‖(vandermondeSq p (fun k => ω.1.1 k) : ℂ)‖ * r ^ (2 * h + 1)
        ≤ (C_F * (ε + r)) * M_V * r ^ (2 * h + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCF_nn (add_nonneg hε.1.le hr.1)))
            (pow_nonneg hr.1 _)
      _ = C_N * (ε + r) * r ^ (2 * h + 1) := by dsimp [C_N]; ring
  -- (6b) Bound on `G_low` from `quotientRemNum_joint_cont_and_hol` on compact `K_pol := Icc 0 r₁ ×ˢ univ`!
  let K_pol : Set (ℝ × ZeroSumSphere p) := Icc (0 : ℝ) r₁ ×ˢ Set.univ
  have hKpol_comp : IsCompact K_pol := isCompact_Icc.prod (isCompact_zeroSumSphere p)
  have hKpol_ball : ∀ pr ∈ K_pol, (pr.1 : ℂ) ∈ Metric.ball (0 : ℂ) ρ_r := fun pr hpr => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hpr.1.1]
    exact hpr.1.2.trans_lt hr₁_lt_ρr
  have hA_Kpol : ContinuousOn (fun t : ℂ × (ℝ × ZeroSumSphere p) => isingSaddleLocalAmp p j t.1 (t.2.1 : ℂ) t.2.2)
      (Metric.ball (0 : ℂ) ρ_e ×ˢ K_pol) :=
    hA_comp
      (fun t : ℂ × (ℝ × ZeroSumSphere p) => t.1)
      (fun t : ℂ × (ℝ × ZeroSumSphere p) => (t.2.1 : ℂ))
      (fun t : ℂ × (ℝ × ZeroSumSphere p) => t.2.2)
      continuousOn_fst (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).continuousOn
      (continuous_snd.comp continuous_snd).continuousOn
      fun (t : ℂ × (ℝ × ZeroSumSphere p)) (ht : t ∈ Metric.ball (0 : ℂ) ρ_e ×ˢ K_pol) =>
        ⟨ht.1, hKpol_ball t.2 ht.2⟩
  have hL_Kpol : ContinuousOn (fun t : ℂ × (ℝ × ZeroSumSphere p) => isingMorseDenomC p j t.1 (t.2.1 : ℂ) t.2.2)
      (Metric.ball (0 : ℂ) ρ_e ×ˢ K_pol) :=
    hL_comp
      (fun t : ℂ × (ℝ × ZeroSumSphere p) => t.1)
      (fun t : ℂ × (ℝ × ZeroSumSphere p) => (t.2.1 : ℂ))
      (fun t : ℂ × (ℝ × ZeroSumSphere p) => t.2.2)
      continuousOn_fst (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).continuousOn
      (continuous_snd.comp continuous_snd).continuousOn
      fun (t : ℂ × (ℝ × ZeroSumSphere p)) (ht : t ∈ Metric.ball (0 : ℂ) ρ_e ×ˢ K_pol) =>
        ⟨ht.1, hKpol_ball t.2 ht.2⟩
  have hQ_props := quotientRemNum_joint_cont_and_hol (P := ℝ × ZeroSumSphere p)
    Metric.isOpen_ball hKpol_comp
    (A := fun t : ℂ × (ℝ × ZeroSumSphere p) => isingSaddleLocalAmp p j t.1 (t.2.1 : ℂ) t.2.2)
    (L := fun t : ℂ × (ℝ × ZeroSumSphere p) => isingMorseDenomC p j t.1 (t.2.1 : ℂ) t.2.2)
    hA_Kpol
    (fun pr hpr => (hAL_e (pr.1 : ℂ) (hKpol_ball pr hpr) pr.2).1)
    hL_Kpol
    (fun pr hpr => (hAL_e (pr.1 : ℂ) (hKpol_ball pr hpr) pr.2).2)
  have hB_ex : ∀ k ∈ Finset.range (h + 1), ∃ B ≥ 0,
      ∀ e ∈ Metric.closedBall (0 : ℂ) ε₀, ∀ pr ∈ K_pol,
        ‖quotientRemNum (fun u => isingSaddleLocalAmp p j u (pr.1 : ℂ) pr.2)
          (fun u => isingMorseDenomC p j u (pr.1 : ℂ) pr.2) (h + 1) k e‖ ≤ B := by
    intro k _
    obtain ⟨B_raw, hB_raw⟩ := ((isCompact_closedBall (0 : ℂ) ε₀).prod hKpol_comp).exists_bound_of_continuousOn
      ((hQ_props (h + 1) k).1.mono (Set.prod_mono (Metric.closedBall_subset_ball hε₀_lt_ρe) Subset.rfl))
    exact ⟨max B_raw 0, le_max_right _ _, fun e he pr hpr => (hB_raw (e, pr) ⟨he, hpr⟩).trans (le_max_left _ _)⟩
  choose B_fn hB_nn hB_bd using hB_ex
  set B_max : ℝ := ∑ k ∈ Finset.range (h + 1), if hk : k ∈ Finset.range (h + 1) then B_fn k hk else 0
  have hBmax_nn : 0 ≤ B_max := Finset.sum_nonneg fun k hk => by
    simp only [hk, ↓reduceDIte]; exact hB_nn k hk
  have hBmax_ge : ∀ k ∈ Finset.range (h + 1), ∀ e ∈ Metric.closedBall (0 : ℂ) ε₀, ∀ pr ∈ K_pol,
      ‖quotientRemNum (fun u => isingSaddleLocalAmp p j u (pr.1 : ℂ) pr.2)
        (fun u => isingMorseDenomC p j u (pr.1 : ℂ) pr.2) (h + 1) k e‖ ≤ B_max := by
    intro k hk e he pr hpr
    refine (hB_bd k hk e he pr hpr).trans ?_
    have hle := Finset.single_le_sum (f := fun i => if hi : i ∈ Finset.range (h + 1) then B_fn i hi else 0)
      (fun i hi => by simp only [hi, ↓reduceDIte]; exact hB_nn i hi) hk
    simpa only [hk, ↓reduceDIte] using hle
  set K_inv : ℝ := max 1 (2 / c_L) ^ (h + 1)
  have hKinv_nn : 0 ≤ K_inv := by positivity
  set C_low : ℝ := M_V * B_max * K_inv
  have hClow_nn : 0 ≤ C_low := mul_nonneg (mul_nonneg hMV_nn hBmax_nn) hKinv_nn
  have hGlow_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
      ‖G_low ε r ω‖ ≤ C_low * ∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1) := by
    intro ε hε r hr ω
    dsimp only [G_low]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hr.1]
    have hε_cl : (ε : ℂ) ∈ Metric.closedBall (0 : ℂ) ε₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hε.1.le]; exact hε.2.le
    have hsum_bd : ‖∑ k ∈ Finset.range (h + 1),
        quotientRemNum (fun u => isingSaddleLocalAmp p j u (r : ℂ) ω)
          (fun u => isingMorseDenomC p j u (r : ℂ) ω) (h + 1) k (ε : ℂ) /
          isingMorseDenom p j ε r ω ^ (k + 1)‖ ≤
        B_max * K_inv * ∑ k ∈ Finset.range (h + 1), 1 / (ε + r ^ 2) ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [norm_div, norm_pow]
      have hnum := hBmax_ge k hk (ε : ℂ) hε_cl (r, ω) ⟨hr, trivial⟩
      have hden_pos : 0 < (c_L / 2) * (ε + r ^ 2) := mul_pos (half_pos hcL_pos) (add_pos_of_pos_of_nonneg hε.1 (sq_nonneg r))
      have hden_lb : ((c_L / 2) * (ε + r ^ 2)) ^ (k + 1) ≤ ‖isingMorseDenom p j ε r ω‖ ^ (k + 1) :=
        pow_le_pow_left₀ hden_pos.le (hL_lb ε hε r hr ω) (k + 1)
      have hpow_le : (2 / c_L) ^ (k + 1) ≤ K_inv := by
        have hk_le : k + 1 ≤ h + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        calc (2 / c_L) ^ (k + 1) ≤ (max 1 (2 / c_L)) ^ (k + 1) :=
              pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
          _ ≤ (max 1 (2 / c_L)) ^ (h + 1) := pow_le_pow_right₀ (le_max_left _ _) hk_le
      calc ‖quotientRemNum (fun u => isingSaddleLocalAmp p j u (r : ℂ) ω)
              (fun u => isingMorseDenomC p j u (r : ℂ) ω) (h + 1) k (ε : ℂ)‖ /
            ‖isingMorseDenom p j ε r ω‖ ^ (k + 1)
          ≤ B_max / ((c_L / 2) * (ε + r ^ 2)) ^ (k + 1) :=
            div_le_div₀ hBmax_nn hnum (pow_pos hden_pos _) hden_lb
        _ = B_max * (2 / c_L) ^ (k + 1) * (1 / (ε + r ^ 2) ^ (k + 1)) := by
            rw [mul_pow, ← div_div, div_eq_mul_inv B_max ((c_L / 2) ^ (k + 1)), ← inv_pow, inv_div,
              div_eq_mul_inv _ ((ε + r ^ 2) ^ (k + 1)), one_div]
        _ ≤ B_max * K_inv * (1 / (ε + r ^ 2) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hBmax_nn)
              (div_nonneg zero_le_one (pow_nonneg (add_nonneg hε.1.le (sq_nonneg r)) _))
    have hmul_r : ∀ a : ℝ, r ^ (2 * h + 1) * (∑ k ∈ Finset.range (h + 1), 1 / (ε + r ^ 2) ^ (k + 1)) =
        ∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1) := fun _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    calc ‖(vandermondeSq p (fun k => ω.1.1 k) : ℂ)‖ * r ^ (2 * h + 1) *
          ‖∑ k ∈ Finset.range (h + 1), _‖
        ≤ M_V * r ^ (2 * h + 1) * (B_max * K_inv * ∑ k ∈ Finset.range (h + 1), 1 / (ε + r ^ 2) ^ (k + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hMV_bd ω) (pow_nonneg hr.1 _)) hsum_bd
            (norm_nonneg _) (mul_nonneg hMV_nn (pow_nonneg hr.1 _))
      _ = C_low * (r ^ (2 * h + 1) * ∑ k ∈ Finset.range (h + 1), 1 / (ε + r ^ 2) ^ (k + 1)) := by
          dsimp [C_low]; ring
      _ = C_low * ∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1) := by
          rw [hmul_r 0]
  -- (6c) Holomorphic regular `cothReg` integral `I_reg` + `X_out` radial derivative `G_out`!
  let μ_pol : Measure (ZeroSumSphere p × ℝ) :=
    (zeroSumSphereMeasure p).prod ((volume : Measure ℝ).restrict (Icc (0 : ℝ) r₁))
  let F_reg : ℂ → (ZeroSumSphere p × ℝ) → ℂ := fun e pr =>
    (cothReg (isingMorseDenomC p j e (pr.2 : ℂ) pr.1) / 2) *
      isingSaddleLocalAmp p j e (pr.2 : ℂ) pr.1 *
      (vandermondeSq p (fun k => pr.1.1.1 k) : ℂ) * (pr.2 : ℂ) ^ (2 * h + 1)
  let I_reg : ℂ → ℂ := fun e => ∫ pr in (Set.univ ×ˢ Icc (0 : ℝ) r₁), F_reg e pr ∂μ_pol
  have hIreg_diff : DifferentiableOn ℂ I_reg (Metric.ball (0 : ℂ) ρ_e) := by
    have hK_pr : IsCompact ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) :=
      (isCompact_zeroSumSphere p).prod isCompact_Icc
    have hKm_pr : MeasurableSet ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) :=
      MeasurableSet.univ.prod measurableSet_Icc
    have hfin_pr : μ_pol ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) ≠ ⊤ := by
      dsimp only [μ_pol]
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
    refine differentiableOn_setIntegral_of_compact_holomorphic
      (G := fun (pr : ZeroSumSphere p × ℝ) (e : ℂ) => F_reg e pr)
      hK_pr hKm_pr hfin_pr Metric.isOpen_ball ?_ ?_
    · dsimp only [F_reg]
      have hL_pr : ContinuousOn (fun t : (ZeroSumSphere p × ℝ) × ℂ =>
          isingMorseDenomC p j t.2 (t.1.2 : ℂ) t.1.1)
          (((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) ×ˢ Metric.ball (0 : ℂ) ρ_e) :=
        hL_comp (fun t : (ZeroSumSphere p × ℝ) × ℂ => t.2) (fun t => (t.1.2 : ℂ)) (fun t => t.1.1)
          continuousOn_snd (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).continuousOn
          (continuous_fst.comp continuous_fst).continuousOn
          fun t ht => ⟨ht.2, hKpol_ball (t.1.2, t.1.1) ⟨ht.1.2, trivial⟩⟩
      have hA_pr : ContinuousOn (fun t : (ZeroSumSphere p × ℝ) × ℂ =>
          isingSaddleLocalAmp p j t.2 (t.1.2 : ℂ) t.1.1)
          (((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) ×ˢ Metric.ball (0 : ℂ) ρ_e) :=
        hA_comp (fun t : (ZeroSumSphere p × ℝ) × ℂ => t.2) (fun t => (t.1.2 : ℂ)) (fun t => t.1.1)
          continuousOn_snd (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).continuousOn
          (continuous_fst.comp continuous_fst).continuousOn
          fun t ht => ⟨ht.2, hKpol_ball (t.1.2, t.1.1) ⟨ht.1.2, trivial⟩⟩
      have hcoth_pr : ContinuousOn (fun t : (ZeroSumSphere p × ℝ) × ℂ =>
          cothReg (isingMorseDenomC p j t.2 (t.1.2 : ℂ) t.1.1) / 2)
          (((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) ×ˢ Metric.ball (0 : ℂ) ρ_e) :=
        (ContinuousOn.comp (g := cothReg)
          (f := fun t : (ZeroSumSphere p × ℝ) × ℂ => isingMorseDenomC p j t.2 (t.1.2 : ℂ) t.1.1)
          cothReg_differentiableOn.continuousOn hL_pr fun t ht => by
          rw [mem_ball_zero_iff]
          exact (hpoly_all t.2 ht.2 (t.1.2 : ℂ) (hKpol_ball (t.1.2, t.1.1) ⟨ht.1.2, trivial⟩) t.1.1).2.2.2).div_const 2
      exact ((hcoth_pr.mul hA_pr).mul
        ((hvand_cont.comp (continuous_fst.comp continuous_fst)).continuousOn)).mul
        ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).continuousOn.pow _)
    · intro pr hpr
      have hr_ball := hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩
      have hcoth_d : DifferentiableOn ℂ (fun e => cothReg (isingMorseDenomC p j e (pr.2 : ℂ) pr.1) / 2)
          (Metric.ball (0 : ℂ) ρ_e) :=
        (cothReg_differentiableOn.comp (hAL_e (pr.2 : ℂ) hr_ball pr.1).2 fun e he => by
          rw [mem_ball_zero_iff]; exact (hpoly_all e he (pr.2 : ℂ) hr_ball pr.1).2.2.2).div_const 2
      exact ((hcoth_d.mul (hAL_e (pr.2 : ℂ) hr_ball pr.1).1).mul (differentiableOn_const _)).mul
        (differentiableOn_const _)
  let X_out_ray : ℂ → ℂ := fun e => X_out ((1 - e) * ζ)
  have hXout_ray_diff : DifferentiableOn ℂ X_out_ray (Metric.ball (0 : ℂ) r_out) := by
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp only [ζ]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I α
    exact hXout_diff.comp (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).mul (differentiableOn_const ζ))
      fun e he => by
        rw [Metric.mem_ball, Complex.dist_eq, show (1 - e) * ζ - ζ = -(e * ζ) by ring,
          norm_neg, norm_mul, hζ_norm, mul_one]
        exact mem_ball_zero_iff.mp he
  let G_out : ℝ → ℂ := fun ε =>
    iteratedDeriv r_sing (fun t : ℝ => I_reg (t : ℂ)) ε +
    iteratedDeriv r_sing (fun t : ℝ => X_out_ray (t : ℂ)) ε
  have hGout_cont : ContinuousOn (fun e : ℂ =>
      iteratedDeriv r_sing I_reg e + iteratedDeriv r_sing X_out_ray e) (Metric.closedBall (0 : ℂ) ε₀) :=
    ((differentiableOn_iteratedDeriv_of_isOpen Metric.isOpen_ball hIreg_diff r_sing).continuousOn.mono
      (Metric.closedBall_subset_ball hε₀_lt_ρe)).add
    ((differentiableOn_iteratedDeriv_of_isOpen Metric.isOpen_ball hXout_ray_diff r_sing).continuousOn.mono
      (Metric.closedBall_subset_ball hε₀_lt_out))
  obtain ⟨M_out_raw, hMout_raw⟩ := (isCompact_closedBall (0 : ℂ) ε₀).exists_bound_of_continuousOn hGout_cont
  set M_out : ℝ := max M_out_raw 0
  have hMout_nn : 0 ≤ M_out := le_max_right _ _
  have hGout_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ‖G_out ε‖ ≤ M_out := by
    intro ε hε
    have hε_ρe : (ε : ℂ) ∈ Metric.ball (0 : ℂ) ρ_e := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
      exact hε.2.trans hε₀_lt_ρe
    have hε_out : (ε : ℂ) ∈ Metric.ball (0 : ℂ) r_out := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
      exact hε.2.trans hε₀_lt_out
    have hε_cl : (ε : ℂ) ∈ Metric.closedBall (0 : ℂ) ε₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hε.1.le]; exact hε.2.le
    dsimp only [G_out]
    rw [iteratedDeriv_comp_ofReal_eq Metric.isOpen_ball hIreg_diff r_sing ε hε_ρe,
      iteratedDeriv_comp_ofReal_eq Metric.isOpen_ball hXout_ray_diff r_sing ε hε_out]
    exact (hMout_raw (ε : ℂ) hε_cl).trans (le_max_left _ _)
  -- Step 7: Product integrability `hslice_int` (continuous on compact `ZeroSumSphere p × Icc 0 r₁`)!
  have hslice_int : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      Integrable (Function.uncurry fun (ω : ZeroSumSphere p) (r : ℝ) =>
        isingSaddleRadialPrefactor p *
          ((isingMorseAngularPrefactor p j ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) /
            isingMorseDenom p j ε r ω ^ (h + 2)) + G_low ε r ω)
        ((zeroSumSphereMeasure p).prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) r₁))) := by
    intro ε hε
    have hεm : ε ∈ Ioo (0 : ℝ) ε₀_m := ⟨hε.1, hε.2.trans_le hε₀_m⟩
    have hε_ρe : (ε : ℂ) ∈ Metric.ball (0 : ℂ) ρ_e := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
      exact hε.2.trans hε₀_lt_ρe
    have hL_c : ContinuousOn (fun pr : ZeroSumSphere p × ℝ => isingMorseDenom p j ε pr.2 pr.1)
        (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
      hL_comp (fun _ : ZeroSumSphere p × ℝ => (ε : ℂ)) (fun pr => (pr.2 : ℂ)) (fun pr => pr.1)
        continuousOn_const (Complex.continuous_ofReal.comp continuous_snd).continuousOn continuousOn_fst
        fun pr hpr => ⟨hε_ρe, hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩⟩
    have hA_c : ContinuousOn (fun pr : ZeroSumSphere p × ℝ => isingSaddleLocalAmp p j (ε : ℂ) (pr.2 : ℂ) pr.1)
        (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
      hA_comp (fun _ : ZeroSumSphere p × ℝ => (ε : ℂ)) (fun pr => (pr.2 : ℂ)) (fun pr => pr.1)
        continuousOn_const (Complex.continuous_ofReal.comp continuous_snd).continuousOn continuousOn_fst
        fun pr hpr => ⟨hε_ρe, hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩⟩
    have hL_ne_pr : ∀ pr ∈ (Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁,
        isingMorseDenom p j ε pr.2 pr.1 ≠ 0 := fun pr hpr =>
      hL_m_ne ε hεm pr.2 ⟨hpr.2.1, hpr.2.2.trans hr₁_le_m⟩ pr.1
    have hdL_c : ContinuousOn (fun pr : ZeroSumSphere p × ℝ =>
        deriv (fun u => isingMorseDenomC p j u (pr.2 : ℂ) pr.1) (ε : ℂ))
        (Set.univ ×ˢ Icc (0 : ℝ) r₁) := by
      have hd := continuousOn_deriv_of_joint_holomorphic Metric.isOpen_ball hKpol_comp
        (F := fun t : ℂ × (ℝ × ZeroSumSphere p) => isingMorseDenomC p j t.1 (t.2.1 : ℂ) t.2.2)
        (hL_comp (fun t : ℂ × (ℝ × ZeroSumSphere p) => t.1) (fun t => (t.2.1 : ℂ)) (fun t => t.2.2)
          continuousOn_fst (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).continuousOn
          (continuous_snd.comp continuous_snd).continuousOn fun t ht => ⟨ht.1, hKpol_ball t.2 ht.2⟩)
        (fun pr hpr => (hAL_e (pr.1 : ℂ) (hKpol_ball pr hpr) pr.2).2)
      exact ContinuousOn.comp
        (g := fun t : ℂ × (ℝ × ZeroSumSphere p) => deriv (fun u => isingMorseDenomC p j u (t.2.1 : ℂ) t.2.2) t.1)
        (f := fun pr : ZeroSumSphere p × ℝ => ((ε : ℂ), (pr.2, pr.1)))
        hd.1 (continuousOn_const.prodMk (continuousOn_snd.prodMk continuousOn_fst))
        fun pr hpr => ⟨hε_ρe, hpr.2, trivial⟩
    have hc0_c : Continuous (isingMorseAngularPrefactor p j) := by
      unfold isingMorseAngularPrefactor; exact continuous_const.mul hvand_cont
    have hA0_c : Continuous (fun ω : ZeroSumSphere p => isingSaddleLocalAmp p j 0 0 ω) :=
      continuousOn_univ.mp (hA_comp
        (fun _ : ZeroSumSphere p => (0 : ℂ)) (fun _ => (0 : ℂ)) id
        continuousOn_const continuousOn_const continuousOn_id
        fun _ _ => ⟨Metric.mem_ball_self hρe_pos, Metric.mem_ball_self hρr_pos⟩)
    have hN_c : ContinuousOn (fun pr : ZeroSumSphere p × ℝ => N_rem ε pr.2 pr.1)
        (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
      ((((hA_c.mul (hdL_c.pow (h + 1))).div_const _).sub
        (hA0_c.comp continuous_fst).continuousOn).mul
        (hvand_cont.comp continuous_fst).continuousOn).mul
        ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.pow _)
    have hGlow_c : ContinuousOn (fun pr : ZeroSumSphere p × ℝ => G_low ε pr.2 pr.1)
        (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
      (((hvand_cont.comp continuous_fst).continuousOn.mul
        ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.pow _)).mul
        (continuousOn_finsetSum _ fun k _ =>
          (ContinuousOn.comp (f := fun pr : ZeroSumSphere p × ℝ => ((ε : ℂ), (pr.2, pr.1)))
            (s := Set.univ ×ˢ Icc (0 : ℝ) r₁)
            (hQ_props (h + 1) k).1
            (continuousOn_const.prodMk (continuousOn_snd.prodMk continuousOn_fst))
            fun pr hpr => ⟨hε_ρe, hpr.2, trivial⟩).div
          (hL_c.pow (k + 1)) fun pr hpr => pow_ne_zero _ (hL_ne_pr pr hpr)))
    have htot_c : ContinuousOn (Function.uncurry fun (ω : ZeroSumSphere p) (r : ℝ) =>
        isingSaddleRadialPrefactor p *
          ((isingMorseAngularPrefactor p j ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) /
            isingMorseDenom p j ε r ω ^ (h + 2)) + G_low ε r ω)
        (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
      (continuousOn_const.mul
        ((((hc0_c.comp continuous_fst).continuousOn.mul
          ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.pow _)).add hN_c).div
          (hL_c.pow (h + 2)) fun pr hpr => pow_ne_zero _ (hL_ne_pr pr hpr))).add hGlow_c
    have hcompact : IsCompact ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) :=
      (isCompact_zeroSumSphere p).prod isCompact_Icc
    have : IsFiniteMeasure ((zeroSumSphereMeasure p).prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) r₁))) := by
      refine ⟨?_⟩
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
    obtain ⟨M_sl, hM_sl⟩ := hcompact.exists_bound_of_continuousOn htot_c
    have hmeas : MeasurableSet ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Ioc (0 : ℝ) r₁) :=
      MeasurableSet.univ.prod measurableSet_Ioc
    have hae : ∀ᵐ pr ∂((zeroSumSphereMeasure p).prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) r₁))),
        pr ∈ (Set.univ : Set (ZeroSumSphere p)) ×ˢ Ioc (0 : ℝ) r₁ := by
      rw [← Measure.restrict_univ (μ := zeroSumSphereMeasure p), Measure.prod_restrict]
      exact ae_restrict_mem hmeas
    refine (integrable_const (max M_sl 0)).mono' ?_ ?_
    · rw [← Measure.restrict_univ (μ := zeroSumSphereMeasure p), Measure.prod_restrict]
      exact (htot_c.mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)).aestronglyMeasurable hmeas
    · filter_upwards [hae] with pr hpr
      exact (hM_sl pr ⟨trivial, Ioc_subset_Icc_self hpr.2⟩).trans (le_max_left _ _)
  -- Step 8: Prove `hXp_rep` via polar split + `iteratedDeriv_real_integral_of_compact_holomorphic` + `iteratedDeriv_div_decomp`!
  have hXp_rep : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      iteratedDeriv r_sing (fun t : ℝ => isingConstrainedSectorIntegral p (((1 - t : ℝ) : ℂ) * ζ)) ε =
        (∫ ω : ZeroSumSphere p, (∫ r : ℝ in (0 : ℝ)..r₁,
          isingSaddleRadialPrefactor p *
            ((isingMorseAngularPrefactor p j ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) /
              isingMorseDenom p j ε r ω ^ (h + 2)) +
          G_low ε r ω) ∂zeroSumSphereMeasure p) + G_out ε := by
    intro ε hε
    let F_pole : ℂ × (ZeroSumSphere p × ℝ) → ℂ := fun t =>
      (isingSaddleLocalAmp p j t.1 (t.2.2 : ℂ) t.2.1 *
        (vandermondeSq p (fun k => t.2.1.1.1 k) : ℂ) * (t.2.2 : ℂ) ^ (2 * h + 1)) /
        isingMorseDenomC p j t.1 (t.2.2 : ℂ) t.2.1
    let I_pole : ℝ → ℂ := fun t => ∫ pr in (Set.univ ×ˢ Icc (0 : ℝ) r₁), F_pole ((t : ℂ), pr) ∂μ_pol
    -- (8a) On `t ∈ Ioo 0 ε₀`: `isingConstrainedSectorIntegral p ((1 - t) * ζ) = I_pole t + I_reg t + X_out_ray t`!
    have hsplit_eq : ∀ t ∈ Ioo (0 : ℝ) ε₀,
        isingConstrainedSectorIntegral p (((1 - t : ℝ) : ℂ) * ζ) =
          I_pole t + I_reg (t : ℂ) + X_out_ray (t : ℂ) := by
      intro t ht
      have htm : t ∈ Ioo (0 : ℝ) ε₀_m := ⟨ht.1, ht.2.trans_le hε₀_m⟩
      have ht_ρe : (t : ℂ) ∈ Metric.ball (0 : ℂ) ρ_e := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        exact ht.2.trans hε₀_lt_ρe
      rw [hsplit_hom t ⟨ht.1, ht.2.trans_le hε₀_hom⟩]
      have hXout_eq : X_out (((1 - t : ℝ) : ℂ) * ζ) = X_out_ray (t : ℂ) := by
        dsimp only [X_out_ray]; congr 1; push_cast; ring
      rw [hXout_eq]
      congr 1
      -- Apply `integral_liftToZeroSum_ball_eq_polar`!
      let f_t : zeroSumSubspace p → ℂ := fun u =>
        isingConstrainedIntegrand p (((1 - t : ℝ) : ℂ) * ζ)
          (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ))
      have hf_t_cont : ContinuousOn f_t (Metric.closedBall (0 : zeroSumSubspace p) r₁) := by
        have hlift_v : ∀ u : zeroSumSubspace p, ∀ k : Fin p,
            liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ)) k =
              if k.val < p - 1 then (α : ℂ) + (u.1.ofLp k : ℂ)
              else (α : ℂ) + (u.1.ofLp k : ℂ) - (2 * Real.pi * (j : ℝ) : ℂ) := by
          intro u k
          have hr1 : liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ)) k =
              (liftTorus p ((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) k : ℂ) := by
            unfold liftTorusC liftTorus; split_ifs <;> simp
          have hv : liftTorus p ((liftToZeroSum p hp1).symm u) k = u.1.ofLp k :=
            congrArg (fun x : zeroSumSubspace p => x.1.ofLp k) ((liftToZeroSum p hp1).apply_symm_apply u)
          rw [hr1, liftTorus_add_const_saddle hp1 j _ k, hv]
          split_ifs <;> (dsimp only [α]; push_cast; ring)
        have harg_slit : ∀ u ∈ Metric.closedBall (0 : zeroSumSubspace p) r₁, ∀ k : Fin p,
            (((1 - t : ℝ) : ℂ) * ζ) + (((1 - t : ℝ) : ℂ) * ζ)⁻¹ -
              Complex.cos (liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ)) k)
              ∈ isingSlitDomain := by
          intro u hu k
          have hu_le : ‖u‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
          have hcos_u : Complex.cos (liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) +
              (liftToZeroSum p hp1).symm u) a : ℂ)) k) = Complex.cos ((α : ℂ) + (u.1.ofLp k : ℂ)) := by
            rw [hlift_v u k]; split_ifs
            · rfl
            · rw [show (α : ℂ) + (u.1.ofLp k : ℂ) - (2 * Real.pi * (j : ℝ) : ℂ) =
                  ((α : ℂ) + (u.1.ofLp k : ℂ)) + ((-j : ℤ) : ℂ) * (2 * Real.pi : ℂ) by push_cast; ring,
                Complex.cos_add_int_mul_two_pi]
          rw [hcos_u]
          by_cases hu0 : u = 0
          · subst hu0
            have h0_val : ((0 : zeroSumSubspace p).1.ofLp k : ℂ) = 0 := by
              change ((0 : EuclideanSpace ℝ (Fin p)).ofLp k : ℂ) = 0
              simp
            have hne : liftToZeroSum p hp1 (fun _ : Fin (p - 1) => (1 : ℝ)) ≠ 0 := by
              intro h0
              have h1 := congrArg (fun x : zeroSumSubspace p => x.1.ofLp ⟨0, by omega⟩) h0
              have hlt0 : (0 : ℕ) < p - 1 := by omega
              simp [liftToZeroSum, liftTorus, hlt0] at h1
            let ω₀ : ZeroSumSphere p :=
              ⟨‖liftToZeroSum p hp1 (fun _ => 1)‖⁻¹ • liftToZeroSum p hp1 (fun _ => 1), by
                rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
                  abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
            have hsl0 := (hpoly_all (t : ℂ) ht_ρe 0 (Metric.mem_ball_self hρr_pos) ω₀).2.2.1 k
            rw [h0_val, add_zero]
            simpa only [zero_mul, add_zero, Complex.ofReal_sub, Complex.ofReal_one] using hsl0
          · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
            let ω_u : ZeroSumSphere p := ⟨‖u‖⁻¹ • u, by
              rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']⟩
            have hcoord : (‖u‖ : ℂ) * (ω_u.1.1 k : ℂ) = (u.1.ofLp k : ℂ) := by
              change (‖u‖ : ℂ) * ((‖u‖⁻¹ * u.1.ofLp k : ℝ) : ℂ) = (u.1.ofLp k : ℂ)
              rw [Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm_pos.ne',
                Complex.ofReal_one, one_mul]
            rw [← hcoord]
            simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
              (hpoly_all (t : ℂ) ht_ρe (‖u‖ : ℂ)
                (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le]
                    exact hu_le.trans_lt hr₁_lt_ρr) ω_u).2.2.1 k
        have hsh_ne_u : ∀ u ∈ Metric.closedBall (0 : zeroSumSubspace p) r₁,
            Complex.sinh ((∑ k : Fin p, isingDisp (((1 - t : ℝ) : ℂ) * ζ)
              (liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ)) k)) / 2) ≠ 0 := by
          intro u hu
          have hu_le : ‖u‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
          -- Express `∑_k γ_k` as `isingMorseDenom p j t ‖u‖ ω_u - 2π i j`, where `0 < ‖L‖ < 2π`!
          have hex : ∃ ω_u : ZeroSumSphere p,
              (∑ k : Fin p, isingDisp (((1 - t : ℝ) : ℂ) * ζ)
                (liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ)) k)) =
              isingMorseDenom p j t ‖u‖ ω_u - (j : ℂ) * (2 * Real.pi * Complex.I) := by
            have hchoose : ∃ ω_u : ZeroSumSphere p, ∀ k : Fin p, (‖u‖ : ℂ) * (ω_u.1.1 k : ℂ) = (u.1.ofLp k : ℂ) := by
              by_cases hu0 : u = 0
              · subst hu0
                refine ⟨⟨(‖liftToZeroSum p hp1 (fun _ => 1)‖)⁻¹ • liftToZeroSum p hp1 (fun _ => 1), by
                  have hne : liftToZeroSum p hp1 (fun _ : Fin (p - 1) => (1 : ℝ)) ≠ 0 := by
                    intro h0
                    have h1 := congrArg (fun x : zeroSumSubspace p => x.1.ofLp ⟨0, by omega⟩) h0
                    have hlt0 : (0 : ℕ) < p - 1 := by omega
                    simp [liftToZeroSum, liftTorus, hlt0] at h1
                  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
                    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩,
                  fun k => by simp⟩
              · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
                refine ⟨⟨‖u‖⁻¹ • u, by
                  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
                    abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']⟩, fun k => ?_⟩
                change (‖u‖ : ℂ) * ((‖u‖⁻¹ * u.1.ofLp k : ℝ) : ℂ) = (u.1.ofLp k : ℂ)
                rw [Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm_pos.ne',
                  Complex.ofReal_one, one_mul]
            obtain ⟨ω_u, hω_u⟩ := hchoose
            refine ⟨ω_u, ?_⟩
            have hdisp_u : ∀ k : Fin p,
                isingDisp (((1 - t : ℝ) : ℂ) * ζ)
                  (liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ)) k) =
                isingDispRay ζ (t : ℂ) ((α : ℂ) + (‖u‖ : ℂ) * (ω_u.1.1 k : ℂ)) := fun k => by
              unfold isingDispRay isingDisp
              rw [hlift_v u k, hω_u k]
              have hcos : Complex.cos (if k.val < p - 1 then (α : ℂ) + (u.1.ofLp k : ℂ)
                  else (α : ℂ) + (u.1.ofLp k : ℂ) - (2 * Real.pi * (j : ℝ) : ℂ)) =
                  Complex.cos ((α : ℂ) + (u.1.ofLp k : ℂ)) := by
                split_ifs
                · rfl
                · rw [show (α : ℂ) + (u.1.ofLp k : ℂ) - (2 * Real.pi * (j : ℝ) : ℂ) =
                      ((α : ℂ) + (u.1.ofLp k : ℂ)) + ((-j : ℤ) : ℂ) * (2 * Real.pi : ℂ) by push_cast; ring,
                    Complex.cos_add_int_mul_two_pi]
              rw [hcos]; simp
            simp_rw [hdisp_u]
            have hLdef : isingMorseDenom p j t ‖u‖ ω_u =
                (∑ k : Fin p, isingDispRay ζ (t : ℂ) ((α : ℂ) + (‖u‖ : ℂ) * (ω_u.1.1 k : ℂ))) +
                  Complex.I * (p : ℂ) * (α : ℂ) := rfl
            rw [hLdef]
            have hpa : (p : ℂ) * (α : ℂ) = 2 * Real.pi * (j : ℂ) := by
              dsimp only [α]; push_cast; field_simp [Nat.cast_ne_zero.mpr hp.pos.ne']
            linear_combination -(Complex.I * hpa)
          obtain ⟨ω_u, hω_u⟩ := hex
          rw [hω_u]
          have hL_ne := hL_m_ne t htm ‖u‖ ⟨norm_nonneg _, hu_le.trans hr₁_le_m⟩ ω_u
          have hL_lt := (hpoly_all (t : ℂ) ht_ρe (‖u‖ : ℂ)
            (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
                exact hu_le.trans_lt hr₁_lt_ρr) ω_u).2.2.2
          have hshL : Complex.sinh (isingMorseDenom p j t ‖u‖ ω_u / 2) ≠ 0 := by
            rw [← half_mul_cothRegDen]
            exact mul_ne_zero (div_ne_zero hL_ne two_ne_zero) (cothRegDen_ne_zero_of_norm_lt hL_lt)
          rw [show (isingMorseDenom p j t ‖u‖ ω_u - (j : ℂ) * (2 * Real.pi * Complex.I)) / 2 =
              isingMorseDenom p j t ‖u‖ ω_u / 2 + ((-j : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring]
          exact sinh_add_int_mul_pi_mul_I_ne_zero hshL (-j)
        -- Continuity of `f_t` on `Metric.closedBall 0 r₁`!
        have hlift_c : ∀ k : Fin p, Continuous (fun u : zeroSumSubspace p =>
            liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ)) k) := by
          intro k
          have hlin : Continuous (fun u : zeroSumSubspace p => (liftToZeroSum p hp1).symm u) :=
            (liftToZeroSum p hp1).symm.toContinuousLinearEquiv.continuous
          unfold liftTorusC; split_ifs with hk
          · exact Complex.continuous_ofReal.comp (continuous_const.add
              ((continuous_apply (⟨k.val, hk⟩ : Fin (p - 1))).comp hlin))
          · exact (continuous_finsetSum _ fun a _ =>
              Complex.continuous_ofReal.comp (continuous_const.add ((continuous_apply a).comp hlin))).neg
        have hdisp_c : ∀ k : Fin p, ContinuousOn (fun u : zeroSumSubspace p =>
            isingDisp (((1 - t : ℝ) : ℂ) * ζ)
              (liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ)) k))
            (Metric.closedBall 0 r₁) := fun k => by
          unfold isingDisp
          exact differentiableOn_isingGamma.continuousOn.comp
            (continuousOn_const.sub (Complex.continuous_cos.comp (hlift_c k)).continuousOn)
            fun u hu => harg_slit u hu k
        unfold f_t isingConstrainedIntegrand
        refine (((continuousOn_const.mul ((Complex.continuous_cosh.comp_continuousOn
          ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const 2)).div
          (Complex.continuous_sinh.comp_continuousOn
            ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const 2))
          fun u hu => hsh_ne_u u hu)).mul
          (continuousOn_finsetProd _ fun k _ => (Complex.continuous_sinh.comp_continuousOn (hdisp_c k)).inv₀
            fun u hu => sinh_isingGamma_ne_zero (harg_slit u hu k))).mul
          (continuousOn_finsetProd _ fun q' _ => ContinuousOn.pow (by
            unfold isingPairKernel
            exact (Complex.continuous_sin.comp (((hlift_c q'.1).sub (hlift_c q'.2)).div_const 2)).continuousOn.div
              (Complex.continuous_sinh.comp_continuousOn (((hdisp_c q'.1).add (hdisp_c q'.2)).div_const 2))
              fun u hu => ising_pair_sinh_ne_zero_on_slitDomain (harg_slit u hu q'.1) (harg_slit u hu q'.2)) 2))
      have hpol := integral_liftToZeroSum_ball_eq_polar hp3 hr₁_pos hf_t_cont
      have heq_f : (∫ v in (liftToZeroSum p hp1) ⁻¹' Metric.closedBall (0 : zeroSumSubspace p) r₁,
            isingConstrainedIntegrand p (((1 - t : ℝ) : ℂ) * ζ)
              (fun a => (((fun _ : Fin (p - 1) => α) + v) a : ℂ))) =
          ∫ v in (liftToZeroSum p hp1) ⁻¹' Metric.closedBall (0 : zeroSumSubspace p) r₁,
            f_t (liftToZeroSum p hp1 v) :=
        setIntegral_congr_fun
          (Metric.isClosed_closedBall.measurableSet.preimage (liftToZeroSum p hp1).toContinuousLinearEquiv.continuous.measurable)
          fun v _ => by dsimp only [f_t]; rw [LinearEquiv.symm_apply_apply]
      rw [heq_f, hpol, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      -- Push scalar `(2 * (√p)⁻¹)` into inner interval integral and apply `isingConstrainedIntegrand_polar_decomp`!
      have hpt_pol : ∀ ω : ZeroSumSphere p, ∀ r ∈ Icc (0 : ℝ) r₁,
          (2 : ℂ) * ((Real.sqrt p : ℂ)⁻¹ * ((r : ℂ) ^ (p - 2) * f_t (r • ω.1))) =
            F_pole ((t : ℂ), (ω, r)) + F_reg (t : ℂ) (ω, r) := by
        intro ω r hr
        have hL_ne := hL_m_ne t htm r ⟨hr.1, hr.2.trans hr₁_le_m⟩ ω
        have hL_lt := (hpoly_all (t : ℂ) ht_ρe (r : ℂ) (hKpol_ball (r, ω) ⟨hr, trivial⟩) ω).2.2.2
        have hsh_ne : Complex.sinh (isingMorseDenom p j t r ω / 2) ≠ 0 := by
          rw [← half_mul_cothRegDen]
          exact mul_ne_zero (div_ne_zero hL_ne two_ne_zero) (cothRegDen_ne_zero_of_norm_lt hL_lt)
        exact isingConstrainedIntegrand_polar_decomp hp hp5 j hα ω hL_ne hsh_ne
      -- Convert product integrals `I_pole t + I_reg (t : ℂ)` to iterated integral via Fubini!
      have hA_tc : ContinuousOn (fun pr : ZeroSumSphere p × ℝ => isingSaddleLocalAmp p j (t : ℂ) (pr.2 : ℂ) pr.1)
          (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
        hA_comp (fun _ : ZeroSumSphere p × ℝ => (t : ℂ)) (fun pr => (pr.2 : ℂ)) (fun pr => pr.1)
          continuousOn_const (Complex.continuous_ofReal.comp continuous_snd).continuousOn continuousOn_fst
          fun pr hpr => ⟨ht_ρe, hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩⟩
      have hL_tc : ContinuousOn (fun pr : ZeroSumSphere p × ℝ => isingMorseDenomC p j (t : ℂ) (pr.2 : ℂ) pr.1)
          (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
        hL_comp (fun _ : ZeroSumSphere p × ℝ => (t : ℂ)) (fun pr => (pr.2 : ℂ)) (fun pr => pr.1)
          continuousOn_const (Complex.continuous_ofReal.comp continuous_snd).continuousOn continuousOn_fst
          fun pr hpr => ⟨ht_ρe, hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩⟩
      have hF_pole_c : ContinuousOn (fun pr : ZeroSumSphere p × ℝ => F_pole ((t : ℂ), pr))
          (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
        ((hA_tc.mul (hvand_cont.comp continuous_fst).continuousOn).mul
          ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.pow _)).div
        hL_tc fun pr hpr => hL_m_ne t htm pr.2 ⟨hpr.2.1, hpr.2.2.trans hr₁_le_m⟩ pr.1
      have hF_reg_c : ContinuousOn (fun pr : ZeroSumSphere p × ℝ => F_reg (t : ℂ) pr)
          (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
        ((((ContinuousOn.comp (g := cothReg)
            (f := fun pr : ZeroSumSphere p × ℝ => isingMorseDenomC p j (t : ℂ) (pr.2 : ℂ) pr.1)
            cothReg_differentiableOn.continuousOn hL_tc fun pr hpr => by
              rw [mem_ball_zero_iff]
              exact (hpoly_all (t : ℂ) ht_ρe (pr.2 : ℂ) (hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩) pr.1).2.2.2).div_const 2).mul
          hA_tc).mul
          (hvand_cont.comp continuous_fst).continuousOn).mul
          ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.pow _)
      have hfin_pol : IsFiniteMeasure μ_pol := ⟨by
        dsimp only [μ_pol]
        rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc]
        exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top⟩
      have hcomp_pr : IsCompact ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) :=
        (isCompact_zeroSumSphere p).prod isCompact_Icc
      have hInt_on : ∀ G : ZeroSumSphere p × ℝ → ℂ, ContinuousOn G (Set.univ ×ˢ Icc (0 : ℝ) r₁) →
          Integrable G μ_pol := fun G hG => by
        obtain ⟨MG, hMG⟩ := hcomp_pr.exists_bound_of_continuousOn hG
        have hae : ∀ᵐ pr ∂μ_pol, pr ∈ (Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁ := by
          dsimp only [μ_pol]; rw [← Measure.restrict_univ (μ := zeroSumSphereMeasure p), Measure.prod_restrict]
          exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)
        refine (integrable_const (max MG 0)).mono' ?_ (hae.mono fun pr hpr => (hMG pr hpr).trans (le_max_left _ _))
        dsimp only [μ_pol]; rw [← Measure.restrict_univ (μ := zeroSumSphereMeasure p), Measure.prod_restrict]
        exact hG.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Icc)
      have hrest_eq : μ_pol.restrict ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) = μ_pol := by
        dsimp only [μ_pol]
        rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
      have hIp_fub : I_pole t = ∫ ω : ZeroSumSphere p,
          (∫ r : ℝ in (0 : ℝ)..r₁, F_pole ((t : ℂ), (ω, r))) ∂zeroSumSphereMeasure p := by
        dsimp only [I_pole]; rw [hrest_eq, MeasureTheory.integral_prod _ (hInt_on _ hF_pole_c)]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le hr₁_pos.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hIr_fub : I_reg (t : ℂ) = ∫ ω : ZeroSumSphere p,
          (∫ r : ℝ in (0 : ℝ)..r₁, F_reg (t : ℂ) (ω, r)) ∂zeroSumSphereMeasure p := by
        dsimp only [I_reg]; rw [hrest_eq, MeasureTheory.integral_prod _ (hInt_on _ hF_reg_c)]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le hr₁_pos.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [hIp_fub, hIr_fub, ← MeasureTheory.integral_add
        ((hInt_on _ hF_pole_c).integral_prod_left.congr (Eventually.of_forall fun ω => by
          dsimp only
          rw [intervalIntegral.integral_of_le hr₁_pos.le, MeasureTheory.integral_Icc_eq_integral_Ioc]))
        ((hInt_on _ hF_reg_c).integral_prod_left.congr (Eventually.of_forall fun ω => by
          dsimp only
          rw [intervalIntegral.integral_of_le hr₁_pos.le, MeasureTheory.integral_Icc_eq_integral_Ioc]))]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      have hpole_int : IntervalIntegrable (fun r : ℝ => F_pole ((t : ℂ), (ω, r))) volume 0 r₁ :=
        (ContinuousOn.comp (f := fun r : ℝ => (ω, r)) (s := Icc (0 : ℝ) r₁)
          hF_pole_c (continuousOn_const.prodMk continuousOn_id) fun r hr => ⟨trivial, hr⟩).intervalIntegrable_of_Icc hr₁_pos.le
      have hreg_int : IntervalIntegrable (fun r : ℝ => F_reg (t : ℂ) (ω, r)) volume 0 r₁ :=
        (ContinuousOn.comp (f := fun r : ℝ => (ω, r)) (s := Icc (0 : ℝ) r₁)
          hF_reg_c (continuousOn_const.prodMk continuousOn_id) fun r hr => ⟨trivial, hr⟩).intervalIntegrable_of_Icc hr₁_pos.le
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hpole_int hreg_int]
      exact intervalIntegral.integral_congr fun r hr => hpt_pol ω r (by rwa [uIcc_of_le hr₁_pos.le] at hr)
    -- (8b) Differentiate `I_pole + I_reg + X_out_ray` `r_sing` times at `ε ∈ Ioo 0 ε₀`!
    have hev_split : (fun t : ℝ => isingConstrainedSectorIntegral p (((1 - t : ℝ) : ℂ) * ζ)) =ᶠ[𝓝 ε]
        fun t : ℝ => I_pole t + (I_reg (t : ℂ) + X_out_ray (t : ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hε] with t ht
      rw [hsplit_eq t ht]; ring
    rw [hev_split.iteratedDeriv_eq r_sing]
    -- Find open ball `Metric.ball (ε : ℂ) δ_ε ⊆ Metric.ball 0 ρ_e` on which `L_C ≠ 0` over ALL compact `Set.univ ×ˢ Icc 0 r₁`!
    have hε_ρe : (ε : ℂ) ∈ Metric.ball (0 : ℂ) ρ_e := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hε.1.le]; exact hε.2.trans hε₀_lt_ρe
    let W_nz_open : Set (ℂ × (ZeroSumSphere p × ℝ)) :=
      (Metric.ball (0 : ℂ) ρ_e ×ˢ (Set.univ ×ˢ Metric.ball (0 : ℝ) ρ_r)) ∩
      (fun t : ℂ × (ZeroSumSphere p × ℝ) => isingMorseDenomC p j t.1 (t.2.2 : ℂ) t.2.1) ⁻¹' {z | z ≠ 0}
    have hL_open_c : ContinuousOn (fun t : ℂ × (ZeroSumSphere p × ℝ) =>
        isingMorseDenomC p j t.1 (t.2.2 : ℂ) t.2.1)
        (Metric.ball (0 : ℂ) ρ_e ×ˢ (Set.univ ×ˢ Metric.ball (0 : ℝ) ρ_r)) :=
      hL_comp (fun t : ℂ × (ZeroSumSphere p × ℝ) => t.1) (fun t => (t.2.2 : ℂ)) (fun t => t.2.1)
        continuousOn_fst (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).continuousOn
        (continuous_fst.comp continuous_snd).continuousOn
        fun t ht => ⟨ht.1, by rw [mem_ball_zero_iff, Complex.norm_real]; exact mem_ball_zero_iff.mp ht.2.2⟩
    have hWnz_isOpen : IsOpen W_nz_open :=
      hL_open_c.isOpen_inter_preimage
        (Metric.isOpen_ball.prod (isOpen_univ.prod Metric.isOpen_ball)) isOpen_ne
    have hcomp_pr : IsCompact ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) :=
      (isCompact_zeroSumSphere p).prod isCompact_Icc
    obtain ⟨U_ε, hUε_open, hε_Uε, O_ε, _, hK_Oε, hUO_ε⟩ :=
      compact_tube_open (p₀ := (ε : ℂ)) hWnz_isOpen hcomp_pr fun pr hpr =>
        ⟨⟨hε_ρe, trivial, by rw [mem_ball_zero_iff, Real.norm_of_nonneg hpr.2.1]; exact hpr.2.2.trans_lt hr₁_lt_ρr⟩,
          hL_m_ne ε ⟨hε.1, hε.2.trans_le hε₀_m⟩ pr.2 ⟨hpr.2.1, hpr.2.2.trans hr₁_le_m⟩ pr.1⟩
    have hUε_sub : ∀ z ∈ U_ε, ∀ pr ∈ (Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁,
        z ∈ Metric.ball (0 : ℂ) ρ_e ∧ isingMorseDenomC p j z (pr.2 : ℂ) pr.1 ≠ 0 := by
      intro z hz pr hpr
      have hmem : (z, pr) ∈ W_nz_open := hUO_ε ⟨hz, hK_Oε hpr⟩
      exact ⟨hmem.1.1, hmem.2⟩
    have hFpole_cont_Uε : ContinuousOn F_pole (U_ε ×ˢ (Set.univ ×ˢ Icc (0 : ℝ) r₁)) := by
      have hA_U : ContinuousOn (fun t : ℂ × (ZeroSumSphere p × ℝ) =>
          isingSaddleLocalAmp p j t.1 (t.2.2 : ℂ) t.2.1) (U_ε ×ˢ (Set.univ ×ˢ Icc (0 : ℝ) r₁)) :=
        hA_comp (fun t : ℂ × (ZeroSumSphere p × ℝ) => t.1) (fun t => (t.2.2 : ℂ)) (fun t => t.2.1)
          continuousOn_fst (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).continuousOn
          (continuous_fst.comp continuous_snd).continuousOn
          fun t ht => ⟨(hUε_sub t.1 ht.1 t.2 ht.2).1, hKpol_ball (t.2.2, t.2.1) ⟨ht.2.2, trivial⟩⟩
      have hL_U : ContinuousOn (fun t : ℂ × (ZeroSumSphere p × ℝ) =>
          isingMorseDenomC p j t.1 (t.2.2 : ℂ) t.2.1) (U_ε ×ˢ (Set.univ ×ˢ Icc (0 : ℝ) r₁)) :=
        hL_comp (fun t : ℂ × (ZeroSumSphere p × ℝ) => t.1) (fun t => (t.2.2 : ℂ)) (fun t => t.2.1)
          continuousOn_fst (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).continuousOn
          (continuous_fst.comp continuous_snd).continuousOn
          fun t ht => ⟨(hUε_sub t.1 ht.1 t.2 ht.2).1, hKpol_ball (t.2.2, t.2.1) ⟨ht.2.2, trivial⟩⟩
      exact ((hA_U.mul (hvand_cont.comp (continuous_fst.comp continuous_snd)).continuousOn).mul
        ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).continuousOn.pow _)).div
        hL_U fun t ht => (hUε_sub t.1 ht.1 t.2 ht.2).2
    have hFpole_hol_Uε : ∀ pr ∈ (Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁,
        DifferentiableOn ℂ (fun z => F_pole (z, pr)) U_ε := fun pr hpr => by
      have hsub : U_ε ⊆ Metric.ball (0 : ℂ) ρ_e := fun z hz => (hUε_sub z hz pr hpr).1
      have hr_b := hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩
      dsimp only [F_pole]
      exact ((((hAL_e (pr.2 : ℂ) hr_b pr.1).1.mono hsub).mul
          (differentiableOn_const (vandermondeSq p (fun k => pr.1.1.1 k) : ℂ))).mul
        (differentiableOn_const ((pr.2 : ℂ) ^ (2 * h + 1)))).div
        ((hAL_e (pr.2 : ℂ) hr_b pr.1).2.mono hsub)
        fun z hz => (hUε_sub z hz pr hpr).2
    -- Differentiability of `I_pole`, `I_reg`, `X_out_ray` at `ε` → `iteratedDeriv` is linear across `+`!
    have hfin_pr : μ_pol ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) ≠ ⊤ := by
      dsimp only [μ_pol]
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
    let I_poleC : ℂ → ℂ := fun z => ∫ pr in (Set.univ ×ˢ Icc (0 : ℝ) r₁), F_pole (z, pr) ∂μ_pol
    have hIpoleC_diff : DifferentiableOn ℂ I_poleC U_ε :=
      differentiableOn_setIntegral_of_compact_holomorphic
        (G := fun (pr : ZeroSumSphere p × ℝ) (z : ℂ) => F_pole (z, pr))
        hcomp_pr (MeasurableSet.univ.prod measurableSet_Icc) hfin_pr hUε_open
        (ContinuousOn.comp (g := F_pole) (f := fun t : (ZeroSumSphere p × ℝ) × ℂ => (t.2, t.1))
          hFpole_cont_Uε (continuousOn_snd.prodMk continuousOn_fst) fun t ht => ⟨ht.2, ht.1⟩)
        hFpole_hol_Uε
    have hI_add : iteratedDeriv r_sing (fun t : ℝ => I_pole t + (I_reg (t : ℂ) + X_out_ray (t : ℂ))) ε =
        iteratedDeriv r_sing I_pole ε + G_out ε := by
      have hU_int_open : IsOpen (U_ε ∩ (Metric.ball (0 : ℂ) ρ_e ∩ Metric.ball (0 : ℂ) r_out)) :=
        hUε_open.inter (Metric.isOpen_ball.inter Metric.isOpen_ball)
      have hε_int : (ε : ℂ) ∈ U_ε ∩ (Metric.ball (0 : ℂ) ρ_e ∩ Metric.ball (0 : ℂ) r_out) :=
        ⟨hε_Uε, hε_ρe, by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact hε.2.trans hε₀_lt_out⟩
      have hd1 : DifferentiableOn ℂ I_poleC (U_ε ∩ (Metric.ball (0 : ℂ) ρ_e ∩ Metric.ball (0 : ℂ) r_out)) :=
        hIpoleC_diff.mono Set.inter_subset_left
      have hd2 : DifferentiableOn ℂ I_reg (U_ε ∩ (Metric.ball (0 : ℂ) ρ_e ∩ Metric.ball (0 : ℂ) r_out)) :=
        hIreg_diff.mono (Set.inter_subset_right.trans Set.inter_subset_left)
      have hd3 : DifferentiableOn ℂ X_out_ray (U_ε ∩ (Metric.ball (0 : ℂ) ρ_e ∩ Metric.ball (0 : ℂ) r_out)) :=
        hXout_ray_diff.mono (Set.inter_subset_right.trans Set.inter_subset_right)
      have hlin : ∀ (f g : ℂ → ℂ), DifferentiableOn ℂ f (U_ε ∩ (Metric.ball (0 : ℂ) ρ_e ∩ Metric.ball (0 : ℂ) r_out)) →
          DifferentiableOn ℂ g (U_ε ∩ (Metric.ball (0 : ℂ) ρ_e ∩ Metric.ball (0 : ℂ) r_out)) →
          iteratedDeriv r_sing (fun z => f z + g z) (ε : ℂ) =
            iteratedDeriv r_sing f (ε : ℂ) + iteratedDeriv r_sing g (ε : ℂ) := fun f g hf hg => by
        exact iteratedDeriv_add
          ((hf.analyticOnNhd hU_int_open (ε : ℂ) hε_int).contDiffAt.of_le le_top)
          ((hg.analyticOnNhd hU_int_open (ε : ℂ) hε_int).contDiffAt.of_le le_top)
      dsimp only [G_out]
      have hd23 : DifferentiableOn ℂ (fun z => I_reg z + X_out_ray z)
          (U_ε ∩ (Metric.ball (0 : ℂ) ρ_e ∩ Metric.ball (0 : ℂ) r_out)) :=
        DifferentiableOn.fun_add hd2 hd3
      have hd123 : DifferentiableOn ℂ (fun z => I_poleC z + (I_reg z + X_out_ray z))
          (U_ε ∩ (Metric.ball (0 : ℂ) ρ_e ∩ Metric.ball (0 : ℂ) r_out)) :=
        DifferentiableOn.fun_add hd1 hd23
      rw [show (fun t : ℝ => I_pole t + (I_reg (t : ℂ) + X_out_ray (t : ℂ))) =
            fun t : ℝ => (fun z : ℂ => I_poleC z + (I_reg z + X_out_ray z)) (t : ℂ) from rfl,
        iteratedDeriv_comp_ofReal_eq hU_int_open hd123 r_sing ε hε_int,
        hlin I_poleC (fun z => I_reg z + X_out_ray z) hd1 hd23,
        hlin I_reg X_out_ray hd2 hd3,
        ← iteratedDeriv_comp_ofReal_eq hU_int_open hd1 r_sing ε hε_int,
        ← iteratedDeriv_comp_ofReal_eq hU_int_open hd2 r_sing ε hε_int,
        ← iteratedDeriv_comp_ofReal_eq hU_int_open hd3 r_sing ε hε_int]
    rw [hI_add]
    congr 1
    -- Apply `iteratedDeriv_real_integral_of_compact_holomorphic` on `I_pole`!
    rw [iteratedDeriv_real_integral_of_compact_holomorphic hcomp_pr
      (MeasurableSet.univ.prod measurableSet_Icc) hfin_pr hUε_open hFpole_cont_Uε hFpole_hol_Uε
      r_sing ε hε_Uε]
    -- Pointwise `iteratedDeriv_div_decomp` inside the integral!
    have hpt_deriv : ∀ pr ∈ (Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁,
        iteratedDeriv r_sing (fun z => F_pole (z, pr)) (ε : ℂ) =
          isingSaddleRadialPrefactor p *
            ((isingMorseAngularPrefactor p j pr.1 * (pr.2 : ℂ) ^ (2 * h + 1) + N_rem ε pr.2 pr.1) /
              isingMorseDenom p j ε pr.2 pr.1 ^ (h + 2)) + G_low ε pr.2 pr.1 := by
      intro pr hpr
      have hsub : U_ε ⊆ Metric.ball (0 : ℂ) ρ_e := fun z hz => (hUε_sub z hz pr hpr).1
      have hr_b := hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩
      have hA_pr_d : DifferentiableOn ℂ (fun z => isingSaddleLocalAmp p j z (pr.2 : ℂ) pr.1) U_ε :=
        (hAL_e (pr.2 : ℂ) hr_b pr.1).1.mono hsub
      have hL_pr_d : DifferentiableOn ℂ (fun z => isingMorseDenomC p j z (pr.2 : ℂ) pr.1) U_ε :=
        (hAL_e (pr.2 : ℂ) hr_b pr.1).2.mono hsub
      have hfactor_c : (fun z => F_pole (z, pr)) =
          fun z => ((vandermondeSq p (fun k => pr.1.1.1 k) : ℂ) * (pr.2 : ℂ) ^ (2 * h + 1)) *
            (isingSaddleLocalAmp p j z (pr.2 : ℂ) pr.1 / isingMorseDenomC p j z (pr.2 : ℂ) pr.1) := by
        ext z; dsimp only [F_pole]; ring
      rw [hfactor_c, iteratedDeriv_const_mul_field, hr_sing_eq,
        iteratedDeriv_div_decomp hUε_open hA_pr_d hL_pr_d (fun z hz => (hUε_sub z hz pr hpr).2)
          (h + 1) (ε : ℂ) hε_Uε]
      have hL_real : isingMorseDenomC p j (ε : ℂ) (pr.2 : ℂ) pr.1 = isingMorseDenom p j ε pr.2 pr.1 := rfl
      rw [hL_real, mul_add]
      congr 1
      · -- Leading term algebraic match!
        have hp_ne : (2 * (p : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hp.pos.ne')
        have hpref_eq : isingSaddleRadialPrefactor p =
            (-1 : ℂ) ^ (h + 1) * (2 * (p : ℂ)) ^ (h + 1) * ((h + 1).factorial : ℂ) := by
          unfold isingSaddleRadialPrefactor; dsimp only [h]
          rw [show (-2 * (p : ℂ)) = (-1 : ℂ) * (2 * (p : ℂ)) by ring, mul_pow]
        have hc0_eq := isingSaddleLocalAmp_at_zero hp hp5 j hα pr.1
        dsimp only [N_rem, F_lead]
        rw [hpref_eq, ← hc0_eq, show h + 1 + 1 = h + 2 by omega]
        field_simp [pow_ne_zero (h + 1) hp_ne]
        ring
    -- Convert back to iterated integral `∫ ω, ∫ r in 0..r₁, ...` via Fubini!
    have hrest_eq : μ_pol.restrict ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) = μ_pol := by
      dsimp only [μ_pol]
      rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
    rw [setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) hpt_deriv, hrest_eq]
    have hIcc_eq_Ioc : (volume : Measure ℝ).restrict (Icc (0 : ℝ) r₁) =
        (volume : Measure ℝ).restrict (Ioc (0 : ℝ) r₁) := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    have hint_pol : Integrable (fun pr : ZeroSumSphere p × ℝ =>
        isingSaddleRadialPrefactor p *
          ((isingMorseAngularPrefactor p j pr.1 * (pr.2 : ℂ) ^ (2 * h + 1) + N_rem ε pr.2 pr.1) /
            isingMorseDenom p j ε pr.2 pr.1 ^ (h + 2)) + G_low ε pr.2 pr.1) μ_pol := by
      dsimp only [μ_pol]; rw [hIcc_eq_Ioc]; exact hslice_int ε hε
    rw [MeasureTheory.integral_prod _ hint_pol]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le hr₁_pos.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
  -- Step 9: Assemble the complete bundle!
  refine ⟨ε₀, r₁, N_rem, G_low, G_out, C_R, C_N, C_low, M_out,
    hε₀_pos, hr₁_pos, hCR_nn, hCN_nn, hClow_nn, hMout_nn, hc0_int,
    fun ε hε r hr ω => hL_m_decomp ε ⟨hε.1, hε.2.trans_le hε₀_m⟩ r ⟨hr.1, hr.2.trans hr₁_le_m⟩ ω,
    fun ε hε r hr ω => hR_m_bd ε ⟨hε.1, hε.2.trans_le hε₀_m⟩ r ⟨hr.1, hr.2.trans hr₁_le_m⟩ ω,
    hN_bd, hGlow_bd, hGout_bd,
    fun ε hε r hr ω => hL_m_ne ε ⟨hε.1, hε.2.trans_le hε₀_m⟩ r ⟨hr.1, hr.2.trans hr₁_le_m⟩ ω,
    fun r_s hr_s => by
      obtain ⟨c_away, hc_away, haway⟩ := hL_m_away r_s ⟨hr_s.1, hr_s.2.trans_le hr₁_le_m⟩
      exact ⟨c_away, hc_away, fun ε hε r hr ω =>
        haway ε ⟨hε.1, hε.2.trans_le hε₀_m⟩ r ⟨hr.1, hr.2.trans hr₁_le_m⟩ ω⟩,
    hslice_int,
    fun ε hε => (hL0_m_int ε ⟨hε.1, hε.2.trans_le hε₀_m⟩).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc_right hr₁_le_m) le_rfl)),
    integral_isingMorseAngularPrefactor_eq hp_odd hp3 j,
    hXp_rep⟩

/-- **UNCONDITIONAL BRIDGE 2 — EXACT PRIME-SECTOR SADDLE BLOWUP (`bridge2_prime_sector_blowup_unconditional`):**
For EVERY odd prime `p ≥ 5` and EVERY primitive root `ζ = exp(2π i j / p)` (`p ∤ j`,
`α = 2π j / p ∈ (0, π / 2)`), the ACTUAL physical constrained `p`-particle Ising susceptibility
sector integral `isingConstrainedSectorIntegral p` blows up along the inward radial ray
`s = (1 - ε) ζ` with exact order `r_sing = (p^2 - 1) / 2` and strictly nonzero asymptotic limit
`L_p = (h! * isingSaddleAmplitude p j) / (-ζ)^r_sing` — with ZERO remaining analytic hypotheses! -/
public theorem bridge2_prime_sector_blowup_unconditional
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2)) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
    let h : ℕ := (p ^ 2 - 3) / 2
    let r_sing : ℕ := (p ^ 2 - 1) / 2
    0 < ‖((h.factorial : ℂ) * isingSaddleAmplitude p j) / (-ζ) ^ r_sing‖ ∧
    Tendsto (fun ε : ℝ =>
      (ε : ℂ) * iteratedDeriv r_sing (isingConstrainedSectorIntegral p) (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((h.factorial : ℂ) * isingSaddleAmplitude p j) / (-ζ) ^ r_sing)) := by
  intro ζ h r_sing
  set α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  have hc_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hα.1, Real.pi_pos], hα.2⟩
  have hc_lt1 : Real.cos α < 1 := by
    have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith only [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h1
  set C_min : ℝ := Real.cos α
  set C_max : ℝ := 1 + Real.cos α
  have hC0 : 0 < C_min := hc_pos
  have hC_lt : C_min < C_max := by dsimp [C_min, C_max]; linarith
  have hC2 : C_max < 2 := by dsimp [C_max]; linarith only [hc_lt1]
  have hray_col := (unitCircle_firstQuadrant_mem_collar (C_min := C_min) (C_max := C_max) (E₀ := 1)
    one_pos hα.1 hα.2 (by dsimp [C_min]; linarith only [hc_pos])
    (by dsimp [C_max]; linarith only [hc_lt1])).2
  obtain ⟨ε_ray, hεray_pos, hray_U⟩ := hray_col
  obtain ⟨ε₀, r₁, N_rem, G_low, G_out, C_R, C_N, C_low, M_out,
      hε₀_pos, hr₁_pos, hCR_nn, hCN_nn, hClow_nn, hMout_nn, hc0_int,
      hL_decomp, hR_bd, hN_bd, hGlow_bd, hGout_bd, hL_ne, hL_away,
      hslice_int, hL0_int, hMehta, hXp_rep⟩ :=
    bridge2_prime_sector_morse_bundle_unconditional hp hp5 j hj hα
  set ε₁ : ℝ := min ε₀ ε_ray
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos hεray_pos
  have hε₁_le0 : ε₁ ≤ ε₀ := min_le_left _ _
  have hε₁_leray : ε₁ ≤ ε_ray := min_le_right _ _
  have hXp_diff : DifferentiableOn ℂ (isingConstrainedSectorIntegral p) (isingCollarOpen C_min C_max 1) :=
    isingConstrainedSectorIntegral_differentiableOn_collar (by omega) hC0
  exact IsingEndToEnd.nonlinear_morse_saddle_blowup hp hp5 j hj
    (isingCollarOpen_isOpen C_min C_max 1) hXp_diff hε₁_pos hr₁_pos
    (fun ε hε => hray_U ε ⟨hε.1, hε.2.trans_le hε₁_leray⟩)
    hCR_nn hCN_nn hClow_nn hMout_nn hc0_int
    (fun ε hε => hL_decomp ε ⟨hε.1, hε.2.trans_le hε₁_le0⟩)
    (fun ε hε => hR_bd ε ⟨hε.1, hε.2.trans_le hε₁_le0⟩)
    (fun ε hε => hN_bd ε ⟨hε.1, hε.2.trans_le hε₁_le0⟩)
    (fun ε hε => hGlow_bd ε ⟨hε.1, hε.2.trans_le hε₁_le0⟩)
    (fun ε hε => hGout_bd ε ⟨hε.1, hε.2.trans_le hε₁_le0⟩)
    (fun ε hε => hL_ne ε ⟨hε.1, hε.2.trans_le hε₁_le0⟩)
    (fun r_s hr_s => by
      obtain ⟨c_away, hc_away, haway⟩ := hL_away r_s hr_s
      exact ⟨c_away, hc_away, fun ε hε => haway ε ⟨hε.1, hε.2.trans_le hε₁_le0⟩⟩)
    (fun ε hε => hslice_int ε ⟨hε.1, hε.2.trans_le hε₁_le0⟩)
    (fun ε hε => hL0_int ε ⟨hε.1, hε.2.trans_le hε₁_le0⟩)
    hMehta
    (fun ε hε => hXp_rep ε ⟨hε.1, hε.2.trans_le hε₁_le0⟩)

end UnconditionalBridge2

/-! ## Section 5: Unified Unconditional Capstone (All 3 Bridges Discharged) & Concrete Witnesses -/

section UnifiedCapstoneAndWitnesses

/-- The physical Ising prefactor `isingPrefactorAt s = (1 - s^4)^(1/4) / s` is holomorphic on the
entire open first quadrant `{s : ℂ | 0 < s.re ∧ 0 < s.im}` (including the entire closed collar
`isingCollarBar C_min C_max E₀` and its boundary arc on `|s| = 1`, avoiding the pole at `s = 0`). -/
lemma isingPrefactorAt_firstQuadrant_differentiableOn :
    DifferentiableOn ℂ isingPrefactorAt {s : ℂ | 0 < s.re ∧ 0 < s.im} := by
  unfold isingPrefactorAt
  have hs_ne : ∀ s ∈ {s : ℂ | 0 < s.re ∧ 0 < s.im}, s ≠ 0 := fun s hs h0 => by
    rw [h0] at hs; simp at hs
  have hslit4 : ∀ s ∈ {s : ℂ | 0 < s.re ∧ 0 < s.im}, 1 - s ^ 4 ∈ Complex.slitPlane := by
    intro s hs
    have hre4 : (1 - s ^ 4).re = 1 - ((s.re ^ 2 - s.im ^ 2) ^ 2 - 4 * s.re ^ 2 * s.im ^ 2) := by
      simp only [Complex.sub_re, Complex.one_re, pow_succ, pow_zero, one_mul,
        Complex.mul_re, Complex.mul_im]
      ring
    have him4 : (1 - s ^ 4).im = -(4 * s.re * s.im * (s.re ^ 2 - s.im ^ 2)) := by
      simp only [Complex.sub_im, Complex.one_im, pow_succ, pow_zero, one_mul,
        Complex.mul_re, Complex.mul_im]
      ring
    by_cases him : (1 - s ^ 4).im = 0
    · left
      rw [him4, neg_eq_zero] at him
      have hxy : 0 < 4 * s.re * s.im := by nlinarith only [hs.1, hs.2]
      have hsq : s.re ^ 2 - s.im ^ 2 = 0 := (mul_eq_zero.mp him).resolve_left hxy.ne'
      rw [hre4, hsq]
      have hprod : 0 < s.re ^ 2 * s.im ^ 2 := mul_pos (sq_pos_of_pos hs.1) (sq_pos_of_pos hs.2)
      nlinarith only [hprod]
    · exact Or.inr him
  exact (((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 4)).cpow_const hslit4).div
    differentiableOn_id hs_ne

/-- Uniform `C^k` continuity and bounds for the actual physical Ising prefactor `isingPrefactorAt`
on EVERY compact first-quadrant collar `isingCollarBar C_min C_max E₀`. -/
lemma isingPrefactorAt_collar_Ck_bounds {C_min C_max E₀ : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2) (hE₀ : 0 < E₀) (k : ℕ) :
    DifferentiableOn ℂ isingPrefactorAt (isingCollarOpen C_min C_max E₀) ∧
    ∃ M_b ≥ 0,
      (∀ r ≤ k, ContinuousOn (iteratedDeriv r isingPrefactorAt) (isingCollarBar C_min C_max E₀)) ∧
      (∀ r ≤ k, ∀ s ∈ isingCollarBar C_min C_max E₀, ‖iteratedDeriv r isingPrefactorAt s‖ ≤ M_b) := by
  let Q₁ : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im}
  have hQ₁_open : IsOpen Q₁ :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hbar_sub : isingCollarBar C_min C_max E₀ ⊆ Q₁ := fun s hs => ⟨hs.1, hs.2.1⟩
  have hopen_sub : isingCollarOpen C_min C_max E₀ ⊆ Q₁ := fun s hs => ⟨hs.1, hs.2.1⟩
  have hdiff_Q₁ : DifferentiableOn ℂ isingPrefactorAt Q₁ :=
    isingPrefactorAt_firstQuadrant_differentiableOn
  have hiter_cont : ∀ r : ℕ, ContinuousOn (iteratedDeriv r isingPrefactorAt)
      (isingCollarBar C_min C_max E₀) := fun r =>
    (differentiableOn_iteratedDeriv_of_isOpen hQ₁_open hdiff_Q₁ r).continuousOn.mono hbar_sub
  have hcomp_bar : IsCompact (isingCollarBar C_min C_max E₀) :=
    isingCollarBar_isCompact hC0 hC_le hC2 hE₀.le
  have hex_B : ∀ r ∈ Finset.range (k + 1), ∃ B ≥ 0,
      ∀ s ∈ isingCollarBar C_min C_max E₀, ‖iteratedDeriv r isingPrefactorAt s‖ ≤ B := by
    intro r _
    obtain ⟨B_raw, hB_raw⟩ := hcomp_bar.exists_bound_of_continuousOn (hiter_cont r)
    exact ⟨max B_raw 0, le_max_right _ _, fun s hs => (hB_raw s hs).trans (le_max_left _ _)⟩
  choose B_fn hB_nn hB_bd using hex_B
  set M_b : ℝ := ∑ r ∈ Finset.range (k + 1), if hr : r ∈ Finset.range (k + 1) then B_fn r hr else 0
  refine ⟨hdiff_Q₁.mono hopen_sub, M_b,
    Finset.sum_nonneg fun r hr => by simp only [hr, ↓reduceDIte]; exact hB_nn r hr,
    fun r _ => hiter_cont r, fun r hr s hs => ?_⟩
  have hrm : r ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
  refine (hB_bd r hrm s hs).trans ?_
  have hle := Finset.single_le_sum
    (f := fun i => if hi : i ∈ Finset.range (k + 1) then B_fn i hi else 0)
    (fun i hi => by simp only [hi, ↓reduceDIte]; exact hB_nn i hi) hrm
  simpa only [hrm, ↓reduceDIte] using hle

/-- **Unconditional Graded Finite-Sector Holomorphicity on Open Subarcs (Bridge 3 → `hfin_hol`):**
For EVERY `k : ℕ`, EVERY collar `0 < C_min < C_max < 2`, `E₀ > 0`, constructs a nonempty open
subarc `Ioo a_k b_k ⊆ Ioo (arccos(C_max/2)) (arccos(C_min/2))`, an open neighborhood `V_k` of
the unit-circle arc `exp(i Ioo a_k b_k)`, and a holomorphic function `L_k` on `V_k` agreeing with
the finite odd-sector sum `∑_{1 ≤ n < 2k+5, n odd} isingConstrainedSectorIntegral n` on
`isingCollarOpen C_min C_max E₀ ∩ V_k` — 100% unconditionally from Bridge 3! -/
lemma graded_finite_sectors_holomorphic_on_subarcs {C_min C_max : ℝ}
    (hC0 : 0 < C_min) (hClt : C_min < C_max) (hC2 : C_max < 2) (k : ℕ) {E₀ : ℝ} (_hE₀ : 0 < E₀) :
    let θ₁ : ℝ := Real.arccos (C_max / 2)
    let θ₂ : ℝ := Real.arccos (C_min / 2)
    ∃ a_k b_k : ℝ, a_k < b_k ∧ Ioo a_k b_k ⊆ Ioo θ₁ θ₂ ∧
      ∃ (V_k : Set ℂ) (L_k : ℂ → ℂ),
        IsOpen V_k ∧ (∀ θ ∈ Ioo a_k b_k, Complex.exp (Complex.I * (θ : ℂ)) ∈ V_k) ∧
        DifferentiableOn ℂ L_k V_k ∧
        ∀ s ∈ isingCollarOpen C_min C_max E₀ ∩ V_k,
          (∑ n ∈ (Finset.Ico 1 (2 * k + 5)).filter Odd, isingConstrainedSectorIntegral n s) = L_k s := by
  classical
  intro θ₁ θ₂
  have hθ1_pos : 0 < θ₁ := Real.arccos_pos.mpr (by linarith)
  have hθ2_lt_pi2 : θ₂ < Real.pi / 2 := by
    dsimp only [θ₂]
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith)
  have hθ_lt : θ₁ < θ₂ := Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  have hθ2_le_2pi : θ₂ ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  obtain ⟨p, hp, hp_ge, j, hj, hθp⟩ :=
    dense_primitive_prime_roots_on_arc hθ1_pos.le hθ_lt hθ2_le_2pi (2 * k + 6)
  have h2k5_lt_p : 2 * k + 5 < p := by
    have h1 : 2 * k + 6 ≤ p := (le_max_right 5 (2 * k + 6)).trans hp_ge
    omega
  set α_p : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  set ζ_p : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
  have hα_p : α_p ∈ Ioo 0 (Real.pi / 2) := ⟨hθ1_pos.trans hθp.1, hθp.2.trans hθ2_lt_pi2⟩
  let S_k : Finset ℕ := (Finset.Ico 1 (2 * k + 5)).filter Odd
  have hex : ∀ n : ℕ, ∃ (V_n : Set ℂ) (G_n : (Fin (n - 1) → ℝ) → ℂ → ℂ),
      n ∈ S_k →
        IsOpen V_n ∧ ζ_p ∈ V_n ∧
        ContinuousOn (Function.uncurry G_n) (angleCube (n - 1) ×ˢ V_n) ∧
        (∀ w ∈ angleCube (n - 1), DifferentiableOn ℂ (G_n w) V_n) ∧
        (∀ s ∈ Metric.ball (0 : ℂ) 1 ∩ V_n,
          isingConstrainedSectorIntegral n s = ∫ w in angleCube (n - 1), G_n w s) := by
    intro n
    by_cases hn : n ∈ S_k
    · have hmem := Finset.mem_filter.mp hn
      have hnp : n < p := lt_trans (Finset.mem_Ico.mp hmem.1).2 h2k5_lt_p
      obtain ⟨V_n, G_n, h1, h2, h3, h4, h5⟩ :=
        bridge3_lower_sector_homotopy_data hp hmem.2 hnp j hj hα_p
      exact ⟨V_n, G_n, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨Set.univ, fun _ _ => 0, fun h => False.elim (hn h)⟩
  choose V_n G_n hVG using hex
  let V_k : Set ℂ := ⋂ n ∈ S_k, V_n n
  let L_k : ℂ → ℂ := fun s => ∑ n ∈ S_k, ∫ w in angleCube (n - 1), G_n n w s
  have hVk_open : IsOpen V_k := isOpen_biInter_finset fun n hn => (hVG n hn).1
  have hζp_Vk : ζ_p ∈ V_k := Set.mem_iInter₂.mpr fun n hn => (hVG n hn).2.1
  have hLk_diff : DifferentiableOn ℂ L_k V_k := by
    refine DifferentiableOn.fun_sum fun n hn => ?_
    obtain ⟨hVn_open, _, hG_cont, hG_hol, _⟩ := hVG n hn
    have hcube_comp : IsCompact (angleCube (n - 1)) := isCompact_univ_pi fun _ => isCompact_Icc
    have hdiff_n : DifferentiableOn ℂ (fun s => ∫ w in angleCube (n - 1), G_n n w s) (V_n n) :=
      differentiableOn_setIntegral_of_compact_holomorphic hcube_comp (measurableSet_angleCube _)
        hcube_comp.measure_lt_top.ne hVn_open hG_cont hG_hol
    exact hdiff_n.mono fun s hs => Set.mem_iInter₂.mp hs n hn
  have hLk_eq : ∀ s ∈ isingCollarOpen C_min C_max E₀ ∩ V_k,
      (∑ n ∈ S_k, isingConstrainedSectorIntegral n s) = L_k s := by
    intro s hs
    refine Finset.sum_congr rfl fun n hn => ?_
    have hs_ball : s ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hs.1.2.2.1
    have hs_Vn : s ∈ V_n n := Set.mem_iInter₂.mp hs.2 n hn
    exact (hVG n hn).2.2.2.2 s ⟨hs_ball, hs_Vn⟩
  -- Open neighborhood of `α_p` in `Ioo θ₁ θ₂` mapped into `V_k` by `θ ↦ exp(i θ)`!
  have harc_cont : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hW_open : IsOpen ((fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) ⁻¹' V_k ∩ Ioo θ₁ θ₂) :=
    (hVk_open.preimage harc_cont).inter isOpen_Ioo
  have hαp_W : α_p ∈ (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) ⁻¹' V_k ∩ Ioo θ₁ θ₂ := by
    refine ⟨?_, hθp⟩
    have hζ_eq : Complex.exp (Complex.I * (α_p : ℂ)) = ζ_p := by
      dsimp only [α_p, ζ_p]; push_cast; ring_nf
    simpa only [Set.mem_preimage, hζ_eq] using hζp_Vk
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open α_p hαp_W
  refine ⟨α_p - δ / 2, α_p + δ / 2, by linarith, ?_, V_k, L_k, hVk_open, ?_, hLk_diff, hLk_eq⟩
  · intro θ hθ
    exact (hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2])).2
  · intro θ hθ
    exact (hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2])).1

/-- **UNIFIED END-TO-END ISING SUSCEPTIBILITY NATURAL BOUNDARY & DIFFERENTIAL TRANSCENDENCE
THEOREM (100% UNCONDITIONAL — ALL THREE ANALYTIC BRIDGES DISCHARGED!):**

Wires ALL THREE unconditionally proved analytic bridges into one unified top-level capstone:
- **Bridge 1** (`prop21_physical_derive_eq4_and_eq5` + `prop21_physical_tail_Ck_extension`):
  exact Hadamard bordered-determinant + Gaussian-Vandermonde `C^k` continuation of the physical
  odd-sector lattice-sum tail `∑'_{n ≥ m odd} isingPrefactorAt s * ∑'_q isingLatticeSiteIntegral n q s`;
- **Bridge 2** (`prime_sector_homotopy_split_unconditional` + `bridge2_prime_sector_morse_bundle_unconditional`
  + `bridge2_prime_sector_blowup_unconditional`):
  100% unconditional 4-region torus homotopy, exact `±α` even involution, polar Mehta-Hermite
  decomposition, zero-combinatorics iterated quotient derivative bounds, and order-`(p^2 - 1)/2`
  logarithmic saddle blowup of the actual constrained `p`-particle integral
  `isingConstrainedSectorIntegral p` for EVERY odd prime `p ≥ 5`;
- **Bridge 3** (`bridge3_lower_sectors_holomorphic_unconditional` +
  `graded_finite_sectors_holomorphic_on_subarcs`):
  100% unconditional Piola-identity torus homotopy holomorphicity for all lower odd sectors `1 ≤ n < p`
  and graded finite-sector open subarcs;

taking ONLY a holomorphic susceptibility `X` on the open unit disk satisfying the physical
odd-sector expansion on first-quadrant collars (`hX_phys`), and proving unconditionally:
- **(I)** Cyclotomic odd-sector non-collision for all primes `p` and odd `n < p`;
- **(II)** Exact order-`(p^2 - 1)/2` prime-sector blowup `ε * X^{(r_p)}((1 - ε) ζ_p) → L_p ≠ 0`
  at EVERY primitive prime root `ζ_p = exp(2π i j / p)` (`p ≥ 5` prime, `p ∤ j`) on the open arc
  `Ioo (arccos(C_max/2)) (arccos(C_min/2))`;
- **(III)** Natural boundary across the entire open arc `Ioo (arccos(C_max/2)) (arccos(C_min/2))`
  (no holomorphic continuation across ANY point `exp(i θ)` on the arc);
- **(IV)** Full nonlinear differential transcendence of `X` over `ℂ[s]` (no nonzero differential
  polynomial `P ∈ MvPolynomial (Option ℕ) ℂ` of ANY order or degree vanishes identically on the disk). -/
public theorem ising_susceptibility_natural_boundary_and_dtrans_unconditional
    {X : ℂ → ℂ} {C_min C_max : ℝ}
    (hC0 : 0 < C_min) (hClt : C_min < C_max) (hC2 : C_max < 2)
    (hX_disk : DifferentiableOn ℂ X (Metric.ball (0 : ℂ) 1))
    -- Physical odd-sector susceptibility expansion on first-quadrant collars (zero analytic bridges!):
    (hX_phys : ∀ (m : ℕ), Odd m → ∀ E₀ > 0, ∀ s ∈ isingCollarOpen C_min C_max E₀,
      X s = (∑ n ∈ (Finset.Ico 1 m).filter Odd, isingConstrainedSectorIntegral n s) +
        ∑' n : {n : ℕ // m ≤ n ∧ Odd n},
          isingPrefactorAt s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q s) :
    let θ₁ : ℝ := Real.arccos (C_max / 2)
    let θ₂ : ℝ := Real.arccos (C_min / 2)
    -- (I) Cyclotomic odd-sector non-collision for all primes `p` and odd `n < p`:
    (∀ p : ℕ, Nat.Prime p → ∀ n, Odd n → n < p → ∀ j k m : ℤ, ¬ ((p : ℤ) ∣ j) →
      Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) + Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) ≠
        2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ))) ∧
    -- (II) Exact non-zero prime-sector blowup of `X` at every primitive prime root on `Ioo θ₁ θ₂`:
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
  have hθ1_pos : 0 < θ₁ := Real.arccos_pos.mpr (by linarith)
  have hθ2_lt_pi2 : θ₂ < Real.pi / 2 := by
    dsimp only [θ₂]
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith)
  have hθ1_nn : 0 ≤ θ₁ := hθ1_pos.le
  have hθ2_le_2pi : θ₂ ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  -- (I) Cyclotomic odd-sector non-collision from `IsingTorsion`:
  have hI : ∀ p : ℕ, Nat.Prime p → ∀ n, Odd n → n < p → ∀ j k m : ℤ, ¬ ((p : ℤ) ∣ j) →
      Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) + Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) ≠
        2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) := fun p hp n hn hnp j k m hj =>
    no_all_equal_stationary_pole_lt_prime hp hn hnp j hj k m
  -- (II) Exact prime-sector blowup of `X` at EVERY primitive prime root on `Ioo θ₁ θ₂`
  --      (combining Unconditional Bridge 1 + Unconditional Bridge 2 + Unconditional Bridge 3!):
  have hII : ∀ (p : ℕ), Nat.Prime p → 5 ≤ p → ∀ (j : ℤ), ¬ ((p : ℤ) ∣ j) →
      2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo θ₁ θ₂ →
      let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
      let L_p : ℂ := ((((p ^ 2 - 3) / 2).factorial : ℂ) * isingSaddleAmplitude p j) /
        (-ζ) ^ ((p ^ 2 - 1) / 2)
      0 < ‖L_p‖ ∧
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 L_p) := by
    intro p hp hp5 j hj hφ_arc ζ L_p
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hα_p : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2) :=
      ⟨hθ1_pos.trans hφ_arc.1, hφ_arc.2.trans hθ2_lt_pi2⟩
    -- Unconditional Bridge 1 (Prop. 2.1 tail `C^{r_p}` estimates on collar `E₀`):
    obtain ⟨E₀, hE₀_pos, F_ext, B₁, hB₁, c_γ, hcγ, C_many, hCmany, C_few, hCfew,
        hF_eq_phys, hF_diff, hF_cont, hF_eq4, hF_eq5⟩ :=
      prop21_physical_derive_eq4_and_eq5 hC0 hC_le hC2 ((p ^ 2 - 1) / 2)
    obtain ⟨hb_open, M_b, hMb, hb_cont, hb_bd⟩ :=
      isingPrefactorAt_collar_Ck_bounds hC0 hC_le hC2 hE₀_pos ((p ^ 2 - 1) / 2)
    -- Unconditional Bridge 3 (lower odd sectors `1 ≤ n < p` holomorphic at `ζ`):
    obtain ⟨_, hL_diff, _, _, _, _, _, _, hT_low_all⟩ :=
      bridge3_lower_sectors_holomorphic_unconditional hp j hj hα_p hC0 (C_max := C_max) (E₀ := E₀)
    obtain ⟨T_low, hL_eq_T, hL_cont⟩ := hT_low_all ((p ^ 2 - 1) / 2)
    -- Unconditional Bridge 2 (actual physical `p`-sector blowup):
    have hXp_blow := bridge2_prime_sector_blowup_unconditional hp hp5 j hj hα_p
    have hXp_diff : DifferentiableOn ℂ (isingConstrainedSectorIntegral p) (isingCollarOpen C_min C_max E₀) :=
      isingConstrainedSectorIntegral_differentiableOn_collar (by omega) hC0
    -- Collar ray membership:
    have hζ_eq_real : Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)) = ζ := by
      dsimp only [ζ]; push_cast; ring_nf
    obtain ⟨hζ_bar_r, ε_ray, hε_ray, hray_U_r⟩ :=
      firstQuadrant_ray_mem_collarOpen hC0 hC_le hC2 hE₀_pos hφ_arc
    have hζ_bar : ζ ∈ isingCollarBar C_min C_max E₀ := by rwa [← hζ_eq_real]
    have hray_U : ∀ ε ∈ Ioo (0 : ℝ) ε_ray, (((1 - ε : ℝ) : ℂ) * ζ) ∈ isingCollarOpen C_min C_max E₀ :=
      fun ε hε => by rw [← hζ_eq_real]; exact hray_U_r ε hε
    -- Invoke `ising_prop21_prime_saddle_non_cancellation_capstone`:
    let F_odd : ℕ → (ℤ × ℤ) → ℂ → ℂ := fun n q s => if Odd n then F_ext n q s else 0
    have hiter0 : ∀ (r : ℕ) (z : ℂ), iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) z = 0 := fun r z => by
      induction r generalizing z with
      | zero => simp
      | succ r ih =>
        rw [iteratedDeriv_succ, show iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) = 0 by ext u; exact ih u]
        simp
    have hcap := ising_prop21_prime_saddle_non_cancellation_capstone hp hp5 j hj
      (isingCollarOpen_isOpen C_min C_max E₀) (isingCollarOpen_subset_bar C_min C_max E₀)
      hε_ray hMb hb_open hb_cont hb_bd hB₁ hcγ hCmany hCfew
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
    -- Identify `X` with `X_cap` on `isingCollarOpen C_min C_max E₀` via `hX_phys (p + 2)`:
    let X_cap : ℂ → ℂ := fun s =>
      (∑ n ∈ (Finset.Ico 1 p).filter Odd, isingConstrainedSectorIntegral n s) +
        isingConstrainedSectorIntegral p s +
        ∑' n : {n : ℕ // p + 2 ≤ n ∧ Odd n}, isingPrefactorAt s * ∑' q : ℤ × ℤ, F_odd n.1 q s
    have hS_split : (Finset.Ico 1 (p + 2)).filter Odd = insert p ((Finset.Ico 1 p).filter Odd) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, hlt⟩, hn⟩
        by_cases hnp : n = p
        · exact Or.inl hnp
        · right
          have hne_p1 : n ≠ p + 1 := by
            intro heq; subst heq
            obtain ⟨k, hk⟩ := hp_odd
            obtain ⟨m, hm⟩ := hn
            omega
          exact ⟨⟨h1, by omega⟩, hn⟩
      · rintro (rfl | ⟨⟨h1, hlt⟩, hn⟩)
        · exact ⟨⟨by omega, by omega⟩, hp_odd⟩
        · exact ⟨⟨h1, by omega⟩, hn⟩
    have hp_not_mem : p ∉ (Finset.Ico 1 p).filter Odd := by
      simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    have hX_eq_cap : ∀ s ∈ isingCollarOpen C_min C_max E₀, X s = X_cap s := by
      intro s hs
      rw [hX_phys (p + 2) (hp_odd.add_even even_two) E₀ hE₀_pos s hs, hS_split,
        Finset.sum_insert hp_not_mem]
      dsimp only [X_cap]
      rw [add_comm (isingConstrainedSectorIntegral p s)]
      congr 1
      refine tsum_congr fun n => ?_
      congr 1
      refine tsum_congr fun q => ?_
      simp only [F_odd, n.2.2, ↓reduceIte]
      exact (hF_eq_phys n.1 q s hs).symm
    refine ⟨hcap.1, hcap.2.1.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε_ray] with ε hε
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
      by_contra hlt; push Not at hlt
      have h1 : (a + min b 0) / 2 ∈ Ioo a b :=
        ⟨by linarith [lt_min hab hlt], by linarith [min_le_left b 0]⟩
      have h2 := hsub h1
      have : (a + min b 0) / 2 < 0 := by linarith [min_le_right b 0]
      linarith [h2.1, hθ1_nn]
    have hb2pi : b ≤ 2 * Real.pi := by
      by_contra hgt; push Not at hgt
      have h1 : (max a (2 * Real.pi) + b) / 2 ∈ Ioo a b :=
        ⟨by linarith [le_max_left a (2 * Real.pi), max_lt hab hgt], by linarith [max_lt hab hgt]⟩
      have h2 := hsub h1
      have : 2 * Real.pi < (max a (2 * Real.pi) + b) / 2 := by linarith [le_max_right a (2 * Real.pi)]
      linarith [h2.2, hθ2_le_2pi]
    obtain ⟨p, hp, hp_ge, j, hj, hφ_ab⟩ := dense_primitive_prime_roots_on_arc ha0 hab hb2pi P₀
    have hp5 : 5 ≤ p := (le_max_left 5 P₀).trans hp_ge
    obtain ⟨hLp_pos, hlim⟩ := hII p hp hp5 j hj (hsub hφ_ab)
    exact ⟨p, hp, hp_ge, j, hj, hφ_ab, _, norm_pos_iff.mp hLp_pos, hlim⟩
  -- (III) Natural boundary across `Ioo θ₁ θ₂`:
  have hIII := natural_boundary_of_dense_prime_blowups hdense_blow
  -- (IV) Graded `C^k` boundary extension on nonempty subarcs (Bridge 1 + Bridge 3) → differential transcendence!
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
    obtain ⟨hb_open, M_b, hMb, hb_cont, hb_bd⟩ :=
      isingPrefactorAt_collar_Ck_bounds hC0 hC_le hC2 hE₀_pos k
    obtain ⟨T, hT_cont, hT_eq⟩ := htail_ext hMb hb_open hb_cont hb_bd
    obtain ⟨a_k, b_k, hab_k, hsub_k, V_k, L_k, hVk_open, hVk_arc, hLk_diff, hLk_eq_fin⟩ :=
      graded_finite_sectors_holomorphic_on_subarcs hC0 hClt hC2 k hE₀_pos
    have hX_eq_Lk : ∀ s ∈ isingCollarOpen C_min C_max E₀ ∩ V_k,
        X s = L_k s + ∑' n : {n : ℕ // 2 * k + 5 ≤ n ∧ Odd n},
          isingPrefactorAt s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q s := fun s hs => by
      rw [hX_phys (2 * k + 5) ⟨k + 2, by omega⟩ E₀ hE₀_pos s hs.1, hLk_eq_fin s hs]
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
      have hθ_pos : 0 < θ := hθ1_pos.trans hθ_collar.1
      have hθ_lt_pi2 : θ < Real.pi / 2 := hθ_collar.2.trans hθ2_lt_pi2
      have hζ_re_pos : 0 < ζ.re := by
        dsimp only [ζ]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_pi2⟩
      have hζ_im_pos : 0 < ζ.im := by
        dsimp only [ζ]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
        exact Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
      have hζ_norm : ‖ζ‖ = 1 := by
        dsimp only [ζ]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
      have hinv : ζ⁻¹ = starRingEnd ℂ ζ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ_norm]; simp
      have hζ_sum_re : (ζ + ζ⁻¹).re ∈ Ioo C_min C_max := by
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
        have hs1 : ‖s‖ < 1 := mem_ball_zero_iff.mp hs.2
        have hre_pos : 0 < s.re := hs.1.1.1.1.2
        have him_pos : 0 < s.im := hs.1.1.1.2
        have hnsq_pos : 0 < Complex.normSq s :=
          Complex.normSq_pos.mpr (by intro h0; rw [h0] at hre_pos; simp at hre_pos)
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
            ∑' n : {n : ℕ // 2 * k + 5 ≤ n ∧ Odd n},
              isingPrefactorAt z * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q z := by
          filter_upwards [((isingCollarOpen_isOpen C_min C_max E₀).inter hVk_open).mem_nhds hs_both] with z hz
          exact hX_eq_Lk z hz
        rw [hev.iteratedDeriv_eq j.1]
        have hTail_diff : DifferentiableOn ℂ (fun z =>
            ∑' n : {n : ℕ // 2 * k + 5 ≤ n ∧ Odd n},
              isingPrefactorAt z * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q z)
            (isingCollarOpen C_min C_max E₀ ∩ V_k) := by
          have hsub_fn : ∀ z ∈ isingCollarOpen C_min C_max E₀ ∩ V_k,
              (∑' n : {n : ℕ // 2 * k + 5 ≤ n ∧ Odd n},
                isingPrefactorAt z * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q z) =
              X z - L_k z := fun z hz => by linear_combination -(hX_eq_Lk z hz)
          exact ((hX_disk.mono fun (z : ℂ) (hz : z ∈ isingCollarOpen C_min C_max E₀ ∩ V_k) =>
              mem_ball_zero_iff.mpr hz.1.2.2.1).sub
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

/-- **Concrete Normalization Witness (Exact 1-Particle Ising Susceptibility `χ^(1)(s)`):**
Proves that our constrained sector integral `isingConstrainedSectorIntegral 1` reproduces the
exact textbook 1-particle 2D isotropic square-lattice Ising susceptibility
`χ^(1)(s) = (1 - s^4)^(1/4) / (1 - s)^2` on `(0, 1)` to the exact factor of `1`! -/
public theorem witness_sector1_exact_formula {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    isingConstrainedSectorIntegral 1 (s : ℂ) =
      (1 - (s : ℂ) ^ 4) ^ ((1 : ℂ) / 4) / (1 - (s : ℂ)) ^ 2 := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
  have h1ms_ne : (1 - (s : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hs.2).ne'
  have hcube0 : angleCube (1 - 1) = (Set.univ : Set (Fin 0 → ℝ)) := by
    ext w; simp [angleCube]
  have hvol0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp,
      MeasureTheory.volume_pi, Measure.pi_pi]
    simp
  have hconst : ∀ w : Fin 0 → ℝ,
      isingConstrainedIntegrand 1 (s : ℂ) (fun a => (w a : ℂ)) =
        isingPrefactorAt (s : ℂ) *
          (Complex.cosh (isingGamma ((s : ℂ) + (s : ℂ)⁻¹ - 1) / 2) /
            Complex.sinh (isingGamma ((s : ℂ) + (s : ℂ)⁻¹ - 1) / 2)) *
          (Complex.sinh (isingGamma ((s : ℂ) + (s : ℂ)⁻¹ - 1)))⁻¹ := by
    intro w
    unfold isingConstrainedIntegrand
    have hZ0 : liftTorusC 1 (fun a => (w a : ℂ)) 0 = 0 := by
      unfold liftTorusC; simp
    have hΓ0 : isingDisp (s : ℂ) (liftTorusC 1 (fun a => (w a : ℂ)) 0) =
        isingGamma ((s : ℂ) + (s : ℂ)⁻¹ - 1) := by
      rw [hZ0]; unfold isingDisp; simp
    have hempty : Finset.univ.filter (fun p : Fin 1 × Fin 1 => p.1 < p.2) = ∅ := by
      ext ⟨a, b⟩; fin_cases a; fin_cases b; simp
    simp only [Nat.factorial_one, Nat.cast_one, div_one, Nat.sub_self, Nat.cast_zero, neg_zero,
      zpow_zero, mul_one, Fin.sum_univ_one, Fin.prod_univ_one, hΓ0, hempty, Finset.prod_empty]
  unfold isingConstrainedSectorIntegral
  rw [hcube0, setIntegral_congr_fun MeasurableSet.univ fun w _ => hconst w,
    setIntegral_const, Measure.real_def, hvol0, ENNReal.toReal_one, one_smul]
  -- Evaluate `(cosh(Γ/2)/sinh(Γ/2)) / sinh(Γ) = 1 / (cosh Γ - 1) = s / (1 - s)^2`!
  set z₀ : ℂ := (s : ℂ) + (s : ℂ)⁻¹ - 1
  have hz₀_real : z₀ = ((s + s⁻¹ - 1 : ℝ) : ℂ) := by dsimp [z₀]; push_cast; rfl
  have hx_gt1 : 1 < s + s⁻¹ - 1 := by
    have hdiff : (s + s⁻¹ - 1) - 1 = (1 - s) ^ 2 / s := by field_simp [hs.1.ne']; ring
    have hpos : 0 < (1 - s) ^ 2 / s := div_pos (sq_pos_of_pos (sub_pos.mpr hs.2)) hs.1
    linarith
  have hz₀_slit : z₀ ∈ isingSlitDomain := by
    rw [hz₀_real]
    refine ⟨Or.inl ?_, Or.inr ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]; linarith
    · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      linarith
  set Γ₀ : ℂ := isingGamma z₀
  have hcosh : Complex.cosh Γ₀ = z₀ := cosh_isingGamma hz₀_slit
  have hsinh_ne : Complex.sinh Γ₀ ≠ 0 := sinh_isingGamma_ne_zero hz₀_slit
  have h2sh : Complex.sinh Γ₀ = 2 * Complex.sinh (Γ₀ / 2) * Complex.cosh (Γ₀ / 2) := by
    have := Complex.sinh_two_mul (Γ₀ / 2)
    rw [show 2 * (Γ₀ / 2) = Γ₀ by ring] at this
    exact this
  have h2ch : Complex.cosh Γ₀ - 1 = 2 * Complex.sinh (Γ₀ / 2) ^ 2 := by
    have h1 := Complex.cosh_two_mul (Γ₀ / 2)
    rw [show 2 * (Γ₀ / 2) = Γ₀ by ring] at h1
    have h2 := Complex.cosh_sq_sub_sinh_sq (Γ₀ / 2)
    linear_combination h1 + h2
  have hsh_half_ne : Complex.sinh (Γ₀ / 2) ≠ 0 := by
    intro h0; rw [h2sh, h0, mul_zero, zero_mul] at hsinh_ne; exact hsinh_ne rfl
  have hch_half_ne : Complex.cosh (Γ₀ / 2) ≠ 0 := by
    intro h0; rw [h2sh, h0, mul_zero] at hsinh_ne; exact hsinh_ne rfl
  have hfrac : (Complex.cosh (Γ₀ / 2) / Complex.sinh (Γ₀ / 2)) * (Complex.sinh Γ₀)⁻¹ =
      (s : ℂ) / (1 - (s : ℂ)) ^ 2 := by
    have hsub1 : z₀ - 1 = (1 - (s : ℂ)) ^ 2 / (s : ℂ) := by
      dsimp only [z₀]; field_simp [hs_ne]; ring
    have h2sh2 : 2 * Complex.sinh (Γ₀ / 2) ^ 2 = (1 - (s : ℂ)) ^ 2 / (s : ℂ) := by
      rw [← h2ch, hcosh, hsub1]
    rw [h2sh]
    calc Complex.cosh (Γ₀ / 2) / Complex.sinh (Γ₀ / 2) *
            (2 * Complex.sinh (Γ₀ / 2) * Complex.cosh (Γ₀ / 2))⁻¹
        = (2 * Complex.sinh (Γ₀ / 2) ^ 2)⁻¹ := by
          field_simp [hsh_half_ne, hch_half_ne]
      _ = ((1 - (s : ℂ)) ^ 2 / (s : ℂ))⁻¹ := by rw [h2sh2]
      _ = (s : ℂ) / (1 - (s : ℂ)) ^ 2 := by field_simp [hs_ne, h1ms_ne]
  rw [mul_assoc, hfrac]
  unfold isingPrefactorAt
  rw [show (((1 / 4 : ℝ) : ℂ)) = (1 : ℂ) / 4 by push_cast; rfl]
  field_simp [hs_ne, h1ms_ne]

/-- **Concrete Unconditional Bridge 2 Witness (`p = 5, j = 1` on Actual `isingConstrainedSectorIntegral 5`):**
Directly instantiates `bridge2_prime_sector_blowup_unconditional` for the physical 5-particle
Ising susceptibility sector integral at `ζ_5 = exp(2π i / 5)` (`r_sing = 12`), proving its
exact non-zero order-12 radial blowup with ZERO hypotheses! -/
public theorem witness_bridge2_p5_unconditional :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ((1 : ℤ) : ℂ) / ((5 : ℕ) : ℂ)))
    let L_5 : ℂ := (((11 : ℕ).factorial : ℂ) * isingSaddleAmplitude 5 1) / (-ζ) ^ 12
    0 < ‖L_5‖ ∧
    Tendsto (fun ε : ℝ =>
      (ε : ℂ) * iteratedDeriv 12 (isingConstrainedSectorIntegral 5) (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 L_5) := by
  have hα5 : 2 * Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∈ Ioo 0 (Real.pi / 2) := by
    push_cast; constructor <;> linarith [Real.pi_pos]
  simpa only [show (5 ^ 2 - 3) / 2 = 11 by decide, show (5 ^ 2 - 1) / 2 = 12 by decide] using
    bridge2_prime_sector_blowup_unconditional (p := 5) (by decide) (by omega) (j := 1) (by decide) hα5

end UnifiedCapstoneAndWitnesses

end IsingEndToEnd.FullUnconditional

#print axioms IsingEndToEnd.FullUnconditional.prime_sector_homotopy_split_unconditional
#print axioms IsingEndToEnd.FullUnconditional.bridge2_prime_sector_morse_bundle_unconditional
#print axioms IsingEndToEnd.FullUnconditional.bridge2_prime_sector_blowup_unconditional
#print axioms IsingEndToEnd.FullUnconditional.ising_susceptibility_natural_boundary_and_dtrans_unconditional
#print axioms IsingEndToEnd.FullUnconditional.witness_sector1_exact_formula
#print axioms IsingEndToEnd.FullUnconditional.witness_bridge2_p5_unconditional
