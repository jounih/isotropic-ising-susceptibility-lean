module

public import PakPrimes.IsingDiskDefinition
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Exact Fourier/Poisson Lattice-Site Sum Identity & Zero-Hypothesis Tier-L1 Capstone (`Interface 3`)

Closes the final analytic hypothesis (`h_sector_eq_lattice`) in
`PakPrimes.IsingDiskDefinition.isingSusceptibilityX_full_circle_natural_boundary_and_fda_dtrans`,
proving unconditionally for every `n ≥ 1` and every `s` in the open upper half-disk
`{‖s‖ < 1 ∧ 0 < s.im}`:
```
isingConstrainedSectorIntegral n s =
  isingPrefactorAt s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n q s
```
and thereby establishing the **100% ZERO-HYPOTHESIS Tier-L1 Theorem**
`isingSusceptibilityX_zero_hypothesis_natural_boundary_and_fda_dtrans` directly from the concrete
Wu–McCoy–Tracy–Barouch open-disk susceptibility `isingSusceptibilityX`.
-/

set_option warningAsError true
set_option maxHeartbeats 1200000

public section

namespace IsingEndToEnd.SiteSumBridge

open scoped BigOperators Matrix ComplexOrder Interval Topology Differential
open Complex Real Matrix Filter MeasureTheory Set IsingProp21 IsingEndToEnd
  IsingEndToEnd.Bridges IsingEndToEnd.FullUnconditional IsingEndToEnd.FullCircleAndFDA
  IsingEndToEnd.DiskDefinition PakPrimes.StokesSpectralAlgebra

/-! ## Section 1: 1D Periodic Affine Homotopy & Slit-Disk / Annulus Root Geometry (`s ∈ (0, 1)`) -/

private lemma continuousOn_finsetProd_local {α : Type*} [TopologicalSpace α]
    {ι : Type*} (s : Finset ι) {f : ι → α → ℂ} {U : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x => ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
      have hrew : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
        ext x; exact Finset.prod_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_finsetProd_local {ι : Type*} (s : Finset ι)
    {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
      have hrew : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
        ext x; exact Finset.prod_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finsetProd_local {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [CommMonoid β] [ContinuousMul β] (s : Finset ι)
    {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hrew : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
        ext x; exact Finset.prod_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finsetSum_local {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι)
    {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private def insertCoord {m : ℕ} (k : Fin (m + 1)) (x : ℝ) (u : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  k.insertNth (α := fun _ => ℝ) x u

@[simp] private lemma insertCoord_same {m : ℕ} (k : Fin (m + 1)) (x : ℝ) (u : Fin m → ℝ) :
    insertCoord k x u k = x :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) k x u

@[simp] private lemma insertCoord_succAbove {m : ℕ} (k : Fin (m + 1)) (x : ℝ) (u : Fin m → ℝ)
    (j : Fin m) :
    insertCoord k x u (k.succAbove j) = u j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) k x u j

private lemma continuous_insertCoord {m : ℕ} (k : Fin (m + 1)) :
    Continuous (fun p : ℝ × (Fin m → ℝ) => insertCoord k p.1 p.2) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = k
  · rw [hi]
    have : (fun p : ℝ × (Fin m → ℝ) => insertCoord k p.1 p.2 k) = Prod.fst := by
      ext p; exact insertCoord_same k p.1 p.2
    rw [this]; exact continuous_fst
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    have : (fun p : ℝ × (Fin m → ℝ) => insertCoord k p.1 p.2 (k.succAbove j)) =
        fun p => p.2 j := by
      ext p; exact insertCoord_succAbove k p.1 p.2 j
    rw [this]; exact (continuous_apply j).comp continuous_snd

private lemma continuous_inv_two_pi_sinh_mul_one {α : Type*} [TopologicalSpace α]
    {γ : α → ℂ} (hγ : Continuous γ) (hsh : ∀ x, Complex.sinh (γ x) ≠ 0) :
    Continuous (fun x => (2 * (Real.pi : ℂ) * Complex.sinh (γ x))⁻¹ * (1 : ℂ)) := by
  have hden : Continuous (fun x => 2 * (Real.pi : ℂ) * Complex.sinh (γ x)) :=
    (continuous_const (y := 2 * (Real.pi : ℂ))).mul (Complex.continuous_sinh.comp hγ)
  exact (hden.inv₀ fun x => mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (hsh x)).mul
    (continuous_const (y := (1 : ℂ)))

private lemma continuous_exp_damped_osc {α : Type*} [TopologicalSpace α]
    (c₁ c₂ : ℂ) {γ : α → ℂ} {w : α → ℝ} (hγ : Continuous γ) (hw : Continuous w) :
    Continuous (fun x => Complex.exp (c₁ * γ x + c₂ * (w x : ℂ))) :=
  Complex.continuous_exp.comp
    (((continuous_const (y := c₁)).mul hγ).add
      ((continuous_const (y := c₂)).mul (Complex.continuous_ofReal.comp hw)))

private lemma continuous_isingPairKernel_sq {α : Type*} [TopologicalSpace α]
    {w₁ w₂ : α → ℝ} {γ₁ γ₂ : α → ℂ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hsh : ∀ x, Complex.sinh ((γ₁ x + γ₂ x) / 2) ≠ 0) :
    Continuous (fun x => isingPairKernel (w₁ x : ℂ) (w₂ x : ℂ) (γ₁ x) (γ₂ x) ^ 2) := by
  unfold isingPairKernel
  have hnum : Continuous (fun x => Complex.sin (((w₁ x : ℂ) - (w₂ x : ℂ)) / 2)) :=
    Complex.continuous_sin.comp
      (((Complex.continuous_ofReal.comp hw₁).sub (Complex.continuous_ofReal.comp hw₂)).div_const 2)
  have hden : Continuous (fun x => Complex.sinh ((γ₁ x + γ₂ x) / 2)) :=
    Complex.continuous_sinh.comp ((hγ₁.add hγ₂).div_const 2)
  exact (hnum.div hden hsh).pow 2

private lemma cpow_half_sq (w : ℂ) :
    (w ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · have hne : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
    rw [Complex.zero_cpow hne, zero_pow two_ne_zero]
  · rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (Complex.log w * ((1 / 2 : ℝ) : ℂ)) = Complex.log w := by
      push_cast; ring
    rw [h2, Complex.exp_log hw]

/-- Two nonzero elements of the open unit disk with the same Joukowsky sum `u + u⁻¹ = v + v⁻¹`
are equal. -/
private lemma eq_of_joukowsky_eq_of_norm_lt_one {u v : ℂ}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : ‖u‖ < 1) (hv1 : ‖v‖ < 1)
    (heq : u + u⁻¹ = v + v⁻¹) : u = v := by
  have hsub : (u + u⁻¹) - (v + v⁻¹) = 0 := sub_eq_zero.mpr heq
  have hfac : (u - v) * (u * v - 1) / (u * v) = 0 := by
    have hrew : (u + u⁻¹) - (v + v⁻¹) = (u - v) * (u * v - 1) / (u * v) := by
      field_simp [hu0, hv0]; ring
    rwa [← hrew]
  have hnum0 : (u - v) * (u * v - 1) = 0 :=
    (div_eq_zero_iff.mp hfac).resolve_right (mul_ne_zero hu0 hv0)
  have hprod_ne1 : u * v - 1 ≠ 0 := by
    intro h1
    have hnorm1 : ‖u * v‖ = 1 := by rw [sub_eq_zero.mp h1, norm_one]
    have hnorm_lt1 : ‖u * v‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg u) hv1.le).trans_lt hu1
    linarith only [hnorm1, hnorm_lt1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hnum0).resolve_right hprod_ne1)

private lemma affine_homotopy_tube {U : Set ℂ} (hU : IsOpen U)
    {γ₀ γ₁ : ℝ → ℂ} (hγ₀_cont : ContinuousOn γ₀ (Icc (-Real.pi) Real.pi))
    (hγ₁_cont : ContinuousOn γ₁ (Icc (-Real.pi) Real.pi))
    (t₀ : ℝ) (himg0 : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      ((1 - t₀ : ℝ) : ℂ) * γ₀ θ + (t₀ : ℂ) * γ₁ θ ∈ U) :
    ∃ δ > 0, ∀ t ∈ Metric.closedBall t₀ δ, ∀ θ ∈ Icc (-Real.pi) Real.pi,
      ((1 - t : ℝ) : ℂ) * γ₀ θ + (t : ℂ) * γ₁ θ ∈ U := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith only [Real.pi_pos]
  let γ : ℝ × ℝ → ℂ := fun p => ((1 - p.1 : ℝ) : ℂ) * γ₀ p.2 + (p.1 : ℂ) * γ₁ p.2
  have hγ_at : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      ContinuousWithinAt γ (Set.univ ×ˢ Icc (-Real.pi) Real.pi) (t₀, θ) := by
    intro θ hθ
    have h1 : ContinuousWithinAt (fun p : ℝ × ℝ => ((1 - p.1 : ℝ) : ℂ))
        (Set.univ ×ˢ Icc (-Real.pi) Real.pi) (t₀, θ) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousWithinAt
    have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => (p.1 : ℂ))
        (Set.univ ×ˢ Icc (-Real.pi) Real.pi) (t₀, θ) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousWithinAt
    have hg0 : ContinuousWithinAt (fun p : ℝ × ℝ => γ₀ p.2)
        (Set.univ ×ˢ Icc (-Real.pi) Real.pi) (t₀, θ) :=
      (hγ₀_cont θ hθ).comp continuous_snd.continuousWithinAt (fun _ hp => hp.2)
    have hg1 : ContinuousWithinAt (fun p : ℝ × ℝ => γ₁ p.2)
        (Set.univ ×ˢ Icc (-Real.pi) Real.pi) (t₀, θ) :=
      (hγ₁_cont θ hθ).comp continuous_snd.continuousWithinAt (fun _ hp => hp.2)
    exact (h1.mul hg0).add (h2.mul hg1)
  have hloc : ∀ θ : ℝ, ∃ r > 0,
      θ ∈ Icc (-Real.pi) Real.pi →
        ∀ t ∈ Metric.closedBall t₀ r, ∀ θ' ∈ Metric.ball θ r,
          θ' ∈ Icc (-Real.pi) Real.pi → γ (t, θ') ∈ U := by
    intro θ
    by_cases hθ : θ ∈ Icc (-Real.pi) Real.pi
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (γ (t₀, θ)) (himg0 θ hθ)
      obtain ⟨δ₁, hδ₁, hδ₁_map⟩ := (Metric.continuousWithinAt_iff.mp (hγ_at θ hθ)) ε hε
      refine ⟨δ₁ / 2, half_pos hδ₁, fun _ t ht θ' hθ' hθ'_mem => hball ?_⟩
      refine hδ₁_map (x := (t, θ')) ⟨trivial, hθ'_mem⟩ ?_
      rw [Prod.dist_eq]
      exact max_lt (lt_of_le_of_lt ht (half_lt_self hδ₁))
        (lt_trans hθ' (half_lt_self hδ₁))
    · exact ⟨1, one_pos, fun h => (hθ h).elim⟩
  choose r hr_pos hr_prop using hloc
  obtain ⟨s, hs_sub, hs_cov⟩ := isCompact_Icc.elim_nhds_subcover (fun θ => Metric.ball θ (r θ))
    (fun θ _ => Metric.ball_mem_nhds θ (hr_pos θ))
  have hs_ne : s.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hmem := hs_cov (left_mem_Icc.mpr hpi_le)
    simp [hne] at hmem
  let δ := s.inf' hs_ne r
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun θ _ => hr_pos θ
  refine ⟨δ, hδ_pos, fun t ht θ hθ => ?_⟩
  have hmem := hs_cov hθ
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨θ₀, hθ₀_s, hθ_ball⟩ := hmem
  have hδ_le : δ ≤ r θ₀ := Finset.inf'_le r hθ₀_s
  exact hr_prop θ₀ (hs_sub θ₀ hθ₀_s) t (Metric.closedBall_subset_closedBall hδ_le ht) θ hθ_ball hθ

/-- **Universal 1D Closed-Curve Affine Homotopy Theorem (`∫_{-π}^π f(γ₁ θ) γ₁'(θ) = ∫_{-π}^π f(γ₀ θ) γ₀'(θ)`):**
If `f` is holomorphic on an open set `U ⊆ ℂ`, `γ₀, γ₁ : ℝ → ℂ` are `C¹` closed curves on `[-π, π]`
(`γ₀ (-π) = γ₀ π`, `γ₁ (-π) = γ₁ π`), and the straight-line homotopy
`(1 - t) γ₀(θ) + t γ₁(θ)` stays inside `U` for all `(t, θ) ∈ [0, 1] × [-π, π]`, then
the contour integrals of `f` along `γ₀` and `γ₁` coincide. -/
public theorem affine_closed_curve_homotopy_integral_eq
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {γ₀ γ₀' γ₁ γ₁' : ℝ → ℂ}
    (hγ₀_deriv : ∀ θ ∈ Icc (-Real.pi) Real.pi, HasDerivAt γ₀ (γ₀' θ) θ)
    (hγ₁_deriv : ∀ θ ∈ Icc (-Real.pi) Real.pi, HasDerivAt γ₁ (γ₁' θ) θ)
    (hγ₀'_cont : ContinuousOn γ₀' (Icc (-Real.pi) Real.pi))
    (hγ₁'_cont : ContinuousOn γ₁' (Icc (-Real.pi) Real.pi))
    (hγ₀_per : γ₀ (-Real.pi) = γ₀ Real.pi)
    (hγ₁_per : γ₁ (-Real.pi) = γ₁ Real.pi)
    (himg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-Real.pi) Real.pi,
      ((1 - t : ℝ) : ℂ) * γ₀ θ + (t : ℂ) * γ₁ θ ∈ U) :
    (∫ θ : ℝ in Icc (-Real.pi) Real.pi, f (γ₁ θ) * γ₁' θ) =
      ∫ θ : ℝ in Icc (-Real.pi) Real.pi, f (γ₀ θ) * γ₀' θ := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith only [Real.pi_pos]
  have huIcc : uIcc (-Real.pi) Real.pi = Icc (-Real.pi) Real.pi := Set.uIcc_of_le hpi_le
  have hsub_uIoc : Set.uIoc (-Real.pi) Real.pi ⊆ Icc (-Real.pi) Real.pi := by
    rw [Set.uIoc_of_le hpi_le]; exact Set.Ioc_subset_Icc_self
  have hγ₀_cont : ContinuousOn γ₀ (Icc (-Real.pi) Real.pi) :=
    fun θ hθ => (hγ₀_deriv θ hθ).continuousAt.continuousWithinAt
  have hγ₁_cont : ContinuousOn γ₁ (Icc (-Real.pi) Real.pi) :=
    fun θ hθ => (hγ₁_deriv θ hθ).continuousAt.continuousWithinAt
  let γ : ℝ → ℝ → ℂ := fun t θ => ((1 - t : ℝ) : ℂ) * γ₀ θ + (t : ℂ) * γ₁ θ
  let dθγ : ℝ → ℝ → ℂ := fun t θ => ((1 - t : ℝ) : ℂ) * γ₀' θ + (t : ℂ) * γ₁' θ
  let F : ℝ → ℝ → ℂ := fun t θ => f (γ t θ) * dθγ t θ
  let F' : ℝ → ℝ → ℂ := fun t θ =>
    deriv f (γ t θ) * (γ₁ θ - γ₀ θ) * dθγ t θ + f (γ t θ) * (γ₁' θ - γ₀' θ)
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have hf'_cont : ContinuousOn (deriv f) U := (hf.deriv hU).continuousOn
  let I_fun : ℝ → ℂ := fun t => ∫ θ : ℝ in (-Real.pi)..Real.pi, F t θ
  have hI_deriv : ∀ t₀ ∈ uIcc (0 : ℝ) 1, HasDerivAt I_fun 0 t₀ := by
    intro t₀ ht₀
    rw [Set.uIcc_of_le zero_le_one] at ht₀
    obtain ⟨δ, hδ_pos, hδ_U⟩ := affine_homotopy_tube hU hγ₀_cont hγ₁_cont t₀ (himg t₀ ht₀)
    let K_box : Set (ℝ × ℝ) := Metric.closedBall t₀ δ ×ˢ Icc (-Real.pi) Real.pi
    have hK_comp : IsCompact K_box := (isCompact_closedBall t₀ δ).prod isCompact_Icc
    have hF'_cont_K : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) K_box := by
      intro p hp
      have hsnd_p : ContinuousWithinAt Prod.snd K_box p := continuous_snd.continuousWithinAt
      have h1m_p : ContinuousWithinAt (fun q : ℝ × ℝ => ((1 - q.1 : ℝ) : ℂ)) K_box p :=
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousWithinAt
      have ht_p : ContinuousWithinAt (fun q : ℝ × ℝ => (q.1 : ℂ)) K_box p :=
        (Complex.continuous_ofReal.comp continuous_fst).continuousWithinAt
      have hg0_p : ContinuousWithinAt (fun q : ℝ × ℝ => γ₀ q.2) K_box p :=
        ContinuousWithinAt.comp (g := γ₀) (f := Prod.snd) (t := Icc (-Real.pi) Real.pi)
          (hγ₀_cont p.2 hp.2) hsnd_p (fun _ hq => hq.2)
      have hg1_p : ContinuousWithinAt (fun q : ℝ × ℝ => γ₁ q.2) K_box p :=
        ContinuousWithinAt.comp (g := γ₁) (f := Prod.snd) (t := Icc (-Real.pi) Real.pi)
          (hγ₁_cont p.2 hp.2) hsnd_p (fun _ hq => hq.2)
      have hg0'_p : ContinuousWithinAt (fun q : ℝ × ℝ => γ₀' q.2) K_box p :=
        ContinuousWithinAt.comp (g := γ₀') (f := Prod.snd) (t := Icc (-Real.pi) Real.pi)
          (hγ₀'_cont p.2 hp.2) hsnd_p (fun _ hq => hq.2)
      have hg1'_p : ContinuousWithinAt (fun q : ℝ × ℝ => γ₁' q.2) K_box p :=
        ContinuousWithinAt.comp (g := γ₁') (f := Prod.snd) (t := Icc (-Real.pi) Real.pi)
          (hγ₁'_cont p.2 hp.2) hsnd_p (fun _ hq => hq.2)
      have hγ_p : ContinuousWithinAt (fun q : ℝ × ℝ => γ q.1 q.2) K_box p :=
        (h1m_p.mul hg0_p).add (ht_p.mul hg1_p)
      have hdθ_p : ContinuousWithinAt (fun q : ℝ × ℝ => dθγ q.1 q.2) K_box p :=
        (h1m_p.mul hg0'_p).add (ht_p.mul hg1'_p)
      have hdf_p : ContinuousWithinAt (fun q : ℝ × ℝ => deriv f (γ q.1 q.2)) K_box p :=
        ContinuousWithinAt.comp (g := deriv f) (f := fun q : ℝ × ℝ => γ q.1 q.2) (t := U)
          (hf'_cont (γ p.1 p.2) (hδ_U p.1 hp.1 p.2 hp.2)) hγ_p
          (fun q hq => hδ_U q.1 hq.1 q.2 hq.2)
      have hf_p : ContinuousWithinAt (fun q : ℝ × ℝ => f (γ q.1 q.2)) K_box p :=
        ContinuousWithinAt.comp (g := f) (f := fun q : ℝ × ℝ => γ q.1 q.2) (t := U)
          (hf_cont (γ p.1 p.2) (hδ_U p.1 hp.1 p.2 hp.2)) hγ_p
          (fun q hq => hδ_U q.1 hq.1 q.2 hq.2)
      exact ((hdf_p.mul (hg1_p.sub hg0_p)).mul hdθ_p).add (hf_p.mul (hg1'_p.sub hg0'_p))
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont_K
    have hF_cont_t : ∀ t ∈ Metric.closedBall t₀ δ, ContinuousOn (F t) (Icc (-Real.pi) Real.pi) := by
      intro t ht θ hθ
      have hγt : ContinuousWithinAt (γ t) (Icc (-Real.pi) Real.pi) θ :=
        (continuousWithinAt_const.mul (hγ₀_cont θ hθ)).add
          (continuousWithinAt_const.mul (hγ₁_cont θ hθ))
      have hdθt : ContinuousWithinAt (dθγ t) (Icc (-Real.pi) Real.pi) θ :=
        (continuousWithinAt_const.mul (hγ₀'_cont θ hθ)).add
          (continuousWithinAt_const.mul (hγ₁'_cont θ hθ))
      have hf_t : ContinuousWithinAt (fun φ : ℝ => f (γ t φ)) (Icc (-Real.pi) Real.pi) θ :=
        ContinuousWithinAt.comp (g := f) (f := γ t) (t := U)
          (hf_cont (γ t θ) (hδ_U t ht θ hθ)) hγt (fun φ hφ => hδ_U t ht φ hφ)
      exact hf_t.mul hdθt
    have hF'_cont_t0 : ContinuousOn (F' t₀) (Icc (-Real.pi) Real.pi) := by
      intro θ hθ
      exact ContinuousWithinAt.comp
        (g := fun p : ℝ × ℝ => F' p.1 p.2) (f := fun φ : ℝ => (t₀, φ)) (t := K_box)
        (hF'_cont_K (t₀, θ) ⟨Metric.mem_closedBall_self hδ_pos.le, hθ⟩)
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
        (fun _ hφ => ⟨Metric.mem_closedBall_self hδ_pos.le, hφ⟩)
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
    have hF'_bd : ∀ᵐ θ ∂volume, θ ∈ uIoc (-Real.pi) Real.pi → ∀ t ∈ Metric.ball t₀ δ,
        ‖F' t θ‖ ≤ M :=
      ae_of_all _ fun θ hθ t ht =>
        hM (t, θ) ⟨Metric.ball_subset_closedBall ht, hsub_uIoc hθ⟩
    have hF_diff : ∀ᵐ θ ∂volume, θ ∈ uIoc (-Real.pi) Real.pi → ∀ t ∈ Metric.ball t₀ δ,
        HasDerivAt (fun s : ℝ => F s θ) (F' t θ) t := by
      refine ae_of_all _ fun θ hθ t ht => ?_
      have hθ' : θ ∈ Icc (-Real.pi) Real.pi := hsub_uIoc hθ
      have hz_mem : γ t θ ∈ U := hδ_U t (Metric.ball_subset_closedBall ht) θ hθ'
      have hf_at : HasDerivAt f (deriv f (γ t θ)) (γ t θ) :=
        (hf.differentiableAt (hU.mem_nhds hz_mem)).hasDerivAt
      have h1m_d : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ)) (-1 : ℂ) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).ofReal_comp
      have ht_d : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
        (hasDerivAt_id t).ofReal_comp
      have hγ_t : HasDerivAt (fun s : ℝ => γ s θ) (γ₁ θ - γ₀ θ) t := by
        have h := (h1m_d.mul_const (γ₀ θ)).add (ht_d.mul_const (γ₁ θ))
        refine h.congr_deriv ?_; ring
      have hdθ_t : HasDerivAt (fun s : ℝ => dθγ s θ) (γ₁' θ - γ₀' θ) t := by
        have h := (h1m_d.mul_const (γ₀' θ)).add (ht_d.mul_const (γ₁' θ))
        refine h.congr_deriv ?_; ring
      have hcomp : HasDerivAt (fun s : ℝ => f (γ s θ))
          (deriv f (γ t θ) * (γ₁ θ - γ₀ θ)) t := by
        have hc := (hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ_t
        have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (deriv f (γ t θ))).restrictScalars ℝ (γ₁ θ - γ₀ θ) =
            deriv f (γ t θ) * (γ₁ θ - γ₀ θ) := by
          simp [mul_comm]
        exact heq ▸ hc
      exact hcomp.mul hdθ_t
    have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t₀ hδ_pos) hF_meas hF_int hF'_meas hF'_bd
      intervalIntegrable_const hF_diff
    have hftc_eq_zero : ∫ θ : ℝ in (-Real.pi)..Real.pi, F' t₀ θ = 0 := by
      let G : ℝ → ℂ := fun θ => f (γ t₀ θ) * (γ₁ θ - γ₀ θ)
      have hG_deriv : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt G (F' t₀ θ) θ := by
        intro θ hθ
        rw [huIcc] at hθ
        have hz_mem : γ t₀ θ ∈ U := himg t₀ ht₀ θ hθ
        have hf_at : HasDerivAt f (deriv f (γ t₀ θ)) (γ t₀ θ) :=
          (hf.differentiableAt (hU.mem_nhds hz_mem)).hasDerivAt
        have hγ_θ : HasDerivAt (γ t₀) (dθγ t₀ θ) θ :=
          ((hγ₀_deriv θ hθ).const_mul ((1 - t₀ : ℝ) : ℂ)).add
            ((hγ₁_deriv θ hθ).const_mul (t₀ : ℂ))
        have hf_comp : HasDerivAt (fun u : ℝ => f (γ t₀ u))
            (deriv f (γ t₀ θ) * dθγ t₀ θ) θ := by
          have hc := (hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hγ_θ
          have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
              (deriv f (γ t₀ θ))).restrictScalars ℝ (dθγ t₀ θ) =
              deriv f (γ t₀ θ) * dθγ t₀ θ := by
            simp [mul_comm]
          exact heq ▸ hc
        have hdiff_θ : HasDerivAt (fun u : ℝ => γ₁ u - γ₀ u) (γ₁' θ - γ₀' θ) θ :=
          (hγ₁_deriv θ hθ).sub (hγ₀_deriv θ hθ)
        refine (hf_comp.mul hdiff_θ).congr_deriv ?_
        dsimp only [F']
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
        (hF'_cont_t0.intervalIntegrable_of_Icc hpi_le)
      rw [hftc]
      have hG_per : G Real.pi = G (-Real.pi) := by
        dsimp only [G, γ]
        rw [hγ₀_per, hγ₁_per]
      rw [hG_per, sub_self]
    rw [hftc_eq_zero] at hdiff_int
    exact hdiff_int.2
  have hconst : I_fun 1 - I_fun 0 = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hI_deriv intervalIntegrable_const
    simpa using hftc.symm
  have heq : I_fun 1 = I_fun 0 := sub_eq_zero.mp hconst
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
  have h1 : I_fun 1 = ∫ θ : ℝ in (-Real.pi)..Real.pi, f (γ₁ θ) * γ₁' θ := by
    dsimp only [I_fun, F, γ, dθγ]; simp
  have h0 : I_fun 0 = ∫ θ : ℝ in (-Real.pi)..Real.pi, f (γ₀ θ) * γ₀' θ := by
    dsimp only [I_fun, F, γ, dθγ]; simp
  rw [← h1, ← h0, heq]

/-- Real open-disk Joukowsky root `u - √(u^2 - 1) = (u + √(u^2 - 1))⁻¹ ∈ (0, 1)` for `u > 1`. -/
@[expose] noncomputable def realDiskRoot (u : ℝ) : ℝ :=
  (u + Real.sqrt (u ^ 2 - 1))⁻¹

private lemma realDiskRoot_props {u : ℝ} (hu : 1 < u) :
    0 < realDiskRoot u ∧ realDiskRoot u < 1 ∧
      realDiskRoot u + (realDiskRoot u)⁻¹ = 2 * u := by
  have hsq : 0 < u ^ 2 - 1 := by nlinarith only [hu]
  have hsqrt_pos : 0 < Real.sqrt (u ^ 2 - 1) := Real.sqrt_pos.mpr hsq
  have hden_gt1 : 1 < u + Real.sqrt (u ^ 2 - 1) := by linarith only [hu, hsqrt_pos]
  have hden_pos : 0 < u + Real.sqrt (u ^ 2 - 1) := by linarith only [hden_gt1]
  refine ⟨inv_pos.mpr hden_pos, inv_lt_one_of_one_lt₀ hden_gt1, ?_⟩
  unfold realDiskRoot
  rw [inv_inv]
  have hmul : (u + Real.sqrt (u ^ 2 - 1)) * (u - Real.sqrt (u ^ 2 - 1)) = 1 := by
    have h1 : (u + Real.sqrt (u ^ 2 - 1)) * (u - Real.sqrt (u ^ 2 - 1)) =
        u ^ 2 - Real.sqrt (u ^ 2 - 1) ^ 2 := by ring
    rw [h1, Real.sq_sqrt hsq.le]; ring
  have hinv_eq : (u + Real.sqrt (u ^ 2 - 1))⁻¹ = u - Real.sqrt (u ^ 2 - 1) := by
    apply mul_left_cancel₀ hden_pos.ne'
    rw [mul_inv_cancel₀ hden_pos.ne', hmul]
  rw [hinv_eq]; ring

private lemma realDiskRoot_strictAnti {u₁ u₂ : ℝ} (hu₁ : 1 < u₁) (h12 : u₁ < u₂) :
    realDiskRoot u₂ < realDiskRoot u₁ := by
  have hsq₁ : 0 < u₁ ^ 2 - 1 := by nlinarith only [hu₁]
  have hden₁ : 0 < u₁ + Real.sqrt (u₁ ^ 2 - 1) := by
    linarith only [hu₁, Real.sqrt_pos.mpr hsq₁]
  have hsqrt_lt : Real.sqrt (u₁ ^ 2 - 1) < Real.sqrt (u₂ ^ 2 - 1) :=
    Real.sqrt_lt_sqrt hsq₁.le (by nlinarith only [hu₁, h12])
  exact (inv_lt_inv₀ (by linarith only [hden₁, h12, hsqrt_lt]) hden₁).mpr
    (by linarith only [h12, hsqrt_lt])

private lemma joukowsky_gt_two_of_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    2 < s + s⁻¹ := by
  have hsq : 0 < (1 - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs.2.ne')
  have hmul : 2 * s < s ^ 2 + 1 := by nlinarith only [hsq]
  have hdiv : 2 < (s ^ 2 + 1) / s := (lt_div_iff₀ hs.1).mpr hmul
  convert hdiv using 1
  field_simp [hs.1.ne']

private lemma real_joukowsky_sub_cos_mem_slit {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    (s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (x : ℂ) ∈ isingSlitDomain := by
  have hC : 2 < s + s⁻¹ := joukowsky_gt_two_of_Ioo hs
  have hre : (s + s⁻¹ - Real.cos x) = ((s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (x : ℂ)).re := by
    rw [← Complex.ofReal_cos, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re]
  have hgt1 : 1 < ((s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (x : ℂ)).re := by
    rw [← hre]; linarith only [hC, Real.cos_le_one x]
  exact mem_isingSlitDomain_of_re_gt_neg_one (by linarith only [hgt1])
    (Or.inr (by linarith only [hgt1]))

/-- Right branch point `α_+(s) ∈ (0, 1)` solving `α_+ + α_+⁻¹ = 2 (s + s⁻¹ - 1)`. -/
@[expose] noncomputable def alphaPlus (s : ℝ) : ℝ :=
  realDiskRoot (s + s⁻¹ - 1)

/-- Left branch point `α_-(s) ∈ (0, α_+(s))` solving `α_- + α_-⁻¹ = 2 (s + s⁻¹ + 1)`. -/
@[expose] noncomputable def alphaMinus (s : ℝ) : ℝ :=
  realDiskRoot (s + s⁻¹ + 1)

private lemma alphaMinus_alphaPlus_props {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < alphaMinus s ∧ alphaMinus s < alphaPlus s ∧ alphaPlus s < 1 ∧
      alphaPlus s + (alphaPlus s)⁻¹ = 2 * (s + s⁻¹ - 1) ∧
      alphaMinus s + (alphaMinus s)⁻¹ = 2 * (s + s⁻¹ + 1) := by
  have hC : 2 < s + s⁻¹ := joukowsky_gt_two_of_Ioo hs
  have hp := realDiskRoot_props (by linarith only [hC] : 1 < s + s⁻¹ - 1)
  have hm := realDiskRoot_props (by linarith only [hC] : 1 < s + s⁻¹ + 1)
  have hlt := realDiskRoot_strictAnti (by linarith only [hC] : 1 < s + s⁻¹ - 1)
    (by linarith only : s + s⁻¹ - 1 < s + s⁻¹ + 1)
  exact ⟨hm.1, hlt, hp.2.1, hp.2.2, hm.2.2⟩

/-- Open slit-disk domain `{‖Z‖ < α_+(s)⁻¹} \ [α_-(s), α_+(s)]` containing `{‖Z‖ ≤ 1} \ [α_-, α_+]`. -/
@[expose] noncomputable def slitDiskDomain (s : ℝ) : Set ℂ :=
  {Z : ℂ | ‖Z‖ < (alphaPlus s)⁻¹ ∧
    (1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * Z) *
      starRingEnd ℂ (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z) ∈ Complex.slitPlane}

private lemma isOpen_slitDiskDomain (s : ℝ) : IsOpen (slitDiskDomain s) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (Complex.isOpen_slitPlane.preimage (by fun_prop))

private lemma slitDiskDomain_factors_slit {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {Z : ℂ} (hZ : Z ∈ slitDiskDomain s) :
    1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z ≠ 0 ∧
      1 - ((alphaPlus s : ℝ) : ℂ) * Z ∈ Complex.slitPlane ∧
      1 - ((alphaMinus s : ℝ) : ℂ) * Z ∈ Complex.slitPlane ∧
      (1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * Z) /
        (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z) ∈ Complex.slitPlane := by
  obtain ⟨ham_pos, ham_lt_ap, _, _, _⟩ := alphaMinus_alphaPlus_props hs
  have hap_pos : 0 < alphaPlus s := ham_pos.trans ham_lt_ap
  let A : ℂ := 1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * Z
  let B : ℂ := 1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z
  have hAB_slit : A * starRingEnd ℂ B ∈ Complex.slitPlane := hZ.2
  have hAB_ne : A * starRingEnd ℂ B ≠ 0 := Complex.slitPlane_ne_zero hAB_slit
  have hB_ne : B ≠ 0 := fun h0 => hAB_ne (by rw [h0, map_zero, mul_zero])
  have hN_pos : 0 < Complex.normSq B := Complex.normSq_pos.mpr hB_ne
  have hdiv_eq : A / B = (A * starRingEnd ℂ B) * (((Complex.normSq B)⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, Complex.inv_def, mul_assoc]
  have hdiv_slit : A / B ∈ Complex.slitPlane := by
    rw [hdiv_eq, Complex.mem_slitPlane_iff]
    rcases Complex.mem_slitPlane_iff.mp hAB_slit with hre | him
    · left
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_pos hre (inv_pos.mpr hN_pos)
    · right
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      exact mul_ne_zero him (inv_ne_zero hN_pos.ne')
  have h1_slit : 1 - ((alphaPlus s : ℝ) : ℂ) * Z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hnorm : ‖((alphaPlus s : ℝ) : ℂ) * Z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hap_pos]
      exact (mul_lt_mul_of_pos_left hZ.1 hap_pos).trans_eq (mul_inv_cancel₀ hap_pos.ne')
    have hre := Complex.re_le_norm (((alphaPlus s : ℝ) : ℂ) * Z)
    rw [Complex.sub_re, Complex.one_re]; linarith only [hnorm, hre]
  have h2_slit : 1 - ((alphaMinus s : ℝ) : ℂ) * Z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hnorm : ‖((alphaMinus s : ℝ) : ℂ) * Z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ham_pos]
      have h1 : alphaMinus s * ‖Z‖ < alphaPlus s * (alphaPlus s)⁻¹ :=
        mul_lt_mul'' ham_lt_ap hZ.1 ham_pos.le (norm_nonneg Z)
      rwa [mul_inv_cancel₀ hap_pos.ne'] at h1
    have hre := Complex.re_le_norm (((alphaMinus s : ℝ) : ℂ) * Z)
    rw [Complex.sub_re, Complex.one_re]; linarith only [hnorm, hre]
  exact ⟨hB_ne, h1_slit, h2_slit, hdiv_slit⟩

private lemma mem_slitDiskDomain_of_off_cut {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {Z : ℂ} (hZ_le : ‖Z‖ ≤ 1)
    (hoff : Z.im ≠ 0 ∨ Z.re < alphaMinus s ∨ alphaPlus s < Z.re) :
    Z ∈ slitDiskDomain s := by
  obtain ⟨ham_pos, ham_lt_ap, hap_lt1, _, _⟩ := alphaMinus_alphaPlus_props hs
  have hap_pos : 0 < alphaPlus s := ham_pos.trans ham_lt_ap
  have hap_inv_gt1 : 1 < (alphaPlus s)⁻¹ := (one_lt_inv₀ hap_pos).mpr hap_lt1
  refine ⟨hZ_le.trans_lt hap_inv_gt1, ?_⟩
  let a : ℝ := (alphaMinus s)⁻¹
  let b : ℝ := (alphaPlus s)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr ham_pos
  have hb_pos : 0 < b := inv_pos.mpr hap_pos
  have hb_lt_a : b < a := (inv_lt_inv₀ hap_pos ham_pos).mpr ham_lt_ap
  change (1 - (a : ℂ) * Z) * starRingEnd ℂ (1 - (b : ℂ) * Z) ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  rcases hoff with him_ne | hre_lt | hre_gt
  · right
    have him_eq : ((1 - (a : ℂ) * Z) * starRingEnd ℂ (1 - (b : ℂ) * Z)).im =
        (b - a) * Z.im := by
      simp [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re]
      ring
    rw [him_eq]
    exact mul_ne_zero (sub_ne_zero.mpr hb_lt_a.ne) him_ne
  · left
    have hre_eq : ((1 - (a : ℂ) * Z) * starRingEnd ℂ (1 - (b : ℂ) * Z)).re =
        (1 - a * Z.re) * (1 - b * Z.re) + a * b * Z.im ^ 2 := by
      simp [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im]
      ring
    rw [hre_eq]
    have h1 : 0 < 1 - a * Z.re := by
      have hmul : a * Z.re < a * alphaMinus s := mul_lt_mul_of_pos_left hre_lt ha_pos
      rw [inv_mul_cancel₀ ham_pos.ne'] at hmul; linarith only [hmul]
    have h2 : 0 < 1 - b * Z.re := by
      have hmul : b * Z.re < b * alphaPlus s :=
        mul_lt_mul_of_pos_left (hre_lt.trans ham_lt_ap) hb_pos
      rw [inv_mul_cancel₀ hap_pos.ne'] at hmul; linarith only [hmul]
    exact add_pos_of_pos_of_nonneg (mul_pos h1 h2)
      (mul_nonneg (mul_pos ha_pos hb_pos).le (sq_nonneg Z.im))
  · left
    have hre_eq : ((1 - (a : ℂ) * Z) * starRingEnd ℂ (1 - (b : ℂ) * Z)).re =
        (a * Z.re - 1) * (b * Z.re - 1) + a * b * Z.im ^ 2 := by
      simp [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im]
      ring
    rw [hre_eq]
    have h1 : 0 < a * Z.re - 1 := by
      have hmul : a * alphaMinus s < a * Z.re :=
        mul_lt_mul_of_pos_left (ham_lt_ap.trans hre_gt) ha_pos
      rw [inv_mul_cancel₀ ham_pos.ne'] at hmul; linarith only [hmul]
    have h2 : 0 < b * Z.re - 1 := by
      have hmul : b * alphaPlus s < b * Z.re := mul_lt_mul_of_pos_left hre_gt hb_pos
      rw [inv_mul_cancel₀ hap_pos.ne'] at hmul; linarith only [hmul]
    exact add_pos_of_pos_of_nonneg (mul_pos h1 h2)
      (mul_nonneg (mul_pos ha_pos hb_pos).le (sq_nonneg Z.im))

/-- Polynomial `Q(s, Z) = 1 - 2(s + s⁻¹) Z + Z^2`. -/
@[expose] noncomputable def polyQ (s : ℝ) (Z : ℂ) : ℂ :=
  1 - 2 * ((s + s⁻¹ : ℝ) : ℂ) * Z + Z ^ 2

/-- Single-valued holomorphic discriminant `R(s, Z)` on `slitDiskDomain s` with `R(s, 0) = 1`
and `R(s, Z)^2 = Q(s, Z)^2 - 4 Z^2`. -/
@[expose] noncomputable def discR (s : ℝ) (Z : ℂ) : ℂ :=
  (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z) *
    ((1 - ((alphaPlus s : ℝ) : ℂ) * Z) ^ ((1 / 2 : ℝ) : ℂ)) *
    ((1 - ((alphaMinus s : ℝ) : ℂ) * Z) ^ ((1 / 2 : ℝ) : ℂ)) *
    (((1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * Z) /
      (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z)) ^ ((1 / 2 : ℝ) : ℂ))

private lemma discR_zero (s : ℝ) : discR s 0 = 1 := by
  unfold discR
  simp [Complex.one_cpow]

private lemma discR_sq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {Z : ℂ} (hZ : Z ∈ slitDiskDomain s) :
    discR s Z ^ 2 = polyQ s Z ^ 2 - 4 * Z ^ 2 := by
  obtain ⟨_, _, _, hap_eq, ham_eq⟩ := alphaMinus_alphaPlus_props hs
  obtain ⟨hB_ne, _, _, _⟩ := slitDiskDomain_factors_slit hs hZ
  unfold discR polyQ
  have hpow :
      ((1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z) *
        ((1 - ((alphaPlus s : ℝ) : ℂ) * Z) ^ ((1 / 2 : ℝ) : ℂ)) *
        ((1 - ((alphaMinus s : ℝ) : ℂ) * Z) ^ ((1 / 2 : ℝ) : ℂ)) *
        (((1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * Z) /
          (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z)) ^ ((1 / 2 : ℝ) : ℂ))) ^ 2 =
      (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z) ^ 2 *
        ((1 - ((alphaPlus s : ℝ) : ℂ) * Z) ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 *
        ((1 - ((alphaMinus s : ℝ) : ℂ) * Z) ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 *
        (((1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * Z) /
          (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z)) ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 := by
    ring
  rw [hpow, cpow_half_sq, cpow_half_sq, cpow_half_sq]
  have hcancel :
      (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z) ^ 2 *
        (1 - ((alphaPlus s : ℝ) : ℂ) * Z) *
        (1 - ((alphaMinus s : ℝ) : ℂ) * Z) *
        ((1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * Z) /
          (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z)) =
      ((1 - ((alphaPlus s : ℝ) : ℂ) * Z) * (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z)) *
        ((1 - ((alphaMinus s : ℝ) : ℂ) * Z) * (1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * Z)) := by
    field_simp [hB_ne]
  rw [hcancel]
  have hqp : (1 - ((alphaPlus s : ℝ) : ℂ) * Z) * (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z) =
      1 - ((alphaPlus s + (alphaPlus s)⁻¹ : ℝ) : ℂ) * Z + Z ^ 2 := by
    have hap_ne : alphaPlus s ≠ 0 := by
      have hp := alphaMinus_alphaPlus_props hs; linarith only [hp.1, hp.2.1]
    have hmul1 : ((alphaPlus s : ℝ) : ℂ) * (((alphaPlus s)⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hap_ne
    push_cast at hmul1 ⊢; linear_combination (Z ^ 2) * hmul1
  have hqm : (1 - ((alphaMinus s : ℝ) : ℂ) * Z) * (1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * Z) =
      1 - ((alphaMinus s + (alphaMinus s)⁻¹ : ℝ) : ℂ) * Z + Z ^ 2 := by
    have ham_ne : alphaMinus s ≠ 0 := (alphaMinus_alphaPlus_props hs).1.ne'
    have hmul1 : ((alphaMinus s : ℝ) : ℂ) * (((alphaMinus s)⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ ham_ne
    push_cast at hmul1 ⊢; linear_combination (Z ^ 2) * hmul1
  rw [hqp, hqm, hap_eq, ham_eq]
  push_cast; ring

private lemma polyQ_add_discR_ne_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {Z : ℂ} (hZ : Z ∈ slitDiskDomain s) :
    polyQ s Z + discR s Z ≠ 0 := by
  intro hsum
  have hR_eq : discR s Z = -polyQ s Z := eq_neg_of_add_eq_zero_right hsum
  have hsq := discR_sq hs hZ
  rw [hR_eq, neg_sq] at hsq
  have hZ2 : (4 : ℂ) * Z ^ 2 = 0 := by linear_combination hsq
  have hZ0 : Z = 0 := sq_eq_zero_iff.mp (mul_eq_zero.mp hZ2 |>.resolve_left (by norm_num))
  rw [hZ0, polyQ, discR_zero] at hsum
  norm_num at hsum

private lemma differentiableOn_discR {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    DifferentiableOn ℂ (discR s) (slitDiskDomain s) := by
  unfold discR
  have hlin1 : DifferentiableOn ℂ (fun Z : ℂ => 1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z)
      (slitDiskDomain s) :=
    (differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)
  have hlin2 : DifferentiableOn ℂ (fun Z : ℂ => 1 - ((alphaPlus s : ℝ) : ℂ) * Z)
      (slitDiskDomain s) :=
    (differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)
  have hlin3 : DifferentiableOn ℂ (fun Z : ℂ => 1 - ((alphaMinus s : ℝ) : ℂ) * Z)
      (slitDiskDomain s) :=
    (differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)
  have hlin4 : DifferentiableOn ℂ (fun Z : ℂ => 1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * Z)
      (slitDiskDomain s) :=
    (differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)
  have hdiv : DifferentiableOn ℂ
      (fun Z : ℂ => (1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * Z) /
        (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * Z)) (slitDiskDomain s) :=
    hlin4.div hlin1 fun _ hZ => (slitDiskDomain_factors_slit hs hZ).1
  exact ((hlin1.mul (hlin2.cpow_const fun _ hZ => (slitDiskDomain_factors_slit hs hZ).2.1)).mul
    (hlin3.cpow_const fun _ hZ => (slitDiskDomain_factors_slit hs hZ).2.2.1)).mul
    (hdiv.cpow_const fun _ hZ => (slitDiskDomain_factors_slit hs hZ).2.2.2)

/-- Pole-free ratio `η(s, Z) = -2 / (Q(s, Z) + R(s, Z))` (`= Y(Z) / Z`, with `η(s, 0) = -1`). -/
@[expose] noncomputable def etaHolo (s : ℝ) (Z : ℂ) : ℂ :=
  -2 / (polyQ s Z + discR s Z)

/-- Single-valued holomorphic slit-disk branch `Y(s, Z) = Z * η(s, Z)` solving
`(Z + Z⁻¹) + (Y + Y⁻¹) = 2(s + s⁻¹)`. -/
@[expose] noncomputable def yHolo (s : ℝ) (Z : ℂ) : ℂ :=
  Z * etaHolo s Z

private lemma yHolo_zero (s : ℝ) : yHolo s 0 = 0 := by
  simp [yHolo]

private lemma etaHolo_ne_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {Z : ℂ} (hZ : Z ∈ slitDiskDomain s) :
    etaHolo s Z ≠ 0 :=
  div_ne_zero (by norm_num) (polyQ_add_discR_ne_zero hs hZ)

private lemma differentiableOn_etaHolo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    DifferentiableOn ℂ (etaHolo s) (slitDiskDomain s) := by
  unfold etaHolo
  have hQ : DifferentiableOn ℂ (polyQ s) (slitDiskDomain s) := by
    unfold polyQ
    exact ((differentiableOn_const 1).sub
      ((differentiableOn_const _).mul differentiableOn_id)).add (differentiableOn_id.pow 2)
  exact (differentiableOn_const (-2 : ℂ)).div (hQ.add (differentiableOn_discR hs))
    fun _ hZ => polyQ_add_discR_ne_zero hs hZ

private lemma differentiableOn_yHolo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    DifferentiableOn ℂ (yHolo s) (slitDiskDomain s) :=
  differentiableOn_id.mul (differentiableOn_etaHolo hs)

private lemma joukowsky_yHolo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {Z : ℂ} (hZ : Z ∈ slitDiskDomain s) (hZ0 : Z ≠ 0) :
    (Z + Z⁻¹) + (yHolo s Z + (yHolo s Z)⁻¹) = 2 * ((s + s⁻¹ : ℝ) : ℂ) := by
  have hQR_ne := polyQ_add_discR_ne_zero hs hZ
  have hsq := discR_sq hs hZ
  unfold yHolo etaHolo
  have hy_inv : (Z * (-2 / (polyQ s Z + discR s Z)))⁻¹ =
      -(polyQ s Z + discR s Z) / (2 * Z) := by
    field_simp [hZ0, hQR_ne]
  rw [hy_inv]
  have hsum_y : Z * (-2 / (polyQ s Z + discR s Z)) + -(polyQ s Z + discR s Z) / (2 * Z) =
      -polyQ s Z / Z := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hZ0) hQR_ne)
    field_simp [hZ0, hQR_ne]
    linear_combination -hsq
  rw [hsum_y]; unfold polyQ
  field_simp [hZ0]; ring

private lemma norm_exp_neg_isingDisp_le_alphaPlus {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)) =
      ((Real.exp (-(isingDisp (s : ℂ) (θ : ℂ)).re) : ℝ) : ℂ) ∧
    0 < Real.exp (-(isingDisp (s : ℂ) (θ : ℂ)).re) ∧
    Real.exp (-(isingDisp (s : ℂ) (θ : ℂ)).re) ≤ alphaPlus s := by
  have hC : 2 < s + s⁻¹ := joukowsky_gt_two_of_Ioo hs
  have hreal_gt1 : 1 < s + s⁻¹ - Real.cos θ := by
    linarith only [hC, Real.cos_le_one θ]
  have hζ_eq : (s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (θ : ℂ) =
      ((s + s⁻¹ - Real.cos θ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos]; push_cast; rfl
  have hγ_real : isingDisp (s : ℂ) (θ : ℂ) =
      ((Real.log ((s + s⁻¹ - Real.cos θ) + Real.sqrt ((s + s⁻¹ - Real.cos θ) ^ 2 - 1)) : ℝ) : ℂ) := by
    unfold isingDisp; rw [hζ_eq]; exact (isingGamma_of_real_gt_one hreal_gt1).1
  have hγ_im0 : (isingDisp (s : ℂ) (θ : ℂ)).im = 0 := by rw [hγ_real]; simp
  have hexp_real : Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)) =
      ((Real.exp (-(isingDisp (s : ℂ) (θ : ℂ)).re) : ℝ) : ℂ) := by
    have h1 : -isingDisp (s : ℂ) (θ : ℂ) = ((-(isingDisp (s : ℂ) (θ : ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hγ_im0]
    rw [h1, Complex.ofReal_exp]
  let y₀ : ℝ := Real.exp (-(isingDisp (s : ℂ) (θ : ℂ)).re)
  have hy₀_pos : 0 < y₀ := Real.exp_pos _
  have hγ_re_pos : 0 < (isingDisp (s : ℂ) (θ : ℂ)).re := by
    unfold isingDisp; rw [hζ_eq]; exact (isingGamma_of_real_gt_one hreal_gt1).2
  have hy₀_lt1 : y₀ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ_re_pos)
  have hζ_slit : (s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (θ : ℂ) ∈ isingSlitDomain :=
    real_joukowsky_sub_cos_mem_slit hs θ
  have hy₀_quad_c : (y₀ : ℂ) + (y₀ : ℂ)⁻¹ = 2 * ((s + s⁻¹ - Real.cos θ : ℝ) : ℂ) := by
    rw [← hexp_real, ← Complex.exp_neg, neg_neg, add_comm]
    have hch := cosh_isingGamma hζ_slit
    change Complex.exp (isingDisp (s : ℂ) (θ : ℂ)) +
      Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)) = _
    conv_rhs => rw [← hζ_eq, ← hch]
    unfold isingDisp
    rw [Complex.cosh]; ring
  have hy₀_quad : y₀ + y₀⁻¹ = 2 * (s + s⁻¹ - Real.cos θ) :=
    Complex.ofReal_injective (by push_cast at hy₀_quad_c ⊢; exact hy₀_quad_c)
  obtain ⟨ham_pos, ham_lt_ap, hap_lt1, hap_quad, _⟩ := alphaMinus_alphaPlus_props hs
  have hap_pos : 0 < alphaPlus s := ham_pos.trans ham_lt_ap
  have hdiff_ge : 0 ≤ (y₀ + y₀⁻¹) - (alphaPlus s + (alphaPlus s)⁻¹) := by
    rw [hy₀_quad, hap_quad]; linarith only [Real.cos_le_one θ]
  have hfac : (y₀ + y₀⁻¹) - (alphaPlus s + (alphaPlus s)⁻¹) =
      (alphaPlus s - y₀) * (1 - alphaPlus s * y₀) / (alphaPlus s * y₀) := by
    field_simp [hap_pos.ne', hy₀_pos.ne']; ring
  rw [hfac] at hdiff_ge
  have hnum_ge : 0 ≤ (alphaPlus s - y₀) * (1 - alphaPlus s * y₀) := by
    have h := (le_div_iff₀ (mul_pos hap_pos hy₀_pos)).mp hdiff_ge
    simpa using h
  have h1m_pos : 0 < 1 - alphaPlus s * y₀ := by
    have h1 : alphaPlus s * y₀ < 1 * 1 :=
      mul_lt_mul'' hap_lt1 hy₀_lt1 hap_pos.le hy₀_pos.le
    linarith only [h1]
  have hy₀_le : y₀ ≤ alphaPlus s := by
    by_contra hgt
    push Not at hgt
    have hneg : (alphaPlus s - y₀) * (1 - alphaPlus s * y₀) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hgt) h1m_pos
    linarith only [hnum_ge, hneg]
  exact ⟨hexp_real, hy₀_pos, hy₀_le⟩

private lemma norm_yHolo_lt_one_on_closedUnitDisk {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {Z : ℂ} (hZ : Z ∈ slitDiskDomain s) (hZ_le : ‖Z‖ ≤ 1) :
    ‖yHolo s Z‖ < 1 := by
  obtain ⟨ham_pos, ham_lt_ap, hap_lt1, hap_quad, ham_quad⟩ := alphaMinus_alphaPlus_props hs
  have hap_pos : 0 < alphaPlus s := ham_pos.trans ham_lt_ap
  -- Step 1: `‖yHolo s W‖ ≠ 1` for every `W ∈ slitDiskDomain s` with `‖W‖ ≤ 1`!
  have hne_one : ∀ W ∈ slitDiskDomain s, ‖W‖ ≤ 1 → ‖yHolo s W‖ ≠ 1 := by
    intro W hW hW_le hnorm1
    have hW0 : W ≠ 0 := by
      intro h0; rw [h0, yHolo_zero, norm_zero] at hnorm1; exact zero_ne_one hnorm1
    let Y := yHolo s W
    have hY0 : Y ≠ 0 := fun h0 => by
      dsimp only [Y] at h0; rw [h0, norm_zero] at hnorm1; exact zero_ne_one hnorm1
    have hY_inv : Y⁻¹ = starRingEnd ℂ Y := by
      apply mul_left_cancel₀ hY0
      rw [mul_inv_cancel₀ hY0, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow,
        Complex.ofReal_one]
    have hY_sum : Y + Y⁻¹ = ((2 * Y.re : ℝ) : ℂ) := by
      rw [hY_inv]; apply Complex.ext <;> simp [two_mul]
    have hY_re_abs : |Y.re| ≤ 1 := (Complex.abs_re_le_norm Y).trans_eq hnorm1
    have hquad := joukowsky_yHolo hs hW hW0
    change (W + W⁻¹) + (Y + Y⁻¹) = 2 * ((s + s⁻¹ : ℝ) : ℂ) at hquad
    rw [hY_sum] at hquad
    let u : ℝ := s + s⁻¹ - Y.re
    have hC : 2 < s + s⁻¹ := joukowsky_gt_two_of_Ioo hs
    have hu_ge : s + s⁻¹ - 1 ≤ u := by dsimp only [u]; linarith only [(abs_le.mp hY_re_abs).2]
    have hu_le : u ≤ s + s⁻¹ + 1 := by dsimp only [u]; linarith only [(abs_le.mp hY_re_abs).1]
    have hu_gt1 : 1 < u := by linarith only [hC, hu_ge]
    have hW_sum : W + W⁻¹ = ((2 * u : ℝ) : ℂ) := by
      dsimp only [u]; push_cast at hquad ⊢; linear_combination hquad
    have hW_lt1 : ‖W‖ < 1 := by
      rcases lt_or_eq_of_le hW_le with hlt | heq1
      · exact hlt
      · exfalso
        have hW_inv : W⁻¹ = starRingEnd ℂ W := by
          apply mul_left_cancel₀ hW0
          rw [mul_inv_cancel₀ hW0, Complex.mul_conj, Complex.normSq_eq_norm_sq, heq1, one_pow,
            Complex.ofReal_one]
        have hW_re2 : W + W⁻¹ = ((2 * W.re : ℝ) : ℂ) := by
          rw [hW_inv]; apply Complex.ext <;> simp [two_mul]
        rw [hW_re2] at hW_sum
        have hre_eq : 2 * W.re = 2 * u := Complex.ofReal_injective hW_sum
        have hW_re_le1 : W.re ≤ 1 := (Complex.re_le_norm W).trans heq1.le
        linarith only [hre_eq, hW_re_le1, hu_gt1]
    have hW_im0 : W.im = 0 := by
      have him := congrArg Complex.im hW_sum
      rw [Complex.add_im, Complex.inv_im, Complex.ofReal_im] at him
      have hN_pos : 0 < Complex.normSq W := Complex.normSq_pos.mpr hW0
      have hN_lt1 : Complex.normSq W < 1 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith only [hW_lt1, norm_nonneg W]
      have hfac : W.im * (1 - (Complex.normSq W)⁻¹) = 0 := by
        have : W.im + -W.im / Complex.normSq W = W.im * (1 - (Complex.normSq W)⁻¹) := by ring
        linarith only [him, this]
      have hne_fac : 1 - (Complex.normSq W)⁻¹ ≠ 0 := by
        have hgt : 1 < (Complex.normSq W)⁻¹ := (one_lt_inv₀ hN_pos).mpr hN_lt1
        linarith only [hgt]
      exact (mul_eq_zero.mp hfac).resolve_right hne_fac
    let x : ℝ := W.re
    have hW_real : W = (x : ℂ) := Complex.ext rfl hW_im0
    have hx_ne : x ≠ 0 := fun h0 => hW0 (by rw [hW_real, h0, Complex.ofReal_zero])
    have hx_lt1 : |x| < 1 := by simpa [hW_real, Complex.norm_real] using hW_lt1
    have hx_sum : x + x⁻¹ = 2 * u :=
      Complex.ofReal_injective (by rw [← hW_sum, hW_real]; push_cast; rfl)
    have hx_pos : 0 < x := by
      by_contra hle; push Not at hle
      have hlt0 : x < 0 := lt_of_le_of_ne hle hx_ne
      have hneg : x + x⁻¹ < 0 := add_neg hlt0 (inv_lt_zero.mpr hlt0)
      linarith only [hx_sum, hneg, hu_gt1]
    have hx_le_ap : x ≤ alphaPlus s := by
      have hdiff : 0 ≤ (x + x⁻¹) - (alphaPlus s + (alphaPlus s)⁻¹) := by
        rw [hx_sum, hap_quad]; linarith only [hu_ge]
      have hfac : (x + x⁻¹) - (alphaPlus s + (alphaPlus s)⁻¹) =
          (alphaPlus s - x) * (1 - alphaPlus s * x) / (alphaPlus s * x) := by
        field_simp [hap_pos.ne', hx_pos.ne']; ring
      rw [hfac] at hdiff
      have hnum : 0 ≤ (alphaPlus s - x) * (1 - alphaPlus s * x) := by
        have h := (le_div_iff₀ (mul_pos hap_pos hx_pos)).mp hdiff
        simpa using h
      have h1m : 0 < 1 - alphaPlus s * x := by
        have h1 : alphaPlus s * x < 1 * 1 :=
          mul_lt_mul'' hap_lt1 (abs_lt.mp hx_lt1).2 hap_pos.le hx_pos.le
        linarith only [h1]
      by_contra hgt; push Not at hgt
      linarith only [hnum, mul_neg_of_neg_of_pos (sub_neg.mpr hgt) h1m]
    have ham_le_x : alphaMinus s ≤ x := by
      have hdiff : 0 ≤ (alphaMinus s + (alphaMinus s)⁻¹) - (x + x⁻¹) := by
        rw [hx_sum, ham_quad]; linarith only [hu_le]
      have hfac : (alphaMinus s + (alphaMinus s)⁻¹) - (x + x⁻¹) =
          (x - alphaMinus s) * (1 - alphaMinus s * x) / (alphaMinus s * x) := by
        field_simp [ham_pos.ne', hx_pos.ne']; ring
      rw [hfac] at hdiff
      have hnum : 0 ≤ (x - alphaMinus s) * (1 - alphaMinus s * x) := by
        have h := (le_div_iff₀ (mul_pos ham_pos hx_pos)).mp hdiff
        simpa using h
      have h1m : 0 < 1 - alphaMinus s * x := by
        have h1 : alphaMinus s * x < 1 * 1 :=
          mul_lt_mul'' (ham_lt_ap.trans hap_lt1) (abs_lt.mp hx_lt1).2 ham_pos.le hx_pos.le
        linarith only [h1]
      by_contra hlt; push Not at hlt
      linarith only [hnum, mul_neg_of_neg_of_pos (sub_neg.mpr hlt) h1m]
    have hslit := hW.2
    rw [hW_real] at hslit
    have hprod_real :
        (1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * (x : ℂ)) *
          starRingEnd ℂ (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * (x : ℂ)) =
        (((1 - (alphaMinus s)⁻¹ * x) * (1 - (alphaPlus s)⁻¹ * x) : ℝ) : ℂ) := by
      push_cast; simp
    rw [hprod_real, Complex.mem_slitPlane_iff, Complex.ofReal_re, Complex.ofReal_im] at hslit
    have hle0 : (1 - (alphaMinus s)⁻¹ * x) * (1 - (alphaPlus s)⁻¹ * x) ≤ 0 := by
      have h1 : 1 - (alphaMinus s)⁻¹ * x ≤ 0 := by
        have : 1 = (alphaMinus s)⁻¹ * alphaMinus s := (inv_mul_cancel₀ ham_pos.ne').symm
        have hmul : (alphaMinus s)⁻¹ * alphaMinus s ≤ (alphaMinus s)⁻¹ * x :=
          mul_le_mul_of_nonneg_left ham_le_x (inv_pos.mpr ham_pos).le
        linarith only [this, hmul]
      have h2 : 0 ≤ 1 - (alphaPlus s)⁻¹ * x := by
        have : 1 = (alphaPlus s)⁻¹ * alphaPlus s := (inv_mul_cancel₀ hap_pos.ne').symm
        have hmul : (alphaPlus s)⁻¹ * x ≤ (alphaPlus s)⁻¹ * alphaPlus s :=
          mul_le_mul_of_nonneg_left hx_le_ap (inv_pos.mpr hap_pos).le
        linarith only [this, hmul]
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    rcases hslit with hpos | him_ne
    · linarith only [hle0, hpos]
    · exact him_ne rfl
  -- Helper: radial IVT from `0` whenever `W.im ≠ 0 ∨ W.re < α_-`!
  have hrad_lt1 : ∀ W : ℂ, ‖W‖ ≤ 1 → (W.im ≠ 0 ∨ W.re < alphaMinus s) → ‖yHolo s W‖ < 1 := by
    intro W hW_le hW_off
    let γ : ℝ → ℂ := fun t => (t : ℂ) * W
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ slitDiskDomain s ∧ ‖γ t‖ ≤ 1 := by
      intro t ht
      have hnorm : ‖γ t‖ ≤ 1 := by
        dsimp only [γ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg W) ht.2).trans hW_le
      refine ⟨mem_slitDiskDomain_of_off_cut hs hnorm ?_, hnorm⟩
      rcases hW_off with him_ne | hre_lt
      · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · right; left
          dsimp only [γ]; simp only [Complex.ofReal_zero, zero_mul, Complex.zero_re]; exact ham_pos
        · left; dsimp only [γ]; simp [ht_pos.ne', him_ne]
      · right; left
        dsimp only [γ]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rcases le_or_gt W.re 0 with hle0 | hgt0
        · exact (mul_nonpos_of_nonneg_of_nonpos ht.1 hle0).trans_lt ham_pos
        · exact (mul_le_of_le_one_left hgt0.le ht.2).trans_lt hre_lt
    let g : ℝ → ℝ := fun t => ‖yHolo s (γ t)‖
    have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
      continuous_norm.comp_continuousOn ((differentiableOn_yHolo hs).continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        (fun t ht => (hγ_mem t ht).1))
    have hg0 : g 0 = 0 := by simp [g, γ, yHolo_zero]
    by_contra hge1; push Not at hge1
    have hg1 : 1 ≤ g 1 := by simpa [g, γ] using hge1
    obtain ⟨t₁, ht₁, hgt₁⟩ := intermediate_value_Icc zero_le_one hg_cont ⟨by linarith only [hg0], hg1⟩
    exact hne_one (γ t₁) (hγ_mem t₁ ht₁).1 (hγ_mem t₁ ht₁).2 hgt₁
  by_cases him : Z.im ≠ 0
  · exact hrad_lt1 Z hZ_le (Or.inl him)
  · push Not at him
    rcases lt_or_ge Z.re (alphaMinus s) with hlt | hge
    · exact hrad_lt1 Z hZ_le (Or.inr hlt)
    · have hre_gt : alphaPlus s < Z.re := by
        by_contra hle; push Not at hle
        have hZ_real : Z = (Z.re : ℂ) := Complex.ext rfl him
        have hslit := hZ.2
        rw [hZ_real] at hslit
        have hprod_real :
            (1 - (((alphaMinus s)⁻¹ : ℝ) : ℂ) * (Z.re : ℂ)) *
              starRingEnd ℂ (1 - (((alphaPlus s)⁻¹ : ℝ) : ℂ) * (Z.re : ℂ)) =
            (((1 - (alphaMinus s)⁻¹ * Z.re) * (1 - (alphaPlus s)⁻¹ * Z.re) : ℝ) : ℂ) := by
          push_cast; simp
        rw [hprod_real, Complex.mem_slitPlane_iff, Complex.ofReal_re, Complex.ofReal_im] at hslit
        have h1 : 1 - (alphaMinus s)⁻¹ * Z.re ≤ 0 := by
          have : 1 = (alphaMinus s)⁻¹ * alphaMinus s := (inv_mul_cancel₀ ham_pos.ne').symm
          have hmul : (alphaMinus s)⁻¹ * alphaMinus s ≤ (alphaMinus s)⁻¹ * Z.re :=
            mul_le_mul_of_nonneg_left hge (inv_pos.mpr ham_pos).le
          linarith only [this, hmul]
        have h2 : 0 ≤ 1 - (alphaPlus s)⁻¹ * Z.re := by
          have : 1 = (alphaPlus s)⁻¹ * alphaPlus s := (inv_mul_cancel₀ hap_pos.ne').symm
          have hmul : (alphaPlus s)⁻¹ * Z.re ≤ (alphaPlus s)⁻¹ * alphaPlus s :=
            mul_le_mul_of_nonneg_left hle (inv_pos.mpr hap_pos).le
          linarith only [this, hmul]
        have hle0 := mul_nonpos_of_nonpos_of_nonneg h1 h2
        rcases hslit with hpos | him_ne
        · linarith only [hle0, hpos]
        · exact him_ne rfl
      -- Connect `Complex.I` (`‖yHolo s I‖ < 1`) to `Z` (`Z.im = 0, Z.re > α_+`) along `(1 - t) * I + t * Z`!
      have hI_lt1 : ‖yHolo s Complex.I‖ < 1 :=
        hrad_lt1 Complex.I (by simp) (Or.inl (by simp))
      let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * Complex.I + (t : ℂ) * Z
      have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ slitDiskDomain s ∧ ‖γ t‖ ≤ 1 := by
        intro t ht
        have hnorm : ‖γ t‖ ≤ 1 := by
          dsimp only [γ]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2),
            abs_of_nonneg ht.1]
          nlinarith only [ht.1, ht.2, hZ_le]
        refine ⟨mem_slitDiskDomain_of_off_cut hs hnorm ?_, hnorm⟩
        rcases lt_or_eq_of_le ht.2 with ht_lt1 | rfl
        · left
          dsimp only [γ]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, him]
          linarith only [ht_lt1]
        · right; right; simpa [γ] using hre_gt
      let g : ℝ → ℝ := fun t => ‖yHolo s (γ t)‖
      have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
        continuous_norm.comp_continuousOn ((differentiableOn_yHolo hs).continuousOn.comp
          (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
            continuous_const).add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          (fun t ht => (hγ_mem t ht).1))
      have hg0 : g 0 < 1 := by simpa [g, γ] using hI_lt1
      by_contra hge1; push Not at hge1
      have hg1 : 1 ≤ g 1 := by simpa [g, γ] using hge1
      obtain ⟨t₁, ht₁, hgt₁⟩ := intermediate_value_Icc zero_le_one hg_cont ⟨hg0.le, hg1⟩
      exact hne_one (γ t₁) (hγ_mem t₁ ht₁).1 (hγ_mem t₁ ht₁).2 hgt₁

private lemma yHolo_exp_I_mul_ofReal {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    yHolo s (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)) := by
  obtain ⟨ham_pos, ham_lt_ap, hap_lt1, _, _⟩ := alphaMinus_alphaPlus_props hs
  let Z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hZ_norm : ‖Z‖ = 1 := by
    dsimp only [Z]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
  have hZ_mem : Z ∈ slitDiskDomain s := by
    refine mem_slitDiskDomain_of_off_cut hs hZ_norm.le ?_
    by_cases him : Z.im ≠ 0
    · exact Or.inl him
    · push Not at him
      have hsq : Z.re ^ 2 = 1 := by
        have h1 : Complex.normSq Z = 1 := by rw [Complex.normSq_eq_norm_sq, hZ_norm, one_pow]
        rw [Complex.normSq_apply, him] at h1; linarith only [h1]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact Or.inr (Or.inr (by linarith only [h1, hap_lt1]))
      · exact Or.inr (Or.inl (by linarith only [hm1, ham_pos]))
  have hZ0 : Z ≠ 0 := Complex.exp_ne_zero _
  have hy_lt1 : ‖yHolo s Z‖ < 1 := norm_yHolo_lt_one_on_closedUnitDisk hs hZ_mem hZ_norm.le
  have hy_ne : yHolo s Z ≠ 0 := mul_ne_zero hZ0 (etaHolo_ne_zero hs hZ_mem)
  obtain ⟨hexp_real, hy₀_pos, hy₀_le_ap⟩ := norm_exp_neg_isingDisp_le_alphaPlus hs θ
  let y₀ : ℂ := Complex.exp (-isingDisp (s : ℂ) (θ : ℂ))
  have hy₀_ne : y₀ ≠ 0 := Complex.exp_ne_zero _
  have hy₀_lt1 : ‖y₀‖ < 1 := by
    dsimp only [y₀]; rw [hexp_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy₀_pos]
    exact hy₀_le_ap.trans_lt hap_lt1
  have hZ_cos : Z + Z⁻¹ = 2 * Complex.cos (θ : ℂ) := by
    dsimp only [Z]
    rw [mul_comm Complex.I, ← Complex.exp_neg, Complex.cos]
    have h2 : -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I := by ring
    rw [h2]; ring
  have hquad1 : yHolo s Z + (yHolo s Z)⁻¹ =
      2 * ((s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (θ : ℂ)) := by
    have hq := joukowsky_yHolo hs hZ_mem hZ0
    rw [hZ_cos] at hq
    push_cast at hq ⊢; linear_combination hq
  have hζ_slit : (s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (θ : ℂ) ∈ isingSlitDomain :=
    real_joukowsky_sub_cos_mem_slit hs θ
  have hquad2 : y₀ + y₀⁻¹ = 2 * ((s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (θ : ℂ)) := by
    dsimp only [y₀, isingDisp]
    rw [← Complex.exp_neg, neg_neg]
    conv_rhs => rw [← cosh_isingGamma hζ_slit]
    rw [Complex.cosh]; ring
  exact eq_of_joukowsky_eq_of_norm_lt_one hy_ne hy₀_ne hy_lt1 hy₀_lt1 (hquad1.trans hquad2.symm)

/-- Right half-plane `{1 < U.re}` holomorphic Joukowsky disk root
`diskRootRight U = (U + U * (1 - U⁻²)^(1/2))⁻¹`. -/
@[expose] noncomputable def diskRootRight (U : ℂ) : ℂ :=
  (U + U * ((1 - (U ^ 2)⁻¹) ^ ((1 / 2 : ℝ) : ℂ)))⁻¹

private lemma diskRootRight_props {U : ℂ} (hU : 1 < U.re) :
    U ≠ 0 ∧ 1 - (U ^ 2)⁻¹ ∈ Complex.slitPlane ∧
      U + U * ((1 - (U ^ 2)⁻¹) ^ ((1 / 2 : ℝ) : ℂ)) ≠ 0 ∧
      diskRootRight U ≠ 0 ∧
      diskRootRight U + (diskRootRight U)⁻¹ = 2 * U ∧
      ‖diskRootRight U‖ < 1 := by
  have hU_norm_gt1 : 1 < ‖U‖ := hU.trans_le (Complex.re_le_norm U)
  have hU_ne : U ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hU_norm_gt1)
  have hU2_inv_lt1 : ‖(U ^ 2)⁻¹‖ < 1 := by
    rw [norm_inv, norm_pow]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hU_norm_gt1 two_ne_zero)
  have hslit : 1 - (U ^ 2)⁻¹ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hre := Complex.re_le_norm (U ^ 2)⁻¹
    rw [Complex.sub_re, Complex.one_re]; linarith only [hU2_inv_lt1, hre]
  let S : ℂ := (1 - (U ^ 2)⁻¹) ^ ((1 / 2 : ℝ) : ℂ)
  have hprod1 : (U + U * S) * (U - U * S) = 1 := by
    have hS2 : S ^ 2 = 1 - (U ^ 2)⁻¹ := cpow_half_sq _
    have h1 : (U + U * S) * (U - U * S) = U ^ 2 * (1 - S ^ 2) := by ring
    rw [h1, hS2]
    field_simp [pow_ne_zero 2 hU_ne]; ring
  have hden_ne : U + U * S ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod1; exact zero_ne_one hprod1
  have hz_ne : diskRootRight U ≠ 0 := inv_ne_zero hden_ne
  have hinv_eq : diskRootRight U = U - U * S := by
    unfold diskRootRight
    apply mul_left_cancel₀ hden_ne
    rw [mul_inv_cancel₀ hden_ne]; exact hprod1.symm
  have hquad : diskRootRight U + (diskRootRight U)⁻¹ = 2 * U := by
    have h2 : (diskRootRight U)⁻¹ = U + U * S := inv_inv (U + U * S)
    rw [h2, hinv_eq]; ring
  -- Now prove `‖diskRootRight U‖ < 1` by 1D IVT on convex `{W : ℂ | 1 < W.re}` from `(2 : ℂ)`!
  have hne_one_all : ∀ W : ℂ, 1 < W.re → ‖diskRootRight W‖ ≠ 1 := by
    intro W hW hnorm1
    have hW_norm_gt1 : 1 < ‖W‖ := hW.trans_le (Complex.re_le_norm W)
    have hW_ne : W ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hW_norm_gt1)
    let SW : ℂ := (1 - (W ^ 2)⁻¹) ^ ((1 / 2 : ℝ) : ℂ)
    have hpW : (W + W * SW) * (W - W * SW) = 1 := by
      have hSW2 : SW ^ 2 = 1 - (W ^ 2)⁻¹ := cpow_half_sq _
      have h1 : (W + W * SW) * (W - W * SW) = W ^ 2 * (1 - SW ^ 2) := by ring
      rw [h1, hSW2]; field_simp [hW_ne]; ring
    have hdW : W + W * SW ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpW; exact zero_ne_one hpW
    have hzW_ne : diskRootRight W ≠ 0 := inv_ne_zero hdW
    have hzW_eq : diskRootRight W = W - W * SW := by
      unfold diskRootRight; apply mul_left_cancel₀ hdW
      rw [mul_inv_cancel₀ hdW]; exact hpW.symm
    have hqW : diskRootRight W + (diskRootRight W)⁻¹ = 2 * W := by
      have h2 : (diskRootRight W)⁻¹ = W + W * SW := inv_inv (W + W * SW)
      rw [h2, hzW_eq]; ring
    have hinv_conj : (diskRootRight W)⁻¹ = starRingEnd ℂ (diskRootRight W) := by
      apply mul_left_cancel₀ hzW_ne
      rw [mul_inv_cancel₀ hzW_ne, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow,
        Complex.ofReal_one]
    have hre2 : diskRootRight W + (diskRootRight W)⁻¹ = ((2 * (diskRootRight W).re : ℝ) : ℂ) := by
      rw [hinv_conj]; apply Complex.ext <;> simp [two_mul]
    rw [hre2] at hqW
    have hre_eq : 2 * (diskRootRight W).re = 2 * W.re := by
      have := congrArg Complex.re hqW; simpa using this
    have hle1 : (diskRootRight W).re ≤ 1 := (Complex.re_le_norm _).trans hnorm1.le
    linarith only [hre_eq, hle1, hW]
  have h2_lt1 : ‖diskRootRight (2 : ℂ)‖ < 1 := by
    unfold diskRootRight
    have h34 : (1 : ℂ) - ((2 : ℂ) ^ 2)⁻¹ = ((3 / 4 : ℝ) : ℂ) := by push_cast; norm_num
    rw [h34]
    have hcpow_real : (((3 / 4 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) =
        (((3 / 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_cpow (by norm_num) (1 / 2 : ℝ)).symm
    rw [hcpow_real]
    have hden_real : (2 : ℂ) + (2 : ℂ) * (((3 / 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
        ((2 + 2 * (3 / 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hden_real, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ (3 / 4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    rw [abs_of_pos (by linarith only [hnn])]
    exact inv_lt_one_of_one_lt₀ (by linarith only [hnn])
  have hdiff_half : DifferentiableOn ℂ diskRootRight {W : ℂ | 1 < W.re} := by
    unfold diskRootRight
    have hW_ne_on : ∀ W ∈ {W : ℂ | 1 < W.re}, W ^ 2 ≠ 0 := fun W hW =>
      pow_ne_zero 2 (norm_pos_iff.mp (zero_lt_one.trans (hW.trans_le (Complex.re_le_norm W))))
    have hslit_on : ∀ W ∈ {W : ℂ | 1 < W.re}, 1 - (W ^ 2)⁻¹ ∈ Complex.slitPlane := by
      intro W hW
      have h1 : 1 < ‖W‖ := hW.trans_le (Complex.re_le_norm W)
      have h2 : ‖(W ^ 2)⁻¹‖ < 1 := by
        rw [norm_inv, norm_pow]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 two_ne_zero)
      rw [Complex.mem_slitPlane_iff]; left
      have hre := Complex.re_le_norm (W ^ 2)⁻¹
      rw [Complex.sub_re, Complex.one_re]; linarith only [h2, hre]
    have hden_ne_on : ∀ W ∈ {W : ℂ | 1 < W.re},
        W + W * ((1 - (W ^ 2)⁻¹) ^ ((1 / 2 : ℝ) : ℂ)) ≠ 0 := by
      intro W hW h0
      have hW0 : W ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hW.trans_le (Complex.re_le_norm W)))
      have hSW2 : ((1 - (W ^ 2)⁻¹) ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 = 1 - (W ^ 2)⁻¹ := cpow_half_sq _
      have hp : (W + W * ((1 - (W ^ 2)⁻¹) ^ ((1 / 2 : ℝ) : ℂ))) *
          (W - W * ((1 - (W ^ 2)⁻¹) ^ ((1 / 2 : ℝ) : ℂ))) = 1 := by
        have h1 : (W + W * ((1 - (W ^ 2)⁻¹) ^ ((1 / 2 : ℝ) : ℂ))) *
            (W - W * ((1 - (W ^ 2)⁻¹) ^ ((1 / 2 : ℝ) : ℂ))) =
            W ^ 2 * (1 - ((1 - (W ^ 2)⁻¹) ^ ((1 / 2 : ℝ) : ℂ)) ^ 2) := by ring
        rw [h1, hSW2]; field_simp [hW0]; ring
      rw [h0, zero_mul] at hp; exact zero_ne_one hp
    have hsub : DifferentiableOn ℂ (fun W : ℂ => 1 - (W ^ 2)⁻¹) {W : ℂ | 1 < W.re} :=
      (differentiableOn_const 1).sub ((differentiableOn_id.pow 2).inv hW_ne_on)
    exact (differentiableOn_id.add (differentiableOn_id.mul (hsub.cpow_const hslit_on))).inv
      hden_ne_on
  let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * (2 : ℂ) + (t : ℂ) * U
  have hγ_re : ∀ t ∈ Icc (0 : ℝ) 1, 1 < (γ t).re := by
    intro t ht
    dsimp only [γ]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, zero_mul]
    have h1 : 1 - t ≤ (1 - t) * 2 := by linarith only [ht.2]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · linarith only [hU]
    · have h2 : t * 1 < t * U.re := mul_lt_mul_of_pos_left hU ht_pos
      linarith only [h1, h2]
  let g : ℝ → ℝ := fun t => ‖diskRootRight (γ t)‖
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    continuous_norm.comp_continuousOn (hdiff_half.continuousOn.comp
      (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const).add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      hγ_re)
  have hg0 : g 0 < 1 := by simpa [g, γ] using h2_lt1
  have hlt1 : ‖diskRootRight U‖ < 1 := by
    by_contra hge1; push Not at hge1
    have hg1 : 1 ≤ g 1 := by simpa [g, γ] using hge1
    obtain ⟨t₁, ht₁, hgt₁⟩ := intermediate_value_Icc zero_le_one hg_cont ⟨hg0.le, hg1⟩
    exact hne_one_all (γ t₁) (hγ_re t₁ ht₁) hgt₁
  exact ⟨hU_ne, hslit, hden_ne, hz_ne, hquad, hlt1⟩

/-- Open annulus `{α_+(s) < ‖Y‖ < α_+(s)⁻¹}` containing `|Y| = 1`. -/
@[expose] noncomputable def annulusDomain (s : ℝ) : Set ℂ :=
  {Y : ℂ | alphaPlus s < ‖Y‖ ∧ ‖Y‖ < (alphaPlus s)⁻¹}

private lemma isOpen_annulusDomain (s : ℝ) : IsOpen (annulusDomain s) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

/-- Dual Joukowsky parameter `U(s, Y) = (s + s⁻¹) - (Y + Y⁻¹) / 2`. -/
@[expose] noncomputable def uOfY (s : ℝ) (Y : ℂ) : ℂ :=
  ((s + s⁻¹ : ℝ) : ℂ) - (Y + Y⁻¹) / 2

/-- Dual holomorphic annulus root `zFromY s Y = diskRootRight (uOfY s Y)` solving
`(z + z⁻¹) + (Y + Y⁻¹) = 2(s + s⁻¹)` with `‖zFromY s Y‖ < 1` on `annulusDomain s`. -/
@[expose] noncomputable def zFromY (s : ℝ) (Y : ℂ) : ℂ :=
  diskRootRight (uOfY s Y)

private lemma re_uOfY_gt_one {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {Y : ℂ} (hY : Y ∈ annulusDomain s) :
    1 < (uOfY s Y).re ∧ Y ≠ 0 := by
  obtain ⟨ham_pos, ham_lt_ap, _, hap_quad, _⟩ := alphaMinus_alphaPlus_props hs
  have hap_pos : 0 < alphaPlus s := ham_pos.trans ham_lt_ap
  have hY_norm_pos : 0 < ‖Y‖ := hap_pos.trans hY.1
  have hY_ne : Y ≠ 0 := norm_pos_iff.mp hY_norm_pos
  let r : ℝ := ‖Y‖
  have hr_prod_neg : (r - alphaPlus s) * (r - (alphaPlus s)⁻¹) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hY.1) (sub_neg.mpr hY.2)
  have hr_sum_lt : r + r⁻¹ < alphaPlus s + (alphaPlus s)⁻¹ := by
    have hmul : r ^ 2 + 1 < r * (alphaPlus s + (alphaPlus s)⁻¹) := by
      have hexp : (r - alphaPlus s) * (r - (alphaPlus s)⁻¹) =
          r ^ 2 - r * (alphaPlus s + (alphaPlus s)⁻¹) + alphaPlus s * (alphaPlus s)⁻¹ := by ring
      rw [mul_inv_cancel₀ hap_pos.ne'] at hexp
      linarith only [hr_prod_neg, hexp]
    have hdiv := (div_lt_iff₀ hY_norm_pos).mpr (by linarith only [hmul] :
      r ^ 2 + 1 < (alphaPlus s + (alphaPlus s)⁻¹) * r)
    dsimp only [r] at hdiv ⊢
    convert hdiv using 1
    field_simp [hY_norm_pos.ne']
  rw [hap_quad] at hr_sum_lt
  have hre_bound : (Y + Y⁻¹).re ≤ r + r⁻¹ := by
    refine (Complex.re_le_norm (Y + Y⁻¹)).trans ?_
    refine (norm_add_le Y Y⁻¹).trans ?_
    rw [norm_inv]
  unfold uOfY
  rw [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re]
  exact ⟨by linarith only [hr_sum_lt, hre_bound], hY_ne⟩

private lemma differentiableOn_zFromY {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    DifferentiableOn ℂ (zFromY s) (annulusDomain s) := by
  have hU_diff : DifferentiableOn ℂ (uOfY s) (annulusDomain s) := by
    unfold uOfY
    exact (differentiableOn_const _).sub
      ((differentiableOn_id.add (differentiableOn_id.inv fun _ hY => (re_uOfY_gt_one hs hY).2)).div_const 2)
  have hdisk_diff : DifferentiableOn ℂ diskRootRight {W : ℂ | 1 < W.re} := by
    unfold diskRootRight
    have hW2 : ∀ W ∈ {W : ℂ | 1 < W.re}, W ^ 2 ≠ 0 := fun W hW =>
      pow_ne_zero 2 (diskRootRight_props hW).1
    have hsub : DifferentiableOn ℂ (fun W : ℂ => 1 - (W ^ 2)⁻¹) {W : ℂ | 1 < W.re} :=
      (differentiableOn_const 1).sub ((differentiableOn_id.pow 2).inv hW2)
    exact (differentiableOn_id.add (differentiableOn_id.mul
      (hsub.cpow_const fun _ hW => (diskRootRight_props hW).2.1))).inv
      fun _ hW => (diskRootRight_props hW).2.2.1
  exact hdisk_diff.comp hU_diff fun _ hY => (re_uOfY_gt_one hs hY).1

private lemma zFromY_props {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {Y : ℂ} (hY : Y ∈ annulusDomain s) :
    zFromY s Y ≠ 0 ∧ ‖zFromY s Y‖ < 1 ∧
      (zFromY s Y + (zFromY s Y)⁻¹) + (Y + Y⁻¹) = 2 * ((s + s⁻¹ : ℝ) : ℂ) := by
  have hre := (re_uOfY_gt_one hs hY).1
  have hp := diskRootRight_props hre
  refine ⟨hp.2.2.2.1, hp.2.2.2.2.2, ?_⟩
  change (diskRootRight (uOfY s Y) + (diskRootRight (uOfY s Y))⁻¹) + (Y + Y⁻¹) = _
  rw [hp.2.2.2.2.1]; unfold uOfY; ring

private lemma deriv_zFromY_joukowsky {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {Y : ℂ} (hY : Y ∈ annulusDomain s) :
    (1 - ((zFromY s Y) ^ 2)⁻¹) * deriv (zFromY s) Y = -(1 - (Y ^ 2)⁻¹) := by
  have hY_ne : Y ≠ 0 := (re_uOfY_gt_one hs hY).2
  obtain ⟨hz_ne, _, _⟩ := zFromY_props hs hY
  have hz_at : HasDerivAt (zFromY s) (deriv (zFromY s) Y) Y :=
    ((differentiableOn_zFromY hs).differentiableAt
      ((isOpen_annulusDomain s).mem_nhds hY)).hasDerivAt
  have hlhs : HasDerivAt (fun W => zFromY s W + (zFromY s W)⁻¹)
      ((1 - ((zFromY s Y) ^ 2)⁻¹) * deriv (zFromY s) Y) Y := by
    refine (hz_at.add (hz_at.inv hz_ne)).congr_deriv ?_
    field_simp [hz_ne]; ring
  have hrhs : HasDerivAt (fun W : ℂ => 2 * ((s + s⁻¹ : ℝ) : ℂ) - (W + W⁻¹))
      (-(1 - (Y ^ 2)⁻¹)) Y := by
    have hid : HasDerivAt (fun W : ℂ => W) 1 Y := hasDerivAt_id Y
    refine ((hid.add (hid.inv hY_ne)).const_sub (2 * ((s + s⁻¹ : ℝ) : ℂ))).congr_deriv ?_
    field_simp [hY_ne]; ring
  have hev : (fun W => zFromY s W + (zFromY s W)⁻¹) =ᶠ[𝓝 Y]
      (fun W : ℂ => 2 * ((s + s⁻¹ : ℝ) : ℂ) - (W + W⁻¹)) := by
    filter_upwards [(isOpen_annulusDomain s).mem_nhds hY] with W hW
    have hq := (zFromY_props hs hW).2.2
    linear_combination hq
  exact (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs

private lemma zFromY_exp_I_mul_ofReal {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    zFromY s (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (-isingDisp (s : ℂ) (φ : ℂ)) := by
  obtain ⟨ham_pos, ham_lt_ap, hap_lt1, _, _⟩ := alphaMinus_alphaPlus_props hs
  have hap_pos : 0 < alphaPlus s := ham_pos.trans ham_lt_ap
  let Y : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hY_norm : ‖Y‖ = 1 := by
    dsimp only [Y]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I φ
  have hY_ann : Y ∈ annulusDomain s := by
    refine ⟨?_, ?_⟩ <;> rw [hY_norm]
    · exact hap_lt1
    · exact (one_lt_inv₀ hap_pos).mpr hap_lt1
  obtain ⟨hz_ne, hz_lt1, hquad⟩ := zFromY_props hs hY_ann
  have hY_cos : Y + Y⁻¹ = 2 * Complex.cos (φ : ℂ) := by
    dsimp only [Y]
    rw [mul_comm Complex.I, ← Complex.exp_neg, Complex.cos]
    have h2 : -((φ : ℂ) * Complex.I) = -(φ : ℂ) * Complex.I := by ring
    rw [h2]; ring
  have hquad1 : zFromY s Y + (zFromY s Y)⁻¹ =
      2 * ((s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (φ : ℂ)) := by
    rw [hY_cos] at hquad
    push_cast at hquad ⊢; linear_combination hquad
  obtain ⟨hexp_real, hy₀_pos, hy₀_le_ap⟩ := norm_exp_neg_isingDisp_le_alphaPlus hs φ
  let y₀ : ℂ := Complex.exp (-isingDisp (s : ℂ) (φ : ℂ))
  have hy₀_ne : y₀ ≠ 0 := Complex.exp_ne_zero _
  have hy₀_lt1 : ‖y₀‖ < 1 := by
    dsimp only [y₀]; rw [hexp_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy₀_pos]
    exact hy₀_le_ap.trans_lt hap_lt1
  have hζ_slit : (s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (φ : ℂ) ∈ isingSlitDomain :=
    real_joukowsky_sub_cos_mem_slit hs φ
  have hquad2 : y₀ + y₀⁻¹ = 2 * ((s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (φ : ℂ)) := by
    dsimp only [y₀, isingDisp]
    rw [← Complex.exp_neg, neg_neg]
    conv_rhs => rw [← cosh_isingGamma hζ_slit]
    rw [Complex.cosh]; ring
  exact eq_of_joukowsky_eq_of_norm_lt_one hz_ne hy₀_ne hz_lt1 hy₀_lt1 (hquad1.trans hquad2.symm)

private lemma stage1_homotopy_mem_and_yHolo_circle {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    let r₀ : ℝ := (alphaPlus s + 1) / 2
    (∀ θ : ℝ, ((r₀ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ∈ annulusDomain s) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-Real.pi) Real.pi,
      let Z := ((1 - t : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
        (t : ℂ) * zFromY s ((r₀ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))
      Z ∈ slitDiskDomain s ∧ ‖yHolo s Z‖ < 1) ∧
    (∀ θ ∈ Icc (-Real.pi) Real.pi,
      yHolo s (zFromY s ((r₀ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) =
        (r₀ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) := by
  obtain ⟨ham_pos, ham_lt_ap, hap_lt1, hap_quad, ham_quad⟩ := alphaMinus_alphaPlus_props hs
  have hap_pos : 0 < alphaPlus s := ham_pos.trans ham_lt_ap
  intro r₀
  have hr₀_gt_ap : alphaPlus s < r₀ := by dsimp only [r₀]; linarith only [hap_lt1]
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith only [hap_lt1]
  have hr₀_pos : 0 < r₀ := hap_pos.trans hr₀_gt_ap
  have hap_inv_gt1 : 1 < (alphaPlus s)⁻¹ := (one_lt_inv₀ hap_pos).mpr hap_lt1
  have hann : ∀ θ : ℝ, ((r₀ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) ∈ annulusDomain s := by
    intro θ
    have hnorm : ‖(r₀ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))‖ = r₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos,
        show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨by rw [hnorm]; exact hr₀_gt_ap, by rw [hnorm]; exact hr₀_lt1.trans hap_inv_gt1⟩
  have hhom : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-Real.pi) Real.pi,
      let Z := ((1 - t : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
        (t : ℂ) * zFromY s ((r₀ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))
      Z ∈ slitDiskDomain s ∧ ‖yHolo s Z‖ < 1 := by
    intro t ht θ hθ Z
    let Yθ : ℂ := (r₀ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
    let z₁ : ℂ := zFromY s Yθ
    obtain ⟨hz₁_ne, hz₁_lt1, hz₁_quad⟩ := zFromY_props hs (hann θ)
    have he_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
    have hZ_le1 : ‖Z‖ ≤ 1 := by
      dsimp only [Z]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, he_norm, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2),
        abs_of_nonneg ht.1]
      nlinarith only [ht.1, ht.2, hz₁_lt1.le]
    -- Compute `Yθ + Yθ⁻¹` explicitly in `re` and `im`!
    have hYθ_inv : Yθ⁻¹ = ((r₀⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      dsimp only [Yθ]
      rw [_root_.mul_inv_rev, ← Complex.exp_neg, neg_mul, neg_neg, ← Complex.ofReal_inv, mul_comm]
    have hYθ_im : (Yθ + Yθ⁻¹).im = (r₀⁻¹ - r₀) * Real.sin θ := by
      rw [hYθ_inv]; dsimp only [Yθ]
      have he1 : Complex.exp (-Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have he2 : Complex.exp (Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      rw [he1, he2]
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hYθ_re : (Yθ + Yθ⁻¹).re = (r₀ + r₀⁻¹) * Real.cos θ := by
      rw [hYθ_inv]; dsimp only [Yθ]
      have he1 : Complex.exp (-Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have he2 : Complex.exp (Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      rw [he1, he2]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    --Relate `z₁.im` to `Real.sin θ` via `(z₁ + z₁⁻¹).im = -(Yθ + Yθ⁻¹).im`!
    have hz₁_im_eq : z₁.im * (1 - (Complex.normSq z₁)⁻¹) = -((r₀⁻¹ - r₀) * Real.sin θ) := by
      have him_q := congrArg Complex.im hz₁_quad
      rw [Complex.add_im, Complex.add_im, Complex.inv_im, hYθ_im] at him_q
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, add_zero] at him_q
      have hrew : z₁.im + -z₁.im / Complex.normSq z₁ =
          z₁.im * (1 - (Complex.normSq z₁)⁻¹) := by ring
      linarith only [him_q, hrew]
    have hN_pos : 0 < Complex.normSq z₁ := Complex.normSq_pos.mpr hz₁_ne
    have hN_lt1 : Complex.normSq z₁ < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith only [hz₁_lt1, norm_nonneg z₁]
    have h1mN_neg : 1 - (Complex.normSq z₁)⁻¹ < 0 := by
      have hgt : 1 < (Complex.normSq z₁)⁻¹ := (one_lt_inv₀ hN_pos).mpr hN_lt1
      linarith only [hgt]
    have hr₀_diff_pos : 0 < r₀⁻¹ - r₀ := by
      have hgt : 1 < r₀⁻¹ := (one_lt_inv₀ hr₀_pos).mpr hr₀_lt1
      linarith only [hr₀_lt1, hgt]
    have hZ_def : Z = ((1 - t : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (t : ℂ) * z₁ := rfl
    have hZ_mem : Z ∈ slitDiskDomain s := by
      refine mem_slitDiskDomain_of_off_cut hs hZ_le1 ?_
      by_cases hsin : Real.sin θ ≠ 0
      · left
        have he_im : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
          rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
        have hz₁_im_sign : 0 < z₁.im * Real.sin θ := by
          have hmul_sin := congrArg (fun x => x * Real.sin θ) hz₁_im_eq
          have hrhs_neg : -((r₀⁻¹ - r₀) * Real.sin θ) * Real.sin θ < 0 := by
            have : -((r₀⁻¹ - r₀) * Real.sin θ) * Real.sin θ =
                -((r₀⁻¹ - r₀) * Real.sin θ ^ 2) := by ring
            rw [this]
            exact neg_neg_of_pos (mul_pos hr₀_diff_pos (sq_pos_of_ne_zero hsin))
          have hlhs_eq : z₁.im * (1 - (Complex.normSq z₁)⁻¹) * Real.sin θ =
              (z₁.im * Real.sin θ) * (1 - (Complex.normSq z₁)⁻¹) := by ring
          rw [hlhs_eq] at hmul_sin
          by_contra hle; push Not at hle
          have hnn : 0 ≤ (z₁.im * Real.sin θ) * (1 - (Complex.normSq z₁)⁻¹) :=
            mul_nonneg_of_nonpos_of_nonpos hle h1mN_neg.le
          linarith only [hmul_sin, hrhs_neg, hnn]
        have hZ_im : Z.im = (1 - t) * Real.sin θ + t * z₁.im := by
          rw [hZ_def, Complex.add_im, Complex.mul_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, he_im]
          ring
        intro hZ_im0
        have hmul0 : Z.im * Real.sin θ = 0 := by rw [hZ_im0, zero_mul]
        rw [hZ_im] at hmul0
        have hexp : ((1 - t) * Real.sin θ + t * z₁.im) * Real.sin θ =
            (1 - t) * Real.sin θ ^ 2 + t * (z₁.im * Real.sin θ) := by ring
        rw [hexp] at hmul0
        have hsin2_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · rw [sub_zero, one_mul, zero_mul, add_zero] at hmul0
          linarith only [hmul0, hsin2_pos]
        · have h1 : 0 ≤ (1 - t) * Real.sin θ ^ 2 :=
            mul_nonneg (sub_nonneg.mpr ht.2) hsin2_pos.le
          have h2 : 0 < t * (z₁.im * Real.sin θ) := mul_pos ht_pos hz₁_im_sign
          linarith only [hmul0, h1, h2]
      · push Not at hsin
        -- On `[-π, π]`, `sin θ = 0` implies `cos θ = 1` (`θ = 0`) or `cos θ = -1` (`θ = ±π`)!
        have hz₁_im0 : z₁.im = 0 := by
          rw [hsin, mul_zero, neg_zero] at hz₁_im_eq
          exact (mul_eq_zero.mp hz₁_im_eq).resolve_right h1mN_neg.ne
        have hz₁_real : z₁ = (z₁.re : ℂ) := Complex.ext rfl hz₁_im0
        have hz₁_re_ne : z₁.re ≠ 0 := fun h0 =>
          hz₁_ne (by show z₁ = 0; rw [hz₁_real, h0, Complex.ofReal_zero])
        have hz₁_re_abs : |z₁.re| < 1 := by
          have h1 : ‖z₁‖ < 1 := hz₁_lt1
          rw [hz₁_real, Complex.norm_real, Real.norm_eq_abs] at h1
          exact h1
        have hre_quad : z₁.re + (z₁.re)⁻¹ = 2 * (s + s⁻¹) - (r₀ + r₀⁻¹) * Real.cos θ := by
          have hre_q := congrArg Complex.re hz₁_quad
          rw [Complex.add_re, hYθ_re] at hre_q
          have hz_re_sum : (z₁ + z₁⁻¹).re = z₁.re + (z₁.re)⁻¹ := by
            conv_lhs => rw [hz₁_real]
            rw [← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.ofReal_re]
          rw [hz_re_sum] at hre_q
          simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero] at hre_q
          linarith only [hre_q]
        have hr₀_sum_gt2 : 2 < r₀ + r₀⁻¹ := joukowsky_gt_two_of_Ioo ⟨hr₀_pos, hr₀_lt1⟩
        have hr₀_sum_lt : r₀ + r₀⁻¹ < 2 * (s + s⁻¹ - 1) := by
          have hneg : (r₀ - alphaPlus s) * (r₀ - (alphaPlus s)⁻¹) < 0 :=
            mul_neg_of_pos_of_neg (sub_pos.mpr hr₀_gt_ap)
              (sub_neg.mpr (hr₀_lt1.trans hap_inv_gt1))
          have hexp : (r₀ - alphaPlus s) * (r₀ - (alphaPlus s)⁻¹) =
              r₀ ^ 2 - r₀ * (alphaPlus s + (alphaPlus s)⁻¹) +
                alphaPlus s * (alphaPlus s)⁻¹ := by ring
          rw [mul_inv_cancel₀ hap_pos.ne', hap_quad] at hexp
          have hdiv := (div_lt_iff₀ hr₀_pos).mpr
            (by linarith only [hneg, hexp] : r₀ ^ 2 + 1 < 2 * (s + s⁻¹ - 1) * r₀)
          convert hdiv using 1; field_simp [hr₀_pos.ne']
        have hz₁_re_pos : 0 < z₁.re := by
          have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
          have hprod_le : (r₀ + r₀⁻¹) * Real.cos θ ≤ r₀ + r₀⁻¹ :=
            mul_le_of_le_one_right (by positivity) hcos_le1
          have hsum_gt2 : 2 < z₁.re + (z₁.re)⁻¹ := by
            linarith only [hre_quad, hprod_le, hr₀_sum_lt]
          by_contra hle; push Not at hle
          have hlt0 : z₁.re < 0 := lt_of_le_of_ne hle hz₁_re_ne
          have hneg : z₁.re + (z₁.re)⁻¹ < 0 := add_neg hlt0 (inv_lt_zero.mpr hlt0)
          linarith only [hsum_gt2, hneg]
        have hcos_sq : Real.cos θ ^ 2 = 1 := by
          have h1 := Real.sin_sq_add_cos_sq θ
          rw [hsin, zero_pow two_ne_zero, zero_add] at h1; exact h1
        have he_re : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
          rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
        have hZ_re : Z.re = (1 - t) * Real.cos θ + t * z₁.re := by
          rw [hZ_def, Complex.add_re, Complex.mul_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, he_re]
          ring
        rcases sq_eq_one_iff.mp hcos_sq with hcos1 | hcosm1
        · right; right
          -- `cos θ = 1`: `z₁.re > α_+` and `cos θ = 1 > α_+`!
          have hz₁_gt_ap : alphaPlus s < z₁.re := by
            rw [hcos1, mul_one] at hre_quad
            have hdiff_neg : (z₁.re + (z₁.re)⁻¹) - (alphaPlus s + (alphaPlus s)⁻¹) < 0 := by
              rw [hre_quad, hap_quad]; linarith only [hr₀_sum_gt2]
            have hfac : (z₁.re + (z₁.re)⁻¹) - (alphaPlus s + (alphaPlus s)⁻¹) =
                (alphaPlus s - z₁.re) * (1 - alphaPlus s * z₁.re) / (alphaPlus s * z₁.re) := by
              field_simp [hap_pos.ne', hz₁_re_ne]; ring
            rw [hfac] at hdiff_neg
            have h1m_pos : 0 < 1 - alphaPlus s * z₁.re := by
              have h1 : alphaPlus s * z₁.re < 1 * 1 :=
                mul_lt_mul'' hap_lt1 (abs_lt.mp hz₁_re_abs).2 hap_pos.le hz₁_re_pos.le
              linarith only [h1]
            by_contra hle; push Not at hle
            have hnn : 0 ≤ (alphaPlus s - z₁.re) * (1 - alphaPlus s * z₁.re) /
                (alphaPlus s * z₁.re) :=
              div_nonneg (mul_nonneg (sub_nonneg.mpr hle) h1m_pos.le)
                (mul_pos hap_pos hz₁_re_pos).le
            linarith only [hdiff_neg, hnn]
          rw [hZ_re, hcos1]
          have h1 : (1 - t) * alphaPlus s ≤ (1 - t) * 1 :=
            mul_le_mul_of_nonneg_left hap_lt1.le (sub_nonneg.mpr ht.2)
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · linarith only [hap_lt1]
          · have h2 : t * alphaPlus s < t * z₁.re := mul_lt_mul_of_pos_left hz₁_gt_ap ht_pos
            linarith only [h1, h2]
        · right; left
          -- `cos θ = -1`: `z₁.re < α_-` and `cos θ = -1 < α_-`!
          have hz₁_lt_am : z₁.re < alphaMinus s := by
            rw [hcosm1, mul_neg_one, sub_neg_eq_add] at hre_quad
            have hdiff_pos : 0 < (z₁.re + (z₁.re)⁻¹) - (alphaMinus s + (alphaMinus s)⁻¹) := by
              rw [hre_quad, ham_quad]; linarith only [hr₀_sum_gt2]
            have hfac : (z₁.re + (z₁.re)⁻¹) - (alphaMinus s + (alphaMinus s)⁻¹) =
                (alphaMinus s - z₁.re) * (1 - alphaMinus s * z₁.re) / (alphaMinus s * z₁.re) := by
              field_simp [ham_pos.ne', hz₁_re_ne]; ring
            rw [hfac] at hdiff_pos
            have h1m_pos : 0 < 1 - alphaMinus s * z₁.re := by
              have h1 : alphaMinus s * z₁.re < 1 * 1 :=
                mul_lt_mul'' (ham_lt_ap.trans hap_lt1) (abs_lt.mp hz₁_re_abs).2
                  ham_pos.le hz₁_re_pos.le
              linarith only [h1]
            by_contra hge; push Not at hge
            have hnp : (alphaMinus s - z₁.re) * (1 - alphaMinus s * z₁.re) /
                (alphaMinus s * z₁.re) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) h1m_pos.le)
                (mul_pos ham_pos hz₁_re_pos).le
            linarith only [hdiff_pos, hnp]
          rw [hZ_re, hcosm1]
          have hm1_lt : (-1 : ℝ) < alphaMinus s := by linarith only [ham_pos]
          have h1 : (1 - t) * (-1) ≤ (1 - t) * alphaMinus s :=
            mul_le_mul_of_nonneg_left hm1_lt.le (sub_nonneg.mpr ht.2)
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · linarith only [hm1_lt]
          · have h2 : t * z₁.re < t * alphaMinus s := mul_lt_mul_of_pos_left hz₁_lt_am ht_pos
            linarith only [h1, h2]
    exact ⟨hZ_mem, norm_yHolo_lt_one_on_closedUnitDisk hs hZ_mem hZ_le1⟩
  refine ⟨hann, hhom, fun θ hθ => ?_⟩
  let Yθ : ℂ := (r₀ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  let z₁ : ℂ := zFromY s Yθ
  obtain ⟨hz₁_ne, _, hz₁_quad⟩ := zFromY_props hs (hann θ)
  have hz₁_mem_and_lt := hhom 1 (right_mem_Icc.mpr zero_le_one) θ hθ
  have hz₁_eq_hom : ((1 - (1 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
      ((1 : ℝ) : ℂ) * z₁ = z₁ := by simp
  rw [hz₁_eq_hom] at hz₁_mem_and_lt
  have hy₁_ne : yHolo s z₁ ≠ 0 := mul_ne_zero hz₁_ne (etaHolo_ne_zero hs hz₁_mem_and_lt.1)
  have hYθ_ne : Yθ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
    (Complex.exp_ne_zero _)
  have hYθ_lt1 : ‖Yθ‖ < 1 := by
    dsimp only [Yθ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos,
      show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr₀_lt1
  have hq_y₁ := joukowsky_yHolo hs hz₁_mem_and_lt.1 hz₁_ne
  have heq_j : yHolo s z₁ + (yHolo s z₁)⁻¹ = Yθ + Yθ⁻¹ := by
    linear_combination hq_y₁ - hz₁_quad
  exact eq_of_joukowsky_eq_of_norm_lt_one hy₁_ne hYθ_ne hz₁_mem_and_lt.2 hYθ_lt1 heq_j

/-! ## Section 2: 1D Contour Swap & `n`-Dimensional `(M, N) ↔ (N, M)` Lattice Rotation Symmetry -/

/-- Left pair-kernel form `-(Za - Zb)^2 / (Za * Zb) * (Ya * Yb) / (1 - Ya * Yb)^2`. -/
@[expose] noncomputable def pairLeft (Za Ya Zb Yb : ℂ) : ℂ :=
  -(Za - Zb) ^ 2 / (Za * Zb) * (Ya * Yb) / (1 - Ya * Yb) ^ 2

/-- Right pair-kernel form `-(Ya - Yb)^2 / (Ya * Yb) * (Za * Zb) / (1 - Za * Zb)^2`. -/
@[expose] noncomputable def pairRight (Za Ya Zb Yb : ℂ) : ℂ :=
  -(Ya - Yb) ^ 2 / (Ya * Yb) * (Za * Zb) / (1 - Za * Zb) ^ 2

private lemma continuous_pairLeft_of {α : Type*} [TopologicalSpace α]
    {Za Ya Zb Yb : α → ℂ}
    (hZa : Continuous Za) (hYa : Continuous Ya)
    (hZb : Continuous Zb) (hYb : Continuous Yb)
    (hZa0 : ∀ x, Za x ≠ 0) (hZb0 : ∀ x, Zb x ≠ 0)
    (h1mY : ∀ x, 1 - Ya x * Yb x ≠ 0) :
    Continuous (fun x => pairLeft (Za x) (Ya x) (Zb x) (Yb x)) := by
  unfold pairLeft
  have hnum1 : Continuous (fun x => -(Za x - Zb x) ^ 2) := ((hZa.sub hZb).pow 2).neg
  have hden1 : Continuous (fun x => Za x * Zb x) := hZa.mul hZb
  have hnum2 : Continuous (fun x => Ya x * Yb x) := hYa.mul hYb
  have hden2 : Continuous (fun x => (1 - Ya x * Yb x) ^ 2) :=
    ((continuous_const (y := (1 : ℂ))).sub (hYa.mul hYb)).pow 2
  exact ((hnum1.div hden1 fun x => mul_ne_zero (hZa0 x) (hZb0 x)).mul hnum2).div
    hden2 fun x => pow_ne_zero 2 (h1mY x)

private lemma continuous_pairRight_of {α : Type*} [TopologicalSpace α]
    {Za Ya Zb Yb : α → ℂ}
    (hZa : Continuous Za) (hYa : Continuous Ya)
    (hZb : Continuous Zb) (hYb : Continuous Yb)
    (hYa0 : ∀ x, Ya x ≠ 0) (hYb0 : ∀ x, Yb x ≠ 0)
    (h1mZ : ∀ x, 1 - Za x * Zb x ≠ 0) :
    Continuous (fun x => pairRight (Za x) (Ya x) (Zb x) (Yb x)) := by
  unfold pairRight
  have hnum1 : Continuous (fun x => -(Ya x - Yb x) ^ 2) := ((hYa.sub hYb).pow 2).neg
  have hden1 : Continuous (fun x => Ya x * Yb x) := hYa.mul hYb
  have hnum2 : Continuous (fun x => Za x * Zb x) := hZa.mul hZb
  have hden2 : Continuous (fun x => (1 - Za x * Zb x) ^ 2) :=
    ((continuous_const (y := (1 : ℂ))).sub (hZa.mul hZb)).pow 2
  exact ((hnum1.div hden1 fun x => mul_ne_zero (hYa0 x) (hYb0 x)).mul hnum2).div
    hden2 fun x => pow_ne_zero 2 (h1mZ x)

/-- **Algebraic Curve Pair-Kernel Swap Identity:**
On the Ising dispersion curve `(Za + Za⁻¹) + (Ya + Ya⁻¹) = (Zb + Zb⁻¹) + (Yb + Yb⁻¹)`,
`pairLeft Za Ya Zb Yb = pairRight Za Ya Zb Yb`. -/
public theorem pairLeft_eq_pairRight_on_curve {Za Ya Zb Yb : ℂ}
    (hZa : Za ≠ 0) (hYa : Ya ≠ 0) (hZb : Zb ≠ 0) (hYb : Yb ≠ 0)
    (hYab : 1 - Ya * Yb ≠ 0) (hZab : 1 - Za * Zb ≠ 0)
    (hcurve : (Za + Za⁻¹) + (Ya + Ya⁻¹) = (Zb + Zb⁻¹) + (Yb + Yb⁻¹)) :
    pairLeft Za Ya Zb Yb = pairRight Za Ya Zb Yb := by
  have hrel : (Za - Zb) * (Za * Zb - 1) * (Ya * Yb) +
      (Ya - Yb) * (Ya * Yb - 1) * (Za * Zb) = 0 := by
    have hsub : ((Za + Za⁻¹) - (Zb + Zb⁻¹)) + ((Ya + Ya⁻¹) - (Yb + Yb⁻¹)) = 0 := by
      linear_combination hcurve
    have hmul := congrArg (fun t => t * (Za * Zb * Ya * Yb)) hsub
    rw [zero_mul] at hmul
    have hrew : (((Za + Za⁻¹) - (Zb + Zb⁻¹)) + ((Ya + Ya⁻¹) - (Yb + Yb⁻¹))) *
        (Za * Zb * Ya * Yb) =
        (Za - Zb) * (Za * Zb - 1) * (Ya * Yb) +
          (Ya - Yb) * (Ya * Yb - 1) * (Za * Zb) := by
      field_simp [hZa, hYa, hZb, hYb]; ring
    rwa [hrew] at hmul
  have hsq_eq : (Za - Zb) ^ 2 * (1 - Za * Zb) ^ 2 * (Ya * Yb) ^ 2 =
      (Ya - Yb) ^ 2 * (1 - Ya * Yb) ^ 2 * (Za * Zb) ^ 2 := by
    have h1 : (Za - Zb) * (Za * Zb - 1) * (Ya * Yb) =
        -((Ya - Yb) * (Ya * Yb - 1) * (Za * Zb)) := eq_neg_of_add_eq_zero_left hrel
    have h2 := congrArg (fun t => t ^ 2) h1
    linear_combination h2
  unfold pairLeft pairRight
  have hZaZb : Za * Zb ≠ 0 := mul_ne_zero hZa hZb
  have hYaYb : Ya * Yb ≠ 0 := mul_ne_zero hYa hYb
  have hY2 : (1 - Ya * Yb) ^ 2 ≠ 0 := pow_ne_zero 2 hYab
  have hZ2 : (1 - Za * Zb) ^ 2 ≠ 0 := pow_ne_zero 2 hZab
  rw [div_eq_div_iff hY2 hZ2]
  apply mul_right_cancel₀ (mul_ne_zero hZaZb hYaYb)
  have hl : -(Za - Zb) ^ 2 / (Za * Zb) * (Ya * Yb) * (1 - Za * Zb) ^ 2 * (Za * Zb * (Ya * Yb)) =
      -((Za - Zb) ^ 2 * (1 - Za * Zb) ^ 2 * (Ya * Yb) ^ 2) := by
    field_simp [hZaZb]
  have hr : -(Ya - Yb) ^ 2 / (Ya * Yb) * (Za * Zb) * (1 - Ya * Yb) ^ 2 * (Za * Zb * (Ya * Yb)) =
      -((Ya - Yb) ^ 2 * (1 - Ya * Yb) ^ 2 * (Za * Zb) ^ 2) := by
    field_simp [hYaYb]
  rw [hl, hr, hsq_eq]

private lemma isingPairKernel_sq_eq_pairLeft (w₁ w₂ : ℝ) (γ₁ γ₂ : ℂ)
    (hsh : Complex.sinh ((γ₁ + γ₂) / 2) ≠ 0) :
    isingPairKernel (w₁ : ℂ) (w₂ : ℂ) γ₁ γ₂ ^ 2 =
      pairLeft (Complex.exp (Complex.I * (w₁ : ℂ))) (Complex.exp (-γ₁))
        (Complex.exp (Complex.I * (w₂ : ℂ))) (Complex.exp (-γ₂)) := by
  let Z₁ := Complex.exp (Complex.I * (w₁ : ℂ))
  let Z₂ := Complex.exp (Complex.I * (w₂ : ℂ))
  let Y₁ := Complex.exp (-γ₁)
  let Y₂ := Complex.exp (-γ₂)
  have hZ₁ : Z₁ ≠ 0 := Complex.exp_ne_zero _
  have hZ₂ : Z₂ ≠ 0 := Complex.exp_ne_zero _
  have hsin_sq : Complex.sin (((w₁ : ℂ) - (w₂ : ℂ)) / 2) ^ 2 =
      -(Z₁ - Z₂) ^ 2 / (4 * Z₁ * Z₂) := by
    let u₁ := Complex.exp (Complex.I * (w₁ : ℂ) / 2)
    let u₂ := Complex.exp (Complex.I * (w₂ : ℂ) / 2)
    have hu₁_ne : u₁ ≠ 0 := Complex.exp_ne_zero _
    have hu₂_ne : u₂ ≠ 0 := Complex.exp_ne_zero _
    have hu₁_sq : u₁ ^ 2 = Z₁ := by
      dsimp only [u₁, Z₁]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hu₂_sq : u₂ ^ 2 = Z₂ := by
      dsimp only [u₂, Z₂]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hsin_eq : Complex.sin (((w₁ : ℂ) - (w₂ : ℂ)) / 2) =
        ((u₂ / u₁ - u₁ / u₂) * Complex.I) / 2 := by
      rw [Complex.sin]
      have h1 : -(((w₁ : ℂ) - (w₂ : ℂ)) / 2) * Complex.I =
          Complex.I * (w₂ : ℂ) / 2 - Complex.I * (w₁ : ℂ) / 2 := by ring
      have h2 : (((w₁ : ℂ) - (w₂ : ℂ)) / 2) * Complex.I =
          Complex.I * (w₁ : ℂ) / 2 - Complex.I * (w₂ : ℂ) / 2 := by ring
      rw [h1, h2, Complex.exp_sub, Complex.exp_sub]
    rw [hsin_eq, ← hu₁_sq, ← hu₂_sq]
    field_simp [hu₁_ne, hu₂_ne]
    simp only [Complex.I_sq]; ring
  have hsinh_sq : Complex.sinh ((γ₁ + γ₂) / 2) ^ 2 =
      (1 - Y₁ * Y₂) ^ 2 / (4 * Y₁ * Y₂) := by
    let w := Complex.exp (-((γ₁ + γ₂) / 2))
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hw_sq : w ^ 2 = Y₁ * Y₂ := by
      dsimp only [w, Y₁, Y₂]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hsh_eq : Complex.sinh ((γ₁ + γ₂) / 2) = (1 - w ^ 2) / (2 * w) := by
      rw [Complex.sinh]
      have hinv : Complex.exp ((γ₁ + γ₂) / 2) = w⁻¹ := by
        dsimp only [w]; rw [← Complex.exp_neg, neg_neg]
      rw [hinv]
      change (w⁻¹ - w) / 2 = (1 - w ^ 2) / (2 * w)
      field_simp [hw_ne]
    rw [hsh_eq, div_pow, mul_pow, hw_sq]; ring
  have h1mY_ne : 1 - Y₁ * Y₂ ≠ 0 := by
    intro h0
    have hsh0 : Complex.sinh ((γ₁ + γ₂) / 2) ^ 2 = 0 := by
      rw [hsinh_sq, h0, zero_pow two_ne_zero, zero_div]
    exact hsh (sq_eq_zero_iff.mp hsh0)
  have hY₁ : Y₁ ≠ 0 := Complex.exp_ne_zero _
  have hY₂ : Y₂ ≠ 0 := Complex.exp_ne_zero _
  change (Complex.sin (((w₁ : ℂ) - (w₂ : ℂ)) / 2) / Complex.sinh ((γ₁ + γ₂) / 2)) ^ 2 =
    pairLeft Z₁ Y₁ Z₂ Y₂
  unfold pairLeft
  rw [div_pow, hsin_sq, hsinh_sq]
  field_simp [hZ₁, hZ₂, hY₁, hY₂, h1mY_ne]

private lemma isingPairKernel_sq_eq_pairRight (w₁ w₂ : ℝ) (γ₁ γ₂ : ℂ)
    (hsh : Complex.sinh ((γ₁ + γ₂) / 2) ≠ 0) :
    isingPairKernel (w₁ : ℂ) (w₂ : ℂ) γ₁ γ₂ ^ 2 =
      pairRight (Complex.exp (-γ₁)) (Complex.exp (Complex.I * (w₁ : ℂ)))
        (Complex.exp (-γ₂)) (Complex.exp (Complex.I * (w₂ : ℂ))) := by
  rw [isingPairKernel_sq_eq_pairLeft w₁ w₂ γ₁ γ₂ hsh]
  rfl

/-- **Universal 1D Ising Contour-Swap Identity (`(M, N) ↔ (N, M)` on One Coordinate):**
Holding any finite set `A` of already-swapped coordinates (`‖Za‖ ≤ α_+(s)`, `Ya ≠ 0`, on curve)
and any finite set `B` of unswapped coordinates (`‖Yb‖ ≤ α_+(s)`, `Zb ≠ 0`, on curve) fixed,
the 1D integral over `θ ∈ [-π, π]` swaps `(M, N)` to `(N, M)`! -/
private theorem one_dim_ising_swap_integral_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (M N : ℕ) {ιA ιB : Type*} (SA : Finset ιA) (SB : Finset ιB)
    (Za Ya : ιA → ℂ) (Zb Yb : ιB → ℂ)
    (hZa_bd : ∀ a ∈ SA, ‖Za a‖ ≤ alphaPlus s ∧ Za a ≠ 0 ∧ Ya a ≠ 0 ∧
      (Za a + (Za a)⁻¹) + (Ya a + (Ya a)⁻¹) = 2 * ((s + s⁻¹ : ℝ) : ℂ))
    (hYb_bd : ∀ b ∈ SB, ‖Yb b‖ ≤ alphaPlus s ∧ Zb b ≠ 0 ∧ Yb b ≠ 0 ∧
      (Zb b + (Zb b)⁻¹) + (Yb b + (Yb b)⁻¹) = 2 * ((s + s⁻¹ : ℝ) : ℂ)) :
    (∫ θ : ℝ in Icc (-Real.pi) Real.pi,
      (Complex.exp (Complex.I * (θ : ℂ)) ^ M *
        Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)) ^ N /
        (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (θ : ℂ)))) *
      (∏ a ∈ SA, pairRight (Za a) (Ya a)
        (Complex.exp (Complex.I * (θ : ℂ))) (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)))) *
      (∏ b ∈ SB, pairLeft (Complex.exp (Complex.I * (θ : ℂ)))
        (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ))) (Zb b) (Yb b))) =
    (∫ φ : ℝ in Icc (-Real.pi) Real.pi,
      (Complex.exp (-isingDisp (s : ℂ) (φ : ℂ)) ^ M *
        Complex.exp (Complex.I * (φ : ℂ)) ^ N /
        (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (φ : ℂ)))) *
      (∏ a ∈ SA, pairRight (Za a) (Ya a)
        (Complex.exp (-isingDisp (s : ℂ) (φ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ)))) *
      (∏ b ∈ SB, pairLeft (Complex.exp (-isingDisp (s : ℂ) (φ : ℂ)))
        (Complex.exp (Complex.I * (φ : ℂ))) (Zb b) (Yb b))) := by
  obtain ⟨ham_pos, ham_lt_ap, hap_lt1, _, _⟩ := alphaMinus_alphaPlus_props hs
  have hap_pos : 0 < alphaPlus s := ham_pos.trans ham_lt_ap
  have hap_inv_gt1 : 1 < (alphaPlus s)⁻¹ := (one_lt_inv₀ hap_pos).mpr hap_lt1
  let r₀ : ℝ := (alphaPlus s + 1) / 2
  have hr₀_gt_ap : alphaPlus s < r₀ := by dsimp only [r₀]; linarith only [hap_lt1]
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith only [hap_lt1]
  have hr₀_pos : 0 < r₀ := hap_pos.trans hr₀_gt_ap
  obtain ⟨hann_r₀, hhom1, hy_z₁_eq⟩ := stage1_homotopy_mem_and_yHolo_circle hs
  -- Stage 1 open domain `U_Z = {Z ∈ slitDiskDomain s | ‖yHolo s Z‖ < 1}`!
  let U_Z : Set ℂ := {Z : ℂ | Z ∈ slitDiskDomain s ∧ ‖yHolo s Z‖ < 1}
  have hUZ_open : IsOpen U_Z := by
    rw [Metric.isOpen_iff]
    intro Z hZ
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp (isOpen_slitDiskDomain s) Z hZ.1
    have hcont_at : ContinuousAt (fun W => ‖yHolo s W‖) Z :=
      continuous_norm.continuousAt.comp
        ((differentiableOn_yHolo hs).continuousOn.continuousAt
          ((isOpen_slitDiskDomain s).mem_nhds hZ.1))
    obtain ⟨r₂, hr₂_pos, hr₂_lt⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt continuous_id continuous_const) (‖yHolo s Z‖) hZ.2
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at r₂ hr₂_pos
    refine ⟨min r₁ δ, lt_min hr₁_pos hδ_pos, fun W hW => ?_⟩
    rw [Metric.mem_ball] at hW
    exact ⟨hr₁_sub (Metric.mem_ball.mpr (lt_of_lt_of_le hW (min_le_left _ _))),
      hr₂_lt (Metric.mem_ball.mpr (hδ (lt_of_lt_of_le hW (min_le_right _ _))))⟩
  -- Pole-free holomorphic integrand `f_Z : ℂ → ℂ` on `U_Z`!
  let pairA_Z : ιA → ℂ → ℂ := fun a Z =>
    (Za a * (Ya a - yHolo s Z) ^ 2 * (polyQ s Z + discR s Z)) /
      (2 * Ya a * (1 - Za a * Z) ^ 2)
  let pairB_Z : ιB → ℂ → ℂ := fun b Z =>
    (-(Z - Zb b) ^ 2 * Yb b * etaHolo s Z) / (Zb b * (1 - yHolo s Z * Yb b) ^ 2)
  let f_Z : ℂ → ℂ := fun Z =>
    ((2 * Real.pi * Complex.I : ℂ)⁻¹) *
      ((2 * etaHolo s Z * Z ^ M * (yHolo s Z) ^ N) / (1 - (yHolo s Z) ^ 2)) *
      (∏ a ∈ SA, pairA_Z a Z) *
      (∏ b ∈ SB, pairB_Z b Z)
  have h1mY2_ne_UZ : ∀ Z ∈ U_Z, 1 - (yHolo s Z) ^ 2 ≠ 0 := by
    intro Z hZ h0
    have h1 : ‖(yHolo s Z) ^ 2‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    have hlt : ‖(yHolo s Z) ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hZ.2 two_ne_zero
    linarith only [h1, hlt]
  have h1mZaZ_ne_UZ : ∀ a ∈ SA, ∀ Z ∈ U_Z, 1 - Za a * Z ≠ 0 := by
    intro a ha Z hZ h0
    have h1 : ‖Za a * Z‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    have hlt : ‖Za a * Z‖ < 1 := by
      rw [norm_mul]
      have hbd := (hZa_bd a ha).1
      have hZ_lt : ‖Z‖ < (alphaPlus s)⁻¹ := hZ.1.1
      calc ‖Za a‖ * ‖Z‖ ≤ alphaPlus s * ‖Z‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg Z)
        _ < alphaPlus s * (alphaPlus s)⁻¹ := mul_lt_mul_of_pos_left hZ_lt hap_pos
        _ = 1 := mul_inv_cancel₀ hap_pos.ne'
    linarith only [h1, hlt]
  have h1mYYb_ne_UZ : ∀ b ∈ SB, ∀ Z ∈ U_Z, 1 - yHolo s Z * Yb b ≠ 0 := by
    intro b hb Z hZ h0
    have h1 : ‖yHolo s Z * Yb b‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    have hlt : ‖yHolo s Z * Yb b‖ < 1 := by
      rw [norm_mul]
      have hbd : ‖Yb b‖ < 1 := ((hYb_bd b hb).1).trans_lt hap_lt1
      exact (mul_le_of_le_one_right (norm_nonneg _) hbd.le).trans_lt hZ.2
    linarith only [h1, hlt]
  have hfZ_diff : DifferentiableOn ℂ f_Z U_Z := by
    have hsub_slit : U_Z ⊆ slitDiskDomain s := fun _ h => h.1
    have heta : DifferentiableOn ℂ (etaHolo s) U_Z := (differentiableOn_etaHolo hs).mono hsub_slit
    have hy : DifferentiableOn ℂ (yHolo s) U_Z := (differentiableOn_yHolo hs).mono hsub_slit
    have hQR : DifferentiableOn ℂ (fun Z => polyQ s Z + discR s Z) U_Z := by
      have hQ : DifferentiableOn ℂ (polyQ s) U_Z :=
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)).add
          (differentiableOn_id.pow 2)
      exact hQ.add ((differentiableOn_discR hs).mono hsub_slit)
    have h1body : DifferentiableOn ℂ
        (fun Z => (2 * etaHolo s Z * Z ^ M * (yHolo s Z) ^ N) / (1 - (yHolo s Z) ^ 2)) U_Z :=
      (((((differentiableOn_const (2 : ℂ)).mul heta).mul (differentiableOn_id.pow M)).mul
        (hy.pow N)).div ((differentiableOn_const (1 : ℂ)).sub (hy.pow 2)) h1mY2_ne_UZ)
    have hprodA : DifferentiableOn ℂ (fun Z => ∏ a ∈ SA, pairA_Z a Z) U_Z :=
      differentiableOn_finsetProd_local SA fun a ha => by
        dsimp only [pairA_Z]
        exact (((differentiableOn_const (Za a)).mul
          (((differentiableOn_const (Ya a)).sub hy).pow 2)).mul hQR).div
          ((differentiableOn_const (2 * Ya a)).mul
            (((differentiableOn_const (1 : ℂ)).sub
              ((differentiableOn_const (Za a)).mul differentiableOn_id)).pow 2))
          (fun Z hZ => mul_ne_zero (mul_ne_zero two_ne_zero (hZa_bd a ha).2.2.1)
            (pow_ne_zero 2 (h1mZaZ_ne_UZ a ha Z hZ)))
    have hprodB : DifferentiableOn ℂ (fun Z => ∏ b ∈ SB, pairB_Z b Z) U_Z :=
      differentiableOn_finsetProd_local SB fun b hb => by
        dsimp only [pairB_Z]
        exact ((((differentiableOn_id.sub (differentiableOn_const (Zb b))).pow 2).neg.mul
          (differentiableOn_const (Yb b))).mul heta).div
          ((differentiableOn_const (Zb b)).mul
            (((differentiableOn_const (1 : ℂ)).sub
              (hy.mul (differentiableOn_const (Yb b)))).pow 2))
          (fun Z hZ => mul_ne_zero (hYb_bd b hb).2.1
            (pow_ne_zero 2 (h1mYYb_ne_UZ b hb Z hZ)))
    exact ((((differentiableOn_const _).mul h1body).mul hprodA).mul hprodB)
  -- Curves `γ₀(θ) = exp(I * θ)` and `γ₁(θ) = zFromY s (r₀ * exp(-I * θ))` for Stage 1!
  let γ₀ : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (θ : ℂ))
  let γ₀' : ℝ → ℂ := fun θ => Complex.I * Complex.exp (Complex.I * (θ : ℂ))
  let Y_r₀ : ℝ → ℂ := fun θ => (r₀ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  let Y_r₀' : ℝ → ℂ := fun θ => -Complex.I * ((r₀ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))
  let γ₁ : ℝ → ℂ := fun θ => zFromY s (Y_r₀ θ)
  let γ₁' : ℝ → ℂ := fun θ => deriv (zFromY s) (Y_r₀ θ) * Y_r₀' θ
  have hγ₀_deriv : ∀ θ : ℝ, HasDerivAt γ₀ (γ₀' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul Complex.I
    refine (h1.cexp).congr_deriv ?_; dsimp only [γ₀']; ring
  have hYr₀_deriv : ∀ θ : ℝ, HasDerivAt Y_r₀ (Y_r₀' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun u : ℝ => -Complex.I * (u : ℂ)) (-Complex.I) θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul (-Complex.I)
    refine ((h1.cexp).const_mul (r₀ : ℂ)).congr_deriv ?_; dsimp only [Y_r₀']; ring
  have hγ₁_deriv : ∀ θ : ℝ, HasDerivAt γ₁ (γ₁' θ) θ := by
    intro θ
    have hf_at : HasDerivAt (zFromY s) (deriv (zFromY s) (Y_r₀ θ)) (Y_r₀ θ) :=
      ((differentiableOn_zFromY hs).differentiableAt
        ((isOpen_annulusDomain s).mem_nhds (hann_r₀ θ))).hasDerivAt
    have hc := (hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ (hYr₀_deriv θ)
    have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv (zFromY s) (Y_r₀ θ))).restrictScalars ℝ (Y_r₀' θ) = γ₁' θ := by
      dsimp only [γ₁']; simp [mul_comm]
    exact heq ▸ hc
  have hγ₀'_cont : ContinuousOn γ₀' (Icc (-Real.pi) Real.pi) := (by fun_prop)
  have hγ₁'_cont : ContinuousOn γ₁' (Icc (-Real.pi) Real.pi) := by
    have hder_diff : DifferentiableOn ℂ (deriv (zFromY s)) (annulusDomain s) :=
      (differentiableOn_zFromY hs).deriv (isOpen_annulusDomain s)
    have hYr₀_cont : ContinuousOn Y_r₀ (Icc (-Real.pi) Real.pi) := (by fun_prop)
    have hYr₀'_cont : ContinuousOn Y_r₀' (Icc (-Real.pi) Real.pi) := (by fun_prop)
    exact (hder_diff.continuousOn.comp hYr₀_cont (fun θ _ => hann_r₀ θ)).mul hYr₀'_cont
  have hexp_pi_eq : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (Real.pi : ℂ)) := by
    rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg, Real.sin_pi]
    simp
  have hexp_neg_pi_eq : Complex.exp (-Complex.I * ((-Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (Real.pi : ℂ)) := by
    have h1 : -Complex.I * ((-Real.pi : ℝ) : ℂ) = Complex.I * (Real.pi : ℂ) := by push_cast; ring
    have h2 : -Complex.I * (Real.pi : ℂ) = Complex.I * ((-Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, hexp_pi_eq]
  have hγ₀_per : γ₀ (-Real.pi) = γ₀ Real.pi := hexp_pi_eq
  have hγ₁_per : γ₁ (-Real.pi) = γ₁ Real.pi := by dsimp only [γ₁, Y_r₀]; rw [hexp_neg_pi_eq]
  have hstage1 := affine_closed_curve_homotopy_integral_eq hUZ_open hfZ_diff
    (fun θ _ => hγ₀_deriv θ) (fun θ _ => hγ₁_deriv θ) hγ₀'_cont hγ₁'_cont hγ₀_per hγ₁_per
    (fun t ht θ hθ => hhom1 t ht θ hθ)
  have hpairA_eq : ∀ a ∈ SA, ∀ Z ∈ U_Z, Z ≠ 0 →
      pairA_Z a Z = pairRight (Za a) (Ya a) Z (yHolo s Z) := by
    intro a ha Z hZ hZ0
    have hQR_ne := polyQ_add_discR_ne_zero hs hZ.1
    have hYa_ne : Ya a ≠ 0 := (hZa_bd a ha).2.2.1
    have h1mZaZ := h1mZaZ_ne_UZ a ha Z hZ
    dsimp only [pairA_Z, pairRight, yHolo, etaHolo]
    field_simp [hZ0, hQR_ne, hYa_ne, h1mZaZ]
  have hpairB_eq : ∀ b ∈ SB, ∀ Z ∈ U_Z, Z ≠ 0 →
      pairB_Z b Z = pairLeft Z (yHolo s Z) (Zb b) (Yb b) := by
    intro b hb Z hZ hZ0
    have hZb_ne : Zb b ≠ 0 := (hYb_bd b hb).2.1
    have h1mYYb := h1mYYb_ne_UZ b hb Z hZ
    dsimp only [pairB_Z, pairLeft, yHolo]
    field_simp [hZ0, hZb_ne, h1mYYb]
  have hlhs_match :
      (∫ θ : ℝ in Icc (-Real.pi) Real.pi, f_Z (γ₀ θ) * γ₀' θ) =
      (∫ θ : ℝ in Icc (-Real.pi) Real.pi,
        (Complex.exp (Complex.I * (θ : ℂ)) ^ M *
          Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)) ^ N /
          (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (θ : ℂ)))) *
        (∏ a ∈ SA, pairRight (Za a) (Ya a)
          (Complex.exp (Complex.I * (θ : ℂ))) (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)))) *
        (∏ b ∈ SB, pairLeft (Complex.exp (Complex.I * (θ : ℂ)))
          (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ))) (Zb b) (Yb b))) := by
    refine setIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
    have hZ0_mem : γ₀ θ ∈ U_Z := by
      have h0 := hhom1 0 (left_mem_Icc.mpr zero_le_one) θ hθ
      have heq0 : ((1 - (0 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
          ((0 : ℝ) : ℂ) * zFromY s (Y_r₀ θ) = γ₀ θ := by
        dsimp only [γ₀]; simp
      change ((1 - (0 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
          ((0 : ℝ) : ℂ) * zFromY s (Y_r₀ θ) ∈ U_Z at h0
      rwa [heq0] at h0
    have hZ0_ne : γ₀ θ ≠ 0 := Complex.exp_ne_zero _
    have hy_eq : yHolo s (γ₀ θ) = Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)) :=
      yHolo_exp_I_mul_ofReal hs θ
    have hprodA_eq : (∏ a ∈ SA, pairA_Z a (γ₀ θ)) =
        ∏ a ∈ SA, pairRight (Za a) (Ya a) (γ₀ θ) (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ))) := by
      refine Finset.prod_congr rfl fun a ha => ?_
      rw [hpairA_eq a ha (γ₀ θ) hZ0_mem hZ0_ne, hy_eq]
    have hprodB_eq : (∏ b ∈ SB, pairB_Z b (γ₀ θ)) =
        ∏ b ∈ SB, pairLeft (γ₀ θ) (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ))) (Zb b) (Yb b) := by
      refine Finset.prod_congr rfl fun b hb => ?_
      rw [hpairB_eq b hb (γ₀ θ) hZ0_mem hZ0_ne, hy_eq]
    have hsinh_inv : (2 * etaHolo s (γ₀ θ)) / (1 - (yHolo s (γ₀ θ)) ^ 2) * γ₀' θ *
        ((2 * Real.pi * Complex.I : ℂ)⁻¹) =
        (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (θ : ℂ)))⁻¹ := by
      have h1 : etaHolo s (γ₀ θ) * γ₀' θ = Complex.I * yHolo s (γ₀ θ) := by
        dsimp only [yHolo, γ₀', γ₀]; ring
      have hsh_eq : Complex.sinh (isingDisp (s : ℂ) (θ : ℂ)) =
          (1 - (yHolo s (γ₀ θ)) ^ 2) / (2 * yHolo s (γ₀ θ)) := by
        rw [hy_eq, Complex.sinh, Complex.exp_neg]
        let u := Complex.exp (isingDisp (s : ℂ) (θ : ℂ))
        have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
        change (u - u⁻¹) / 2 = (1 - u⁻¹ ^ 2) / (2 * u⁻¹)
        field_simp [hu_ne]
      have hy_ne : yHolo s (γ₀ θ) ≠ 0 := by rw [hy_eq]; exact Complex.exp_ne_zero _
      have h1mY2 := h1mY2_ne_UZ (γ₀ θ) hZ0_mem
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [hsh_eq]
      calc (2 * etaHolo s (γ₀ θ)) / (1 - (yHolo s (γ₀ θ)) ^ 2) * γ₀' θ *
              ((2 * Real.pi * Complex.I : ℂ)⁻¹)
          = (2 * (etaHolo s (γ₀ θ) * γ₀' θ)) / (1 - (yHolo s (γ₀ θ)) ^ 2) *
              ((2 * Real.pi * Complex.I : ℂ)⁻¹) := by ring
        _ = (2 * (Complex.I * yHolo s (γ₀ θ))) / (1 - (yHolo s (γ₀ θ)) ^ 2) *
              ((2 * Real.pi * Complex.I : ℂ)⁻¹) := by rw [h1]
        _ = (2 * Real.pi * ((1 - (yHolo s (γ₀ θ)) ^ 2) / (2 * yHolo s (γ₀ θ))))⁻¹ := by
              field_simp [hy_ne, h1mY2, hpi_ne, Complex.I_ne_zero]
    dsimp only [f_Z]
    rw [hprodA_eq, hprodB_eq]
    have hfactor : ((2 * Real.pi * Complex.I : ℂ)⁻¹) *
        ((2 * etaHolo s (γ₀ θ) * (γ₀ θ) ^ M * (yHolo s (γ₀ θ)) ^ N) /
          (1 - (yHolo s (γ₀ θ)) ^ 2)) *
        (∏ a ∈ SA, pairRight (Za a) (Ya a) (γ₀ θ) (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)))) *
        (∏ b ∈ SB, pairLeft (γ₀ θ) (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ))) (Zb b) (Yb b)) *
        γ₀' θ =
        (((2 * etaHolo s (γ₀ θ)) / (1 - (yHolo s (γ₀ θ)) ^ 2) * γ₀' θ *
          ((2 * Real.pi * Complex.I : ℂ)⁻¹)) * ((γ₀ θ) ^ M * (yHolo s (γ₀ θ)) ^ N)) *
        (∏ a ∈ SA, pairRight (Za a) (Ya a) (γ₀ θ) (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)))) *
        (∏ b ∈ SB, pairLeft (γ₀ θ) (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ))) (Zb b) (Yb b)) := by
      ring
    rw [hfactor, hsinh_inv, hy_eq]
    dsimp only [γ₀]
    ring
  -- Stage 2: Holomorphic integrand `f_Y : ℂ → ℂ` on `annulusDomain s` (with `-` compensating `-I`!)
  let f_Y : ℂ → ℂ := fun Y =>
    -((2 * Real.pi * Complex.I : ℂ)⁻¹) *
      ((2 * zFromY s Y * (zFromY s Y) ^ M * Y ^ N) / (Y * (1 - (zFromY s Y) ^ 2))) *
      (∏ a ∈ SA, pairRight (Za a) (Ya a) (zFromY s Y) Y) *
      (∏ b ∈ SB, pairLeft (zFromY s Y) Y (Zb b) (Yb b))
  have h1mZ2_ne_UY : ∀ Y ∈ annulusDomain s, 1 - (zFromY s Y) ^ 2 ≠ 0 := by
    intro Y hY h0
    have h1 : ‖(zFromY s Y) ^ 2‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    have hlt : ‖(zFromY s Y) ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (zFromY_props hs hY).2.1 two_ne_zero
    linarith only [h1, hlt]
  have h1mZaZ_ne_UY : ∀ a ∈ SA, ∀ Y ∈ annulusDomain s, 1 - Za a * zFromY s Y ≠ 0 := by
    intro a ha Y hY h0
    have h1 : ‖Za a * zFromY s Y‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    have hlt : ‖Za a * zFromY s Y‖ < 1 := by
      rw [norm_mul]
      have hbd : ‖Za a‖ < 1 := ((hZa_bd a ha).1).trans_lt hap_lt1
      exact (mul_le_of_le_one_left (norm_nonneg _) hbd.le).trans_lt (zFromY_props hs hY).2.1
    linarith only [h1, hlt]
  have h1mYYb_ne_UY : ∀ b ∈ SB, ∀ Y ∈ annulusDomain s, 1 - Y * Yb b ≠ 0 := by
    intro b hb Y hY h0
    have h1 : ‖Y * Yb b‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    have hlt : ‖Y * Yb b‖ < 1 := by
      rw [norm_mul]
      calc ‖Y‖ * ‖Yb b‖ ≤ ‖Y‖ * alphaPlus s :=
            mul_le_mul_of_nonneg_left (hYb_bd b hb).1 (norm_nonneg Y)
        _ < (alphaPlus s)⁻¹ * alphaPlus s := mul_lt_mul_of_pos_right hY.2 hap_pos
        _ = 1 := inv_mul_cancel₀ hap_pos.ne'
    linarith only [h1, hlt]
  have hfY_diff : DifferentiableOn ℂ f_Y (annulusDomain s) := by
    have hz : DifferentiableOn ℂ (zFromY s) (annulusDomain s) := differentiableOn_zFromY hs
    have hY_ne : ∀ Y ∈ annulusDomain s, Y ≠ 0 := fun _ hY => (re_uOfY_gt_one hs hY).2
    have hz_ne : ∀ Y ∈ annulusDomain s, zFromY s Y ≠ 0 := fun _ hY => (zFromY_props hs hY).1
    have h1body : DifferentiableOn ℂ
        (fun Y => (2 * zFromY s Y * (zFromY s Y) ^ M * Y ^ N) / (Y * (1 - (zFromY s Y) ^ 2)))
        (annulusDomain s) :=
      (((((differentiableOn_const (2 : ℂ)).mul hz).mul (hz.pow M)).mul
        (differentiableOn_id.pow N)).div
        (differentiableOn_id.mul ((differentiableOn_const (1 : ℂ)).sub (hz.pow 2)))
        (fun Y hY => mul_ne_zero (hY_ne Y hY) (h1mZ2_ne_UY Y hY)))
    have hprodA : DifferentiableOn ℂ
        (fun Y => ∏ a ∈ SA, pairRight (Za a) (Ya a) (zFromY s Y) Y) (annulusDomain s) :=
      differentiableOn_finsetProd_local SA fun a ha => by
        unfold pairRight
        exact (((((differentiableOn_const (Ya a)).sub differentiableOn_id).pow 2).neg.div
          ((differentiableOn_const (Ya a)).mul differentiableOn_id)
          (fun Y hY => mul_ne_zero (hZa_bd a ha).2.2.1 (hY_ne Y hY))).mul
          ((differentiableOn_const (Za a)).mul hz)).div
          (((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const (Za a)).mul hz)).pow 2)
          (fun Y hY => pow_ne_zero 2 (h1mZaZ_ne_UY a ha Y hY))
    have hprodB : DifferentiableOn ℂ
        (fun Y => ∏ b ∈ SB, pairLeft (zFromY s Y) Y (Zb b) (Yb b)) (annulusDomain s) :=
      differentiableOn_finsetProd_local SB fun b hb => by
        unfold pairLeft
        exact (((((hz.sub (differentiableOn_const (Zb b))).pow 2).neg.div
          (hz.mul (differentiableOn_const (Zb b)))
          (fun Y hY => mul_ne_zero (hz_ne Y hY) (hYb_bd b hb).2.1)).mul
          (differentiableOn_id.mul (differentiableOn_const (Yb b)))).div
          (((differentiableOn_const (1 : ℂ)).sub
            (differentiableOn_id.mul (differentiableOn_const (Yb b)))).pow 2)
          (fun Y hY => pow_ne_zero 2 (h1mYYb_ne_UY b hb Y hY)))
    exact ((((differentiableOn_const _).mul h1body).mul hprodA).mul hprodB)
  have hbridge_12 :
      (∫ θ : ℝ in Icc (-Real.pi) Real.pi, f_Z (γ₁ θ) * γ₁' θ) =
        ∫ θ : ℝ in Icc (-Real.pi) Real.pi, f_Y (Y_r₀ θ) * Y_r₀' θ := by
    refine setIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
    have hZ1_mem : γ₁ θ ∈ U_Z := by
      have h1 := hhom1 1 (right_mem_Icc.mpr zero_le_one) θ hθ
      have heq1 : ((1 - (1 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
          ((1 : ℝ) : ℂ) * zFromY s (Y_r₀ θ) = γ₁ θ := by
        dsimp only [γ₁]; simp
      change ((1 - (1 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
          ((1 : ℝ) : ℂ) * zFromY s (Y_r₀ θ) ∈ U_Z at h1
      rwa [heq1] at h1
    have hY0_ann : Y_r₀ θ ∈ annulusDomain s := hann_r₀ θ
    have hZ1_ne : γ₁ θ ≠ 0 := (zFromY_props hs hY0_ann).1
    have hY0_ne : Y_r₀ θ ≠ 0 := (re_uOfY_gt_one hs hY0_ann).2
    have hy_z1 : yHolo s (γ₁ θ) = Y_r₀ θ := hy_z₁_eq θ hθ
    have hprodA_eq : (∏ a ∈ SA, pairA_Z a (γ₁ θ)) =
        ∏ a ∈ SA, pairRight (Za a) (Ya a) (γ₁ θ) (Y_r₀ θ) := by
      refine Finset.prod_congr rfl fun a ha => ?_
      rw [hpairA_eq a ha (γ₁ θ) hZ1_mem hZ1_ne, hy_z1]
    have hprodB_eq : (∏ b ∈ SB, pairB_Z b (γ₁ θ)) =
        ∏ b ∈ SB, pairLeft (γ₁ θ) (Y_r₀ θ) (Zb b) (Yb b) := by
      refine Finset.prod_congr rfl fun b hb => ?_
      rw [hpairB_eq b hb (γ₁ θ) hZ1_mem hZ1_ne, hy_z1]
    have hder_j := deriv_zFromY_joukowsky hs hY0_ann
    have h1mY2 : 1 - (Y_r₀ θ) ^ 2 ≠ 0 := by
      rw [← hy_z1]; exact h1mY2_ne_UZ (γ₁ θ) hZ1_mem
    have h1mZ2 : 1 - (γ₁ θ) ^ 2 ≠ 0 := h1mZ2_ne_UY (Y_r₀ θ) hY0_ann
    have hjac_eq : (2 * etaHolo s (γ₁ θ)) / (1 - (Y_r₀ θ) ^ 2) * deriv (zFromY s) (Y_r₀ θ) =
        -(2 * γ₁ θ) / (Y_r₀ θ * (1 - (γ₁ θ) ^ 2)) := by
      have heta_eq : etaHolo s (γ₁ θ) = Y_r₀ θ / γ₁ θ := by
        have : Y_r₀ θ = γ₁ θ * etaHolo s (γ₁ θ) := hy_z1.symm
        exact (eq_div_iff hZ1_ne).mpr (by linear_combination this.symm)
      rw [heta_eq]
      have hder_frac : deriv (zFromY s) (Y_r₀ θ) * (1 - (γ₁ θ) ^ 2) * (Y_r₀ θ) ^ 2 =
          -(γ₁ θ) ^ 2 * (1 - (Y_r₀ θ) ^ 2) := by
        have hmul := congrArg (fun t => t * ((γ₁ θ) ^ 2 * (Y_r₀ θ) ^ 2)) hder_j
        have hz1_ne' : zFromY s (Y_r₀ θ) ≠ 0 := hZ1_ne
        dsimp only [γ₁] at hmul ⊢
        have hl : (1 - ((zFromY s (Y_r₀ θ)) ^ 2)⁻¹) * deriv (zFromY s) (Y_r₀ θ) *
            ((zFromY s (Y_r₀ θ)) ^ 2 * (Y_r₀ θ) ^ 2) =
            -deriv (zFromY s) (Y_r₀ θ) * (1 - (zFromY s (Y_r₀ θ)) ^ 2) * (Y_r₀ θ) ^ 2 := by
          field_simp [hz1_ne']; ring
        have hr : -(1 - ((Y_r₀ θ) ^ 2)⁻¹) * ((zFromY s (Y_r₀ θ)) ^ 2 * (Y_r₀ θ) ^ 2) =
            (zFromY s (Y_r₀ θ)) ^ 2 * (1 - (Y_r₀ θ) ^ 2) := by
          field_simp [hY0_ne]; ring
        rw [hl, hr] at hmul
        linear_combination -hmul
      field_simp [hZ1_ne, hY0_ne, h1mY2, h1mZ2]
      dsimp only [Y_r₀] at hder_frac ⊢
      linear_combination hder_frac
    dsimp only [f_Z, f_Y, γ₁']
    rw [hprodA_eq, hprodB_eq, hy_z1]
    have hrew_l :
        ((2 * Real.pi * Complex.I : ℂ)⁻¹) *
          ((2 * etaHolo s (γ₁ θ) * (γ₁ θ) ^ M * (Y_r₀ θ) ^ N) /
            (1 - (Y_r₀ θ) ^ 2)) *
          (∏ a ∈ SA, pairRight (Za a) (Ya a) (γ₁ θ) (Y_r₀ θ)) *
          (∏ b ∈ SB, pairLeft (γ₁ θ) (Y_r₀ θ) (Zb b) (Yb b)) *
          (deriv (zFromY s) (Y_r₀ θ) * Y_r₀' θ) =
        (((2 * etaHolo s (γ₁ θ)) / (1 - (Y_r₀ θ) ^ 2) *
            deriv (zFromY s) (Y_r₀ θ)) *
          (((2 * Real.pi * Complex.I : ℂ)⁻¹) * ((γ₁ θ) ^ M * (Y_r₀ θ) ^ N) * Y_r₀' θ)) *
          (∏ a ∈ SA, pairRight (Za a) (Ya a) (γ₁ θ) (Y_r₀ θ)) *
          (∏ b ∈ SB, pairLeft (γ₁ θ) (Y_r₀ θ) (Zb b) (Yb b)) := by
      ring
    rw [hrew_l, hjac_eq]
    dsimp only [γ₁]
    ring
  -- Concentric annulus expansion from `Y_r₀(θ) = r₀ * exp(-I * θ)` to `Y_1(θ) = exp(-I * θ)`!
  let Y_1 : ℝ → ℂ := fun θ => Complex.exp (-Complex.I * (θ : ℂ))
  let Y_1' : ℝ → ℂ := fun θ => -Complex.I * Complex.exp (-Complex.I * (θ : ℂ))
  have hY1_deriv : ∀ θ : ℝ, HasDerivAt Y_1 (Y_1' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun u : ℝ => -Complex.I * (u : ℂ)) (-Complex.I) θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul (-Complex.I)
    refine (h1.cexp).congr_deriv ?_; dsimp only [Y_1']; ring
  have hhom2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-Real.pi) Real.pi,
      ((1 - t : ℝ) : ℂ) * Y_r₀ θ + (t : ℂ) * Y_1 θ ∈ annulusDomain s := by
    intro t ht θ _
    let rt : ℝ := (1 - t) * r₀ + t
    have hrt_gt : alphaPlus s < rt := by
      dsimp only [rt]
      have h1 : (1 - t) * alphaPlus s ≤ (1 - t) * r₀ :=
        mul_le_mul_of_nonneg_left hr₀_gt_ap.le (sub_nonneg.mpr ht.2)
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith only [hr₀_gt_ap]
      · have h2 : t * alphaPlus s < t * 1 := mul_lt_mul_of_pos_left hap_lt1 ht_pos
        linarith only [h1, h2]
    have hrt_lt : rt < (alphaPlus s)⁻¹ := by
      dsimp only [rt]
      have h1 : (1 - t) * r₀ ≤ (1 - t) * 1 :=
        mul_le_mul_of_nonneg_left hr₀_lt1.le (sub_nonneg.mpr ht.2)
      linarith only [h1, hap_inv_gt1]
    have hrt_pos : 0 < rt := hap_pos.trans hrt_gt
    have heq_Y : ((1 - t : ℝ) : ℂ) * Y_r₀ θ + (t : ℂ) * Y_1 θ =
        (rt : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
      dsimp only [Y_r₀, Y_1, rt]; push_cast; ring
    have hnorm : ‖(rt : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))‖ = rt := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos,
        show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [heq_Y]; exact ⟨by rw [hnorm]; exact hrt_gt, by rw [hnorm]; exact hrt_lt⟩
  have hstage2 := affine_closed_curve_homotopy_integral_eq (isOpen_annulusDomain s) hfY_diff
    (fun θ _ => hYr₀_deriv θ) (fun θ _ => hY1_deriv θ)
    (by fun_prop) (by fun_prop)
    (by dsimp only [Y_r₀]; rw [hexp_neg_pi_eq]) hexp_neg_pi_eq hhom2
  -- Finally reflect `θ ↦ -φ` on `[-π, π]` (`Y_1 (-φ) = exp(I * φ)`)!
  have hpi_le : -Real.pi ≤ Real.pi := by linarith only [Real.pi_pos]
  have hrefl :
      (∫ θ : ℝ in Icc (-Real.pi) Real.pi, f_Y (Y_1 θ) * Y_1' θ) =
        ∫ φ : ℝ in Icc (-Real.pi) Real.pi, f_Y (Y_1 (-φ)) * Y_1' (-φ) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
    have hneg := intervalIntegral.integral_comp_neg (fun θ => f_Y (Y_1 θ) * Y_1' θ)
      (a := -Real.pi) (b := Real.pi)
    rw [neg_neg] at hneg
    exact hneg.symm
  have hrhs_match :
      (∫ φ : ℝ in Icc (-Real.pi) Real.pi, f_Y (Y_1 (-φ)) * Y_1' (-φ)) =
      (∫ φ : ℝ in Icc (-Real.pi) Real.pi,
        (Complex.exp (-isingDisp (s : ℂ) (φ : ℂ)) ^ M *
          Complex.exp (Complex.I * (φ : ℂ)) ^ N /
          (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (φ : ℂ)))) *
        (∏ a ∈ SA, pairRight (Za a) (Ya a)
          (Complex.exp (-isingDisp (s : ℂ) (φ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ)))) *
        (∏ b ∈ SB, pairLeft (Complex.exp (-isingDisp (s : ℂ) (φ : ℂ)))
          (Complex.exp (Complex.I * (φ : ℂ))) (Zb b) (Yb b))) := by
    refine setIntegral_congr_fun measurableSet_Icc fun φ _ => ?_
    have hY_eq : Y_1 (-φ) = Complex.exp (Complex.I * (φ : ℂ)) := by
      dsimp only [Y_1]; congr 1; push_cast; ring
    have hY'_eq : Y_1' (-φ) = -Complex.I * Complex.exp (Complex.I * (φ : ℂ)) := by
      dsimp only [Y_1']; rw [show -Complex.I * ((-φ : ℝ) : ℂ) = Complex.I * (φ : ℂ) by push_cast; ring]
    have hz_eq : zFromY s (Complex.exp (Complex.I * (φ : ℂ))) =
        Complex.exp (-isingDisp (s : ℂ) (φ : ℂ)) :=
      zFromY_exp_I_mul_ofReal hs φ
    let eI : ℂ := Complex.exp (Complex.I * (φ : ℂ))
    let eG : ℂ := Complex.exp (-isingDisp (s : ℂ) (φ : ℂ))
    have heI_ne : eI ≠ 0 := Complex.exp_ne_zero _
    have heG_ne : eG ≠ 0 := Complex.exp_ne_zero _
    have h1mG2 : 1 - eG ^ 2 ≠ 0 := by
      have heI_ann : eI ∈ annulusDomain s := by
        have hn : ‖eI‖ = 1 := by
          dsimp only [eI]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I φ
        exact ⟨by rw [hn]; exact hap_lt1, by rw [hn]; exact hap_inv_gt1⟩
      have := h1mZ2_ne_UY eI heI_ann
      rwa [hz_eq] at this
    have hsh_eq : Complex.sinh (isingDisp (s : ℂ) (φ : ℂ)) = (1 - eG ^ 2) / (2 * eG) := by
      dsimp only [eG]; rw [Complex.sinh, Complex.exp_neg]
      let u := Complex.exp (isingDisp (s : ℂ) (φ : ℂ))
      have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
      change (u - u⁻¹) / 2 = (1 - u⁻¹ ^ 2) / (2 * u⁻¹)
      field_simp [hu_ne]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp only [f_Y]
    rw [hY_eq, hY'_eq, hz_eq, hsh_eq]
    change -((2 * ↑Real.pi * Complex.I)⁻¹) * ((2 * eG * eG ^ M * eI ^ N) / (eI * (1 - eG ^ 2))) *
        (∏ a ∈ SA, pairRight (Za a) (Ya a) eG eI) *
        (∏ b ∈ SB, pairLeft eG eI (Zb b) (Yb b)) * (-Complex.I * eI) =
      (eG ^ M * eI ^ N / (2 * ↑Real.pi * ((1 - eG ^ 2) / (2 * eG)))) *
        (∏ a ∈ SA, pairRight (Za a) (Ya a) eG eI) *
        (∏ b ∈ SB, pairLeft eG eI (Zb b) (Yb b))
    have hpref : -((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
        ((2 * eG * eG ^ M * eI ^ N) / (eI * (1 - eG ^ 2))) * (-Complex.I * eI) =
        eG ^ M * eI ^ N / (2 * (Real.pi : ℂ) * ((1 - eG ^ 2) / (2 * eG))) := by
      field_simp [heI_ne, heG_ne, h1mG2, hpi_ne, Complex.I_ne_zero]
    linear_combination (∏ a ∈ SA, pairRight (Za a) (Ya a) eG eI) *
      (∏ b ∈ SB, pairLeft eG eI (Zb b) (Yb b)) * hpref
  rw [← hlhs_match, ← hstage1, hbridge_12, ← hstage2, hrefl, hrhs_match]

/-- Intermediate `n`-particle integrand with the first `k` coordinates swapped to `(N, M)`
and the remaining `n - k` coordinates at `(M, N)`. -/
private noncomputable def mixedSiteIntegrand (n : ℕ) (s : ℝ) (M N k : ℕ)
    (w : Fin n → ℝ) : ℂ :=
  let Z : Fin n → ℂ := fun j =>
    if j.val < k then Complex.exp (-isingDisp (s : ℂ) (w j : ℂ))
    else Complex.exp (Complex.I * (w j : ℂ))
  let Y : Fin n → ℂ := fun j =>
    if j.val < k then Complex.exp (Complex.I * (w j : ℂ))
    else Complex.exp (-isingDisp (s : ℂ) (w j : ℂ))
  (∏ j : Fin n, ((Z j) ^ M * (Y j) ^ N) /
      (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (w j : ℂ)))) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      if p.2.val < k then pairRight (Z p.1) (Y p.1) (Z p.2) (Y p.2)
      else pairLeft (Z p.1) (Y p.1) (Z p.2) (Y p.2)

private lemma continuous_mixedSiteIntegrand {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (n M N k : ℕ) :
    Continuous (mixedSiteIntegrand n s M N k) := by
  obtain ⟨ham_pos, ham_lt_ap, hap_lt1, _, _⟩ := alphaMinus_alphaPlus_props hs
  have hslit_w : ∀ x : ℝ, (s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (x : ℂ) ∈ isingSlitDomain :=
    real_joukowsky_sub_cos_mem_slit hs
  have hdisp_cont : Continuous (fun x : ℝ => isingDisp (s : ℂ) (x : ℂ)) := by
    unfold isingDisp
    refine differentiableOn_isingGamma.continuousOn.comp_continuous ?_ hslit_w
    fun_prop
  have hZ_cont : ∀ j : Fin n, Continuous (fun w : Fin n → ℝ =>
      if j.val < k then Complex.exp (-isingDisp (s : ℂ) (w j : ℂ))
      else Complex.exp (Complex.I * (w j : ℂ))) := by
    intro j; by_cases hj : j.val < k <;> simp only [hj, ↓reduceIte]
    · exact Complex.continuous_exp.comp ((hdisp_cont.comp (continuous_apply j)).neg)
    · fun_prop
  have hY_cont : ∀ j : Fin n, Continuous (fun w : Fin n → ℝ =>
      if j.val < k then Complex.exp (Complex.I * (w j : ℂ))
      else Complex.exp (-isingDisp (s : ℂ) (w j : ℂ))) := by
    intro j; by_cases hj : j.val < k <;> simp only [hj, ↓reduceIte]
    · fun_prop
    · exact Complex.continuous_exp.comp ((hdisp_cont.comp (continuous_apply j)).neg)
  have hZ_ne : ∀ (j : Fin n) (w : Fin n → ℝ),
      (if j.val < k then Complex.exp (-isingDisp (s : ℂ) (w j : ℂ))
       else Complex.exp (Complex.I * (w j : ℂ))) ≠ 0 := by
    intro j w; split_ifs <;> exact Complex.exp_ne_zero _
  have hY_ne : ∀ (j : Fin n) (w : Fin n → ℝ),
      (if j.val < k then Complex.exp (Complex.I * (w j : ℂ))
       else Complex.exp (-isingDisp (s : ℂ) (w j : ℂ))) ≠ 0 := by
    intro j w; split_ifs <;> exact Complex.exp_ne_zero _
  have hnorm_damped : ∀ x : ℝ, ‖Complex.exp (-isingDisp (s : ℂ) (x : ℂ))‖ < 1 := by
    intro x
    obtain ⟨hexp, hpos, hle⟩ := norm_exp_neg_isingDisp_le_alphaPlus hs x
    rw [hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact hle.trans_lt hap_lt1
  have h1body : Continuous (fun w : Fin n → ℝ =>
      ∏ j : Fin n,
        (((if j.val < k then Complex.exp (-isingDisp (s : ℂ) (w j : ℂ))
           else Complex.exp (Complex.I * (w j : ℂ))) ^ M *
          (if j.val < k then Complex.exp (Complex.I * (w j : ℂ))
           else Complex.exp (-isingDisp (s : ℂ) (w j : ℂ))) ^ N) /
          (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (w j : ℂ))))) := by
    refine continuous_finsetProd_local Finset.univ fun j _ => ?_
    refine (((hZ_cont j).pow M).mul ((hY_cont j).pow N)).div
      (continuous_const.mul (Complex.continuous_sinh.comp (hdisp_cont.comp (continuous_apply j))))
      fun w => mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (sinh_isingGamma_ne_zero (hslit_w (w j)))
  have hpairs : Continuous (fun w : Fin n → ℝ =>
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        if p.2.val < k then
          pairRight
            (if p.1.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ))
             else Complex.exp (Complex.I * (w p.1 : ℂ)))
            (if p.1.val < k then Complex.exp (Complex.I * (w p.1 : ℂ))
             else Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ)))
            (if p.2.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))
             else Complex.exp (Complex.I * (w p.2 : ℂ)))
            (if p.2.val < k then Complex.exp (Complex.I * (w p.2 : ℂ))
             else Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ)))
        else
          pairLeft
            (if p.1.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ))
             else Complex.exp (Complex.I * (w p.1 : ℂ)))
            (if p.1.val < k then Complex.exp (Complex.I * (w p.1 : ℂ))
             else Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ)))
            (if p.2.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))
             else Complex.exp (Complex.I * (w p.2 : ℂ)))
            (if p.2.val < k then Complex.exp (Complex.I * (w p.2 : ℂ))
             else Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ)))) := by
    refine continuous_finsetProd_local _ fun p hp => ?_
    have hlt_p : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
    by_cases hp2 : p.2.val < k
    · have hp1 : p.1.val < k := hlt_p.trans hp2
      have hrew : (fun w : Fin n → ℝ =>
          if p.2.val < k then
            pairRight
              (if p.1.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ))
               else Complex.exp (Complex.I * (w p.1 : ℂ)))
              (if p.1.val < k then Complex.exp (Complex.I * (w p.1 : ℂ))
               else Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ)))
              (if p.2.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))
               else Complex.exp (Complex.I * (w p.2 : ℂ)))
              (if p.2.val < k then Complex.exp (Complex.I * (w p.2 : ℂ))
               else Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ)))
          else
            pairLeft
              (if p.1.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ))
               else Complex.exp (Complex.I * (w p.1 : ℂ)))
              (if p.1.val < k then Complex.exp (Complex.I * (w p.1 : ℂ))
               else Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ)))
              (if p.2.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))
               else Complex.exp (Complex.I * (w p.2 : ℂ)))
              (if p.2.val < k then Complex.exp (Complex.I * (w p.2 : ℂ))
               else Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ)))) =
          fun w => pairRight
            (if p.1.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ))
             else Complex.exp (Complex.I * (w p.1 : ℂ)))
            (if p.1.val < k then Complex.exp (Complex.I * (w p.1 : ℂ))
             else Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ)))
            (if p.2.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))
             else Complex.exp (Complex.I * (w p.2 : ℂ)))
            (if p.2.val < k then Complex.exp (Complex.I * (w p.2 : ℂ))
             else Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))) := by
        ext w; simp only [hp2, ↓reduceIte]
      rw [hrew]
      refine continuous_pairRight_of (hZ_cont p.1) (hY_cont p.1) (hZ_cont p.2) (hY_cont p.2)
        (hY_ne p.1) (hY_ne p.2) fun w => ?_
      simp only [hp1, hp2, ↓reduceIte]
      intro h0
      have h1 : ‖Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ)) *
          Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))‖ = 1 := by
        rw [← sub_eq_zero.mp h0, norm_one]
      have hlt : ‖Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ)) *
          Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hnorm_damped _).le).trans_lt (hnorm_damped _)
      linarith only [h1, hlt]
    · have hrew : (fun w : Fin n → ℝ =>
          if p.2.val < k then
            pairRight
              (if p.1.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ))
               else Complex.exp (Complex.I * (w p.1 : ℂ)))
              (if p.1.val < k then Complex.exp (Complex.I * (w p.1 : ℂ))
               else Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ)))
              (if p.2.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))
               else Complex.exp (Complex.I * (w p.2 : ℂ)))
              (if p.2.val < k then Complex.exp (Complex.I * (w p.2 : ℂ))
               else Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ)))
          else
            pairLeft
              (if p.1.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ))
               else Complex.exp (Complex.I * (w p.1 : ℂ)))
              (if p.1.val < k then Complex.exp (Complex.I * (w p.1 : ℂ))
               else Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ)))
              (if p.2.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))
               else Complex.exp (Complex.I * (w p.2 : ℂ)))
              (if p.2.val < k then Complex.exp (Complex.I * (w p.2 : ℂ))
               else Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ)))) =
          fun w => pairLeft
            (if p.1.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ))
             else Complex.exp (Complex.I * (w p.1 : ℂ)))
            (if p.1.val < k then Complex.exp (Complex.I * (w p.1 : ℂ))
             else Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ)))
            (if p.2.val < k then Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))
             else Complex.exp (Complex.I * (w p.2 : ℂ)))
            (if p.2.val < k then Complex.exp (Complex.I * (w p.2 : ℂ))
             else Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))) := by
        ext w; simp only [hp2, ↓reduceIte]
      rw [hrew]
      refine continuous_pairLeft_of (hZ_cont p.1) (hY_cont p.1) (hZ_cont p.2) (hY_cont p.2)
        (hZ_ne p.1) (hZ_ne p.2) fun w => ?_
      simp only [hp2, ↓reduceIte]
      intro h0
      have h1 : ‖(if p.1.val < k then Complex.exp (Complex.I * (w p.1 : ℂ))
          else Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ))) *
          Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))‖ = 1 := by
        rw [← sub_eq_zero.mp h0, norm_one]
      have hnorm1_le : ‖if p.1.val < k then Complex.exp (Complex.I * (w p.1 : ℂ))
          else Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ))‖ ≤ 1 := by
        split_ifs
        · rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        · exact (hnorm_damped _).le
      have hlt : ‖(if p.1.val < k then Complex.exp (Complex.I * (w p.1 : ℂ))
          else Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ))) *
          Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ))‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hnorm1_le).trans_lt (hnorm_damped _)
      linarith only [h1, hlt]
  exact h1body.mul hpairs

private lemma mixedSiteIntegrand_step_integral_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (n M N : ℕ) :
    ∀ k ≤ n,
      (∫ w : Fin n → ℝ in angleCube n, mixedSiteIntegrand n s M N k w) =
        ∫ w : Fin n → ℝ in angleCube n, mixedSiteIntegrand n s M N 0 w := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← ih (Nat.le_of_succ_le hk)]
      cases n with
      | zero => omega
      | succ m =>
          let k_fin : Fin (m + 1) := ⟨k, hk⟩
          let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)
          have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Icc]⟩
          let μₘ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ₁)
          have hμₘ_eq : μₘ = (volume : Measure (Fin m → ℝ)).restrict (angleCube m) :=
            (volume_restrict_angleCube m).symm
          let e := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ₁) k_fin).symm
          have hsplit : ∀ g : (Fin (m + 1) → ℝ) → ℂ,
              (∫ w : Fin (m + 1) → ℝ in angleCube (m + 1), g w) =
                ∫ p : ℝ × (Fin m → ℝ), g (insertCoord k_fin p.1 p.2) ∂(μ₁.prod μₘ) := by
            intro g
            rw [volume_restrict_angleCube (m + 1), ← e.integral_comp']
            refine integral_congr_ae (ae_of_all _ fun p => ?_)
            simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
            rfl
          rw [hsplit, hsplit]
          have hprod_meas : μ₁.prod μₘ =
              (volume : Measure (ℝ × (Fin m → ℝ))).restrict
                (Icc (-Real.pi) Real.pi ×ˢ angleCube m) := by
            dsimp only [μ₁]
            rw [hμₘ_eq, Measure.volume_eq_prod]
            exact Measure.prod_restrict (Icc (-Real.pi) Real.pi) (angleCube m)
          have hcomp : IsCompact (Icc (-Real.pi) Real.pi ×ˢ angleCube m) :=
            isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
          have hins_cont : Continuous (fun p : ℝ × (Fin m → ℝ) => insertCoord k_fin p.1 p.2) :=
            continuous_insertCoord k_fin
          have hint_succ : Integrable
              (fun p : ℝ × (Fin m → ℝ) => mixedSiteIntegrand (m + 1) s M N (k + 1) (insertCoord k_fin p.1 p.2))
              (μ₁.prod μₘ) := by
            rw [hprod_meas]
            exact ((continuous_mixedSiteIntegrand hs (m + 1) M N (k + 1)).comp hins_cont).continuousOn.integrableOn_compact hcomp
          have hint_k : Integrable
              (fun p : ℝ × (Fin m → ℝ) => mixedSiteIntegrand (m + 1) s M N k (insertCoord k_fin p.1 p.2))
              (μ₁.prod μₘ) := by
            rw [hprod_meas]
            exact ((continuous_mixedSiteIntegrand hs (m + 1) M N k).comp hins_cont).continuousOn.integrableOn_compact hcomp
          rw [MeasureTheory.integral_prod_symm _ hint_succ,
            MeasureTheory.integral_prod_symm _ hint_k]
          refine integral_congr_ae (ae_of_all _ fun u => ?_)
          -- Fix `u : Fin m → ℝ` and factor out all factors not involving `k_fin`!
          let SA : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => (k_fin.succAbove j).val < k)
          let SB : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => k < (k_fin.succAbove j).val)
          let P_all := Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2)
          let P_other := P_all.filter (fun p => p.1 ≠ k_fin ∧ p.2 ≠ k_fin)
          let Z_u : Fin m → ℂ := fun j =>
            if (k_fin.succAbove j).val < k then Complex.exp (-isingDisp (s : ℂ) (u j : ℂ))
            else Complex.exp (Complex.I * (u j : ℂ))
          let Y_u : Fin m → ℂ := fun j =>
            if (k_fin.succAbove j).val < k then Complex.exp (Complex.I * (u j : ℂ))
            else Complex.exp (-isingDisp (s : ℂ) (u j : ℂ))
          let const_u : ℂ :=
            (∏ j : Fin m, ((Z_u j) ^ M * (Y_u j) ^ N) /
                (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (u j : ℂ)))) *
              ∏ p ∈ P_other,
                let w₀ := insertCoord k_fin (0 : ℝ) u
                let Z₀ : Fin (m + 1) → ℂ := fun i =>
                  if i.val < k then Complex.exp (-isingDisp (s : ℂ) (w₀ i : ℂ))
                  else Complex.exp (Complex.I * (w₀ i : ℂ))
                let Y₀ : Fin (m + 1) → ℂ := fun i =>
                  if i.val < k then Complex.exp (Complex.I * (w₀ i : ℂ))
                  else Complex.exp (-isingDisp (s : ℂ) (w₀ i : ℂ))
                if p.2.val < k then pairRight (Z₀ p.1) (Y₀ p.1) (Z₀ p.2) (Y₀ p.2)
                else pairLeft (Z₀ p.1) (Y₀ p.1) (Z₀ p.2) (Y₀ p.2)
          -- Helper: curve equation for `(exp(I*x), exp(-γ(x)))` and `(exp(-γ(x)), exp(I*x))`!
          have hcurve_real : ∀ x : ℝ,
              let eI := Complex.exp (Complex.I * (x : ℂ))
              let eG := Complex.exp (-isingDisp (s : ℂ) (x : ℂ))
              (eI + eI⁻¹) + (eG + eG⁻¹) = 2 * ((s + s⁻¹ : ℝ) : ℂ) ∧
                ‖eG‖ ≤ alphaPlus s := by
            intro x eI eG
            obtain ⟨hexp_r, hpos_r, hle_ap⟩ := norm_exp_neg_isingDisp_le_alphaPlus hs x
            have hnorm_le : ‖eG‖ ≤ alphaPlus s := by
              dsimp only [eG]; rw [hexp_r, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_r]
              exact hle_ap
            have heI_sum : eI + eI⁻¹ = 2 * Complex.cos (x : ℂ) := by
              dsimp only [eI]
              rw [mul_comm Complex.I, ← Complex.exp_neg, Complex.cos]
              have h2 : -((x : ℂ) * Complex.I) = -(x : ℂ) * Complex.I := by ring
              rw [h2]; ring
            have hζ_slit : (s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (x : ℂ) ∈ isingSlitDomain :=
              real_joukowsky_sub_cos_mem_slit hs x
            have heG_sum : eG + eG⁻¹ = 2 * ((s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (x : ℂ)) := by
              dsimp only [eG, isingDisp]
              rw [← Complex.exp_neg, neg_neg]
              conv_rhs => rw [← cosh_isingGamma hζ_slit]
              rw [Complex.cosh]; ring
            refine ⟨?_, hnorm_le⟩
            rw [heI_sum, heG_sum]; push_cast; ring
          have hap_lt1 := (alphaMinus_alphaPlus_props hs).2.2.1
          -- Decompose `mixedSiteIntegrand` at `k` and `k + 1` into `const_u * inner(θ)`!
          have hdecomp_k : ∀ θ : ℝ,
              mixedSiteIntegrand (m + 1) s M N k (insertCoord k_fin θ u) =
              const_u *
                ((Complex.exp (Complex.I * (θ : ℂ)) ^ M *
                    Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)) ^ N /
                    (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (θ : ℂ)))) *
                  (∏ a ∈ SA, pairRight (Z_u a) (Y_u a)
                    (Complex.exp (Complex.I * (θ : ℂ))) (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)))) *
                  (∏ b ∈ SB, pairLeft (Complex.exp (Complex.I * (θ : ℂ)))
                    (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ))) (Z_u b) (Y_u b))) := by
            intro θ
            unfold mixedSiteIntegrand
            let w := insertCoord k_fin θ u
            let Z : Fin (m + 1) → ℂ := fun i =>
              if i.val < k then Complex.exp (-isingDisp (s : ℂ) (w i : ℂ))
              else Complex.exp (Complex.I * (w i : ℂ))
            let Y : Fin (m + 1) → ℂ := fun i =>
              if i.val < k then Complex.exp (Complex.I * (w i : ℂ))
              else Complex.exp (-isingDisp (s : ℂ) (w i : ℂ))
            have hw_same : w k_fin = θ := insertCoord_same k_fin θ u
            have hw_succ : ∀ j : Fin m, w (k_fin.succAbove j) = u j :=
              fun j => insertCoord_succAbove k_fin θ u j
            have hZk : Z k_fin = Complex.exp (Complex.I * (θ : ℂ)) := by
              dsimp only [Z]; rw [hw_same]; simp [k_fin]
            have hYk : Y k_fin = Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)) := by
              dsimp only [Y]; rw [hw_same]; simp [k_fin]
            have hZu : ∀ j : Fin m, Z (k_fin.succAbove j) = Z_u j := by
              intro j; dsimp only [Z, Z_u]; rw [hw_succ j]
            have hYu : ∀ j : Fin m, Y (k_fin.succAbove j) = Y_u j := by
              intro j; dsimp only [Y, Y_u]; rw [hw_succ j]
            have h1_prod :
                (∏ i : Fin (m + 1), ((Z i) ^ M * (Y i) ^ N) /
                  (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (w i : ℂ)))) =
                ((Complex.exp (Complex.I * (θ : ℂ)) ^ M *
                    Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)) ^ N) /
                  (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (θ : ℂ)))) *
                ∏ j : Fin m, ((Z_u j) ^ M * (Y_u j) ^ N) /
                  (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (u j : ℂ))) := by
              rw [Fin.prod_univ_succAbove _ k_fin, hZk, hYk, hw_same]
              congr 1
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [hZu j, hYu j, hw_succ j]
            -- Split `P_all` into `P_other` (neither is `k_fin`), `p.2 = k_fin` (`SA`), and `p.1 = k_fin` (`SB`)!
            let P_left := P_all.filter (fun p => p.2 = k_fin)
            let P_right := P_all.filter (fun p => p.1 = k_fin)
            have hdisj1 : Disjoint P_other P_left := by
              rw [Finset.disjoint_left]; intro p hp1 hp2
              exact (Finset.mem_filter.mp hp1).2.2 (Finset.mem_filter.mp hp2).2
            have hdisj2 : Disjoint (P_other ∪ P_left) P_right := by
              rw [Finset.disjoint_left]; intro p hp1 hp2
              have hk1 := (Finset.mem_filter.mp hp2).2
              rcases Finset.mem_union.mp hp1 with ho | hl
              · exact (Finset.mem_filter.mp ho).2.1 hk1
              · have hk2 := (Finset.mem_filter.mp hl).2
                have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
                rw [hk1, hk2] at hlt; exact lt_irrefl _ hlt
            have hunion : P_all = (P_other ∪ P_left) ∪ P_right := by
              ext p; simp only [P_other, P_left, P_right, Finset.mem_union, Finset.mem_filter]
              constructor
              · intro hp
                by_cases h1 : p.1 = k_fin
                · exact Or.inr ⟨hp, h1⟩
                · by_cases h2 : p.2 = k_fin
                  · exact Or.inl (Or.inr ⟨hp, h2⟩)
                  · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
              · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
            let g_pair : Fin (m + 1) × Fin (m + 1) → ℂ := fun p =>
              if p.2.val < k then pairRight (Z p.1) (Y p.1) (Z p.2) (Y p.2)
              else pairLeft (Z p.1) (Y p.1) (Z p.2) (Y p.2)
            change (∏ i : Fin (m + 1), _) * (∏ p ∈ P_all, g_pair p) = _
            rw [h1_prod, hunion, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
            have hP_other_eq : (∏ p ∈ P_other, g_pair p) =
                ∏ p ∈ P_other,
                  let w₀ := insertCoord k_fin (0 : ℝ) u
                  let Z₀ : Fin (m + 1) → ℂ := fun i =>
                    if i.val < k then Complex.exp (-isingDisp (s : ℂ) (w₀ i : ℂ))
                    else Complex.exp (Complex.I * (w₀ i : ℂ))
                  let Y₀ : Fin (m + 1) → ℂ := fun i =>
                    if i.val < k then Complex.exp (Complex.I * (w₀ i : ℂ))
                    else Complex.exp (-isingDisp (s : ℂ) (w₀ i : ℂ))
                  if p.2.val < k then pairRight (Z₀ p.1) (Y₀ p.1) (Z₀ p.2) (Y₀ p.2)
                  else pairLeft (Z₀ p.1) (Y₀ p.1) (Z₀ p.2) (Y₀ p.2) := by
              refine Finset.prod_congr rfl fun p hp => ?_
              obtain ⟨_, h1_ne, h2_ne⟩ := Finset.mem_filter.mp hp
              obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq h1_ne
              obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq h2_ne
              dsimp only [g_pair, Z, Y]
              rw [← hj₁, ← hj₂, hw_succ j₁, hw_succ j₂,
                insertCoord_succAbove k_fin (0 : ℝ) u j₁,
                insertCoord_succAbove k_fin (0 : ℝ) u j₂]
            -- On `P_left` (`p.2 = k_fin`, `p.1 < k_fin` so `p.1 = k_fin.succAbove a` with `a ∈ SA`):
            -- note `p.2.val = k` so `¬ (p.2.val < k)`, giving `pairLeft`, which equals `pairRight` on the curve!
            have hP_left_eq : (∏ p ∈ P_left, g_pair p) =
                ∏ a ∈ SA, pairRight (Z_u a) (Y_u a)
                  (Complex.exp (Complex.I * (θ : ℂ))) (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ))) := by
              refine (Finset.prod_bij (fun a _ => (k_fin.succAbove a, k_fin)) ?_ ?_ ?_ ?_).symm
              · intro a ha
                have hlt_a : (k_fin.succAbove a).val < k := (Finset.mem_filter.mp ha).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_a⟩, rfl⟩
              · intro a₁ _ a₂ _ h
                exact k_fin.succAbove_right_injective (Prod.mk.inj h).1
              · intro p hp
                obtain ⟨hp_all, hp2⟩ := Finset.mem_filter.mp hp
                have hlt_p : p.1 < p.2 := (Finset.mem_filter.mp hp_all).2
                rw [hp2] at hlt_p
                obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hlt_p.ne
                refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext ha hp2.symm⟩
                rw [ha]; exact hlt_p
              · intro a ha
                have hlt_a : (k_fin.succAbove a).val < k := (Finset.mem_filter.mp ha).2
                have hnot_k : ¬ (k_fin.val < k) := Nat.lt_irrefl k
                dsimp only [g_pair]
                simp only [hnot_k, ↓reduceIte, hZu a, hYu a, hZk, hYk]
                -- Prove `pairRight = pairLeft` on the curve!
                have hZa_eq : Z_u a = Complex.exp (-isingDisp (s : ℂ) (u a : ℂ)) := by
                  dsimp only [Z_u]; simp [hlt_a]
                have hYa_eq : Y_u a = Complex.exp (Complex.I * (u a : ℂ)) := by
                  dsimp only [Y_u]; simp [hlt_a]
                rw [hZa_eq, hYa_eq]
                have hca := hcurve_real (u a)
                have hcθ := hcurve_real θ
                have h1mY : 1 - Complex.exp (Complex.I * (u a : ℂ)) *
                    Complex.exp (-isingDisp (s : ℂ) (θ : ℂ)) ≠ 0 := by
                  intro h0
                  have h1 : ‖Complex.exp (Complex.I * (u a : ℂ)) *
                      Complex.exp (-isingDisp (s : ℂ) (θ : ℂ))‖ = 1 := by
                    rw [← sub_eq_zero.mp h0, norm_one]
                  have hn1 : ‖Complex.exp (Complex.I * (u a : ℂ))‖ = 1 := by
                    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I (u a)
                  have hlt : ‖Complex.exp (Complex.I * (u a : ℂ)) *
                      Complex.exp (-isingDisp (s : ℂ) (θ : ℂ))‖ < 1 := by
                    rw [norm_mul, hn1, one_mul]; exact hcθ.2.trans_lt hap_lt1
                  linarith only [h1, hlt]
                have h1mZ : 1 - Complex.exp (-isingDisp (s : ℂ) (u a : ℂ)) *
                    Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
                  intro h0
                  have h1 : ‖Complex.exp (-isingDisp (s : ℂ) (u a : ℂ)) *
                      Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
                    rw [← sub_eq_zero.mp h0, norm_one]
                  have hn2 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
                    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
                  have hlt : ‖Complex.exp (-isingDisp (s : ℂ) (u a : ℂ)) *
                      Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
                    rw [norm_mul, hn2, mul_one]; exact hca.2.trans_lt hap_lt1
                  linarith only [h1, hlt]
                exact (pairLeft_eq_pairRight_on_curve (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
                  (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) h1mY h1mZ
                  (by linear_combination hca.1 - hcθ.1)).symm
            have hP_right_eq : (∏ p ∈ P_right, g_pair p) =
                ∏ b ∈ SB, pairLeft (Complex.exp (Complex.I * (θ : ℂ)))
                  (Complex.exp (-isingDisp (s : ℂ) (θ : ℂ))) (Z_u b) (Y_u b) := by
              refine (Finset.prod_bij (fun b _ => (k_fin, k_fin.succAbove b)) ?_ ?_ ?_ ?_).symm
              · intro b hb
                have hgt_b : k < (k_fin.succAbove b).val := (Finset.mem_filter.mp hb).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_b⟩, rfl⟩
              · intro b₁ _ b₂ _ h
                exact k_fin.succAbove_right_injective (Prod.mk.inj h).2
              · intro p hp
                obtain ⟨hp_all, hp1⟩ := Finset.mem_filter.mp hp
                have hlt_p : p.1 < p.2 := (Finset.mem_filter.mp hp_all).2
                rw [hp1] at hlt_p
                obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hlt_p.ne'
                refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hp1.symm hb⟩
                rw [hb]; exact hlt_p
              · intro b hb
                have hgt_b : k < (k_fin.succAbove b).val := (Finset.mem_filter.mp hb).2
                have hnot : ¬ ((k_fin.succAbove b).val < k) := not_lt.mpr hgt_b.le
                dsimp only [g_pair]
                simp only [hnot, ↓reduceIte, hZk, hYk, hZu b, hYu b]
            rw [hP_other_eq, hP_left_eq, hP_right_eq]
            dsimp only [const_u]; ring
          -- Same decomposition for `k + 1`!
          have hdecomp_succ : ∀ φ : ℝ,
              mixedSiteIntegrand (m + 1) s M N (k + 1) (insertCoord k_fin φ u) =
              const_u *
                ((Complex.exp (-isingDisp (s : ℂ) (φ : ℂ)) ^ M *
                    Complex.exp (Complex.I * (φ : ℂ)) ^ N /
                    (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (φ : ℂ)))) *
                  (∏ a ∈ SA, pairRight (Z_u a) (Y_u a)
                    (Complex.exp (-isingDisp (s : ℂ) (φ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ)))) *
                  (∏ b ∈ SB, pairLeft (Complex.exp (-isingDisp (s : ℂ) (φ : ℂ)))
                    (Complex.exp (Complex.I * (φ : ℂ))) (Z_u b) (Y_u b))) := by
            intro φ
            unfold mixedSiteIntegrand
            let w := insertCoord k_fin φ u
            let Z1 : Fin (m + 1) → ℂ := fun i =>
              if i.val < k + 1 then Complex.exp (-isingDisp (s : ℂ) (w i : ℂ))
              else Complex.exp (Complex.I * (w i : ℂ))
            let Y1 : Fin (m + 1) → ℂ := fun i =>
              if i.val < k + 1 then Complex.exp (Complex.I * (w i : ℂ))
              else Complex.exp (-isingDisp (s : ℂ) (w i : ℂ))
            have hw_same : w k_fin = φ := insertCoord_same k_fin φ u
            have hw_succ : ∀ j : Fin m, w (k_fin.succAbove j) = u j :=
              fun j => insertCoord_succAbove k_fin φ u j
            have hZk : Z1 k_fin = Complex.exp (-isingDisp (s : ℂ) (φ : ℂ)) := by
              dsimp only [Z1]; rw [hw_same]; simp [k_fin]
            have hYk : Y1 k_fin = Complex.exp (Complex.I * (φ : ℂ)) := by
              dsimp only [Y1]; rw [hw_same]; simp [k_fin]
            have hsucc_lt_iff : ∀ j : Fin m, (k_fin.succAbove j).val < k + 1 ↔
                (k_fin.succAbove j).val < k := by
              intro j
              have hne : (k_fin.succAbove j).val ≠ k :=
                fun hv => k_fin.succAbove_ne j (Fin.ext hv)
              omega
            have hZu : ∀ j : Fin m, Z1 (k_fin.succAbove j) = Z_u j := by
              intro j; dsimp only [Z1, Z_u]; simp only [hsucc_lt_iff j, hw_succ j]
            have hYu : ∀ j : Fin m, Y1 (k_fin.succAbove j) = Y_u j := by
              intro j; dsimp only [Y1, Y_u]; simp only [hsucc_lt_iff j, hw_succ j]
            have h1_prod :
                (∏ i : Fin (m + 1), ((Z1 i) ^ M * (Y1 i) ^ N) /
                  (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (w i : ℂ)))) =
                ((Complex.exp (-isingDisp (s : ℂ) (φ : ℂ)) ^ M *
                    Complex.exp (Complex.I * (φ : ℂ)) ^ N) /
                  (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (φ : ℂ)))) *
                ∏ j : Fin m, ((Z_u j) ^ M * (Y_u j) ^ N) /
                  (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (u j : ℂ))) := by
              rw [Fin.prod_univ_succAbove _ k_fin, hZk, hYk, hw_same]
              congr 1
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [hZu j, hYu j, hw_succ j]
            let P_left := P_all.filter (fun p => p.2 = k_fin)
            let P_right := P_all.filter (fun p => p.1 = k_fin)
            have hdisj1 : Disjoint P_other P_left := by
              rw [Finset.disjoint_left]; intro p hp1 hp2
              exact (Finset.mem_filter.mp hp1).2.2 (Finset.mem_filter.mp hp2).2
            have hdisj2 : Disjoint (P_other ∪ P_left) P_right := by
              rw [Finset.disjoint_left]; intro p hp1 hp2
              have hk1 := (Finset.mem_filter.mp hp2).2
              rcases Finset.mem_union.mp hp1 with ho | hl
              · exact (Finset.mem_filter.mp ho).2.1 hk1
              · have hk2 := (Finset.mem_filter.mp hl).2
                have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
                rw [hk1, hk2] at hlt; exact lt_irrefl _ hlt
            have hunion : P_all = (P_other ∪ P_left) ∪ P_right := by
              ext p; simp only [P_other, P_left, P_right, Finset.mem_union, Finset.mem_filter]
              constructor
              · intro hp
                by_cases h1 : p.1 = k_fin
                · exact Or.inr ⟨hp, h1⟩
                · by_cases h2 : p.2 = k_fin
                  · exact Or.inl (Or.inr ⟨hp, h2⟩)
                  · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
              · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
            let g_pair1 : Fin (m + 1) × Fin (m + 1) → ℂ := fun p =>
              if p.2.val < k + 1 then pairRight (Z1 p.1) (Y1 p.1) (Z1 p.2) (Y1 p.2)
              else pairLeft (Z1 p.1) (Y1 p.1) (Z1 p.2) (Y1 p.2)
            change (∏ i : Fin (m + 1), _) * (∏ p ∈ P_all, g_pair1 p) = _
            rw [h1_prod, hunion, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
            have hP_other_eq : (∏ p ∈ P_other, g_pair1 p) =
                ∏ p ∈ P_other,
                  let w₀ := insertCoord k_fin (0 : ℝ) u
                  let Z₀ : Fin (m + 1) → ℂ := fun i =>
                    if i.val < k then Complex.exp (-isingDisp (s : ℂ) (w₀ i : ℂ))
                    else Complex.exp (Complex.I * (w₀ i : ℂ))
                  let Y₀ : Fin (m + 1) → ℂ := fun i =>
                    if i.val < k then Complex.exp (Complex.I * (w₀ i : ℂ))
                    else Complex.exp (-isingDisp (s : ℂ) (w₀ i : ℂ))
                  if p.2.val < k then pairRight (Z₀ p.1) (Y₀ p.1) (Z₀ p.2) (Y₀ p.2)
                  else pairLeft (Z₀ p.1) (Y₀ p.1) (Z₀ p.2) (Y₀ p.2) := by
              refine Finset.prod_congr rfl fun p hp => ?_
              obtain ⟨_, h1_ne, h2_ne⟩ := Finset.mem_filter.mp hp
              obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq h1_ne
              obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq h2_ne
              dsimp only [g_pair1, Z1, Y1]
              rw [← hj₁, ← hj₂]
              simp only [hsucc_lt_iff j₁, hsucc_lt_iff j₂, hw_succ j₁, hw_succ j₂,
                insertCoord_succAbove]
            have hP_left_eq : (∏ p ∈ P_left, g_pair1 p) =
                ∏ a ∈ SA, pairRight (Z_u a) (Y_u a)
                  (Complex.exp (-isingDisp (s : ℂ) (φ : ℂ))) (Complex.exp (Complex.I * (φ : ℂ))) := by
              refine (Finset.prod_bij (fun a _ => (k_fin.succAbove a, k_fin)) ?_ ?_ ?_ ?_).symm
              · intro a ha
                have hlt_a : (k_fin.succAbove a).val < k := (Finset.mem_filter.mp ha).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_a⟩, rfl⟩
              · intro a₁ _ a₂ _ h
                exact k_fin.succAbove_right_injective (Prod.mk.inj h).1
              · intro p hp
                obtain ⟨hp_all, hp2⟩ := Finset.mem_filter.mp hp
                have hlt_p : p.1 < p.2 := (Finset.mem_filter.mp hp_all).2
                rw [hp2] at hlt_p
                obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hlt_p.ne
                refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext ha hp2.symm⟩
                rw [ha]; exact hlt_p
              · intro a _
                have hk_lt : k_fin.val < k + 1 := Nat.lt_succ_self k
                dsimp only [g_pair1]
                simp only [hk_lt, ↓reduceIte, hZu a, hYu a, hZk, hYk]
            have hP_right_eq : (∏ p ∈ P_right, g_pair1 p) =
                ∏ b ∈ SB, pairLeft (Complex.exp (-isingDisp (s : ℂ) (φ : ℂ)))
                  (Complex.exp (Complex.I * (φ : ℂ))) (Z_u b) (Y_u b) := by
              refine (Finset.prod_bij (fun b _ => (k_fin, k_fin.succAbove b)) ?_ ?_ ?_ ?_).symm
              · intro b hb
                have hgt_b : k < (k_fin.succAbove b).val := (Finset.mem_filter.mp hb).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_b⟩, rfl⟩
              · intro b₁ _ b₂ _ h
                exact k_fin.succAbove_right_injective (Prod.mk.inj h).2
              · intro p hp
                obtain ⟨hp_all, hp1⟩ := Finset.mem_filter.mp hp
                have hlt_p : p.1 < p.2 := (Finset.mem_filter.mp hp_all).2
                rw [hp1] at hlt_p
                obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hlt_p.ne'
                refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hp1.symm hb⟩
                rw [hb]; exact hlt_p
              · intro b hb
                have hgt_b : k < (k_fin.succAbove b).val := (Finset.mem_filter.mp hb).2
                have hnot : ¬ ((k_fin.succAbove b).val < k + 1) := by
                  rw [hsucc_lt_iff b]; exact not_lt.mpr hgt_b.le
                dsimp only [g_pair1]
                simp only [hnot, ↓reduceIte, hZk, hYk, hZu b, hYu b]
            rw [hP_other_eq, hP_left_eq, hP_right_eq]
            dsimp only [const_u]; ring
          simp_rw [hdecomp_succ, hdecomp_k, MeasureTheory.integral_const_mul]
          congr 1
          dsimp only [μ₁]
          exact (one_dim_ising_swap_integral_eq hs M N SA SB Z_u Y_u Z_u Y_u
            (fun a ha => by
              have hlt_a : (k_fin.succAbove a).val < k := (Finset.mem_filter.mp ha).2
              have hZ_eq : Z_u a = Complex.exp (-isingDisp (s : ℂ) (u a : ℂ)) := by
                dsimp only [Z_u]; simp [hlt_a]
              have hY_eq : Y_u a = Complex.exp (Complex.I * (u a : ℂ)) := by
                dsimp only [Y_u]; simp [hlt_a]
              rw [hZ_eq, hY_eq]
              have hc := hcurve_real (u a)
              exact ⟨hc.2, Complex.exp_ne_zero _, Complex.exp_ne_zero _,
                by linear_combination hc.1⟩)
            (fun b hb => by
              have hgt_b : k < (k_fin.succAbove b).val := (Finset.mem_filter.mp hb).2
              have hnot : ¬ ((k_fin.succAbove b).val < k) := not_lt.mpr hgt_b.le
              have hZ_eq : Z_u b = Complex.exp (Complex.I * (u b : ℂ)) := by
                dsimp only [Z_u]; simp [hnot]
              have hY_eq : Y_u b = Complex.exp (-isingDisp (s : ℂ) (u b : ℂ)) := by
                dsimp only [Y_u]; simp [hnot]
              rw [hZ_eq, hY_eq]
              have hc := hcurve_real (u b)
              exact ⟨hc.2, Complex.exp_ne_zero _, Complex.exp_ne_zero _, hc.1⟩)).symm

/-- **Isotropic 2D Square-Lattice `90°` Rotation Symmetry (`(M, N) ↔ (N, M)` for All `n, M, N : ℕ`):** -/
public theorem isingPhysicalSiteIntegral_swap_nat (n M N : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    isingPhysicalSiteIntegral n (M : ℤ) N (s : ℂ) =
      isingPhysicalSiteIntegral n (N : ℤ) M (s : ℂ) := by
  have hslit_w : ∀ x : ℝ, (s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (x : ℂ) ∈ isingSlitDomain :=
    real_joukowsky_sub_cos_mem_slit hs
  have h0_eq : ∀ w : Fin n → ℝ,
      mixedSiteIntegrand n s M N 0 w =
        isingSiteAmp n (fun t => (t : ℂ)) (fun _ => (1 : ℂ)) w (s : ℂ) *
          ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
            Complex.I * ((M : ℤ) : ℂ) * (w j : ℂ)) := by
    intro w
    unfold mixedSiteIntegrand isingSiteAmp
    simp only [Nat.not_lt_zero, ↓reduceIte, mul_one]
    have h1 : (∏ j : Fin n,
        (Complex.exp (Complex.I * (w j : ℂ)) ^ M *
          Complex.exp (-isingDisp (s : ℂ) (w j : ℂ)) ^ N) /
          (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (w j : ℂ)))) =
      (∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (w j : ℂ)))⁻¹) *
        ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
          Complex.I * ((M : ℤ) : ℂ) * (w j : ℂ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have hexp_eq : (M : ℕ) * (Complex.I * (w j : ℂ)) +
          (N : ℕ) * (-isingDisp (s : ℂ) (w j : ℂ)) =
          -(N : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
            Complex.I * ((M : ℤ) : ℂ) * (w j : ℂ) := by
        push_cast; ring
      rw [hexp_eq, div_eq_inv_mul]
    have hp : (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        pairLeft (Complex.exp (Complex.I * (w p.1 : ℂ)))
          (Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ)))
          (Complex.exp (Complex.I * (w p.2 : ℂ)))
          (Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ)))) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        isingPairKernel (w p.1 : ℂ) (w p.2 : ℂ)
          (isingDisp (s : ℂ) (w p.1 : ℂ)) (isingDisp (s : ℂ) (w p.2 : ℂ)) ^ 2 := by
      refine Finset.prod_congr rfl fun p _ => ?_
      exact (isingPairKernel_sq_eq_pairLeft (w p.1) (w p.2) _ _
        (ising_pair_sinh_ne_zero_on_slitDomain (hslit_w (w p.1)) (hslit_w (w p.2)))).symm
    rw [h1, hp]; ring
  have hn_eq : ∀ w : Fin n → ℝ,
      mixedSiteIntegrand n s M N n w =
        isingSiteAmp n (fun t => (t : ℂ)) (fun _ => (1 : ℂ)) w (s : ℂ) *
          ∏ j : Fin n, Complex.exp (-(M : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
            Complex.I * ((N : ℤ) : ℂ) * (w j : ℂ)) := by
    intro w
    unfold mixedSiteIntegrand isingSiteAmp
    simp only [Fin.is_lt, ↓reduceIte, mul_one]
    have h1 : (∏ j : Fin n,
        (Complex.exp (-isingDisp (s : ℂ) (w j : ℂ)) ^ M *
          Complex.exp (Complex.I * (w j : ℂ)) ^ N) /
          (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (w j : ℂ)))) =
      (∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (w j : ℂ)))⁻¹) *
        ∏ j : Fin n, Complex.exp (-(M : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
          Complex.I * ((N : ℤ) : ℂ) * (w j : ℂ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have hexp_eq : (M : ℕ) * (-isingDisp (s : ℂ) (w j : ℂ)) +
          (N : ℕ) * (Complex.I * (w j : ℂ)) =
          -(M : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
            Complex.I * ((N : ℤ) : ℂ) * (w j : ℂ) := by
        push_cast; ring
      rw [hexp_eq, div_eq_inv_mul]
    have hp : (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        pairRight (Complex.exp (-isingDisp (s : ℂ) (w p.1 : ℂ)))
          (Complex.exp (Complex.I * (w p.1 : ℂ)))
          (Complex.exp (-isingDisp (s : ℂ) (w p.2 : ℂ)))
          (Complex.exp (Complex.I * (w p.2 : ℂ)))) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        isingPairKernel (w p.1 : ℂ) (w p.2 : ℂ)
          (isingDisp (s : ℂ) (w p.1 : ℂ)) (isingDisp (s : ℂ) (w p.2 : ℂ)) ^ 2 := by
      refine Finset.prod_congr rfl fun p _ => ?_
      exact (isingPairKernel_sq_eq_pairRight (w p.1) (w p.2) _ _
        (ising_pair_sinh_ne_zero_on_slitDomain (hslit_w (w p.1)) (hslit_w (w p.2)))).symm
    rw [h1, hp]; ring
  unfold isingPhysicalSiteIntegral isingSiteIntegralOnContour
  congr 1
  simp_rw [← h0_eq, ← hn_eq]
  exact (mixedSiteIntegrand_step_integral_eq hs n M N n le_rfl).symm

private lemma setIntegral_angleCube_neg :
    ∀ (n : ℕ) {g : (Fin n → ℝ) → ℂ},
      ContinuousOn g (angleCube n) →
      (∫ w : Fin n → ℝ in angleCube n, g (-w)) =
        ∫ w : Fin n → ℝ in angleCube n, g w
  | 0, g, _ => by
      refine setIntegral_congr_fun (measurableSet_angleCube 0) fun w _ => ?_
      congr 1; ext i; exact i.elim0
  | m + 1, g, hg => by
      have hpi_le : -Real.pi ≤ Real.pi := by linarith only [Real.pi_pos]
      have hneg_mem : ∀ {k : ℕ} {v : Fin k → ℝ}, v ∈ angleCube k → -v ∈ angleCube k := by
        intro k v hv j _
        have hj := hv j trivial
        exact ⟨by dsimp; linarith only [hj.2], by dsimp; linarith only [hj.1]⟩
      let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)
      have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Icc]⟩
      let μₘ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ₁)
      have hμₘ_eq : μₘ = (volume : Measure (Fin m → ℝ)).restrict (angleCube m) :=
        (volume_restrict_angleCube m).symm
      let e := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ₁) 0).symm
      have hsplit : ∀ h : (Fin (m + 1) → ℝ) → ℂ,
          (∫ w : Fin (m + 1) → ℝ in angleCube (m + 1), h w) =
            ∫ p : ℝ × (Fin m → ℝ), h (Fin.cons p.1 p.2) ∂(μ₁.prod μₘ) := by
        intro h
        rw [volume_restrict_angleCube (m + 1), ← e.integral_comp']
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.insertNth_zero, Equiv.coe_fn_mk, cast_eq]
      rw [hsplit, hsplit]
      have hcons_cont : Continuous (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
        refine continuous_pi fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      have hcons_maps : MapsTo (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2)
          (Icc (-Real.pi) Real.pi ×ˢ angleCube m) (angleCube (m + 1)) := by
        intro p hp i _
        refine Fin.cases hp.1 (fun j => hp.2 j trivial) i
      have hprod_meas : μ₁.prod μₘ =
          (volume : Measure (ℝ × (Fin m → ℝ))).restrict
            (Icc (-Real.pi) Real.pi ×ˢ angleCube m) := by
        dsimp only [μ₁]
        rw [hμₘ_eq, Measure.volume_eq_prod]
        exact Measure.prod_restrict (Icc (-Real.pi) Real.pi) (angleCube m)
      have hcomp : IsCompact (Icc (-Real.pi) Real.pi ×ˢ angleCube m) :=
        isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      have hg_cons : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => g (Fin.cons p.1 p.2))
          (Icc (-Real.pi) Real.pi ×ˢ angleCube m) :=
        hg.comp hcons_cont.continuousOn hcons_maps
      have hg_neg_cons : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => g (-Fin.cons p.1 p.2))
          (Icc (-Real.pi) Real.pi ×ˢ angleCube m) :=
        hg.comp (continuous_neg.comp hcons_cont).continuousOn
          (fun p hp => hneg_mem (hcons_maps hp))
      have hint1 : Integrable
          (fun p : ℝ × (Fin m → ℝ) => g (-Fin.cons p.1 p.2)) (μ₁.prod μₘ) := by
        rw [hprod_meas]; exact hg_neg_cons.integrableOn_compact hcomp
      have hint2 : Integrable
          (fun p : ℝ × (Fin m → ℝ) => g (Fin.cons p.1 p.2)) (μ₁.prod μₘ) := by
        rw [hprod_meas]; exact hg_cons.integrableOn_compact hcomp
      rw [MeasureTheory.integral_prod_symm _ hint1, MeasureTheory.integral_prod_symm _ hint2]
      have hcons_neg : ∀ (x : ℝ) (u : Fin m → ℝ),
          -(Fin.cons x u : Fin (m + 1) → ℝ) = Fin.cons (-x) (-u) := by
        intro x u; ext i; refine Fin.cases rfl (fun _ => rfl) i
      have h1d : ∀ u : Fin m → ℝ,
          (∫ x : ℝ, g (-Fin.cons x u) ∂μ₁) = ∫ x : ℝ, g (Fin.cons x (-u)) ∂μ₁ := by
        intro u
        simp_rw [hcons_neg]
        dsimp only [μ₁]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
        have hneg := intervalIntegral.integral_comp_neg (fun x => g (Fin.cons x (-u)))
          (a := -Real.pi) (b := Real.pi)
        rwa [neg_neg] at hneg
      simp_rw [h1d, hμₘ_eq]
      refine setIntegral_angleCube_neg m (g := fun u => ∫ x : ℝ, g (Fin.cons x u) ∂μ₁) ?_
      -- Continuity of the parameter integral on `angleCube m`:
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cons
      refine MeasureTheory.continuousOn_of_dominated (bound := fun _ : ℝ => max M 0) ?_ ?_
        (integrable_const _) ?_
      · intro u hu
        exact (hg_cons.comp (continuousOn_id.prodMk continuousOn_const)
          (fun x hx => ⟨hx, hu⟩)).aestronglyMeasurable measurableSet_Icc
      · intro u hu
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact (hM (x, u) ⟨hx, hu⟩).trans (le_max_left M 0)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact hg_cons.comp (continuousOn_const.prodMk continuousOn_id)
          (fun u hu => ⟨hx, hu⟩)

/-- **Reflection Symmetry `M ↦ -M` of `isingPhysicalSiteIntegral`:** -/
public theorem isingPhysicalSiteIntegral_neg_M (n : ℕ) (M : ℤ) (N : ℕ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    isingPhysicalSiteIntegral n (-M) N (s : ℂ) =
      isingPhysicalSiteIntegral n M N (s : ℂ) := by
  have hslit_w : ∀ x : ℝ, (s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (x : ℂ) ∈ isingSlitDomain :=
    real_joukowsky_sub_cos_mem_slit hs
  have hdisp_cont : Continuous (fun x : ℝ => isingDisp (s : ℂ) (x : ℂ)) := by
    unfold isingDisp
    refine differentiableOn_isingGamma.continuousOn.comp_continuous ?_ hslit_w
    fun_prop
  let g : (Fin n → ℝ) → ℂ := fun w =>
    isingSiteAmp n (fun t => (t : ℂ)) (fun _ => (1 : ℂ)) w (s : ℂ) *
      ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
        Complex.I * (M : ℂ) * (w j : ℂ))
  have hg_cont : Continuous g := by
    dsimp only [g, isingSiteAmp]
    have h1 : Continuous (fun w : Fin n → ℝ =>
        ∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (w j : ℂ)))⁻¹ * (1 : ℂ)) :=
      continuous_finsetProd_local _ fun j _ =>
        continuous_inv_two_pi_sinh_mul_one (hdisp_cont.comp (continuous_apply j))
          (fun w => sinh_isingGamma_ne_zero (hslit_w (w j)))
    have h2 : Continuous (fun w : Fin n → ℝ =>
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          isingPairKernel (w p.1 : ℂ) (w p.2 : ℂ)
            (isingDisp (s : ℂ) (w p.1 : ℂ)) (isingDisp (s : ℂ) (w p.2 : ℂ)) ^ 2) :=
      continuous_finsetProd_local _ fun p _ =>
        continuous_isingPairKernel_sq (continuous_apply p.1) (continuous_apply p.2)
          (hdisp_cont.comp (continuous_apply p.1)) (hdisp_cont.comp (continuous_apply p.2))
          (fun w => ising_pair_sinh_ne_zero_on_slitDomain (hslit_w (w p.1)) (hslit_w (w p.2)))
    have h3 : Continuous (fun w : Fin n → ℝ =>
        ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
          Complex.I * (M : ℂ) * (w j : ℂ))) :=
      continuous_finsetProd_local _ fun j _ =>
        continuous_exp_damped_osc (-(N : ℂ)) (Complex.I * (M : ℂ))
          (hdisp_cont.comp (continuous_apply j)) (continuous_apply j)
    exact (h1.mul h2).mul h3
  have hg_neg : ∀ w : Fin n → ℝ,
      isingSiteAmp n (fun t => (t : ℂ)) (fun _ => (1 : ℂ)) w (s : ℂ) *
        (∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
          Complex.I * ((-M : ℤ) : ℂ) * (w j : ℂ))) = g (-w) := by
    intro w
    dsimp only [g, isingSiteAmp, Pi.neg_apply]
    have hdisp_neg : ∀ x : ℝ, isingDisp (s : ℂ) ((-x : ℝ) : ℂ) = isingDisp (s : ℂ) (x : ℂ) := by
      intro x; unfold isingDisp; rw [Complex.ofReal_neg, Complex.cos_neg]
    have hpair_neg : ∀ x₁ x₂ : ℝ,
        isingPairKernel ((-x₁ : ℝ) : ℂ) ((-x₂ : ℝ) : ℂ)
          (isingDisp (s : ℂ) ((-x₁ : ℝ) : ℂ)) (isingDisp (s : ℂ) ((-x₂ : ℝ) : ℂ)) ^ 2 =
        isingPairKernel (x₁ : ℂ) (x₂ : ℂ)
          (isingDisp (s : ℂ) (x₁ : ℂ)) (isingDisp (s : ℂ) (x₂ : ℂ)) ^ 2 := by
      intro x₁ x₂
      rw [hdisp_neg x₁, hdisp_neg x₂]
      unfold isingPairKernel
      have hsub : (((-x₁ : ℝ) : ℂ) - ((-x₂ : ℝ) : ℂ)) / 2 =
          -(((x₁ : ℂ) - (x₂ : ℂ)) / 2) := by push_cast; ring
      rw [hsub, Complex.sin_neg, neg_div, neg_sq]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [hdisp_neg (w j)]
      · refine Finset.prod_congr rfl fun p _ => (hpair_neg (w p.1) (w p.2)).symm
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [hdisp_neg (w j)]
      congr 1; push_cast; ring
  unfold isingPhysicalSiteIntegral isingSiteIntegralOnContour
  congr 1
  simp_rw [hg_neg]
  exact setIntegral_angleCube_neg n hg_cont.continuousOn

private lemma isingPhysicalSiteIntegral_eq_natAbs (n : ℕ) (M : ℤ) (N : ℕ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    isingPhysicalSiteIntegral n M N (s : ℂ) =
      isingPhysicalSiteIntegral n (M.natAbs : ℤ) N (s : ℂ) := by
  rcases Int.natAbs_eq M with h | h
  · conv_lhs => rw [h]
  · conv_lhs => rw [h]
    exact isingPhysicalSiteIntegral_neg_M n (M.natAbs : ℤ) N hs

/-- **Exact Lattice-Octant Unfolding (`isingLatticeSiteIntegral n q s = isingPhysicalSiteIntegral n q.1 |q.2| s`):**
Combines `90°` lattice rotation symmetry `(M, N) ↔ (N, M)` with `M ↦ -M` reflection to unfold
the `canonicalLatM` / `canonicalLatN` symmetrization across all of `ℤ × ℤ`. -/
public theorem isingLatticeSiteIntegral_eq_unfolded (n : ℕ) (q : ℤ × ℤ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    isingLatticeSiteIntegral n q (s : ℂ) =
      isingPhysicalSiteIntegral n q.1 q.2.natAbs (s : ℂ) := by
  unfold isingLatticeSiteIntegral canonicalLatM canonicalLatN latticeRadius
  by_cases hle : q.1.natAbs ≤ q.2.natAbs
  · simp only [hle, ↓reduceIte, Nat.max_eq_right hle]
  · simp only [hle, ↓reduceIte]
    push Not at hle
    rw [Nat.max_eq_left hle.le,
      isingPhysicalSiteIntegral_eq_natAbs n q.2 q.1.natAbs hs,
      isingPhysicalSiteIntegral_swap_nat n q.2.natAbs q.1.natAbs hs,
      ← isingPhysicalSiteIntegral_eq_natAbs n q.1 q.2.natAbs hs]

/-! ## Section 3: Exact `ℤ × ℤ` Geometric + Abel–Poisson Fourier Identity on `s ∈ (0, 1)` -/

private lemma int_summable_and_tsum_split {f : ℤ → ℂ}
    (hnonneg : Summable (fun m : ℕ => f (m : ℤ)))
    (hneg : Summable (fun m : ℕ => f (-((m + 1 : ℕ) : ℤ)))) :
    Summable f ∧
      (∑' k : ℤ, f k) =
        (∑' m : ℕ, f (m : ℤ)) + ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) := by
  let f₁ : ℤ → ℂ := fun k => if 0 ≤ k then f k else 0
  let f₂ : ℤ → ℂ := fun k => if 0 ≤ k then 0 else f k
  have hf_eq : f = fun k => f₁ k + f₂ k := by
    ext k; dsimp only [f₁, f₂]; by_cases h : 0 ≤ k <;> simp [h]
  let emb₁ : ℕ → ℤ := fun m => (m : ℤ)
  have hemb₁_inj : Function.Injective emb₁ := Int.ofNat_injective
  have hsupp₁ : Function.support f₁ ⊆ Set.range emb₁ := by
    intro k hk
    rw [Function.mem_support] at hk
    have h0 : 0 ≤ k := by
      by_contra hlt; exact hk (by dsimp only [f₁]; simp [hlt])
    exact ⟨k.natAbs, Int.natAbs_of_nonneg h0⟩
  have hf₁_comp : f₁ ∘ emb₁ = fun m : ℕ => f (m : ℤ) := by
    ext m; dsimp only [Function.comp_apply, f₁, emb₁]
    simp [Int.natCast_nonneg m]
  have hzero₁ : ∀ k ∉ Set.range emb₁, f₁ k = 0 := fun k hk => by
    by_contra hne; exact hk (hsupp₁ (Function.mem_support.mpr hne))
  have hf₁_sum : Summable f₁ := by
    rw [← Function.Injective.summable_iff hemb₁_inj hzero₁, hf₁_comp]; exact hnonneg
  have hf₁_tsum : (∑' k : ℤ, f₁ k) = ∑' m : ℕ, f (m : ℤ) := by
    rw [← hemb₁_inj.tsum_eq hsupp₁]; exact tsum_congr (congrFun hf₁_comp)
  let emb₂ : ℕ → ℤ := fun m => -((m + 1 : ℕ) : ℤ)
  have hemb₂_inj : Function.Injective emb₂ := by
    intro a b h; dsimp only [emb₂] at h; omega
  have hsupp₂ : Function.support f₂ ⊆ Set.range emb₂ := by
    intro k hk
    rw [Function.mem_support] at hk
    have hlt : k < 0 := by
      by_contra hge; push Not at hge
      exact hk (by dsimp only [f₂]; simp [hge])
    refine ⟨k.natAbs - 1, ?_⟩
    dsimp only [emb₂]; omega
  have hf₂_comp : f₂ ∘ emb₂ = fun m : ℕ => f (-((m + 1 : ℕ) : ℤ)) := by
    ext m; dsimp only [Function.comp_apply, f₂, emb₂]
    have hnot : ¬ ((0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ)) := by omega
    simp only [hnot, ↓reduceIte]
  have hzero₂ : ∀ k ∉ Set.range emb₂, f₂ k = 0 := fun k hk => by
    by_contra hne; exact hk (hsupp₂ (Function.mem_support.mpr hne))
  have hf₂_sum : Summable f₂ := by
    rw [← Function.Injective.summable_iff hemb₂_inj hzero₂, hf₂_comp]; exact hneg
  have hf₂_tsum : (∑' k : ℤ, f₂ k) = ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) := by
    rw [← hemb₂_inj.tsum_eq hsupp₂]; exact tsum_congr (congrFun hf₂_comp)
  have hf_sum : Summable f := by rw [hf_eq]; exact hf₁_sum.add hf₂_sum
  refine ⟨hf_sum, ?_⟩
  conv_lhs => rw [hf_eq]
  rw [hf₁_sum.tsum_add hf₂_sum, hf₁_tsum, hf₂_tsum]

private lemma int_summable_real_of_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℤ => ρ ^ k.natAbs) := by
  have hc := (int_summable_and_tsum_split (f := fun k : ℤ => ((ρ : ℂ) ^ k.natAbs))
    (by
      have : (fun m : ℕ => ((ρ : ℂ) ^ (m : ℤ).natAbs)) = fun m : ℕ => (ρ : ℂ) ^ m := by
        ext m; simp
      rw [this]
      exact summable_geometric_of_norm_lt_one (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1))
    (by
      have : (fun m : ℕ => ((ρ : ℂ) ^ (-((m + 1 : ℕ) : ℤ)).natAbs)) =
          fun m : ℕ => (ρ : ℂ) * (ρ : ℂ) ^ m := by
        ext m
        have hna : (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
        rw [hna, pow_succ']
      rw [this]
      exact (summable_geometric_of_norm_lt_one
        (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1)).mul_left _)).1
  have hnorm := hc.norm
  refine hnorm.congr fun k => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]

private lemma hasSum_int_natAbs_pow {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℤ => x ^ k.natAbs) ((1 + x) / (1 - x)) := by
  have h1mx_ne : 1 - x ≠ 0 := by
    intro h0
    have h1 : ‖x‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith only [h1, hx]
  have h1 : Summable (fun m : ℕ => x ^ (m : ℤ).natAbs) ∧
      (∑' m : ℕ, x ^ (m : ℤ).natAbs) = (1 - x)⁻¹ := by
    have heq : (fun m : ℕ => x ^ (m : ℤ).natAbs) = fun m : ℕ => x ^ m := by ext m; simp
    rw [heq]
    exact ⟨summable_geometric_of_norm_lt_one hx, tsum_geometric_of_norm_lt_one hx⟩
  have h2 : Summable (fun m : ℕ => x ^ (-((m + 1 : ℕ) : ℤ)).natAbs) ∧
      (∑' m : ℕ, x ^ (-((m + 1 : ℕ) : ℤ)).natAbs) = x * (1 - x)⁻¹ := by
    have heq : (fun m : ℕ => x ^ (-((m + 1 : ℕ) : ℤ)).natAbs) =
        fun m : ℕ => x * x ^ m := by
      ext m
      have hna : (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
      rw [hna, pow_succ']
    rw [heq]
    exact ⟨(summable_geometric_of_norm_lt_one hx).mul_left x,
      by rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hx]⟩
  obtain ⟨hsum, htsum⟩ :=
    int_summable_and_tsum_split (f := fun k : ℤ => x ^ k.natAbs) h1.1 h2.1
  rw [h1.2, h2.2] at htsum
  have halg : (1 - x)⁻¹ + x * (1 - x)⁻¹ = (1 + x) / (1 - x) := by
    field_simp [h1mx_ne]
  rw [halg] at htsum
  exact htsum ▸ hsum.hasSum

private lemma poissonKernel_denom_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (Ω : ℝ) :
    0 < 1 - 2 * r * Real.cos Ω + r ^ 2 := by
  have h1 : 1 - 2 * r * Real.cos Ω + r ^ 2 =
      (1 - r) ^ 2 + 2 * r * (1 - Real.cos Ω) := by ring
  rw [h1]
  have hsq : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr.2)
  have hcos : 0 ≤ 2 * r * (1 - Real.cos Ω) :=
    mul_nonneg (by linarith only [hr.1]) (sub_nonneg.mpr (Real.cos_le_one Ω))
  linarith only [hsq, hcos]

private lemma hasSum_poissonKernel_int {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (Ω : ℝ) :
    HasSum (fun k : ℤ => ((r : ℂ) ^ k.natAbs) * Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ)))
      (((1 - r ^ 2) / (1 - 2 * r * Real.cos Ω + r ^ 2) : ℝ) : ℂ) := by
  let z₁ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (Ω : ℂ))
  let z₂ : ℂ := (r : ℂ) * Complex.exp (-Complex.I * (Ω : ℂ))
  have hz₁_norm : ‖z₁‖ < 1 := by
    dsimp only [z₁]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2
  have hz₂_norm : ‖z₂‖ < 1 := by
    dsimp only [z₂]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
      show -Complex.I * (Ω : ℂ) = ((-Ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2
  have h1z₁_ne : 1 - z₁ ≠ 0 := fun h0 => by
    have : ‖z₁‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith only [this, hz₁_norm]
  have h1z₂_ne : 1 - z₂ ≠ 0 := fun h0 => by
    have : ‖z₂‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith only [this, hz₂_norm]
  let f : ℤ → ℂ := fun k => ((r : ℂ) ^ k.natAbs) * Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ))
  have h_pos : (fun m : ℕ => f (m : ℤ)) = fun m : ℕ => z₁ ^ m := by
    ext m; dsimp only [f, z₁]
    rw [Int.natAbs_natCast, mul_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have h_neg : (fun m : ℕ => f (-((m + 1 : ℕ) : ℤ))) = fun m : ℕ => z₂ * z₂ ^ m := by
    ext m; dsimp only [f, z₂]
    have hna : (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
    rw [hna, ← pow_succ', mul_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hs₁ : Summable (fun m : ℕ => f (m : ℤ)) := by
    rw [h_pos]; exact summable_geometric_of_norm_lt_one hz₁_norm
  have hs₂ : Summable (fun m : ℕ => f (-((m + 1 : ℕ) : ℤ))) := by
    rw [h_neg]; exact (summable_geometric_of_norm_lt_one hz₂_norm).mul_left z₂
  obtain ⟨hf_sum, hf_tsum⟩ := int_summable_and_tsum_split hs₁ hs₂
  rw [h_pos, tsum_geometric_of_norm_lt_one hz₁_norm, h_neg, tsum_mul_left,
    tsum_geometric_of_norm_lt_one hz₂_norm] at hf_tsum
  have hprod_z : z₁ * z₂ = ((r ^ 2 : ℝ) : ℂ) := by
    dsimp only [z₁, z₂]
    have : ((r : ℂ) * Complex.exp (Complex.I * (Ω : ℂ))) *
        ((r : ℂ) * Complex.exp (-Complex.I * (Ω : ℂ))) =
        (r : ℂ) ^ 2 * (Complex.exp (Complex.I * (Ω : ℂ)) *
          Complex.exp (-Complex.I * (Ω : ℂ))) := by ring
    rw [this, ← Complex.exp_add, show Complex.I * (Ω : ℂ) + -Complex.I * (Ω : ℂ) = 0 by ring,
      Complex.exp_zero, mul_one]
    push_cast; rfl
  have hsum_z : z₁ + z₂ = ((2 * r * Real.cos Ω : ℝ) : ℂ) := by
    dsimp only [z₁, z₂]
    have : (r : ℂ) * Complex.exp (Complex.I * (Ω : ℂ)) +
        (r : ℂ) * Complex.exp (-Complex.I * (Ω : ℂ)) =
        (r : ℂ) * (Complex.exp ((Ω : ℂ) * Complex.I) +
          Complex.exp (-(Ω : ℂ) * Complex.I)) := by
      rw [mul_comm Complex.I, show -Complex.I * (Ω : ℂ) = -(Ω : ℂ) * Complex.I by ring, mul_add]
    rw [this]
    have hcos : Complex.exp ((Ω : ℂ) * Complex.I) + Complex.exp (-(Ω : ℂ) * Complex.I) =
        2 * (Real.cos Ω : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]; ring
    rw [hcos]; push_cast; ring
  have hden_ne : (((1 - 2 * r * Real.cos Ω + r ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (poissonKernel_denom_pos hr Ω).ne'
  have hden_eq : (1 - z₁) * (1 - z₂) = ((1 - 2 * r * Real.cos Ω + r ^ 2 : ℝ) : ℂ) := by
    have : (1 - z₁) * (1 - z₂) = 1 - (z₁ + z₂) + z₁ * z₂ := by ring
    rw [this, hsum_z, hprod_z]; push_cast; ring
  have hnum_eq : (1 - z₂) + z₂ * (1 - z₁) = ((1 - r ^ 2 : ℝ) : ℂ) := by
    have : (1 - z₂) + z₂ * (1 - z₁) = 1 - z₁ * z₂ := by ring
    rw [this, hprod_z]; push_cast; rfl
  have halg : (1 - z₁)⁻¹ + z₂ * (1 - z₂)⁻¹ =
      (((1 - r ^ 2) / (1 - 2 * r * Real.cos Ω + r ^ 2) : ℝ) : ℂ) := by
    have h1 : (1 - z₁)⁻¹ + z₂ * (1 - z₂)⁻¹ =
        ((1 - z₂) + z₂ * (1 - z₁)) / ((1 - z₁) * (1 - z₂)) := by
      field_simp [h1z₁_ne, h1z₂_ne]
    rw [h1, hnum_eq, hden_eq]; push_cast; rfl
  rw [halg] at hf_tsum
  exact hf_tsum ▸ hf_sum.hasSum

private lemma integral_Icc_exp_int_mul (k : ℤ) :
    (∫ Ω : ℝ in Icc (-Real.pi) Real.pi,
      Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ))) =
    if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith only [Real.pi_pos]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
      intervalIntegral.integral_const]
    simp; ring
  · simp only [hk, ↓reduceIte]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
    have hIk_ne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun Ω => Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ)) / (Complex.I * (k : ℂ))
    have hF_deriv : ∀ Ω ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ))) Ω := by
      intro Ω _
      have h1 : HasDerivAt (fun u : ℝ => Complex.I * (k : ℂ) * (u : ℂ)) (Complex.I * (k : ℂ)) Ω := by
        simpa [mul_assoc] using ((hasDerivAt_id Ω).ofReal_comp).const_mul (Complex.I * (k : ℂ))
      refine ((h1.cexp).div_const (Complex.I * (k : ℂ))).congr_deriv ?_
      field_simp [hIk_ne]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((by fun_prop : Continuous fun Ω : ℝ => Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ))).intervalIntegrable _ _)
    rw [hftc]
    have hper : F Real.pi = F (-Real.pi) := by
      dsimp only [F]
      congr 1
      apply mul_right_cancel₀ (Complex.exp_ne_zero (Complex.I * (k : ℂ) * (Real.pi : ℂ)))
      rw [← Complex.exp_add, ← Complex.exp_add]
      have h1 : Complex.I * (k : ℂ) * (Real.pi : ℂ) + Complex.I * (k : ℂ) * (Real.pi : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      have h2 : Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + Complex.I * (k : ℂ) * (Real.pi : ℂ) =
          0 := by push_cast; ring
      rw [h1, h2, Complex.exp_int_mul_two_pi_mul_I k, Complex.exp_zero]
    rw [hper, sub_self]

private lemma integral_Icc_poissonKernel {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∫ Ω : ℝ in Icc (-Real.pi) Real.pi,
      (1 - r ^ 2) / (1 - 2 * r * Real.cos Ω + r ^ 2)) = 2 * Real.pi := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Icc]⟩
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := μ₁)
    (F := fun (k : ℤ) (Ω : ℝ) => ((r : ℂ) ^ k.natAbs) * Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ)))
    (f := fun Ω : ℝ => (((1 - r ^ 2) / (1 - 2 * r * Real.cos Ω + r ^ 2) : ℝ) : ℂ))
    (bound := fun (k : ℤ) (_ : ℝ) => r ^ k.natAbs)
    (fun k => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun k => ae_of_all _ fun Ω => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
        show Complex.I * (k : ℂ) * (Ω : ℂ) = (((k : ℝ) * Ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])
    (ae_of_all _ fun _ => int_summable_real_of_geom hr.1.le hr.2)
    (integrable_const _)
    (ae_of_all _ fun Ω => hasSum_poissonKernel_int hr Ω)
  have htsum := hdom.tsum_eq.symm
  have heval : (∑' k : ℤ, ∫ Ω : ℝ, ((r : ℂ) ^ k.natAbs) *
      Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ)) ∂μ₁) = (2 * Real.pi : ℂ) := by
    have hterm : ∀ k : ℤ,
        (∫ Ω : ℝ, ((r : ℂ) ^ k.natAbs) * Complex.exp (Complex.I * (k : ℂ) * (Ω : ℂ)) ∂μ₁) =
          if k = 0 then (2 * Real.pi : ℂ) else 0 := by
      intro k
      rw [MeasureTheory.integral_const_mul]
      dsimp only [μ₁]
      rw [integral_Icc_exp_int_mul k]
      by_cases hk : k = 0 <;> simp [hk]
    simp_rw [hterm]
    rw [tsum_ite_eq]
  rw [heval] at htsum
  have hreal_int :
      (∫ Ω : ℝ, (((1 - r ^ 2) / (1 - 2 * r * Real.cos Ω + r ^ 2) : ℝ) : ℂ) ∂μ₁) =
      (((∫ Ω : ℝ in Icc (-Real.pi) Real.pi,
          (1 - r ^ 2) / (1 - 2 * r * Real.cos Ω + r ^ 2)) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hreal_int] at htsum
  exact Complex.ofReal_injective (by simpa using htsum)

private lemma tendsto_poissonKernel_integral_zero {H : ℝ → ℂ}
    (hH_cont : ContinuousOn H (Icc (-Real.pi) Real.pi)) :
    Tendsto (fun r : ℝ =>
        ((2 * Real.pi : ℂ)⁻¹) *
          ∫ Ω : ℝ in Icc (-Real.pi) Real.pi,
            H Ω * (((1 - r ^ 2) / (1 - 2 * r * Real.cos Ω + r ^ 2) : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (H 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h0_mem : (0 : ℝ) ∈ Icc (-Real.pi) Real.pi :=
    ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_close⟩ :=
    Metric.continuousWithinAt_iff.mp (hH_cont 0 h0_mem) (ε / 2) (half_pos hε)
  let δ : ℝ := min δ₁ (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos Real.pi_pos)
  have hδ_le_pi : δ ≤ Real.pi := (min_le_right _ _).trans (by linarith only [Real.pi_pos])
  have hcos_δ_lt1 : Real.cos δ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ_pos.le, hδ_le_pi⟩ hδ_pos
  have h1m_cos_pos : 0 < 1 - Real.cos δ := sub_pos.mpr hcos_δ_lt1
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hH_cont.sub continuousOn_const : ContinuousOn (fun Ω => H Ω - H 0) (Icc (-Real.pi) Real.pi))
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
  let η : ℝ := min (1 / 2) ((ε / 4) * (1 - Real.cos δ) / (2 * M))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (mul_pos (by positivity) h1m_cos_pos) (by positivity))
  have hmem_nhds : Ioo (1 - η) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Ioo_mem_nhdsLT (by linarith only [hη_pos])
  filter_upwards [hmem_nhds] with r hr
  have hr_gt_half : 1 / 2 < r := by
    have h1 : η ≤ 1 / 2 := min_le_left _ _
    linarith only [hr.1, h1]
  have hr_Ioo : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [hr_gt_half], hr.2⟩
  let P : ℝ → ℝ := fun Ω => (1 - r ^ 2) / (1 - 2 * r * Real.cos Ω + r ^ 2)
  have hP_pos : ∀ Ω : ℝ, 0 < P Ω := fun Ω =>
    div_pos (sub_pos.mpr (pow_lt_one₀ hr_Ioo.1.le hr_Ioo.2 two_ne_zero))
      (poissonKernel_denom_pos hr_Ioo Ω)
  have hP_int_eq : (∫ Ω : ℝ in Icc (-Real.pi) Real.pi, P Ω) = 2 * Real.pi :=
    integral_Icc_poissonKernel hr_Ioo
  have hP_cont : Continuous P := by
    dsimp only [P]
    refine continuous_const.div (by fun_prop) fun Ω => (poissonKernel_denom_pos hr_Ioo Ω).ne'
  have hH0_eq : H 0 = ((2 * Real.pi : ℂ)⁻¹) *
      ∫ Ω : ℝ in Icc (-Real.pi) Real.pi, H 0 * (P Ω : ℂ) := by
    have hreal_int :
        (∫ Ω : ℝ in Icc (-Real.pi) Real.pi, (P Ω : ℂ)) =
        (((∫ Ω : ℝ in Icc (-Real.pi) Real.pi, P Ω) : ℝ) : ℂ) :=
      integral_ofReal
    rw [MeasureTheory.integral_const_mul, hreal_int, hP_int_eq]
    have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    field_simp [hpi_ne]
  rw [dist_eq_norm]
  conv_lhs => rw [hH0_eq]
  have hint_HP : IntegrableOn (fun Ω => H Ω * (P Ω : ℂ)) (Icc (-Real.pi) Real.pi) :=
    (hH_cont.mul (Complex.continuous_ofReal.comp hP_cont).continuousOn).integrableOn_compact isCompact_Icc
  have hint_H0P : IntegrableOn (fun Ω => H 0 * (P Ω : ℂ)) (Icc (-Real.pi) Real.pi) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp hP_cont).continuousOn).integrableOn_compact isCompact_Icc
  rw [← mul_sub, ← integral_sub hint_HP hint_H0P]
  have hsub_rew : (fun Ω : ℝ => H Ω * (P Ω : ℂ) - H 0 * (P Ω : ℂ)) =
      fun Ω : ℝ => (H Ω - H 0) * (P Ω : ℂ) := by ext Ω; ring
  rw [hsub_rew, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  -- Pointwise bound: `‖(H Ω - H 0) * P Ω‖ ≤ (ε / 2) * P Ω + M * (1 - r^2) / (1 - cos δ)` on `[-π, π]`!
  let C_tail : ℝ := M * (1 - r ^ 2) / (1 - Real.cos δ)
  have hC_tail_nn : 0 ≤ C_tail :=
    div_nonneg (mul_nonneg hM_pos.le (sub_nonneg.mpr (pow_le_one₀ hr_Ioo.1.le hr_Ioo.2.le)))
      h1m_cos_pos.le
  have hpt_bd : ∀ Ω ∈ Icc (-Real.pi) Real.pi,
      ‖(H Ω - H 0) * (P Ω : ℂ)‖ ≤ (ε / 2) * P Ω + C_tail := by
    intro Ω hΩ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hP_pos Ω)]
    by_cases hlt_δ : |Ω| < δ
    · have hclose : ‖H Ω - H 0‖ < ε / 2 := by
        have hdist : dist Ω 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero]
          exact lt_of_lt_of_le hlt_δ (min_le_left _ _)
        simpa [dist_eq_norm] using hδ₁_close hΩ hdist
      have h1 : ‖H Ω - H 0‖ * P Ω ≤ (ε / 2) * P Ω :=
        mul_le_mul_of_nonneg_right hclose.le (hP_pos Ω).le
      linarith only [h1, hC_tail_nn]
    · push Not at hlt_δ
      have habs_Icc : |Ω| ∈ Icc (0 : ℝ) Real.pi :=
        ⟨abs_nonneg Ω, abs_le.mpr ⟨hΩ.1, hΩ.2⟩⟩
      have hcos_le : Real.cos Ω ≤ Real.cos δ := by
        rw [← Real.cos_abs Ω]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, hδ_le_pi⟩ habs_Icc hlt_δ
      have hden_ge : 1 - Real.cos δ ≤ 1 - 2 * r * Real.cos Ω + r ^ 2 := by
        have h1 : 1 - 2 * r * Real.cos Ω + r ^ 2 =
            (1 - r) ^ 2 + 2 * r * (1 - Real.cos Ω) := by ring
        have h2 : 1 ≤ 2 * r := by linarith only [hr_gt_half]
        have h3 : 1 - Real.cos δ ≤ 1 - Real.cos Ω := by linarith only [hcos_le]
        have hsq : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
        nlinarith only [h1, h2, h3, hsq, h1m_cos_pos]
      have hP_le : P Ω ≤ (1 - r ^ 2) / (1 - Real.cos δ) := by
        dsimp only [P]
        exact div_le_div_of_nonneg_left
          (sub_nonneg.mpr (pow_le_one₀ hr_Ioo.1.le hr_Ioo.2.le)) h1m_cos_pos hden_ge
      have hH_bd : ‖H Ω - H 0‖ ≤ M := (hM₀ Ω hΩ).trans (le_max_left M₀ 1)
      have hmul : ‖H Ω - H 0‖ * P Ω ≤ C_tail := by
        dsimp only [C_tail]
        rw [mul_div_assoc]
        exact mul_le_mul hH_bd hP_le (hP_pos Ω).le hM_pos.le
      have hpos1 : 0 ≤ (ε / 2) * P Ω := mul_nonneg (by positivity) (hP_pos Ω).le
      linarith only [hmul, hpos1]
  have hint_maj : IntegrableOn (fun Ω : ℝ => (ε / 2) * P Ω + C_tail) (Icc (-Real.pi) Real.pi) :=
    ((hP_cont.const_mul (ε / 2)).add continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have hint_norm_le : ‖∫ Ω : ℝ in Icc (-Real.pi) Real.pi, (H Ω - H 0) * (P Ω : ℂ)‖ ≤
      ∫ Ω : ℝ in Icc (-Real.pi) Real.pi, ((ε / 2) * P Ω + C_tail) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae ((hint_HP.sub hint_H0P).congr_fun (fun Ω _ => by dsimp; ring) measurableSet_Icc).norm
      hint_maj ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with Ω hΩ
    exact hpt_bd Ω hΩ
  have heval_maj : (∫ Ω : ℝ in Icc (-Real.pi) Real.pi, ((ε / 2) * P Ω + C_tail)) =
      (ε / 2) * (2 * Real.pi) + (2 * Real.pi) * C_tail := by
    have hpi_le : -Real.pi ≤ Real.pi := by linarith only [Real.pi_pos]
    have hi1 : IntegrableOn (fun Ω : ℝ => (ε / 2) * P Ω) (Icc (-Real.pi) Real.pi) :=
      (hP_cont.const_mul (ε / 2)).continuousOn.integrableOn_compact isCompact_Icc
    have hi2 : IntegrableOn (fun _ : ℝ => C_tail) (Icc (-Real.pi) Real.pi) :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    rw [integral_add hi1 hi2, MeasureTheory.integral_const_mul, hP_int_eq]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hC_tail_lt : C_tail < ε / 2 := by
    dsimp only [C_tail]
    have h1mr : 1 - r < η := by linarith only [hr.1]
    have h1mr2 : 1 - r ^ 2 < 2 * η := by
      have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [this]; nlinarith only [h1mr, hr_Ioo.1, hr_Ioo.2, hη_pos]
    have hη_le : η ≤ (ε / 4) * (1 - Real.cos δ) / (2 * M) := min_le_right _ _
    have hmul1 : M * (1 - r ^ 2) < M * (2 * η) := mul_lt_mul_of_pos_left h1mr2 hM_pos
    have hmul2 : M * (2 * η) ≤ (ε / 4) * (1 - Real.cos δ) := by
      have := mul_le_mul_of_nonneg_left hη_le (by positivity : 0 ≤ 2 * M)
      have hrw : 2 * M * ((ε / 4) * (1 - Real.cos δ) / (2 * M)) =
          (ε / 4) * (1 - Real.cos δ) := by field_simp [hM_pos.ne']
      linarith only [this, hrw]
    rw [div_lt_iff₀ h1m_cos_pos]
    have h4 : (ε / 4) * (1 - Real.cos δ) < (ε / 2) * (1 - Real.cos δ) :=
      mul_lt_mul_of_pos_right (by linarith only [hε]) h1m_cos_pos
    linarith only [hmul1, hmul2, h4]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∫ Ω : ℝ in Icc (-Real.pi) Real.pi, (H Ω - H 0) * (P Ω : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ Ω : ℝ in Icc (-Real.pi) Real.pi, ((ε / 2) * P Ω + C_tail) :=
        mul_le_mul_of_nonneg_left hint_norm_le (inv_pos.mpr h2pi_pos).le
    _ = ε / 2 + C_tail := by
        rw [heval_maj]; field_simp [h2pi_pos.ne']
    _ < ε / 2 + ε / 2 := by linarith only [hC_tail_lt]
    _ = ε := add_halves ε

/-- **Exact Real-Slice Fourier/Poisson Lattice-Site Sum Identity (`s ∈ (0, 1)`):**
For every `n ≥ 1` and every `s ∈ (0, 1)`, the constrained `(n - 1)`-torus sector integral
`isingConstrainedSectorIntegral n (s : ℂ)` equals `isingPrefactorAt (s : ℂ) * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n q (s : ℂ)`. -/
public theorem isingConstrainedSectorIntegral_eq_lattice_sum_of_Ioo
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    isingConstrainedSectorIntegral n (s : ℂ) =
      isingPrefactorAt (s : ℂ) * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n q (s : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  obtain ⟨ham_pos, ham_lt_ap, hap_lt1, _, _⟩ := alphaMinus_alphaPlus_props hs
  have hap_pos : 0 < alphaPlus s := ham_pos.trans ham_lt_ap
  have hslit_w : ∀ x : ℝ, (s : ℂ) + (s : ℂ)⁻¹ - Complex.cos (x : ℂ) ∈ isingSlitDomain :=
    real_joukowsky_sub_cos_mem_slit hs
  have hdisp_cont : Continuous (fun x : ℝ => isingDisp (s : ℂ) (x : ℂ)) := by
    unfold isingDisp
    refine differentiableOn_isingGamma.continuousOn.comp_continuous ?_ hslit_w
    fun_prop
  -- Step 1: Exponential summability of `isingLatticeSiteIntegral (m + 1) q (s : ℂ)` over `q : ℤ × ℤ`!
  let amp : (Fin (m + 1) → ℝ) → ℂ := fun w =>
    isingSiteAmp (m + 1) (fun t => (t : ℂ)) (fun _ => (1 : ℂ)) w (s : ℂ)
  have hamp_cont : Continuous amp := by
    dsimp only [amp, isingSiteAmp]
    have h1 : Continuous (fun w : Fin (m + 1) → ℝ =>
        ∏ j : Fin (m + 1),
          (2 * Real.pi * Complex.sinh (isingDisp (s : ℂ) (w j : ℂ)))⁻¹ * (1 : ℂ)) :=
      continuous_finsetProd_local _ fun j _ =>
        continuous_inv_two_pi_sinh_mul_one (hdisp_cont.comp (continuous_apply j))
          (fun w => sinh_isingGamma_ne_zero (hslit_w (w j)))
    have h2 : Continuous (fun w : Fin (m + 1) → ℝ =>
        ∏ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2),
          isingPairKernel (w p.1 : ℂ) (w p.2 : ℂ)
            (isingDisp (s : ℂ) (w p.1 : ℂ)) (isingDisp (s : ℂ) (w p.2 : ℂ)) ^ 2) :=
      continuous_finsetProd_local _ fun p _ =>
        continuous_isingPairKernel_sq (continuous_apply p.1) (continuous_apply p.2)
          (hdisp_cont.comp (continuous_apply p.1)) (hdisp_cont.comp (continuous_apply p.2))
          (fun w => ising_pair_sinh_ne_zero_on_slitDomain (hslit_w (w p.1)) (hslit_w (w p.2)))
    exact h1.mul h2
  have hcube_comp : IsCompact (angleCube (m + 1)) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M_amp₀, hM_amp₀⟩ := hcube_comp.exists_bound_of_continuousOn hamp_cont.continuousOn
  let M_amp : ℝ := max M_amp₀ 0
  have hM_amp_nn : 0 ≤ M_amp := le_max_right _ _
  have hexp_damped_bd : ∀ (N : ℕ) (M_int : ℤ) (w : Fin (m + 1) → ℝ),
      ‖∏ j : Fin (m + 1), Complex.exp (-(N : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
          Complex.I * (M_int : ℂ) * (w j : ℂ))‖ ≤ (alphaPlus s) ^ N := by
    intro N M_int w
    rw [norm_prod]
    have h1 : (∏ j : Fin (m + 1),
        ‖Complex.exp (-(N : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
          Complex.I * (M_int : ℂ) * (w j : ℂ))‖) ≤
        ∏ _j : Fin (m + 1), (alphaPlus s) ^ N := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      rw [Complex.exp_add, norm_mul]
      have hnorm_osc : ‖Complex.exp (Complex.I * (M_int : ℂ) * (w j : ℂ))‖ = 1 := by
        rw [show Complex.I * (M_int : ℂ) * (w j : ℂ) = (((M_int : ℝ) * w j : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hpow_g : Complex.exp (-(N : ℂ) * isingDisp (s : ℂ) (w j : ℂ)) =
          (Complex.exp (-isingDisp (s : ℂ) (w j : ℂ))) ^ N := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [hnorm_osc, mul_one, hpow_g, norm_pow]
      obtain ⟨hexp_r, hpos_r, hle_ap⟩ := norm_exp_neg_isingDisp_le_alphaPlus hs (w j)
      have hn_le : ‖Complex.exp (-isingDisp (s : ℂ) (w j : ℂ))‖ ≤ alphaPlus s := by
        rw [hexp_r, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_r]; exact hle_ap
      exact pow_le_pow_left₀ (norm_nonneg _) hn_le N
    refine h1.trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hap_le1 : alphaPlus s ≤ 1 := hap_lt1.le
    exact pow_le_pow_of_le_one hap_pos.le hap_le1 (Nat.le_mul_of_pos_right N (Nat.succ_pos m))
  let vol_cube : ℝ := ((volume : Measure (Fin (m + 1) → ℝ)).real (angleCube (m + 1)))
  have hvol_nn : 0 ≤ vol_cube := ENNReal.toReal_nonneg
  let C_lat : ℝ := (((m + 1).factorial : ℝ)⁻¹) * (M_amp * vol_cube)
  have hC_lat_nn : 0 ≤ C_lat := mul_nonneg (by positivity) (mul_nonneg hM_amp_nn hvol_nn)
  have hsite_bd : ∀ q : ℤ × ℤ,
      ‖isingLatticeSiteIntegral (m + 1) q (s : ℂ)‖ ≤
        C_lat * (Real.sqrt (alphaPlus s)) ^ q.1.natAbs *
          (Real.sqrt (alphaPlus s)) ^ q.2.natAbs := by
    intro q
    unfold isingLatticeSiteIntegral isingPhysicalSiteIntegral isingSiteIntegralOnContour
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hint_bd : ‖∫ w : Fin (m + 1) → ℝ in angleCube (m + 1),
        amp w * ∏ j : Fin (m + 1),
          Complex.exp (-((canonicalLatN q : ℕ) : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
            Complex.I * (canonicalLatM q : ℂ) * (w j : ℂ))‖ ≤
        (M_amp * (alphaPlus s) ^ (canonicalLatN q)) * vol_cube := by
      refine norm_setIntegral_le_of_norm_le_const
        (hcube_comp.measure_lt_top) fun w hw => ?_
      rw [norm_mul]
      exact mul_le_mul ((hM_amp₀ w hw).trans (le_max_left _ _))
        (hexp_damped_bd (canonicalLatN q) (canonicalLatM q) w) (norm_nonneg _) hM_amp_nn
    have hrad_pow : (alphaPlus s) ^ (canonicalLatN q) ≤
        (Real.sqrt (alphaPlus s)) ^ q.1.natAbs * (Real.sqrt (alphaPlus s)) ^ q.2.natAbs := by
      have hsq_ap : Real.sqrt (alphaPlus s) ^ 2 = alphaPlus s := Real.sq_sqrt hap_pos.le
      conv_lhs => rw [← hsq_ap]
      rw [← pow_mul, ← pow_add]
      have hsqrt_le1 : Real.sqrt (alphaPlus s) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hap_lt1.le
      have hle_exp : q.1.natAbs + q.2.natAbs ≤ 2 * canonicalLatN q := by
        unfold canonicalLatN latticeRadius; omega
      exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsqrt_le1 hle_exp
    have h1 : (((m + 1).factorial : ℝ)⁻¹) *
        ‖∫ w : Fin (m + 1) → ℝ in angleCube (m + 1),
          amp w * ∏ j : Fin (m + 1),
            Complex.exp (-((canonicalLatN q : ℕ) : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
              Complex.I * (canonicalLatM q : ℂ) * (w j : ℂ))‖ ≤
        C_lat * (alphaPlus s) ^ (canonicalLatN q) := by
      dsimp only [C_lat]
      have := mul_le_mul_of_nonneg_left hint_bd (by positivity : 0 ≤ (((m + 1).factorial : ℝ)⁻¹))
      linarith only [this]
    refine h1.trans ?_
    conv_rhs => rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hrad_pow hC_lat_nn
  have hsqrt_lt1 : Real.sqrt (alphaPlus s) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hap_pos.le hap_lt1
  have hsum_1d_sqrt : Summable (fun k : ℤ => (Real.sqrt (alphaPlus s)) ^ k.natAbs) :=
    int_summable_real_of_geom (Real.sqrt_nonneg _) hsqrt_lt1
  have hsum_2d_maj : Summable (fun q : ℤ × ℤ =>
      C_lat * (Real.sqrt (alphaPlus s)) ^ q.1.natAbs *
        (Real.sqrt (alphaPlus s)) ^ q.2.natAbs) := by
    have hp : Summable (fun q : ℤ × ℤ =>
        ((Real.sqrt (alphaPlus s)) ^ q.1.natAbs) *
          ((Real.sqrt (alphaPlus s)) ^ q.2.natAbs)) :=
      Summable.mul_of_nonneg hsum_1d_sqrt hsum_1d_sqrt
        (fun _ => pow_nonneg (Real.sqrt_nonneg _) _)
        (fun _ => pow_nonneg (Real.sqrt_nonneg _) _)
    simpa only [mul_assoc] using hp.mul_left C_lat
  have hsum_lat : Summable (fun q : ℤ × ℤ => isingLatticeSiteIntegral (m + 1) q (s : ℂ)) :=
    Summable.of_norm_bounded hsum_2d_maj hsite_bd
  -- Unfold via `isingLatticeSiteIntegral_eq_unfolded` and split `∑' q : ℤ × ℤ` into `∑' q₁, ∑' q₂`!
  have hunf_sum : Summable (fun q : ℤ × ℤ =>
      isingPhysicalSiteIntegral (m + 1) q.1 q.2.natAbs (s : ℂ)) :=
    hsum_lat.congr fun q => isingLatticeSiteIntegral_eq_unfolded (m + 1) q hs
  have hsplit_2d : (∑' q : ℤ × ℤ, isingLatticeSiteIntegral (m + 1) q (s : ℂ)) =
      ∑' q₁ : ℤ, ∑' q₂ : ℤ, isingPhysicalSiteIntegral (m + 1) q₁ q₂.natAbs (s : ℂ) := by
    rw [tsum_congr (fun q => isingLatticeSiteIntegral_eq_unfolded (m + 1) q hs)]
    refine hunf_sum.tsum_prod' fun q₁ => ?_
    refine Summable.of_norm_bounded
      (hsum_1d_sqrt.mul_left (C_lat * (Real.sqrt (alphaPlus s)) ^ q₁.natAbs)) fun q₂ => ?_
    rw [← isingLatticeSiteIntegral_eq_unfolded (m + 1) (q₁, q₂) hs]
    exact hsite_bd (q₁, q₂)
  rw [hsplit_2d]
  -- Step 2: Evaluate the inner `q₂ : ℤ` sum inside `angleCube (m + 1)`!
  let L_fun : (Fin (m + 1) → ℝ) → ℂ := fun w => ∑ j : Fin (m + 1), isingDisp (s : ℂ) (w j : ℂ)
  let Ω_fun : (Fin (m + 1) → ℝ) → ℝ := fun w => ∑ j : Fin (m + 1), w j
  let G_torus : (Fin (m + 1) → ℝ) → ℂ := fun w =>
    amp w * (Complex.cosh (L_fun w / 2) / Complex.sinh (L_fun w / 2))
  have hL_cont : Continuous L_fun :=
    continuous_finsetSum_local _ fun j _ => hdisp_cont.comp (continuous_apply j)
  have hL_exp_lt1 : ∀ w : Fin (m + 1) → ℝ, ‖Complex.exp (-L_fun w)‖ < 1 := by
    intro w
    have hexp_prod : Complex.exp (-L_fun w) =
        ∏ j : Fin (m + 1), Complex.exp (-isingDisp (s : ℂ) (w j : ℂ)) := by
      dsimp only [L_fun]
      rw [← Finset.sum_neg_distrib, Complex.exp_sum]
    rw [hexp_prod, norm_prod]
    have hle : (∏ j : Fin (m + 1), ‖Complex.exp (-isingDisp (s : ℂ) (w j : ℂ))‖) ≤
        ∏ _j : Fin (m + 1), alphaPlus s := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      obtain ⟨hexp_r, hpos_r, hle_ap⟩ := norm_exp_neg_isingDisp_le_alphaPlus hs (w j)
      rw [hexp_r, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_r]; exact hle_ap
    refine hle.trans_lt ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_lt_one₀ hap_pos.le hap_lt1 (Nat.succ_ne_zero m)
  have hsinh_L_half_ne : ∀ w : Fin (m + 1) → ℝ, Complex.sinh (L_fun w / 2) ≠ 0 := by
    intro w h0
    have hexp_eq1 : Complex.exp (-L_fun w) = 1 := by
      rw [Complex.sinh] at h0
      have hsub0 : Complex.exp (L_fun w / 2) - Complex.exp (-(L_fun w / 2)) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right two_ne_zero
      have heq_half : Complex.exp (-(L_fun w / 2)) = Complex.exp (L_fun w / 2) :=
        (sub_eq_zero.mp hsub0).symm
      calc Complex.exp (-L_fun w)
          = Complex.exp (-(L_fun w / 2)) * Complex.exp (-(L_fun w / 2)) := by
            rw [← Complex.exp_add]; congr 1; ring
        _ = Complex.exp (L_fun w / 2) * Complex.exp (-(L_fun w / 2)) :=
            congrArg (· * Complex.exp (-(L_fun w / 2))) heq_half
        _ = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hlt := hL_exp_lt1 w
    rw [hexp_eq1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hG_cont : Continuous G_torus :=
    hamp_cont.mul ((Complex.continuous_cosh.comp (hL_cont.div_const 2)).div
      (Complex.continuous_sinh.comp (hL_cont.div_const 2)) hsinh_L_half_ne)
  let μ_cube : Measure (Fin (m + 1) → ℝ) :=
    (volume : Measure (Fin (m + 1) → ℝ)).restrict (angleCube (m + 1))
  have : IsFiniteMeasure μ_cube :=
    ⟨by dsimp only [μ_cube]; rw [Measure.restrict_apply_univ]; exact hcube_comp.measure_lt_top⟩
  have hinner_q2 : ∀ q₁ : ℤ,
      (∑' q₂ : ℤ, isingPhysicalSiteIntegral (m + 1) q₁ q₂.natAbs (s : ℂ)) =
        (((m + 1).factorial : ℂ)⁻¹) *
          ∫ w : Fin (m + 1) → ℝ in angleCube (m + 1),
            G_torus w * Complex.exp (Complex.I * (q₁ : ℂ) * (Ω_fun w : ℂ)) := by
    intro q₁
    unfold isingPhysicalSiteIntegral isingSiteIntegralOnContour
    rw [tsum_mul_left]
    congr 1
    have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := μ_cube)
      (F := fun (q₂ : ℤ) (w : Fin (m + 1) → ℝ) =>
        amp w * ∏ j : Fin (m + 1),
          Complex.exp (-((q₂.natAbs : ℕ) : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
            Complex.I * (q₁ : ℂ) * (w j : ℂ)))
      (f := fun w : Fin (m + 1) → ℝ =>
        G_torus w * Complex.exp (Complex.I * (q₁ : ℂ) * (Ω_fun w : ℂ)))
      (bound := fun (q₂ : ℤ) (_ : Fin (m + 1) → ℝ) => M_amp * (alphaPlus s) ^ q₂.natAbs)
      (fun q₂ => by
        have hc : Continuous (fun w : Fin (m + 1) → ℝ =>
            amp w * ∏ j : Fin (m + 1),
              Complex.exp (-((q₂.natAbs : ℕ) : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
                Complex.I * (q₁ : ℂ) * (w j : ℂ))) :=
          hamp_cont.mul (continuous_finsetProd_local _ fun j _ =>
            continuous_exp_damped_osc (-((q₂.natAbs : ℕ) : ℂ)) (Complex.I * (q₁ : ℂ))
              (hdisp_cont.comp (continuous_apply j)) (continuous_apply j))
        exact hc.aestronglyMeasurable)
      (fun q₂ => by
        filter_upwards [ae_restrict_mem (measurableSet_angleCube (m + 1))] with w hw
        rw [norm_mul]
        exact mul_le_mul ((hM_amp₀ w hw).trans (le_max_left _ _))
          (hexp_damped_bd q₂.natAbs q₁ w) (norm_nonneg _) hM_amp_nn)
      (ae_of_all _ fun _ => (int_summable_real_of_geom hap_pos.le hap_lt1).mul_left M_amp)
      (integrable_const _)
      (ae_of_all _ fun w => by
        have hrew_term : (fun q₂ : ℤ =>
            amp w * ∏ j : Fin (m + 1),
              Complex.exp (-((q₂.natAbs : ℕ) : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
                Complex.I * (q₁ : ℂ) * (w j : ℂ))) =
            fun q₂ : ℤ => (amp w * Complex.exp (Complex.I * (q₁ : ℂ) * (Ω_fun w : ℂ))) *
              (Complex.exp (-L_fun w)) ^ q₂.natAbs := by
          ext q₂
          rw [← Complex.exp_sum]
          have hsum_eq : (∑ j : Fin (m + 1),
              (-((q₂.natAbs : ℕ) : ℂ) * isingDisp (s : ℂ) (w j : ℂ) +
                Complex.I * (q₁ : ℂ) * (w j : ℂ))) =
              (q₂.natAbs : ℕ) * (-L_fun w) + Complex.I * (q₁ : ℂ) * (Ω_fun w : ℂ) := by
            dsimp only [L_fun, Ω_fun]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            push_cast; ring
          rw [hsum_eq, Complex.exp_add, Complex.exp_nat_mul]; ring
        rw [hrew_term]
        have hcot_eq : (1 + Complex.exp (-L_fun w)) / (1 - Complex.exp (-L_fun w)) =
            Complex.cosh (L_fun w / 2) / Complex.sinh (L_fun w / 2) := by
          have hexp_half : Complex.exp (L_fun w / 2) ≠ 0 := Complex.exp_ne_zero _
          have hnum : (1 + Complex.exp (-L_fun w)) * Complex.exp (L_fun w / 2) =
              Complex.exp (L_fun w / 2) + Complex.exp (-(L_fun w / 2)) := by
            rw [add_mul, one_mul, ← Complex.exp_add]; congr 2; ring
          have hden : (1 - Complex.exp (-L_fun w)) * Complex.exp (L_fun w / 2) =
              Complex.exp (L_fun w / 2) - Complex.exp (-(L_fun w / 2)) := by
            rw [sub_mul, one_mul, ← Complex.exp_add]; congr 2; ring
          rw [Complex.cosh, Complex.sinh, div_div_div_cancel_right₀ two_ne_zero,
            ← mul_div_mul_right (1 + Complex.exp (-L_fun w)) (1 - Complex.exp (-L_fun w)) hexp_half,
            hnum, hden]
        have htarget : G_torus w * Complex.exp (Complex.I * (q₁ : ℂ) * (Ω_fun w : ℂ)) =
            (amp w * Complex.exp (Complex.I * (q₁ : ℂ) * (Ω_fun w : ℂ))) *
              ((1 + Complex.exp (-L_fun w)) / (1 - Complex.exp (-L_fun w))) := by
          dsimp only [G_torus]; rw [hcot_eq]; ring
        rw [htarget]
        exact (hasSum_int_natAbs_pow (hL_exp_lt1 w)).mul_left _)
    exact hdom.tsum_eq
  simp_rw [hinner_q2]
  rw [tsum_mul_left]
  -- Step 3: Shear `angleCube (m + 1)` into `(Ω, u) ∈ [-π, π] × angleCube m` and apply Abel–Poisson `r → 1⁻`!
  let c_fourier : ℤ → ℂ := fun q₁ =>
    ∫ w : Fin (m + 1) → ℝ in angleCube (m + 1),
      G_torus w * Complex.exp (Complex.I * (q₁ : ℂ) * (Ω_fun w : ℂ))
  have hc_summable : Summable (fun q₁ : ℤ => ‖c_fourier q₁‖) := by
    have hbd_c : ∀ q₁ : ℤ,
        ‖c_fourier q₁‖ ≤ ((m + 1).factorial : ℝ) *
          (C_lat * (∑' q₂ : ℤ, (Real.sqrt (alphaPlus s)) ^ q₂.natAbs)) *
          (Real.sqrt (alphaPlus s)) ^ q₁.natAbs := by
      intro q₁
      have heq_c : c_fourier q₁ = ((m + 1).factorial : ℂ) *
          ∑' q₂ : ℤ, isingPhysicalSiteIntegral (m + 1) q₁ q₂.natAbs (s : ℂ) := by
        rw [hinner_q2 q₁, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))), one_mul]
      rw [heq_c, norm_mul, Complex.norm_natCast]
      have hq2_sum_bd : ‖∑' q₂ : ℤ, isingPhysicalSiteIntegral (m + 1) q₁ q₂.natAbs (s : ℂ)‖ ≤
          (C_lat * (Real.sqrt (alphaPlus s)) ^ q₁.natAbs) *
            ∑' q₂ : ℤ, (Real.sqrt (alphaPlus s)) ^ q₂.natAbs := by
        rw [← tsum_mul_left]
        refine norm_tsum_le_tsum_norm ?_ |>.trans ?_
        · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q₂ => ?_)
            (hsum_1d_sqrt.mul_left (C_lat * (Real.sqrt (alphaPlus s)) ^ q₁.natAbs))
          rw [← isingLatticeSiteIntegral_eq_unfolded (m + 1) (q₁, q₂) hs]
          exact hsite_bd (q₁, q₂)
        · refine Summable.tsum_le_tsum (fun q₂ => ?_) ?_
            (hsum_1d_sqrt.mul_left (C_lat * (Real.sqrt (alphaPlus s)) ^ q₁.natAbs))
          · rw [← isingLatticeSiteIntegral_eq_unfolded (m + 1) (q₁, q₂) hs]
            exact hsite_bd (q₁, q₂)
          · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q₂ => ?_)
              (hsum_1d_sqrt.mul_left (C_lat * (Real.sqrt (alphaPlus s)) ^ q₁.natAbs))
            rw [← isingLatticeSiteIntegral_eq_unfolded (m + 1) (q₁, q₂) hs]
            exact hsite_bd (q₁, q₂)
      calc ((m + 1).factorial : ℝ) *
              ‖∑' q₂ : ℤ, isingPhysicalSiteIntegral (m + 1) q₁ q₂.natAbs (s : ℂ)‖
          ≤ ((m + 1).factorial : ℝ) *
              ((C_lat * (Real.sqrt (alphaPlus s)) ^ q₁.natAbs) *
                ∑' q₂ : ℤ, (Real.sqrt (alphaPlus s)) ^ q₂.natAbs) :=
            mul_le_mul_of_nonneg_left hq2_sum_bd (Nat.cast_nonneg _)
        _ = ((m + 1).factorial : ℝ) *
              (C_lat * (∑' q₂ : ℤ, (Real.sqrt (alphaPlus s)) ^ q₂.natAbs)) *
              (Real.sqrt (alphaPlus s)) ^ q₁.natAbs := by ring
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_c (hsum_1d_sqrt.mul_left _)
  -- Define `H_slice(Ω) := ∫ u in angleCube m, G_torus (insertCoord (Fin.last m) (Ω - ∑ a, u a) u)`!
  let k_last : Fin (m + 1) := Fin.last m
  let shear : ℝ → (Fin m → ℝ) → (Fin (m + 1) → ℝ) :=
    fun Ω u => insertCoord k_last (Ω - ∑ a : Fin m, u a) u
  have hshear_cont : Continuous (fun p : ℝ × (Fin m → ℝ) => shear p.1 p.2) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = k_last
    · subst hi
      have : (fun p : ℝ × (Fin m → ℝ) => shear p.1 p.2 k_last) =
          fun p => p.1 - ∑ a : Fin m, p.2 a := by
        ext p; dsimp only [shear]; exact insertCoord_same k_last _ p.2
      rw [this]
      exact continuous_fst.sub (continuous_finsetSum_local _ fun a _ =>
        (continuous_apply a).comp continuous_snd)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      have : (fun p : ℝ × (Fin m → ℝ) => shear p.1 p.2 (k_last.succAbove j)) =
          fun p => p.2 j := by
        ext p; dsimp only [shear]; exact insertCoord_succAbove k_last _ p.2 j
      rw [this]; exact (continuous_apply j).comp continuous_snd
  let H_slice : ℝ → ℂ := fun Ω => ∫ u : Fin m → ℝ in angleCube m, G_torus (shear Ω u)
  have hH_cont : ContinuousOn H_slice (Icc (-Real.pi) Real.pi) := by
    have hcomp_m : IsCompact (angleCube m) := isCompact_univ_pi fun _ => isCompact_Icc
    have : IsFiniteMeasure ((volume : Measure (Fin m → ℝ)).restrict (angleCube m)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hcomp_m.measure_lt_top⟩
    have hG_box : ContinuousOn (fun p : (Fin m → ℝ) × ℝ => G_torus (shear p.2 p.1))
        (angleCube m ×ˢ Icc (-Real.pi) Real.pi) :=
      (hG_cont.comp (hshear_cont.comp continuous_swap)).continuousOn
    obtain ⟨M_s, hM_s⟩ := (hcomp_m.prod isCompact_Icc).exists_bound_of_continuousOn hG_box
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ : Fin m → ℝ => max M_s 0) ?_ ?_
      (integrable_const _) ?_
    · intro Ω _
      exact (hG_cont.comp (hshear_cont.comp
        ((continuous_const (y := Ω)).prodMk continuous_id))).aestronglyMeasurable
    · intro Ω hΩ
      filter_upwards [ae_restrict_mem (measurableSet_angleCube m)] with u hu
      exact (hM_s (u, Ω) ⟨hu, hΩ⟩).trans (le_max_left M_s 0)
    · filter_upwards [ae_restrict_mem (measurableSet_angleCube m)] with u _
      exact (hG_cont.comp (hshear_cont.comp
        (continuous_id.prodMk (continuous_const (y := u))))).continuousOn
  -- Show `G_torus` is `2π`-periodic in `k_last`!
  have hG_per_last : ∀ (u : Fin m → ℝ) (x : ℝ),
      G_torus (insertCoord k_last (x + 2 * Real.pi) u) = G_torus (insertCoord k_last x u) := by
    intro u x
    let w₁ := insertCoord k_last (x + 2 * Real.pi) u
    let w₀ := insertCoord k_last x u
    have hcos_eq : ∀ i : Fin (m + 1), Complex.cos (w₁ i : ℂ) = Complex.cos (w₀ i : ℂ) := by
      intro i
      by_cases hi : i = k_last
      · subst hi
        dsimp only [w₁, w₀]
        rw [insertCoord_same, insertCoord_same]
        push_cast; exact Complex.cos_add_two_pi (x : ℂ)
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        dsimp only [w₁, w₀]
        rw [insertCoord_succAbove, insertCoord_succAbove]
    have hdisp_eq : ∀ i : Fin (m + 1), isingDisp (s : ℂ) (w₁ i : ℂ) = isingDisp (s : ℂ) (w₀ i : ℂ) :=
      fun i => by unfold isingDisp; rw [hcos_eq i]
    have hL_eq : L_fun w₁ = L_fun w₀ := Finset.sum_congr rfl fun i _ => hdisp_eq i
    have hpair_eq : ∀ i₁ i₂ : Fin (m + 1),
        Complex.sin (((w₁ i₁ : ℂ) - (w₁ i₂ : ℂ)) / 2) ^ 2 =
          Complex.sin (((w₀ i₁ : ℂ) - (w₀ i₂ : ℂ)) / 2) ^ 2 := by
      intro i₁ i₂
      by_cases h1 : i₁ = k_last
      · subst h1
        by_cases h2 : i₂ = k_last
        · subst h2; simp
        · obtain ⟨j₂, rfl⟩ := Fin.exists_succAbove_eq h2
          dsimp only [w₁, w₀]
          rw [insertCoord_same, insertCoord_same,
            insertCoord_succAbove, insertCoord_succAbove]
          have : (((x + 2 * Real.pi : ℝ) : ℂ) - (u j₂ : ℂ)) / 2 =
              ((x : ℂ) - (u j₂ : ℂ)) / 2 + Real.pi := by push_cast; ring
          rw [this, Complex.sin_add_pi, neg_sq]
      · obtain ⟨j₁, rfl⟩ := Fin.exists_succAbove_eq h1
        by_cases h2 : i₂ = k_last
        · subst h2
          dsimp only [w₁, w₀]
          rw [insertCoord_succAbove, insertCoord_succAbove,
            insertCoord_same, insertCoord_same]
          have : ((u j₁ : ℂ) - ((x + 2 * Real.pi : ℝ) : ℂ)) / 2 =
              ((u j₁ : ℂ) - (x : ℂ)) / 2 - Real.pi := by push_cast; ring
          rw [this, Complex.sin_sub_pi, neg_sq]
        · obtain ⟨j₂, rfl⟩ := Fin.exists_succAbove_eq h2
          dsimp only [w₁, w₀]
          rw [insertCoord_succAbove, insertCoord_succAbove,
            insertCoord_succAbove, insertCoord_succAbove]
    dsimp only [G_torus, amp, isingSiteAmp]
    rw [hL_eq]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_; rw [hdisp_eq i]
    · refine Finset.prod_congr rfl fun p _ => ?_
      unfold isingPairKernel
      rw [div_pow, div_pow, hpair_eq p.1 p.2, hdisp_eq p.1, hdisp_eq p.2]
  -- Rewrite every Fourier coefficient `c_fourier q₁` as `∫ Ω in Icc (-π) π, H_slice Ω * exp(I * q₁ * Ω)`!
  have hc_eq_slice : ∀ q₁ : ℤ,
      c_fourier q₁ = ∫ Ω : ℝ in Icc (-Real.pi) Real.pi,
        H_slice Ω * Complex.exp (Complex.I * (q₁ : ℂ) * (Ω : ℂ)) := by
    intro q₁
    have hpi_le : -Real.pi ≤ Real.pi := by linarith only [Real.pi_pos]
    let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)
    have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Icc]⟩
    let μₘ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ₁)
    have hμₘ_eq : μₘ = (volume : Measure (Fin m → ℝ)).restrict (angleCube m) :=
      (volume_restrict_angleCube m).symm
    let e : (ℝ × (Fin m → ℝ)) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k_last).symm
    have he : MeasurePreserving e (μ₁.prod μₘ) (Measure.pi (fun _ : Fin (m + 1) => μ₁)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ₁) k_last).symm
    dsimp only [c_fourier]
    rw [volume_restrict_angleCube (m + 1), ← he.integral_comp']
    have hcomp_eq : (fun p : ℝ × (Fin m → ℝ) =>
        (G_torus (e p)) * Complex.exp (Complex.I * (q₁ : ℂ) * (Ω_fun (e p) : ℂ))) =
        fun p : ℝ × (Fin m → ℝ) =>
          G_torus (insertCoord k_last p.1 p.2) *
            Complex.exp (Complex.I * (q₁ : ℂ) * ((p.1 + ∑ a : Fin m, p.2 a : ℝ) : ℂ)) := by
      ext p
      have hep : e p = insertCoord k_last p.1 p.2 := rfl
      have hsum_eq : Ω_fun (insertCoord k_last p.1 p.2) = p.1 + ∑ a : Fin m, p.2 a := by
        dsimp only [Ω_fun]
        rw [Fin.sum_univ_succAbove _ k_last, insertCoord_same]
        congr 1
        exact Finset.sum_congr rfl fun j _ => insertCoord_succAbove k_last p.1 p.2 j
      rw [hep, hsum_eq]
    rw [integral_congr_ae (ae_of_all _ (congrFun hcomp_eq))]
    have hprod_meas : μ₁.prod μₘ =
        (volume : Measure (ℝ × (Fin m → ℝ))).restrict
          (Icc (-Real.pi) Real.pi ×ˢ angleCube m) := by
      dsimp only [μ₁]
      rw [hμₘ_eq, Measure.volume_eq_prod]
      exact Measure.prod_restrict (Icc (-Real.pi) Real.pi) (angleCube m)
    have hcomp_box : IsCompact (Icc (-Real.pi) Real.pi ×ˢ angleCube m) :=
      isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hins_cont : Continuous (fun p : ℝ × (Fin m → ℝ) => insertCoord k_last p.1 p.2) :=
      continuous_insertCoord k_last
    have hint_pre : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        G_torus (insertCoord k_last p.1 p.2) *
          Complex.exp (Complex.I * (q₁ : ℂ) * ((p.1 + ∑ a : Fin m, p.2 a : ℝ) : ℂ)))
        (μ₁.prod μₘ) := by
      rw [hprod_meas]
      have hc : Continuous (fun p : ℝ × (Fin m → ℝ) =>
          G_torus (insertCoord k_last p.1 p.2) *
            Complex.exp (Complex.I * (q₁ : ℂ) * ((p.1 + ∑ a : Fin m, p.2 a : ℝ) : ℂ))) :=
        (hG_cont.comp hins_cont).mul (Complex.continuous_exp.comp
          ((continuous_const (y := Complex.I * (q₁ : ℂ))).mul (Complex.continuous_ofReal.comp
            (continuous_fst.add (continuous_finsetSum_local _ fun a _ =>
              (continuous_apply a).comp continuous_snd)))))
      exact hc.continuousOn.integrableOn_compact hcomp_box
    rw [MeasureTheory.integral_prod_symm _ hint_pre]
    have hshift_1d : ∀ u : Fin m → ℝ,
        (∫ x : ℝ, G_torus (insertCoord k_last x u) *
            Complex.exp (Complex.I * (q₁ : ℂ) * ((x + ∑ a : Fin m, u a : ℝ) : ℂ)) ∂μ₁) =
        ∫ Ω : ℝ, G_torus (shear Ω u) *
            Complex.exp (Complex.I * (q₁ : ℂ) * (Ω : ℂ)) ∂μ₁ := by
      intro u
      let S : ℝ := ∑ a : Fin m, u a
      let h_per : ℝ → ℂ := fun Ω =>
        G_torus (shear Ω u) * Complex.exp (Complex.I * (q₁ : ℂ) * (Ω : ℂ))
      have hh_periodic : Function.Periodic h_per (2 * Real.pi) := by
        intro Ω
        dsimp only [h_per, shear]
        have h1 : Ω + 2 * Real.pi - ∑ a : Fin m, u a =
            (Ω - ∑ a : Fin m, u a) + 2 * Real.pi := by ring
        have h2 : Complex.I * (q₁ : ℂ) * ((Ω + 2 * Real.pi : ℝ) : ℂ) =
            Complex.I * (q₁ : ℂ) * (Ω : ℂ) + (q₁ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; ring
        rw [h1, hG_per_last u (Ω - ∑ a : Fin m, u a), h2, Complex.exp_add,
          Complex.exp_int_mul_two_pi_mul_I q₁, mul_one]
      have hlhs_eq : ∀ x : ℝ,
          G_torus (insertCoord k_last x u) *
            Complex.exp (Complex.I * (q₁ : ℂ) * ((x + S : ℝ) : ℂ)) = h_per (x + S) := by
        intro x; dsimp only [h_per, shear, S]; rw [add_sub_cancel_right]
      rw [integral_congr_ae (ae_of_all _ hlhs_eq)]
      dsimp only [μ₁]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le,
        intervalIntegral.integral_comp_add_right h_per S]
      have hr1 : Real.pi + S = (-Real.pi + S) + 2 * Real.pi := by ring
      have hr2 : Real.pi = -Real.pi + 2 * Real.pi := by ring
      rw [hr1, hh_periodic.intervalIntegral_add_eq (-Real.pi + S) (-Real.pi), ← hr2]
    simp_rw [hshift_1d]
    have hint_post : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        G_torus (shear p.1 p.2) * Complex.exp (Complex.I * (q₁ : ℂ) * (p.1 : ℂ)))
        (μ₁.prod μₘ) := by
      rw [hprod_meas]
      have hc : Continuous (fun p : ℝ × (Fin m → ℝ) =>
          G_torus (shear p.1 p.2) * Complex.exp (Complex.I * (q₁ : ℂ) * (p.1 : ℂ))) :=
        (hG_cont.comp hshear_cont).mul (Complex.continuous_exp.comp
          ((continuous_const (y := Complex.I * (q₁ : ℂ))).mul
            (Complex.continuous_ofReal.comp continuous_fst)))
      exact hc.continuousOn.integrableOn_compact hcomp_box
    rw [← MeasureTheory.integral_prod_symm _ hint_post, MeasureTheory.integral_prod _ hint_post]
    dsimp only [μ₁, H_slice]
    rw [hμₘ_eq]
    refine setIntegral_congr_fun measurableSet_Icc fun Ω _ => ?_
    rw [← MeasureTheory.integral_mul_const]
  -- Now pass to the Abel–Poisson limit `r → 1⁻`!
  have habel_lim1 : Tendsto
      (fun r : ℝ => ((2 * Real.pi : ℂ)⁻¹) * ∑' q₁ : ℤ, ((r : ℂ) ^ q₁.natAbs) * c_fourier q₁)
      (𝓝[<] (1 : ℝ))
      (𝓝 (((2 * Real.pi : ℂ)⁻¹) * ∑' q₁ : ℤ, c_fourier q₁)) := by
    refine Tendsto.const_mul _ ?_
    refine tendsto_tsum_of_dominated_convergence hc_summable (fun q₁ => ?_) ?_
    · have hc_r : Continuous (fun r : ℝ => ((r : ℂ) ^ q₁.natAbs) * c_fourier q₁) :=
        (Complex.continuous_ofReal.pow q₁.natAbs).mul (continuous_const (y := c_fourier q₁))
      simpa [one_pow, one_mul] using (hc_r.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr q₁
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
  have habel_eq_poisson : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∑' q₁ : ℤ, ((r : ℂ) ^ q₁.natAbs) * c_fourier q₁) =
        ∫ Ω : ℝ in Icc (-Real.pi) Real.pi,
          H_slice Ω * (((1 - r ^ 2) / (1 - 2 * r * Real.cos Ω + r ^ 2) : ℝ) : ℂ) := by
    intro r hr
    let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)
    have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Icc]⟩
    obtain ⟨M_H₀, hM_H₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
    let M_H : ℝ := max M_H₀ 0
    have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := μ₁)
      (F := fun (q₁ : ℤ) (Ω : ℝ) =>
        ((r : ℂ) ^ q₁.natAbs) * (H_slice Ω * Complex.exp (Complex.I * (q₁ : ℂ) * (Ω : ℂ))))
      (f := fun Ω : ℝ =>
        H_slice Ω * (((1 - r ^ 2) / (1 - 2 * r * Real.cos Ω + r ^ 2) : ℝ) : ℂ))
      (bound := fun (q₁ : ℤ) (_ : ℝ) => M_H * r ^ q₁.natAbs)
      (fun q₁ => (((continuous_const (y := ((r : ℂ) ^ q₁.natAbs))).continuousOn.mul
        (hH_cont.mul (Complex.continuous_exp.comp
          ((continuous_const (y := Complex.I * (q₁ : ℂ))).mul
            Complex.continuous_ofReal)).continuousOn)).aestronglyMeasurable measurableSet_Icc))
      (fun q₁ => by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with Ω hΩ
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
          show Complex.I * (q₁ : ℂ) * (Ω : ℂ) = (((q₁ : ℝ) * Ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm (r ^ q₁.natAbs)]
        exact mul_le_mul_of_nonneg_right ((hM_H₀ Ω hΩ).trans (le_max_left _ _))
          (pow_nonneg hr.1.le _))
      (ae_of_all _ fun _ => (int_summable_real_of_geom hr.1.le hr.2).mul_left M_H)
      (integrable_const _)
      (ae_of_all _ fun Ω => by
        have hrew : (fun q₁ : ℤ =>
            ((r : ℂ) ^ q₁.natAbs) * (H_slice Ω * Complex.exp (Complex.I * (q₁ : ℂ) * (Ω : ℂ)))) =
            fun q₁ : ℤ => H_slice Ω * (((r : ℂ) ^ q₁.natAbs) *
              Complex.exp (Complex.I * (q₁ : ℂ) * (Ω : ℂ))) := by
          ext q₁; ring
        rw [hrew]
        exact (hasSum_poissonKernel_int hr Ω).mul_left (H_slice Ω))
    rw [← hdom.tsum_eq]
    refine tsum_congr fun q₁ => ?_
    rw [hc_eq_slice q₁]
    dsimp only [μ₁]
    rw [MeasureTheory.integral_const_mul]
  have habel_lim2 : Tendsto
      (fun r : ℝ => ((2 * Real.pi : ℂ)⁻¹) * ∑' q₁ : ℤ, ((r : ℂ) ^ q₁.natAbs) * c_fourier q₁)
      (𝓝[<] (1 : ℝ)) (𝓝 (H_slice 0)) := by
    refine (tendsto_poissonKernel_integral_zero hH_cont).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    rw [habel_eq_poisson r hr]
  have hfourier_eval : ((2 * Real.pi : ℂ)⁻¹) * (∑' q₁ : ℤ, c_fourier q₁) = H_slice 0 :=
    tendsto_nhds_unique habel_lim1 habel_lim2
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have htsum_c : (∑' q₁ : ℤ, c_fourier q₁) = (2 * (Real.pi : ℂ)) * H_slice 0 := by
    apply mul_left_cancel₀ (inv_ne_zero hpi_ne)
    rw [hfourier_eval, ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]
  change isingConstrainedSectorIntegral (m + 1) (s : ℂ) =
    isingPrefactorAt (s : ℂ) * ((((m + 1).factorial : ℂ)⁻¹) * ∑' q₁ : ℤ, c_fourier q₁)
  rw [htsum_c]
  -- Match `isingPrefactorAt s * ((m+1)!⁻¹ * (2π * H_slice 0))` with `isingConstrainedSectorIntegral (m+1) s`!
  unfold isingConstrainedSectorIntegral
  dsimp only [H_slice]
  rw [← mul_assoc, ← mul_assoc, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_angleCube m) fun u _ => ?_
  have hshear0 : ∀ i : Fin (m + 1), (shear 0 u i : ℂ) =
      liftTorusC (m + 1) (fun a => (u a : ℂ)) i := by
    intro i
    dsimp only [shear, liftTorusC]
    by_cases hi : i.val < m
    · have hne : i ≠ k_last := fun h => by rw [h] at hi; exact Nat.lt_irrefl m hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      have hj_val : (k_last.succAbove j).val = j.val := by
        dsimp only [k_last]; rw [Fin.succAbove_last_apply]; rfl
      have hi' : (k_last.succAbove j).val < m + 1 - 1 := hi
      rw [insertCoord_succAbove]
      simp only [hi', ↓reduceDIte]
      congr 2; ext; exact hj_val.symm
    · have hi_eq : i = k_last := Fin.ext (by
        dsimp only [k_last, Fin.val_last]
        have := i.isLt
        omega)
      subst hi_eq
      rw [insertCoord_same]
      have hnot : ¬ (k_last.val < m + 1 - 1) := Nat.lt_irrefl m
      simp only [hnot, ↓reduceDIte, zero_sub]
      push_cast; rfl
  unfold isingConstrainedIntegrand
  dsimp only [G_torus, amp, isingSiteAmp, L_fun]
  simp_rw [hshear0]
  have h1_prod : (∏ j : Fin (m + 1),
      (2 * (Real.pi : ℂ) * Complex.sinh (isingDisp (s : ℂ)
        (liftTorusC (m + 1) (fun a => (u a : ℂ)) j)))⁻¹ * (1 : ℂ)) =
      ((2 * (Real.pi : ℂ))⁻¹) ^ (m + 1) *
        ∏ j : Fin (m + 1),
          (Complex.sinh (isingDisp (s : ℂ) (liftTorusC (m + 1) (fun a => (u a : ℂ)) j)))⁻¹ := by
    simp_rw [mul_one, mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1_prod]
  have hzpow_pi : (2 * (Real.pi : ℂ)) ^ (-((m + 1 - 1 : ℕ) : ℤ)) =
      (2 * (Real.pi : ℂ)) * ((2 * (Real.pi : ℂ))⁻¹) ^ (m + 1) := by
    change (2 * (Real.pi : ℂ)) ^ (-(m : ℤ)) =
      (2 * (Real.pi : ℂ)) * ((2 * (Real.pi : ℂ))⁻¹) ^ (m + 1)
    rw [_root_.zpow_neg, zpow_natCast, inv_pow, pow_succ']
    field_simp [hpi_ne]
  rw [hzpow_pi, div_eq_mul_inv]
  ring

/-! ## Section 4: Analytic Continuation Across `isingBridgeDomain` & Zero-Hypothesis Capstone -/

/-- Preconnected open upper-disk + real-anchor bridge domain
`{‖s‖ < 1 ∧ 0 < s.im} ∪ Metric.ball (1/4 : ℂ) (1/20)` inside `Metric.ball (0 : ℂ) 1 \ {0}`. -/
@[expose] noncomputable def isingBridgeDomain : Set ℂ :=
  {s : ℂ | ‖s‖ < 1 ∧ 0 < s.im} ∪ Metric.ball ((1 / 4 : ℝ) : ℂ) (1 / 20)

private lemma isOpen_isingBridgeDomain : IsOpen isingBridgeDomain :=
  ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)).union Metric.isOpen_ball

private lemma isPreconnected_isingBridgeDomain : IsPreconnected isingBridgeDomain := by
  have h1 : Convex ℝ {s : ℂ | ‖s‖ < 1 ∧ 0 < s.im} := by
    have heq : {s : ℂ | ‖s‖ < 1 ∧ 0 < s.im} =
        Metric.ball (0 : ℂ) 1 ∩ {s : ℂ | 0 < s.im} := by
      ext s; simp
    rw [heq]
    refine (convex_ball (0 : ℂ) 1).inter ?_
    intro x hx y hy a b ha hb hab
    change 0 < x.im at hx
    change 0 < y.im at hy
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [hy]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
  have h2 : Convex ℝ (Metric.ball ((1 / 4 : ℝ) : ℂ) (1 / 20)) :=
    convex_ball _ _
  let s_mid : ℂ := ((1 / 4 : ℝ) : ℂ) + ((1 / 40 : ℝ) : ℂ) * Complex.I
  have hmid1 : s_mid ∈ {s : ℂ | ‖s‖ < 1 ∧ 0 < s.im} := by
    refine ⟨?_, ?_⟩
    · have h1 : ‖s_mid‖ ≤ ‖((1 / 4 : ℝ) : ℂ)‖ + ‖((1 / 40 : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at h1
      norm_num at h1; linarith only [h1]
    · dsimp only [s_mid]; simp
  have hmid2 : s_mid ∈ Metric.ball ((1 / 4 : ℝ) : ℂ) (1 / 20) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : s_mid - ((1 / 4 : ℝ) : ℂ) = ((1 / 40 : ℝ) : ℂ) * Complex.I := by
      dsimp only [s_mid]; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  exact h1.isPreconnected.union' ⟨s_mid, hmid1, hmid2⟩ h2.isPreconnected

private lemma isingBridgeDomain_props {s : ℂ} (hs : s ∈ isingBridgeDomain) :
    ‖s‖ < 1 ∧ s ≠ 0 ∧ ∀ w : ℝ, s + s⁻¹ - Complex.cos (w : ℂ) ∈ isingSlitDomain := by
  rcases hs with ⟨hs1, him⟩ | hball
  · have hs0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him
    refine ⟨hs1, hs0, fun w => ?_⟩
    have hN_pos : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs0
    have hN_lt1 : Complex.normSq s < 1 := by
      rw [Complex.normSq_eq_norm_sq]; simpa using pow_lt_one₀ (norm_nonneg s) hs1 two_ne_zero
    have him_neg : (s + s⁻¹ - Complex.cos (w : ℂ)).im < 0 := by
      rw [← Complex.ofReal_cos, Complex.sub_im, Complex.add_im, Complex.inv_im,
        Complex.ofReal_im, sub_zero]
      have hrew : s.im + -s.im / Complex.normSq s =
          s.im * (Complex.normSq s - 1) / Complex.normSq s := by
        field_simp [hN_pos.ne']; ring
      rw [hrew]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg him (sub_neg.mpr hN_lt1)) hN_pos
    refine ⟨Or.inr ?_, Or.inl ?_⟩
    · rw [Complex.add_im, Complex.one_im, add_zero]; exact him_neg.ne
    · rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        Complex.sub_im, Complex.one_im, sub_zero]
      linarith only [him_neg]
  · rw [Metric.mem_ball, dist_eq_norm] at hball
    have hs1 : ‖s‖ < 1 := by
      have h := norm_add_le (s - ((1 / 4 : ℝ) : ℂ)) ((1 / 4 : ℝ) : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h
      push_cast at hball h
      norm_num at h; linarith only [h, hball]
    have hre_bounds : 1 / 5 < s.re ∧ s.re < 3 / 10 := by
      have h := (Complex.abs_re_le_norm (s - ((1 / 4 : ℝ) : ℂ))).trans_lt hball
      rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h
      constructor <;> linarith only [h.1, h.2]
    have him_bound : |s.im| < 1 / 20 := by
      have h := (Complex.abs_im_le_norm (s - ((1 / 4 : ℝ) : ℂ))).trans_lt hball
      simpa [Complex.sub_im] using h
    have hs0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre_bounds; norm_num at hre_bounds
    have hN_pos : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs0
    have hN_lt : Complex.normSq s < 1 / 10 := by
      rw [Complex.normSq_apply]
      have h1 : s.re * s.re < (3 / 10) * (3 / 10) :=
        mul_lt_mul'' hre_bounds.2 hre_bounds.2 (by linarith only [hre_bounds.1])
          (by linarith only [hre_bounds.1])
      have h2 : s.im * s.im < (1 / 20) * (1 / 20) := by
        have hsq : |s.im| ^ 2 < (1 / 20 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ him_bound (abs_nonneg _) two_ne_zero
        rw [sq_abs] at hsq; simpa [sq] using hsq
      linarith only [h1, h2]
    refine ⟨hs1, hs0, fun w => ?_⟩
    have hre_gt1 : 1 < (s + s⁻¹ - Complex.cos (w : ℂ)).re := by
      rw [← Complex.ofReal_cos, Complex.sub_re, Complex.add_re, Complex.inv_re, Complex.ofReal_re]
      have hinv_gt : 2 < s.re / Complex.normSq s := by
        rw [lt_div_iff₀ hN_pos]
        linarith only [hre_bounds.1, hN_lt]
      have hcos_le1 : Real.cos w ≤ 1 := Real.cos_le_one w
      linarith only [hre_bounds.1, hinv_gt, hcos_le1]
    exact mem_isingSlitDomain_of_re_gt_neg_one (by linarith only [hre_gt1])
      (Or.inr (by linarith only [hre_gt1]))

private lemma exp_neg_isingDisp_eq_isingDiskY_on_isingBridgeDomain
    {s : ℂ} (hs : s ∈ isingBridgeDomain) (w : ℝ) :
    Complex.exp (-isingDisp s (w : ℂ)) = isingDiskY (Real.cos w) s := by
  rcases hs with ⟨hs1, him⟩ | hball
  · exact (isingDiskY_eq_exp_neg_isingDisp w hs1 (Or.inl him)).symm
  · -- On the convex ball `Metric.ball (1/4 : ℂ) (1/20)`, `u = exp(-isingDisp)` and `y = isingDiskY`
    -- satisfy `u + u⁻¹ = y + y⁻¹` with `‖y‖ ≤ ‖s‖ < 1`, so `‖u‖ ≠ 1` everywhere and `‖u(1/4)‖ < 1`!
    let B : Set ℂ := Metric.ball ((1 / 4 : ℝ) : ℂ) (1 / 20)
    have hsub_bridge : B ⊆ isingBridgeDomain := Set.subset_union_right
    have hu_cont : ContinuousOn (fun z : ℂ => Complex.exp (-isingDisp z (w : ℂ))) B := by
      unfold isingDisp
      have hmap : ContinuousOn (fun z : ℂ => z + z⁻¹ - Complex.cos (w : ℂ)) B :=
        (continuousOn_id.add (continuousOn_id.inv₀ fun z hz =>
          (isingBridgeDomain_props (hsub_bridge hz)).2.1)).sub continuousOn_const
      exact Complex.continuous_exp.comp_continuousOn
        ((differentiableOn_isingGamma.continuousOn.comp hmap
          fun z hz => (isingBridgeDomain_props (hsub_bridge hz)).2.2 w).neg)
    have hne_one : ∀ z ∈ B, ‖Complex.exp (-isingDisp z (w : ℂ))‖ ≠ 1 := by
      intro z hz hnorm1
      obtain ⟨hz1, hz0, hz_slit⟩ := isingBridgeDomain_props (hsub_bridge hz)
      let u := Complex.exp (-isingDisp z (w : ℂ))
      let y := isingDiskY (Real.cos w) z
      have hu0 : u ≠ 0 := Complex.exp_ne_zero _
      have hy0 : y ≠ 0 := mul_ne_zero hz0 (isingDiskYTilde_ne_zero (Real.abs_cos_le_one w) hz1)
      have hy_lt1 : ‖y‖ < 1 := norm_isingDiskY_lt_one (Real.abs_cos_le_one w) hz1
      have hu_quad : u + u⁻¹ = 2 * (z + z⁻¹ - Complex.cos (w : ℂ)) := by
        dsimp only [u, isingDisp]
        rw [← Complex.exp_neg, neg_neg]
        conv_rhs => rw [← cosh_isingGamma (hz_slit w)]
        rw [Complex.cosh]; ring
      have hy_quad : y + y⁻¹ = 2 * (z + z⁻¹ - Complex.cos (w : ℂ)) := by
        dsimp only [y]
        rw [← Complex.ofReal_cos]
        exact isingDiskY_add_inv (Real.abs_cos_le_one w) hz0 hz1
      have hsub : (u + u⁻¹) - (y + y⁻¹) = 0 := by rw [hu_quad, hy_quad, sub_self]
      have hfac : (u - y) * (u * y - 1) / (u * y) = 0 := by
        have hrew : (u + u⁻¹) - (y + y⁻¹) = (u - y) * (u * y - 1) / (u * y) := by
          field_simp [hu0, hy0]; ring
        rwa [← hrew]
      rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hfac).resolve_right (mul_ne_zero hu0 hy0)) with h1 | h2
      · have heq := sub_eq_zero.mp h1
        dsimp only [u] at heq; rw [heq] at hnorm1; linarith only [hnorm1, hy_lt1]
      · have hprod1 : u * y = 1 := sub_eq_zero.mp h2
        have hn1 : ‖u * y‖ = 1 := by rw [hprod1, norm_one]
        rw [norm_mul, hnorm1, one_mul] at hn1
        linarith only [hn1, hy_lt1]
    -- Connect `(1/4 : ℂ)` to `s` inside convex `B`!
    let s₀ : ℂ := ((1 / 4 : ℝ) : ℂ)
    have hs₀_B : s₀ ∈ B := Metric.mem_ball_self (by norm_num)
    have hs₀_lt1 : ‖s₀‖ < 1 := by
      change ‖((1 / 4 : ℝ) : ℂ)‖ < 1
      rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hs₀_re_pos : 0 < s₀.re := by
      change 0 < (((1 / 4 : ℝ) : ℂ)).re; rw [Complex.ofReal_re]; norm_num
    have hs₀_im0 : s₀.im = 0 := Complex.ofReal_im (1 / 4 : ℝ)
    have hu_s₀_lt1 : ‖Complex.exp (-isingDisp s₀ (w : ℂ))‖ < 1 := by
      have heq0 := (isingDiskY_eq_exp_neg_isingDisp w hs₀_lt1
        (Or.inr ⟨hs₀_re_pos, hs₀_im0⟩)).symm
      rw [heq0]
      exact norm_isingDiskY_lt_one (Real.abs_cos_le_one w) hs₀_lt1
    let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * s₀ + (t : ℂ) * s
    have hγ_B : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B := fun t ht => by
      have hconv := convex_ball s₀ (1 / 20) hs₀_B hball (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      change ((1 - t : ℝ) • s₀ + t • s) ∈ B at hconv
      simpa [γ, Complex.real_smul] using hconv
    let g : ℝ → ℝ := fun t => ‖Complex.exp (-isingDisp (γ t) (w : ℂ))‖
    have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
      continuous_norm.comp_continuousOn (hu_cont.comp
        (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
          continuous_const).add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        hγ_B)
    have hu_lt1 : ‖Complex.exp (-isingDisp s (w : ℂ))‖ < 1 := by
      by_contra hge1; push Not at hge1
      have hg0 : g 0 < 1 := by simpa [g, γ] using hu_s₀_lt1
      have hg1 : 1 ≤ g 1 := by simpa [g, γ] using hge1
      obtain ⟨t₁, ht₁, hgt₁⟩ := intermediate_value_Icc zero_le_one hg_cont ⟨hg0.le, hg1⟩
      exact hne_one (γ t₁) (hγ_B t₁ ht₁) hgt₁
    obtain ⟨hs1, hs0, hs_slit⟩ := isingBridgeDomain_props (hsub_bridge hball)
    have hy0 : isingDiskY (Real.cos w) s ≠ 0 :=
      mul_ne_zero hs0 (isingDiskYTilde_ne_zero (Real.abs_cos_le_one w) hs1)
    have hy_lt1 : ‖isingDiskY (Real.cos w) s‖ < 1 :=
      norm_isingDiskY_lt_one (Real.abs_cos_le_one w) hs1
    have hu_quad : Complex.exp (-isingDisp s (w : ℂ)) +
        (Complex.exp (-isingDisp s (w : ℂ)))⁻¹ = 2 * (s + s⁻¹ - Complex.cos (w : ℂ)) := by
      unfold isingDisp
      rw [← Complex.exp_neg, neg_neg]
      conv_rhs => rw [← cosh_isingGamma (hs_slit w)]
      rw [Complex.cosh]; ring
    have hy_quad : isingDiskY (Real.cos w) s + (isingDiskY (Real.cos w) s)⁻¹ =
        2 * (s + s⁻¹ - Complex.cos (w : ℂ)) := by
      rw [← Complex.ofReal_cos]
      exact isingDiskY_add_inv (Real.abs_cos_le_one w) hs0 hs1
    exact eq_of_joukowsky_eq_of_norm_lt_one (Complex.exp_ne_zero _) hy0 hu_lt1 hy_lt1
      (hu_quad.trans hy_quad.symm)

private lemma differentiableOn_latticeSiteSum_isingBridgeDomain {n : ℕ} (hn : 1 ≤ n) :
    DifferentiableOn ℂ
      (fun s : ℂ => isingPrefactorAt s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n q s)
      isingBridgeDomain := by
  have hpref : DifferentiableOn ℂ isingPrefactorAt isingBridgeDomain := by
    unfold isingPrefactorAt
    have h4 : DifferentiableOn ℂ (fun s : ℂ => (1 - s ^ 4) ^ ((1 / 4 : ℝ) : ℂ)) isingBridgeDomain :=
      differentiableOn_isingFourthRootPrefactor.mono
        (fun s hs => mem_ball_zero_iff.mpr (isingBridgeDomain_props hs).1)
    exact h4.div differentiableOn_id (fun s hs => (isingBridgeDomain_props hs).2.1)
  refine hpref.mul (fun s₀ hs₀ => ?_)
  obtain ⟨R₀, hR₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_isingBridgeDomain s₀ hs₀
  have hs₀_lt1 : ‖s₀‖ < 1 := (isingBridgeDomain_props hs₀).1
  let r₀ : ℝ := min (R₀ / 2) ((1 - ‖s₀‖) / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hR₀_pos) (half_pos (sub_pos.mpr hs₀_lt1))
  have hcl_sub : Metric.closedBall s₀ r₀ ⊆ isingBridgeDomain := by
    intro s hs
    apply hball_sub
    rw [Metric.mem_closedBall] at hs
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt hs (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR₀_pos))
  let ρ : ℝ := ‖s₀‖ + r₀
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith only [norm_nonneg s₀, hr₀_pos]
  have hρ_lt1 : ρ < 1 := by
    have hle : r₀ ≤ (1 - ‖s₀‖) / 2 := min_le_right _ _
    dsimp only [ρ]; linarith only [hle, hs₀_lt1]
  have hnorm_le_ρ : ∀ s ∈ Metric.closedBall s₀ r₀, ‖s‖ ≤ ρ := by
    intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have h := norm_add_le (s - s₀) s₀
    rw [sub_add_cancel] at h
    dsimp only [ρ]; linarith only [h, hs]
  -- Termwise holomorphicity on `Metric.ball s₀ r₀` via `isingSiteIntegralOnContour_diffContOnCl`!
  have hterm_diff : ∀ q : ℤ × ℤ,
      DifferentiableOn ℂ (fun s => isingLatticeSiteIntegral n q s) (Metric.ball s₀ r₀) := by
    intro q
    exact (isingSiteIntegralOnContour_diffContOnCl n (canonicalLatM q) (canonicalLatN q) hr₀_pos
      Complex.continuous_ofReal.continuousOn continuousOn_const
      (fun s hs => (isingBridgeDomain_props (hcl_sub hs)).2.1)
      (fun s hs w _ => (isingBridgeDomain_props (hcl_sub hs)).2.2 w)).differentiableOn
  -- Uniform geometric majorant on `Metric.closedBall s₀ r₀`!
  let K_box : Set ((Fin n → ℝ) × ℂ) := angleCube n ×ˢ Metric.closedBall s₀ r₀
  have hK_comp : IsCompact K_box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_closedBall s₀ r₀)
  have hdisp_cont_K : ∀ j : Fin n,
      ContinuousOn (fun p : (Fin n → ℝ) × ℂ => isingDisp p.2 (p.1 j : ℂ)) K_box := by
    intro j
    unfold isingDisp
    have harg : ContinuousOn
        (fun p : (Fin n → ℝ) × ℂ => p.2 + p.2⁻¹ - Complex.cos (p.1 j : ℂ)) K_box :=
      ((continuous_snd.continuousOn (s := K_box)).add
        ((continuous_snd.continuousOn (s := K_box)).inv₀ fun p (hp : p ∈ K_box) =>
          (isingBridgeDomain_props (hcl_sub hp.2)).2.1)).sub
        (Complex.continuous_cos.comp (Complex.continuous_ofReal.comp
          ((continuous_apply j).comp continuous_fst))).continuousOn
    exact differentiableOn_isingGamma.continuousOn.comp harg
      fun p (hp : p ∈ K_box) => (isingBridgeDomain_props (hcl_sub hp.2)).2.2 (p.1 j)
  have hamp_cont_K : ContinuousOn
      (fun p : (Fin n → ℝ) × ℂ =>
        isingSiteAmp n (fun t => (t : ℂ)) (fun _ => (1 : ℂ)) p.1 p.2) K_box := by
    unfold isingSiteAmp
    have h1 : ContinuousOn (fun p : (Fin n → ℝ) × ℂ =>
        ∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp p.2 (p.1 j : ℂ)))⁻¹ * (1 : ℂ)) K_box :=
      continuousOn_finsetProd_local Finset.univ fun j _ =>
        ((continuousOn_const.mul (Complex.continuous_sinh.comp_continuousOn (hdisp_cont_K j))).inv₀
          fun p hp => mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            (sinh_isingGamma_ne_zero ((isingBridgeDomain_props (hcl_sub hp.2)).2.2 (p.1 j)))).mul
          continuousOn_const
    have h2 : ContinuousOn (fun p : (Fin n → ℝ) × ℂ =>
        ∏ r ∈ Finset.univ.filter (fun r : Fin n × Fin n => r.1 < r.2),
          isingPairKernel (p.1 r.1 : ℂ) (p.1 r.2 : ℂ)
            (isingDisp p.2 (p.1 r.1 : ℂ)) (isingDisp p.2 (p.1 r.2 : ℂ)) ^ 2) K_box :=
      continuousOn_finsetProd_local _ fun r _ => by
        unfold isingPairKernel
        refine ContinuousOn.pow (ContinuousOn.div ?_ ?_ ?_) 2
        · exact (Complex.continuous_sin.comp
            (((Complex.continuous_ofReal.comp ((continuous_apply r.1).comp continuous_fst)).sub
              (Complex.continuous_ofReal.comp ((continuous_apply r.2).comp continuous_fst))).div_const 2)).continuousOn
        · exact Complex.continuous_sinh.comp_continuousOn
            (((hdisp_cont_K r.1).add (hdisp_cont_K r.2)).div_const 2)
        · intro p hp
          exact ising_pair_sinh_ne_zero_on_slitDomain
            ((isingBridgeDomain_props (hcl_sub hp.2)).2.2 (p.1 r.1))
            ((isingBridgeDomain_props (hcl_sub hp.2)).2.2 (p.1 r.2))
    exact h1.mul h2
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hamp_cont_K
  let M_amp : ℝ := max M₀ 0
  have hM_amp_nn : 0 ≤ M_amp := le_max_right _ _
  let vol_cube : ℝ := ((volume : Measure (Fin n → ℝ)).real (angleCube n))
  let C_lat : ℝ := ((n.factorial : ℝ)⁻¹) * (M_amp * vol_cube)
  have hC_lat_nn : 0 ≤ C_lat := mul_nonneg (by positivity) (mul_nonneg hM_amp_nn ENNReal.toReal_nonneg)
  have hsqrt_lt1 : Real.sqrt ρ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ_pos.le hρ_lt1
  have hsum_1d : Summable (fun k : ℤ => (Real.sqrt ρ) ^ k.natAbs) :=
    int_summable_real_of_geom (Real.sqrt_nonneg _) hsqrt_lt1
  have hmaj_sum : Summable (fun q : ℤ × ℤ =>
      C_lat * (Real.sqrt ρ) ^ q.1.natAbs * (Real.sqrt ρ) ^ q.2.natAbs) := by
    have hp := Summable.mul_of_nonneg hsum_1d hsum_1d
      (fun _ => pow_nonneg (Real.sqrt_nonneg _) _)
      (fun _ => pow_nonneg (Real.sqrt_nonneg _) _)
    simpa only [mul_assoc] using hp.mul_left C_lat
  have hdiff_ball : DifferentiableOn ℂ
      (fun s : ℂ => ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n q s) (Metric.ball s₀ r₀) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hmaj_sum hterm_diff Metric.isOpen_ball ?_
    intro q s hs_ball
    have hs_cl : s ∈ Metric.closedBall s₀ r₀ := Metric.ball_subset_closedBall hs_ball
    have hs_br : s ∈ isingBridgeDomain := hcl_sub hs_cl
    have hs_lt1 : ‖s‖ < 1 := (isingBridgeDomain_props hs_br).1
    have hs_le_ρ : ‖s‖ ≤ ρ := hnorm_le_ρ s hs_cl
    unfold isingLatticeSiteIntegral isingPhysicalSiteIntegral isingSiteIntegralOnContour
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hint_bd : ‖∫ w : Fin n → ℝ in angleCube n,
        isingSiteAmp n (fun t => (t : ℂ)) (fun _ => (1 : ℂ)) w s *
          ∏ j : Fin n, Complex.exp (-((canonicalLatN q : ℕ) : ℂ) * isingDisp s (w j : ℂ) +
            Complex.I * (canonicalLatM q : ℂ) * (w j : ℂ))‖ ≤
        (M_amp * ρ ^ (canonicalLatN q)) * vol_cube := by
      refine norm_setIntegral_le_of_norm_le_const
        ((isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top) fun w hw => ?_
      rw [norm_mul, norm_prod]
      have hprod_le : (∏ j : Fin n,
          ‖Complex.exp (-((canonicalLatN q : ℕ) : ℂ) * isingDisp s (w j : ℂ) +
            Complex.I * (canonicalLatM q : ℂ) * (w j : ℂ))‖) ≤
          ∏ _j : Fin n, ρ ^ (canonicalLatN q) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        rw [Complex.exp_add, norm_mul]
        have hosc : ‖Complex.exp (Complex.I * (canonicalLatM q : ℂ) * (w j : ℂ))‖ = 1 := by
          rw [show Complex.I * (canonicalLatM q : ℂ) * (w j : ℂ) =
              (((canonicalLatM q : ℝ) * w j : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        have hpow_g : Complex.exp (-((canonicalLatN q : ℕ) : ℂ) * isingDisp s (w j : ℂ)) =
            (Complex.exp (-isingDisp s (w j : ℂ))) ^ (canonicalLatN q) := by
          rw [← Complex.exp_nat_mul]; congr 1; ring
        rw [hosc, mul_one, hpow_g, norm_pow,
          exp_neg_isingDisp_eq_isingDiskY_on_isingBridgeDomain hs_br (w j)]
        have hy_le_ρ : ‖isingDiskY (Real.cos (w j)) s‖ ≤ ρ :=
          (norm_isingDiskY_le_norm (Real.abs_cos_le_one (w j)) hs_lt1).trans hs_le_ρ
        exact pow_le_pow_left₀ (norm_nonneg _) hy_le_ρ _
      have hpow_n : (∏ _j : Fin n, ρ ^ (canonicalLatN q)) ≤ ρ ^ (canonicalLatN q) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        exact pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (Nat.le_mul_of_pos_right _ hn)
      exact mul_le_mul ((hM₀ (w, s) ⟨hw, hs_cl⟩).trans (le_max_left _ _))
        (hprod_le.trans hpow_n) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM_amp_nn
    have hrad_pow : ρ ^ (canonicalLatN q) ≤
        (Real.sqrt ρ) ^ q.1.natAbs * (Real.sqrt ρ) ^ q.2.natAbs := by
      have hsq_ρ : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
      conv_lhs => rw [← hsq_ρ]
      rw [← pow_mul, ← pow_add]
      have hle_exp : q.1.natAbs + q.2.natAbs ≤ 2 * canonicalLatN q := by
        unfold canonicalLatN latticeRadius; omega
      exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsqrt_lt1.le hle_exp
    have h1 : ((n.factorial : ℝ)⁻¹) *
        ‖∫ w : Fin n → ℝ in angleCube n,
          isingSiteAmp n (fun t => (t : ℂ)) (fun _ => (1 : ℂ)) w s *
            ∏ j : Fin n, Complex.exp (-((canonicalLatN q : ℕ) : ℂ) * isingDisp s (w j : ℂ) +
              Complex.I * (canonicalLatM q : ℂ) * (w j : ℂ))‖ ≤
        C_lat * ρ ^ (canonicalLatN q) := by
      dsimp only [C_lat]
      have := mul_le_mul_of_nonneg_left hint_bd (by positivity : 0 ≤ ((n.factorial : ℝ)⁻¹))
      linarith only [this]
    refine h1.trans ?_
    conv_rhs => rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hrad_pow hC_lat_nn
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds s₀ hr₀_pos)).differentiableWithinAt

/-- **Unconditional Upper-Disk Constrained-Sector = Lattice-Site Sum Theorem (`Interface 3 CLOSED`):**
For EVERY `n ≥ 1` and EVERY `s` in the open upper half-disk `{‖s‖ < 1 ∧ 0 < s.im}` (covering BOTH
Q1 and Q2!), `isingConstrainedSectorIntegral n s` equals
`isingPrefactorAt s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n q s`. -/
public theorem isingConstrainedSectorIntegral_eq_lattice_sum
    {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs1 : ‖s‖ < 1) (him : 0 < s.im) :
    isingConstrainedSectorIntegral n s =
      isingPrefactorAt s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n q s := by
  have hLHS_an : AnalyticOnNhd ℂ (isingDiskSectorIntegral n) isingBridgeDomain :=
    ((differentiableOn_isingDiskSectorIntegral hn).mono
      (fun z hz => mem_ball_zero_iff.mpr (isingBridgeDomain_props hz).1)).analyticOnNhd
      isOpen_isingBridgeDomain
  have hRHS_an : AnalyticOnNhd ℂ
      (fun z : ℂ => isingPrefactorAt z * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n q z)
      isingBridgeDomain :=
    (differentiableOn_latticeSiteSum_isingBridgeDomain hn).analyticOnNhd isOpen_isingBridgeDomain
  let z₀ : ℂ := ((1 / 4 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ isingBridgeDomain :=
    Or.inr (Metric.mem_ball_self (by norm_num))
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] z₀,
      isingDiskSectorIntegral n z =
        isingPrefactorAt z * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n q z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, hz₀_V, hV_sub⟩ := hU
    obtain ⟨ε, hε_pos, hball_V⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀_V
    let δ : ℝ := min (ε / 2) (1 / 8)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by norm_num)
    let x : ℝ := 1 / 4 + δ
    have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := by
      have hle : δ ≤ 1 / 8 := min_le_right _ _
      dsimp only [x]; constructor <;> linarith only [hδ_pos, hle]
    refine ⟨(x : ℂ), hV_sub ⟨hball_V ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have : (x : ℂ) - z₀ = (δ : ℂ) := by dsimp only [x, z₀]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
    · rw [Set.mem_compl_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      dsimp only [x, z₀] at hre; simp at hre
      linarith only [hre, hδ_pos]
    · have h1 := isingDiskSectorIntegral_eq_isingConstrainedSectorIntegral hn
        (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_Ioo.1]; exact hx_Ioo.2)
        (Or.inr ⟨by simp [hx_Ioo.1], by simp⟩)
      rw [h1]
      exact isingConstrainedSectorIntegral_eq_lattice_sum_of_Ioo hn hx_Ioo
  have heq_bridge := hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an
    isPreconnected_isingBridgeDomain hz₀_mem hfreq (Or.inl ⟨hs1, him⟩)
  rwa [isingDiskSectorIntegral_eq_isingConstrainedSectorIntegral hn hs1 (Or.inl him)] at heq_bridge

/-- **100% ZERO-HYPOTHESIS TIER-L1 2D ISING SUSCEPTIBILITY CAPSTONE:**
Takes **ZERO** hypotheses! Directly from the concrete global open-disk Wu–McCoy–Tracy–Barouch
susceptibility `isingSusceptibilityX` on `Metric.ball (0 : ℂ) 1`, proves unconditionally:
- **(I)** Complete Unit-Circle Natural Boundary (`‖ζ‖ = 1`, all 4 quadrants + `±1, ±i`);
- **(II.a)** Schwarz Real-Symmetry `isingSusceptibilityX (star s) = star (isingSusceptibilityX s)` on `Metric.ball 0 1`;
- **(II.b)** Cyclotomic odd-sector cosine non-collision for all primes `p` and odd `n < p`;
- **(II.c)** Exact non-zero order-`(p^2 - 1)/2` prime-sector radial blowup across BOTH Q1 `(0, π/2)` and Q2 `(π/2, π)`;
- **(III.a)** Differential transcendence of `isingSusceptibilityX` over `ℂ[s]` on `Metric.ball 0 1`;
- **(III.b)** Universal differential transcendence of `isingSusceptibilityX` over `ℂ(s)` and ALL D-algebraic germs `F_DA(D)` on every nonempty open preconnected `D ⊆ Metric.ball 0 1`;
- **(IV)** Physical inverse-temperature susceptibility `χ_+(β) = β * isingSusceptibilityX (sinh(2 J β))` real-analyticity and differential transcendence over `ℂ[β]`, `ℂ(β)`, and `F_DA(0, β_c)` for every `J > 0`. -/
public theorem isingSusceptibilityX_zero_hypothesis_natural_boundary_and_fda_dtrans :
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
        ¬ SatisfiesAnalyticADEOn (Ioo Iβ.lo Iβ.hi) χ_plus) :=
  isingSusceptibilityX_full_circle_natural_boundary_and_fda_dtrans
    (fun _ hn _ hs1 him _ => isingConstrainedSectorIntegral_eq_lattice_sum hn.pos hs1 him)

end IsingEndToEnd.SiteSumBridge

end


