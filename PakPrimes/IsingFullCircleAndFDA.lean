module

public import PakPrimes.IsingFullUnconditional
public import PakPrimes.StokesSpectralAlgebra
import Mathlib.Tactic

/-! # Full Unit-Circle Natural Boundary, Universal `F_DA` Differential Transcendence & `χ_+(β)` Transfer

Standalone upgrade module on top of `PakPrimes.IsingFullUnconditional` and
`PakPrimes.StokesSpectralAlgebra` (zero `sorry`, zero custom axioms, zero `native_decide`,
zero `@[extern]`), upgrading `ising_susceptibility_natural_boundary_and_dtrans_unconditional` from
the open first-quadrant arc + `ℂ[s]` to:

1. **Universal `F_DA(D)` Differential Transcendence & `χ_+(β)` Temperature Transfer (Section 1):**
   - Constructs the char-0 differential field `MeroField D := FractionRing (HoloRing D)` of
     meromorphic quotients of holomorphic functions on ANY nonempty open preconnected domain
     `D : OpenConnDomain` (in particular `Metric.ball 0 1` or any neighborhood of `(0, 1)`),
     together with its differentially-algebraically closed subfield
     `dAlgField D = dAlgSubfield (ratFuncField D) (MeroField D)`.
   - Lifts nonlinear differential transcendence over `ℂ[s]` unconditionally to differential
     transcendence over **ALL** D-algebraic meromorphic functions `F_DA(D)` via
     `StokesSpectralAlgebra.isDAlgOver_dAlgSubfield_iff`.
   - Constructs the real-analytic meromorphic differential field `IntervalMero I` on `(0, β_c)`
     (`β_c = log(1 + √2) / (2 J) = arsinh(1) / (2 J)`) and proves unconditionally that the physical
     inverse-temperature susceptibility `χ_+(β) = β * X(sinh(2 J β))` is differentially
     transcendental over `ℂ[β]`, `ℂ(β)`, and ALL D-algebraic functions `F_DA(β)` via the
     transcendence-degree tower on `s'(β)^2 = 4 J^2 (1 + s(β)^2)`.
2. **Schwarz Real-Symmetry Reflection & Complex-Conjugation Calculus (Section 2):**
   - Proves exact iterated-derivative conjugation laws for `z ↦ star (f (star z))` and
     `z ↦ star (f (-star z))`, derives `X (star s) = star (X s)` on `Metric.ball 0 1` from
     real-valuedness on `(0, 1)`, and transfers natural-boundary obstruction across the real axis
     (`Q1 → Q4` and `Q2 → Q3`).
3. **Second-Quadrant Dispersion Branch, Exact `ζ ↦ -star ζ` Symmetry & Q2 Bridge 1 (Section 3)**
4. **Second-Quadrant Bridge 3 (Lower Odd Sectors `1 ≤ n < p` Holomorphic at `ζ ∈ Q2`, Section 4)**
5. **Second-Quadrant Bridge 2 (Prime-Sector Order-`(p^2 - 1)/2` Blowup at `ζ ∈ Q2`, Section 5)**
6. **Unified Full Unit-Circle & `F_DA` Capstone Theorem + Concrete Witnesses (Section 6)**
-/

set_option warningAsError true
set_option maxHeartbeats 1600000

public section

namespace IsingEndToEnd.FullCircleAndFDA

open scoped BigOperators Matrix ComplexOrder Interval Topology Differential
open Complex Real Matrix Filter MeasureTheory Set IsingProp21 IsingEndToEnd
  IsingEndToEnd.Bridges IsingEndToEnd.FullUnconditional PakPrimes.StokesSpectralAlgebra
open Algebra (trdeg)

/-! ## Section 1: Universal `F_DA` Differential Transcendence & `χ_+(β)` Transfer -/

section MeromorphicDomainField

/-- Local transparent `Differential ℂ` with identically zero derivation. -/
@[expose, instance_reducible]
def constComplexDiff : Differential ℂ where
  deriv := 0

lemma constComplexDiff_apply (c : ℂ) : constComplexDiff.deriv c = 0 := rfl

/-- Local transparent constructor for `Differential R` from an additive Leibniz map. -/
@[expose, instance_reducible]
def mkDiffLocal {R : Type*} [CommRing R] (f : R →+ R)
    (hleib : ∀ a b, f (a * b) = a * f b + b * f a) : Differential R where
  deriv := Derivation.mk' f.toIntLinearMap fun a b => by
    simpa [smul_eq_mul] using hleib a b

lemma mkDiffLocal_apply {R : Type*} [CommRing R] (f : R →+ R)
    (hleib : ∀ a b, f (a * b) = a * f b + b * f a) (x : R) :
    (mkDiffLocal f hleib).deriv x = f x := rfl

/-- Bundled nonempty open preconnected complex domain `D ⊆ ℂ` (e.g. `Metric.ball 0 1` or any
connected open neighborhood of `(0, 1)`). -/
@[ext]
structure OpenConnDomain where
  carrier : Set ℂ
  isOpen' : IsOpen carrier
  isPreconnected' : IsPreconnected carrier
  nonempty' : carrier.Nonempty

/-- Subalgebra of functions `D.carrier → ℂ` extending to holomorphic functions on `D.carrier`. -/
@[expose] noncomputable def holoSubalgebra (D : OpenConnDomain) : Subalgebra ℂ (D.carrier → ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D.carrier ∧ ∀ z : D.carrier, f z.1 = g z}
  zero_mem' := ⟨fun _ => 0, differentiableOn_const 0, fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1, differentiableOn_const 1, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨fa, hfa, ha⟩ ⟨fb, hfb, hb⟩
    exact ⟨fun z => fa z + fb z, hfa.add hfb, fun z => by simp [ha z, hb z]⟩
  mul_mem' := by
    rintro _ _ ⟨fa, hfa, ha⟩ ⟨fb, hfb, hb⟩
    exact ⟨fun z => fa z * fb z, hfa.mul hfb, fun z => by simp [ha z, hb z]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, differentiableOn_const c, fun _ => rfl⟩

/-- Ring of holomorphic functions on an `OpenConnDomain`. -/
noncomputable abbrev HoloRing (D : OpenConnDomain) := holoSubalgebra D

namespace HoloRing

variable {D : OpenConnDomain}

/-- Construct an element of `HoloRing D` from a function holomorphic on `D.carrier`. -/
@[expose] noncomputable def ofHolo (D : OpenConnDomain) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f D.carrier) : HoloRing D :=
  ⟨fun z => f z.1, f, hf, fun _ => rfl⟩

@[simp] lemma ofHolo_apply (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f D.carrier) (z : D.carrier) :
    (ofHolo D f hf).1 z = f z.1 := rfl

lemma ext_val {a b : HoloRing D} (h : ∀ z : D.carrier, a.1 z = b.1 z) : a = b :=
  Subtype.ext (funext h)

instance (D : OpenConnDomain) : Nontrivial (HoloRing D) :=
  ⟨⟨0, 1, fun h => by
    obtain ⟨z₀, hz₀⟩ := D.nonempty'
    have hv := congrArg (fun a : HoloRing D => a.1 ⟨z₀, hz₀⟩) h
    simp at hv⟩⟩

instance (D : OpenConnDomain) : NoZeroDivisors (HoloRing D) :=
  ⟨fun {a b} hab => by
    obtain ⟨fa, hfa, hfa_val⟩ := a.2
    obtain ⟨fb, hfb, hfb_val⟩ := b.2
    have hmul : ∀ z ∈ D.carrier, fa z * fb z = 0 := by
      intro z hz
      rw [hfa_val ⟨z, hz⟩, hfb_val ⟨z, hz⟩]
      exact congrArg (fun u : HoloRing D => u.1 ⟨z, hz⟩) hab
    have han_a : AnalyticOnNhd ℂ fa D.carrier := hfa.analyticOnNhd D.isOpen'
    have han_b : AnalyticOnNhd ℂ fb D.carrier := hfb.analyticOnNhd D.isOpen'
    rcases han_a.eq_zero_or_eq_zero_of_mul_eq_zero han_b hmul D.isPreconnected' with ha0 | hb0
    · left; exact ext_val fun ⟨z, hz⟩ => by rw [← hfa_val ⟨z, hz⟩, ha0 z hz]; rfl
    · right; exact ext_val fun ⟨z, hz⟩ => by rw [← hfb_val ⟨z, hz⟩, hb0 z hz]; rfl⟩

instance (D : OpenConnDomain) : IsDomain (HoloRing D) := NoZeroDivisors.to_isDomain _

instance (D : OpenConnDomain) : CharZero (HoloRing D) :=
  charZero_of_injective_algebraMap (R := ℂ) fun c₁ c₂ h => by
    obtain ⟨z₀, hz₀⟩ := D.nonempty'
    have hv := congrArg (fun a : HoloRing D => a.1 ⟨z₀, hz₀⟩) h
    simpa using hv

lemma differentiableOn_deriv_of_isOpen {U : Set ℂ} (hU_open : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (deriv f) U :=
  (hf.analyticOnNhd hU_open).deriv.differentiableOn

lemma differentiableOn_iteratedDeriv_of_isOpen' {U : Set ℂ} (hU_open : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (n : ℕ) : DifferentiableOn ℂ (iteratedDeriv n f) U := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact differentiableOn_deriv_of_isOpen hU_open ih

/-- Complex derivation `d/dz` on `HoloRing D`. -/
noncomputable def holoDerivFun (a : HoloRing D) : HoloRing D :=
  ofHolo D (deriv (Classical.choose a.2))
    (differentiableOn_deriv_of_isOpen D.isOpen' (Classical.choose_spec a.2).1)

lemma holoDerivFun_ofHolo (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f D.carrier) :
    holoDerivFun (ofHolo D f hf) = ofHolo D (deriv f) (differentiableOn_deriv_of_isOpen D.isOpen' hf) := by
  apply ext_val
  rintro ⟨z, hz⟩
  simp only [holoDerivFun, ofHolo_apply]
  let g := Classical.choose (ofHolo D f hf).2
  have hg_val := (Classical.choose_spec (ofHolo D f hf).2).2
  have heq : g =ᶠ[𝓝 z] f := by
    filter_upwards [D.isOpen'.mem_nhds hz] with w hw
    exact hg_val ⟨w, hw⟩
  exact heq.deriv_eq

private noncomputable def holoDerivAddHom (D : OpenConnDomain) : HoloRing D →+ HoloRing D where
  toFun := holoDerivFun
  map_zero' := by
    have h0 : (0 : HoloRing D) = ofHolo D (fun _ => 0) (differentiableOn_const 0) := rfl
    rw [h0, holoDerivFun_ofHolo]
    exact ext_val fun ⟨z, _⟩ => by simp
  map_add' := fun a b => by
    obtain ⟨fa, hfa, hfa_val⟩ := a.2
    obtain ⟨fb, hfb, hfb_val⟩ := b.2
    have ha : a = ofHolo D fa hfa := ext_val fun z => (hfa_val z).symm
    have hb : b = ofHolo D fb hfb := ext_val fun z => (hfb_val z).symm
    have hab : a + b = ofHolo D (fun t => fa t + fb t) (hfa.add hfb) :=
      ext_val fun z => by change a.1 z + b.1 z = fa z.1 + fb z.1; rw [hfa_val z, hfb_val z]
    rw [hab, ha, hb, holoDerivFun_ofHolo, holoDerivFun_ofHolo, holoDerivFun_ofHolo]
    refine ext_val fun ⟨z, hz⟩ => ?_
    change deriv (fun t => fa t + fb t) z = deriv fa z + deriv fb z
    exact deriv_add (hfa.differentiableAt (D.isOpen'.mem_nhds hz))
      (hfb.differentiableAt (D.isOpen'.mem_nhds hz))

/-- Canonical `Differential` structure `d/dz` on `HoloRing D`. -/
@[instance_reducible]
noncomputable def instDifferential (D : OpenConnDomain) : Differential (HoloRing D) :=
  mkDiffLocal (holoDerivAddHom D) fun a b => by
    change holoDerivFun (a * b) = a * holoDerivFun b + b * holoDerivFun a
    obtain ⟨fa, hfa, hfa_val⟩ := a.2
    obtain ⟨fb, hfb, hfb_val⟩ := b.2
    have ha : a = ofHolo D fa hfa := ext_val fun z => (hfa_val z).symm
    have hb : b = ofHolo D fb hfb := ext_val fun z => (hfb_val z).symm
    have hab : a * b = ofHolo D (fun t => fa t * fb t) (hfa.mul hfb) :=
      ext_val fun z => by change a.1 z * b.1 z = fa z.1 * fb z.1; rw [hfa_val z, hfb_val z]
    rw [hab, ha, hb, holoDerivFun_ofHolo, holoDerivFun_ofHolo, holoDerivFun_ofHolo]
    refine ext_val fun ⟨z, hz⟩ => ?_
    change deriv (fun t => fa t * fb t) z = fa z * deriv fb z + fb z * deriv fa z
    rw [deriv_fun_mul (hfa.differentiableAt (D.isOpen'.mem_nhds hz))
      (hfb.differentiableAt (D.isOpen'.mem_nhds hz))]
    ring

lemma deriv_ofHolo (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f D.carrier) :
    letI := instDifferential D
    (ofHolo D f hf)′ = ofHolo D (deriv f) (differentiableOn_deriv_of_isOpen D.isOpen' hf) :=
  (mkDiffLocal_apply (holoDerivAddHom D) _ _).trans (holoDerivFun_ofHolo f hf)

lemma diffJet_ofHolo (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f D.carrier) (n : ℕ) :
    letI := instDifferential D
    diffJet (ofHolo D f hf) n =
      ofHolo D (iteratedDeriv n f) (differentiableOn_iteratedDeriv_of_isOpen' D.isOpen' hf n) := by
  let _ := instDifferential D
  induction n with
  | zero => exact ext_val fun ⟨z, _⟩ => by simp
  | succ n ih =>
    rw [diffJet_succ, ih, deriv_ofHolo]
    exact ext_val fun ⟨z, _⟩ => by simp [iteratedDeriv_succ]

lemma deriv_algebraMap (c : ℂ) :
    letI := instDifferential D
    (algebraMap ℂ (HoloRing D) c)′ = 0 := by
  let _ := instDifferential D
  have hc : algebraMap ℂ (HoloRing D) c = ofHolo D (fun _ => c) (differentiableOn_const c) := rfl
  rw [hc, deriv_ofHolo]
  exact ext_val fun ⟨z, _⟩ => by simp

/-- The coordinate function `z ↦ z` inside `HoloRing D`. -/
@[expose] noncomputable def coord (D : OpenConnDomain) : HoloRing D :=
  ofHolo D id differentiableOn_id

lemma deriv_coord (D : OpenConnDomain) :
    letI := instDifferential D
    (coord D)′ = 1 := by
  let _ := instDifferential D
  rw [coord, deriv_ofHolo]
  refine ext_val fun ⟨z, _⟩ => ?_
  change deriv id z = 1
  simp

end HoloRing

/-- Meromorphic field `MeroField D := FractionRing (HoloRing D)` on an `OpenConnDomain`. -/
noncomputable abbrev MeroField (D : OpenConnDomain) := FractionRing (HoloRing D)

/-- Canonical `Differential` structure `d/ds` on `MeroField D`. -/
@[instance_reducible]
noncomputable def meroFieldDifferential (D : OpenConnDomain) : Differential (MeroField D) :=
  letI := HoloRing.instDifferential D
  fracFieldDifferential (HoloRing D) (MeroField D)

/-- Embed a holomorphic function `f` on `D.carrier` into `MeroField D`. -/
@[expose] noncomputable def toMeroField (D : OpenConnDomain) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f D.carrier) : MeroField D :=
  algebraMap (HoloRing D) (MeroField D) (HoloRing.ofHolo D f hf)

/-- Coordinate `s` inside `MeroField D`. -/
@[expose] noncomputable def meroCoord (D : OpenConnDomain) : MeroField D :=
  algebraMap (HoloRing D) (MeroField D) (HoloRing.coord D)

/-- Rational function subfield `ℂ(s)` inside `MeroField D`. -/
@[expose] noncomputable def ratFuncField (D : OpenConnDomain) : IntermediateField ℂ (MeroField D) :=
  IntermediateField.adjoin ℂ ({meroCoord D} : Set (MeroField D))

lemma meroCoord_deriv (D : OpenConnDomain) :
    letI := meroFieldDifferential D
    (meroCoord D)′ = 1 := by
  let _ := HoloRing.instDifferential D
  let _ := meroFieldDifferential D
  have hDA : DifferentialAlgebra (HoloRing D) (MeroField D) :=
    fracFieldDifferentialAlgebra (HoloRing D) (MeroField D)
  rw [meroCoord, DifferentialAlgebra.deriv_algebraMap, HoloRing.deriv_coord D, RingHom.map_one]

lemma mero_deriv_algebraMap_complex (D : OpenConnDomain) (c : ℂ) :
    letI := meroFieldDifferential D
    (algebraMap ℂ (MeroField D) c)′ = 0 := by
  let _ := HoloRing.instDifferential D
  let _ := meroFieldDifferential D
  have hDA : DifferentialAlgebra (HoloRing D) (MeroField D) :=
    fracFieldDifferentialAlgebra (HoloRing D) (MeroField D)
  rw [IsScalarTower.algebraMap_apply ℂ (HoloRing D) (MeroField D),
    DifferentialAlgebra.deriv_algebraMap, HoloRing.deriv_algebraMap, RingHom.map_zero]

lemma ratFuncField_isDiffClosed (D : OpenConnDomain) :
    letI := meroFieldDifferential D
    IsDiffClosed (ratFuncField D) := by
  let _ := meroFieldDifferential D
  let _ := constComplexDiff
  have hDA : DifferentialAlgebra ℂ (MeroField D) :=
    ⟨fun c => by rw [mero_deriv_algebraMap_complex D c, constComplexDiff_apply, map_zero]⟩
  refine isDiffClosed_adjoin fun y hy => ?_
  rw [Set.mem_singleton_iff] at hy
  rw [hy, meroCoord_deriv D]
  exact (ratFuncField D).one_mem

/-- The universal subfield `F_DA(D)` of all meromorphic D-algebraic functions over `ℂ(s)` on `D`. -/
@[expose] noncomputable def dAlgField (D : OpenConnDomain) :
    IntermediateField (ratFuncField D) (MeroField D) :=
  letI := meroFieldDifferential D
  letI := constComplexDiff
  letI : DifferentialAlgebra ℂ (MeroField D) :=
    ⟨fun c => by rw [mero_deriv_algebraMap_complex D c, constComplexDiff_apply, map_zero]⟩
  letI : Differential (ratFuncField D) := diffClosedDifferential _ (ratFuncField_isDiffClosed D)
  letI : DifferentialAlgebra (ratFuncField D) (MeroField D) :=
    (diffClosedDifferentialAlgebra _ (ratFuncField_isDiffClosed D)).2
  letI : CharZero (ratFuncField D) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (ratFuncField D)).injective
  dAlgSubfield (ratFuncField D) (MeroField D)

private lemma meroCoord_transcendental (D : OpenConnDomain) :
    Function.Injective (Polynomial.aeval (meroCoord D) : Polynomial ℂ →ₐ[ℂ] MeroField D) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hinj : Function.Injective (algebraMap (HoloRing D) (MeroField D)) :=
    IsFractionRing.injective (HoloRing D) (MeroField D)
  have hpR : Polynomial.aeval (HoloRing.coord D) p = 0 := by
    apply hinj
    rw [RingHom.map_zero]
    have hcomp : algebraMap (HoloRing D) (MeroField D) (Polynomial.aeval (HoloRing.coord D) p) =
        Polynomial.aeval (meroCoord D) p := by
      change ((IsScalarTower.toAlgHom ℂ (HoloRing D) (MeroField D)).comp
        (Polynomial.aeval (HoloRing.coord D))) p = Polynomial.aeval (meroCoord D) p
      congr 1; ext; simp [meroCoord]
    exact hcomp.trans hp
  have hval : ∀ z ∈ D.carrier, Polynomial.eval z p = 0 := by
    intro z hz
    have h1 := congrArg (fun a : HoloRing D => a.1 ⟨z, hz⟩) hpR
    have h2 : ∀ q : Polynomial ℂ,
        (Polynomial.aeval (HoloRing.coord D) q).1 ⟨z, hz⟩ = Polynomial.eval z q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [map_add, Polynomial.eval_add]; exact congrArg₂ (· + ·) hq₁ hq₂
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
        have hpow : ∀ n : ℕ, ((HoloRing.coord D) ^ n).1 ⟨z, hz⟩ = z ^ n := fun n => by
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [pow_succ, pow_succ]
            change ((HoloRing.coord D) ^ n).1 ⟨z, hz⟩ * (HoloRing.coord D).1 ⟨z, hz⟩ = _
            rw [ihn]; rfl
        change c * ((HoloRing.coord D) ^ k).1 ⟨z, hz⟩ = c * z ^ k
        rw [hpow k]
    rw [h2 p] at h1; exact h1
  by_contra hp0
  obtain ⟨z₀, hz₀⟩ := D.nonempty'
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp D.isOpen' z₀ hz₀
  let n : ℕ := p.natDegree + 1
  let pts : Fin n → ℂ := fun k => z₀ + (((r / ((k.val : ℝ) + 2)) : ℝ) : ℂ)
  have hpts_U : ∀ k : Fin n, pts k ∈ D.carrier := fun k => hr_sub (by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [pts, add_sub_cancel_left, Complex.norm_real]
    have hpos : 0 < r / ((k.val : ℝ) + 2) := by positivity
    rw [Real.norm_of_nonneg hpos.le, div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k.val])
  have hpts_inj : Function.Injective pts := by
    intro k₁ k₂ h
    have h1 : (((r / ((k₁.val : ℝ) + 2)) : ℝ) : ℂ) = (((r / ((k₂.val : ℝ) + 2)) : ℝ) : ℂ) := by
      simpa [pts] using h
    have h2 : r / ((k₁.val : ℝ) + 2) = r / ((k₂.val : ℝ) + 2) := Complex.ofReal_injective h1
    have hd1 : (0 : ℝ) < (k₁.val : ℝ) + 2 := by positivity
    have hd2 : (0 : ℝ) < (k₂.val : ℝ) + 2 := by positivity
    have h3 : (k₁.val : ℝ) + 2 = (k₂.val : ℝ) + 2 := by
      field_simp [hd1.ne', hd2.ne'] at h2
      nlinarith [hr_pos]
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  have hcard : n ≤ p.roots.card := by
    have hsub : (Finset.univ.image pts).val ≤ p.roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
      exact (Polynomial.mem_roots hp0).mpr (hval (pts k) (hpts_U k))
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = (Finset.univ.image pts).card := (Finset.card_image_of_injective _ hpts_inj).symm
      _ ≤ p.roots.card := Multiset.card_le_card hsub
  have hbound : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- **Identity-Theorem + Denominator-Clearing Lift (`dTrans_over_ratFuncField_of_no_disk_ADE`):**
If `X` is holomorphic on `Metric.ball 0 1` and satisfies no nonzero polynomial ADE over `ℂ[s]`
on `Metric.ball 0 1`, then for EVERY `D : OpenConnDomain` with `D.carrier ⊆ Metric.ball 0 1`,
`toMeroField D X (hX_disk.mono hD_sub)` is `D`-transcendental over `ℂ(s) = ratFuncField D`. -/
public theorem dTrans_over_ratFuncField_of_no_disk_ADE
    {X : ℂ → ℂ} (hX_disk : DifferentiableOn ℂ X (Metric.ball (0 : ℂ) 1))
    (hno_ade : ∀ P : MvPolynomial (Option ℕ) ℂ, P ≠ 0 →
      ¬ ∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s P = 0)
    (D : OpenConnDomain) (hD_sub : D.carrier ⊆ Metric.ball (0 : ℂ) 1) :
    letI := meroFieldDifferential D
    IsDTransOver (ratFuncField D) (toMeroField D X (hX_disk.mono hD_sub)) := by
  classical
  let _ := HoloRing.instDifferential D
  let _ := meroFieldDifferential D
  have hDA : DifferentialAlgebra (HoloRing D) (MeroField D) :=
    fracFieldDifferentialAlgebra (HoloRing D) (MeroField D)
  rintro ⟨r, P, hP0, hPval⟩
  have hrat : ∀ z ∈ ratFuncField D, ∃ a b : Polynomial ℂ, b ≠ 0 ∧
      z = Polynomial.aeval (meroCoord D) a / Polynomial.aeval (meroCoord D) b := by
    let M : IntermediateField ℂ (MeroField D) := {
      carrier := {x | ∃ a b : Polynomial ℂ, b ≠ 0 ∧
        x = Polynomial.aeval (meroCoord D) a / Polynomial.aeval (meroCoord D) b}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        have hb₁0 : Polynomial.aeval (meroCoord D) b₁ ≠ 0 :=
          fun h => hb₁ (meroCoord_transcendental D (by simpa using h))
        have hb₂0 : Polynomial.aeval (meroCoord D) b₂ ≠ 0 :=
          fun h => hb₂ (meroCoord_transcendental D (by simpa using h))
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [map_add, map_mul]; field_simp [hb₁0, hb₂0]
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [map_mul]; ring
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : a = 0
        · subst ha; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨b, a, ha, by simp [inv_div]⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩
    }
    have hle : ratFuncField D ≤ M := by
      rw [ratFuncField, IntermediateField.adjoin_le_iff]
      rintro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]
      exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
    exact fun z hz => hle hz
  choose a b hb hab using fun m : Fin (r + 1) →₀ ℕ => hrat (P.coeff m).1 (P.coeff m).2
  let Den : Polynomial ℂ := ∏ m ∈ P.support, b m
  let Q : MvPolynomial (Option ℕ) ℂ :=
    ∑ m ∈ P.support,
      (Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ))
        (a m * ∏ k ∈ P.support.erase m, b k)) *
      MvPolynomial.monomial (m.mapDomain (fun i : Fin (r + 1) => some i.val)) (1 : ℂ)
  have hQ0 : Q ≠ 0 := by
    have hex : ∃ m ∈ P.support, True := by
      by_contra h; push Not at h; apply hP0; apply MvPolynomial.ext; intro m
      exact MvPolynomial.notMem_support_iff.mp (h m)
    obtain ⟨m₀, hm₀, _⟩ := hex
    have ham₀ : a m₀ ≠ 0 := by
      intro h0
      have hc := hab m₀
      rw [h0, map_zero, zero_div] at hc
      exact (MvPolynomial.mem_support_iff.mp hm₀) (Subtype.ext hc)
    let c₀ : Polynomial ℂ := a m₀ * ∏ k ∈ P.support.erase m₀, b k
    have hc₀ : c₀ ≠ 0 := mul_ne_zero ham₀ (Finset.prod_ne_zero_iff.mpr fun k _ => hb k)
    have hex_deg : ∃ d : ℕ, c₀.coeff d ≠ 0 := by
      by_contra h; push Not at h; apply hc₀; ext d; simpa using h d
    obtain ⟨d₀, hd₀⟩ := hex_deg
    intro hQz
    let mon : Option ℕ →₀ ℕ :=
      Finsupp.single (none : Option ℕ) d₀ + m₀.mapDomain (fun i : Fin (r + 1) => some i.val)
    have hcoeff_mon : Q.coeff mon = c₀.coeff d₀ := by
      simp only [Q, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m₀]
      · have hterm_coeff : ∀ (p : Polynomial ℂ) (m : Fin (r + 1) →₀ ℕ) (d : ℕ),
            ((Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ)) p) *
              MvPolynomial.monomial (m.mapDomain (fun j : Fin (r + 1) => some j.val)) (1 : ℂ)).coeff
              (Finsupp.single none d + m.mapDomain (fun j : Fin (r + 1) => some j.val)) = p.coeff d := by
          intro p m d
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ =>
            rw [map_add (Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ))), add_mul,
              AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, h₁, h₂]
          | monomial k c =>
            rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, MvPolynomial.algebraMap_eq,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
            by_cases hkd : k = d
            · subst hkd; simp
            · have hne : Finsupp.single (none : Option ℕ) k ≠ Finsupp.single none d := by
                intro h; have h0 := congrArg (fun f => f none) h; simp at h0; exact hkd h0
              simp [hkd, hne]
        exact hterm_coeff c₀ m₀ d₀
      · intro m _ hmm₀
        have hzero : ∀ (p : Polynomial ℂ),
            ((Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ)) p) *
              MvPolynomial.monomial (m.mapDomain (fun j : Fin (r + 1) => some j.val)) (1 : ℂ)).coeff
                mon = 0 := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ =>
            rw [map_add (Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ))), add_mul,
              AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero]
          | monomial k c =>
            rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
            have hne : Finsupp.single (none : Option ℕ) k +
                m.mapDomain (fun j : Fin (r + 1) => some j.val) ≠ mon := by
              intro h; apply hmm₀; ext i
              have hi := congrArg (fun f => f (some i.val)) h
              have hinj : Function.Injective (fun j : Fin (r + 1) => (some j.val : Option ℕ)) :=
                fun j₁ j₂ hj => Fin.ext (Option.some.inj hj)
              simpa [mon, Finsupp.single_apply, Finsupp.mapDomain_apply_of_injective hinj] using hi
            simp [hne]
        exact hzero _
      · intro h; exact absurd hm₀ h
    rw [hQz] at hcoeff_mon
    exact hd₀ (by simpa using hcoeff_mon.symm)
  have hjet : ∀ k : ℕ, diffJet (toMeroField D X (hX_disk.mono hD_sub)) k =
      toMeroField D (iteratedDeriv k X)
        (HoloRing.differentiableOn_iteratedDeriv_of_isOpen' D.isOpen' (hX_disk.mono hD_sub) k) := fun k => by
    rw [toMeroField, diffJet_algebraMap, HoloRing.diffJet_ofHolo]; rfl
  let valR : Option ℕ → HoloRing D := fun v => match v with
    | none => HoloRing.coord D
    | some k => HoloRing.ofHolo D (iteratedDeriv k X)
        (HoloRing.differentiableOn_iteratedDeriv_of_isOpen' D.isOpen' (hX_disk.mono hD_sub) k)
  let valM : Option ℕ → MeroField D := fun v => algebraMap (HoloRing D) (MeroField D) (valR v)
  have hQ_M : MvPolynomial.aeval valM Q = 0 := by
    have hterm : ∀ m ∈ P.support,
        MvPolynomial.aeval valM
          ((Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ))
              (a m * ∏ k ∈ P.support.erase m, b k)) *
            MvPolynomial.monomial (m.mapDomain (fun i : Fin (r + 1) => some i.val)) (1 : ℂ)) =
        Polynomial.aeval (meroCoord D) Den *
          ((P.coeff m : MeroField D) *
            m.prod fun i e => diffJet (toMeroField D X (hX_disk.mono hD_sub)) i.val ^ e) := by
      intro m hm
      rw [map_mul, MvPolynomial.aeval_monomial, map_one, one_mul]
      have hpoly : MvPolynomial.aeval valM
            (Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ))
              (a m * ∏ k ∈ P.support.erase m, b k)) =
          Polynomial.aeval (meroCoord D) (a m * ∏ k ∈ P.support.erase m, b k) := by
        change ((MvPolynomial.aeval valM).comp (Polynomial.aeval (MvPolynomial.X (R := ℂ) none))) _ = _
        congr 1; ext; simp [valM, valR, meroCoord]
      rw [hpoly]
      have hprod : ((m.mapDomain (fun i : Fin (r + 1) => some i.val)).prod fun v e => valM v ^ e) =
          m.prod fun i e => diffJet (toMeroField D X (hX_disk.mono hD_sub)) i.val ^ e := by
        rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        refine Finsupp.prod_congr fun i _ => ?_
        rw [hjet i.val]; rfl
      rw [hprod]
      have hD_split : Den = b m * ∏ k ∈ P.support.erase m, b k :=
        (Finset.mul_prod_erase P.support b hm).symm
      have hbm0 : Polynomial.aeval (meroCoord D) (b m) ≠ 0 :=
        fun h => hb m (meroCoord_transcendental D (by simpa using h))
      rw [hD_split, hab m, map_mul, map_mul]
      field_simp [hbm0]
    simp only [Q, map_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum : ∑ m ∈ P.support, (P.coeff m : MeroField D) *
          (m.prod fun i e => diffJet (toMeroField D X (hX_disk.mono hD_sub)) i.val ^ e) =
        MvPolynomial.aeval (fun i : Fin (r + 1) =>
          diffJet (toMeroField D X (hX_disk.mono hD_sub)) i.val) P := by
      conv_rhs => rw [P.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.aeval_monomial]; rfl
    rw [hsum, hPval, mul_zero]
  have hQ_R : MvPolynomial.aeval valR Q = 0 := by
    apply IsFractionRing.injective (HoloRing D) (MeroField D)
    rw [RingHom.map_zero]
    have hcomp : algebraMap (HoloRing D) (MeroField D) (MvPolynomial.aeval valR Q) =
        MvPolynomial.aeval valM Q := by
      change ((IsScalarTower.toAlgHom ℂ (HoloRing D) (MeroField D)).comp (MvPolynomial.aeval valR)) Q =
        MvPolynomial.aeval valM Q
      congr 1; ext v; simp [valM]
    exact hcomp.trans hQ_M
  have hQ_U : ∀ s ∈ D.carrier, evalJet X s Q = 0 := by
    intro s hs
    have heval : ∀ R : MvPolynomial (Option ℕ) ℂ,
        (MvPolynomial.aeval valR R).1 ⟨s, hs⟩ = evalJet X s R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c => simp [evalJet]
      | add R₁ R₂ h₁ h₂ =>
        rw [map_add, evalJet, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | mul_X R₁ v h₁ =>
        rw [map_mul, MvPolynomial.aeval_X, evalJet, map_mul, MvPolynomial.aeval_X]
        cases v with
        | none => exact congrArg₂ (· * ·) h₁ rfl
        | some k => exact congrArg₂ (· * ·) h₁ rfl
    have h0 := congrArg (fun a : HoloRing D => a.1 ⟨s, hs⟩) hQ_R
    rw [heval Q] at h0; exact h0
  have hQ_diff : DifferentiableOn ℂ (fun s => evalJet X s Q) (Metric.ball (0 : ℂ) 1) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [evalJet]
    | add R₁ R₂ h₁ h₂ =>
      have : (fun s => evalJet X s (R₁ + R₂)) = fun s => evalJet X s R₁ + evalJet X s R₂ := by
        ext s; simp [evalJet]
      rw [this]; exact h₁.add h₂
    | mul_X R₁ v h₁ =>
      have : (fun s => evalJet X s (R₁ * MvPolynomial.X v)) =
          fun s => evalJet X s R₁ * match v with | none => s | some k => iteratedDeriv k X s := by
        ext s; rw [evalJet, map_mul, MvPolynomial.aeval_X]; rfl
      rw [this]
      cases v with
      | none => exact h₁.mul differentiableOn_id
      | some k =>
        exact h₁.mul (HoloRing.differentiableOn_iteratedDeriv_of_isOpen' Metric.isOpen_ball hX_disk k)
  obtain ⟨z₀, hz₀⟩ := D.nonempty'
  have hev : (fun s => evalJet X s Q) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [D.isOpen'.mem_nhds hz₀] with z hz
    exact hQ_U z hz
  have hQ_ball : ∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s Q = 0 :=
    (hQ_diff.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected (hD_sub hz₀) hev
  exact hno_ade Q hQ0 hQ_ball

/-- **UNIVERSAL `F_DA` DIFFERENTIAL TRANSCENDENCE LIFT (`dTrans_over_dAlgField_of_no_disk_ADE`):**
Upgrades differential transcendence of `X` over `ℂ[s]` unconditionally to differential
transcendence over the ENTIRE differential field `F_DA(D) = dAlgField D` of ALL meromorphic
D-algebraic functions on ANY `D : OpenConnDomain` with `D.carrier ⊆ Metric.ball (0 : ℂ) 1`
(including `Metric.ball 0 1` AND any arbitrarily thin neighborhood of `(0, 1)`), via
`StokesSpectralAlgebra.isDAlgOver_dAlgSubfield_iff`! -/
public theorem dTrans_over_dAlgField_of_no_disk_ADE
    {X : ℂ → ℂ} (hX_disk : DifferentiableOn ℂ X (Metric.ball (0 : ℂ) 1))
    (hno_ade : ∀ P : MvPolynomial (Option ℕ) ℂ, P ≠ 0 →
      ¬ ∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s P = 0)
    (D : OpenConnDomain) (hD_sub : D.carrier ⊆ Metric.ball (0 : ℂ) 1) :
    letI := meroFieldDifferential D
    IsDTransOver (dAlgField D) (toMeroField D X (hX_disk.mono hD_sub)) := by
  let _ := meroFieldDifferential D
  let _ := constComplexDiff
  have hDA_C : DifferentialAlgebra ℂ (MeroField D) :=
    ⟨fun c => by rw [mero_deriv_algebraMap_complex D c, constComplexDiff_apply, map_zero]⟩
  let _ : Differential (ratFuncField D) := diffClosedDifferential _ (ratFuncField_isDiffClosed D)
  have hDA_K : DifferentialAlgebra (ratFuncField D) (MeroField D) :=
    (diffClosedDifferentialAlgebra _ (ratFuncField_isDiffClosed D)).2
  have hCZ_K : CharZero (ratFuncField D) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (ratFuncField D)).injective
  intro hdalg
  exact dTrans_over_ratFuncField_of_no_disk_ADE hX_disk hno_ade D hD_sub
    ((isDAlgOver_dAlgSubfield_iff (K := ratFuncField D)
      (toMeroField D X (hX_disk.mono hD_sub))).mp hdalg)

end MeromorphicDomainField

section InverseTemperatureChiPlus

/-- Bundled nonempty open real interval `(lo, hi)`. -/
@[ext]
structure OpenInterval where
  lo : ℝ
  hi : ℝ
  lt' : lo < hi

/-- Subalgebra of functions `Ioo I.lo I.hi → ℂ` extending to real-analytic functions on `(lo, hi)`. -/
@[expose] noncomputable def intervalAnalyticSubalgebra (I : OpenInterval) :
    Subalgebra ℂ (Ioo I.lo I.hi → ℂ) where
  carrier := {g | ∃ f : ℝ → ℂ, AnalyticOnNhd ℝ f (Ioo I.lo I.hi) ∧ ∀ x : Ioo I.lo I.hi, f x.1 = g x}
  zero_mem' := ⟨fun _ => 0, analyticOnNhd_const, fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1, analyticOnNhd_const, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨fa, hfa, ha⟩ ⟨fb, hfb, hb⟩
    exact ⟨fun t => fa t + fb t, hfa.add hfb, fun x => by simp [ha x, hb x]⟩
  mul_mem' := by
    rintro _ _ ⟨fa, hfa, ha⟩ ⟨fb, hfb, hb⟩
    exact ⟨fun t => fa t * fb t, hfa.mul hfb, fun x => by simp [ha x, hb x]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, analyticOnNhd_const, fun _ => rfl⟩

/-- Ring of real-analytic complex-valued functions on an `OpenInterval`. -/
noncomputable abbrev IntervalAnalytic (I : OpenInterval) := intervalAnalyticSubalgebra I

namespace IntervalAnalytic

variable {I : OpenInterval}

@[expose] noncomputable def ofAnalytic (I : OpenInterval) (f : ℝ → ℂ)
    (hf : AnalyticOnNhd ℝ f (Ioo I.lo I.hi)) : IntervalAnalytic I :=
  ⟨fun x => f x.1, f, hf, fun _ => rfl⟩

@[simp] lemma ofAnalytic_apply (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Ioo I.lo I.hi))
    (x : Ioo I.lo I.hi) : (ofAnalytic I f hf).1 x = f x.1 := rfl

lemma ext_val {x y : IntervalAnalytic I} (h : ∀ t : Ioo I.lo I.hi, x.1 t = y.1 t) : x = y :=
  Subtype.ext (funext h)

instance (I : OpenInterval) : Nontrivial (IntervalAnalytic I) :=
  ⟨⟨0, 1, fun h => by
    have hm : (I.lo + I.hi) / 2 ∈ Ioo I.lo I.hi := ⟨by linarith [I.lt'], by linarith [I.lt']⟩
    have hv := congrArg (fun u : IntervalAnalytic I => u.1 ⟨(I.lo + I.hi) / 2, hm⟩) h
    simp at hv⟩⟩

instance (I : OpenInterval) : NoZeroDivisors (IntervalAnalytic I) :=
  ⟨fun {x y} hxy => by
    obtain ⟨fx, hfx, hfx_val⟩ := x.2
    obtain ⟨fy, hfy, hfy_val⟩ := y.2
    have hmul : ∀ t ∈ Ioo I.lo I.hi, fx t * fy t = 0 := fun t ht => by
      rw [hfx_val ⟨t, ht⟩, hfy_val ⟨t, ht⟩]
      exact congrArg (fun u : IntervalAnalytic I => u.1 ⟨t, ht⟩) hxy
    rcases hfx.eq_zero_or_eq_zero_of_mul_eq_zero hfy hmul isPreconnected_Ioo with hx0 | hy0
    · left; exact ext_val fun ⟨t, ht⟩ => by rw [← hfx_val ⟨t, ht⟩, hx0 t ht]; rfl
    · right; exact ext_val fun ⟨t, ht⟩ => by rw [← hfy_val ⟨t, ht⟩, hy0 t ht]; rfl⟩

instance (I : OpenInterval) : IsDomain (IntervalAnalytic I) := NoZeroDivisors.to_isDomain _

instance (I : OpenInterval) : CharZero (IntervalAnalytic I) :=
  charZero_of_injective_algebraMap (R := ℂ) fun c₁ c₂ h => by
    have hm : (I.lo + I.hi) / 2 ∈ Ioo I.lo I.hi := ⟨by linarith [I.lt'], by linarith [I.lt']⟩
    have hv := congrArg (fun u : IntervalAnalytic I => u.1 ⟨(I.lo + I.hi) / 2, hm⟩) h
    simpa using hv

noncomputable def intervalDerivFun (x : IntervalAnalytic I) : IntervalAnalytic I :=
  ofAnalytic I (deriv (Classical.choose x.2)) ((Classical.choose_spec x.2).1.deriv)

lemma intervalDerivFun_ofAnalytic (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Ioo I.lo I.hi)) :
    intervalDerivFun (ofAnalytic I f hf) = ofAnalytic I (deriv f) hf.deriv := by
  apply ext_val
  rintro ⟨t, ht⟩
  simp only [intervalDerivFun, ofAnalytic_apply]
  let g := Classical.choose (ofAnalytic I f hf).2
  have hg_val := (Classical.choose_spec (ofAnalytic I f hf).2).2
  have heq : g =ᶠ[𝓝 t] f := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact hg_val ⟨y, hy⟩
  exact heq.deriv_eq

private noncomputable def intervalDerivAddHom (I : OpenInterval) :
    IntervalAnalytic I →+ IntervalAnalytic I where
  toFun := intervalDerivFun
  map_zero' := by
    have h0 : (0 : IntervalAnalytic I) = ofAnalytic I (fun _ => 0) analyticOnNhd_const := rfl
    rw [h0, intervalDerivFun_ofAnalytic]
    exact ext_val fun ⟨t, _⟩ => by simp
  map_add' := fun x y => by
    obtain ⟨fx, hfx, hfx_val⟩ := x.2
    obtain ⟨fy, hfy, hfy_val⟩ := y.2
    have hx : x = ofAnalytic I fx hfx := ext_val fun t => (hfx_val t).symm
    have hy : y = ofAnalytic I fy hfy := ext_val fun t => (hfy_val t).symm
    have hxy : x + y = ofAnalytic I (fun t => fx t + fy t) (hfx.add hfy) :=
      ext_val fun t => by change x.1 t + y.1 t = fx t.1 + fy t.1; rw [hfx_val t, hfy_val t]
    rw [hxy, hx, hy, intervalDerivFun_ofAnalytic, intervalDerivFun_ofAnalytic, intervalDerivFun_ofAnalytic]
    refine ext_val fun ⟨t, ht⟩ => ?_
    change deriv (fun s => fx s + fy s) t = deriv fx t + deriv fy t
    exact deriv_add (hfx t ht).differentiableAt (hfy t ht).differentiableAt

@[instance_reducible]
noncomputable def instDifferential (I : OpenInterval) : Differential (IntervalAnalytic I) :=
  mkDiffLocal (intervalDerivAddHom I) fun x y => by
    change intervalDerivFun (x * y) = x * intervalDerivFun y + y * intervalDerivFun x
    obtain ⟨fx, hfx, hfx_val⟩ := x.2
    obtain ⟨fy, hfy, hfy_val⟩ := y.2
    have hx : x = ofAnalytic I fx hfx := ext_val fun t => (hfx_val t).symm
    have hy : y = ofAnalytic I fy hfy := ext_val fun t => (hfy_val t).symm
    have hxy : x * y = ofAnalytic I (fun t => fx t * fy t) (hfx.mul hfy) :=
      ext_val fun t => by change x.1 t * y.1 t = fx t.1 * fy t.1; rw [hfx_val t, hfy_val t]
    rw [hxy, hx, hy, intervalDerivFun_ofAnalytic, intervalDerivFun_ofAnalytic, intervalDerivFun_ofAnalytic]
    refine ext_val fun ⟨t, ht⟩ => ?_
    change deriv (fun s => fx s * fy s) t = fx t * deriv fy t + fy t * deriv fx t
    rw [deriv_fun_mul (hfx t ht).differentiableAt (hfy t ht).differentiableAt]; ring

lemma deriv_ofAnalytic (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Ioo I.lo I.hi)) :
    letI := instDifferential I
    (ofAnalytic I f hf)′ = ofAnalytic I (deriv f) hf.deriv :=
  (mkDiffLocal_apply (intervalDerivAddHom I) _ _).trans (intervalDerivFun_ofAnalytic f hf)

lemma analyticOnNhd_iteratedDeriv (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Ioo I.lo I.hi)) (n : ℕ) :
    AnalyticOnNhd ℝ (iteratedDeriv n f) (Ioo I.lo I.hi) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma diffJet_ofAnalytic (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Ioo I.lo I.hi)) (n : ℕ) :
    letI := instDifferential I
    diffJet (ofAnalytic I f hf) n =
      ofAnalytic I (iteratedDeriv n f) (analyticOnNhd_iteratedDeriv f hf n) := by
  let _ := instDifferential I
  induction n with
  | zero => exact ext_val fun ⟨t, _⟩ => by simp
  | succ n ih =>
    rw [diffJet_succ, ih, deriv_ofAnalytic]
    exact ext_val fun ⟨t, _⟩ => by simp [iteratedDeriv_succ]

lemma deriv_algebraMap (c : ℂ) :
    letI := instDifferential I
    (algebraMap ℂ (IntervalAnalytic I) c)′ = 0 := by
  let _ := instDifferential I
  have hc : algebraMap ℂ (IntervalAnalytic I) c = ofAnalytic I (fun _ => c) analyticOnNhd_const := rfl
  rw [hc, deriv_ofAnalytic]
  exact ext_val fun ⟨t, _⟩ => by simp

lemma analyticOnNhd_ofReal (I : OpenInterval) :
    AnalyticOnNhd ℝ (fun x : ℝ => (x : ℂ)) (Ioo I.lo I.hi) :=
  fun x _ => Complex.ofRealCLM.analyticAt x

@[expose] noncomputable def coord (I : OpenInterval) : IntervalAnalytic I :=
  ofAnalytic I (fun x : ℝ => (x : ℂ)) (analyticOnNhd_ofReal I)

lemma deriv_coord (I : OpenInterval) :
    letI := instDifferential I
    (coord I)′ = 1 := by
  let _ := instDifferential I
  rw [coord, deriv_ofAnalytic]
  refine ext_val fun ⟨t, _⟩ => ?_
  change deriv (fun s : ℝ => (s : ℂ)) t = 1
  exact (Complex.ofRealCLM.hasDerivAt (x := t)).deriv

end IntervalAnalytic

/-- Differential field of meromorphic quotients of real-analytic functions on an `OpenInterval`. -/
noncomputable abbrev IntervalMero (I : OpenInterval) := FractionRing (IntervalAnalytic I)

@[instance_reducible]
noncomputable def intervalMeroDifferential (I : OpenInterval) : Differential (IntervalMero I) :=
  letI := IntervalAnalytic.instDifferential I
  fracFieldDifferential (IntervalAnalytic I) (IntervalMero I)

@[expose] noncomputable def toIntervalMero (I : OpenInterval) (f : ℝ → ℂ)
    (hf : AnalyticOnNhd ℝ f (Ioo I.lo I.hi)) : IntervalMero I :=
  algebraMap (IntervalAnalytic I) (IntervalMero I) (IntervalAnalytic.ofAnalytic I f hf)

@[expose] noncomputable def intervalCoord (I : OpenInterval) : IntervalMero I :=
  algebraMap (IntervalAnalytic I) (IntervalMero I) (IntervalAnalytic.coord I)

@[expose] noncomputable def intervalRatFunc (I : OpenInterval) :
    IntermediateField ℂ (IntervalMero I) :=
  IntermediateField.adjoin ℂ ({intervalCoord I} : Set (IntervalMero I))

lemma interval_deriv_algebraMap_complex (I : OpenInterval) (c : ℂ) :
    letI := intervalMeroDifferential I
    (algebraMap ℂ (IntervalMero I) c)′ = 0 := by
  let _ := IntervalAnalytic.instDifferential I
  let _ := intervalMeroDifferential I
  have hDA : DifferentialAlgebra (IntervalAnalytic I) (IntervalMero I) :=
    fracFieldDifferentialAlgebra (IntervalAnalytic I) (IntervalMero I)
  rw [IsScalarTower.algebraMap_apply ℂ (IntervalAnalytic I) (IntervalMero I),
    DifferentialAlgebra.deriv_algebraMap, IntervalAnalytic.deriv_algebraMap, RingHom.map_zero]

lemma intervalCoord_deriv (I : OpenInterval) :
    letI := intervalMeroDifferential I
    (intervalCoord I)′ = 1 := by
  let _ := IntervalAnalytic.instDifferential I
  let _ := intervalMeroDifferential I
  have hDA : DifferentialAlgebra (IntervalAnalytic I) (IntervalMero I) :=
    fracFieldDifferentialAlgebra (IntervalAnalytic I) (IntervalMero I)
  rw [intervalCoord, DifferentialAlgebra.deriv_algebraMap, IntervalAnalytic.deriv_coord,
    RingHom.map_one]

lemma intervalRatFunc_isDiffClosed (I : OpenInterval) :
    letI := intervalMeroDifferential I
    IsDiffClosed (intervalRatFunc I) := by
  let _ := intervalMeroDifferential I
  let _ := constComplexDiff
  have hDA : DifferentialAlgebra ℂ (IntervalMero I) :=
    ⟨fun c => by rw [interval_deriv_algebraMap_complex I c, constComplexDiff_apply, map_zero]⟩
  refine isDiffClosed_adjoin fun y hy => ?_
  rw [Set.mem_singleton_iff] at hy
  rw [hy, intervalCoord_deriv I]
  exact (intervalRatFunc I).one_mem

/-- Universal D-algebraic subfield `F_DA(I)` over `ℂ(β)` inside `IntervalMero I`. -/
@[expose] noncomputable def intervalDAlgField (I : OpenInterval) :
    IntermediateField (intervalRatFunc I) (IntervalMero I) :=
  letI := intervalMeroDifferential I
  letI := constComplexDiff
  letI : DifferentialAlgebra ℂ (IntervalMero I) :=
    ⟨fun c => by rw [interval_deriv_algebraMap_complex I c, constComplexDiff_apply, map_zero]⟩
  letI : Differential (intervalRatFunc I) := diffClosedDifferential _ (intervalRatFunc_isDiffClosed I)
  letI : DifferentialAlgebra (intervalRatFunc I) (IntervalMero I) :=
    (diffClosedDifferentialAlgebra _ (intervalRatFunc_isDiffClosed I)).2
  letI : CharZero (intervalRatFunc I) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (intervalRatFunc I)).injective
  dAlgSubfield (intervalRatFunc I) (IntervalMero I)

private lemma intervalCoord_transcendental (I : OpenInterval) :
    Function.Injective (Polynomial.aeval (intervalCoord I) : Polynomial ℂ →ₐ[ℂ] IntervalMero I) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hinj : Function.Injective (algebraMap (IntervalAnalytic I) (IntervalMero I)) :=
    IsFractionRing.injective (IntervalAnalytic I) (IntervalMero I)
  have hpR : Polynomial.aeval (IntervalAnalytic.coord I) p = 0 := by
    apply hinj
    rw [RingHom.map_zero]
    have hcomp : algebraMap (IntervalAnalytic I) (IntervalMero I)
          (Polynomial.aeval (IntervalAnalytic.coord I) p) =
        Polynomial.aeval (intervalCoord I) p := by
      change ((IsScalarTower.toAlgHom ℂ (IntervalAnalytic I) (IntervalMero I)).comp
        (Polynomial.aeval (IntervalAnalytic.coord I))) p = _
      congr 1; ext; simp [intervalCoord]
    exact hcomp.trans hp
  have hval : ∀ t ∈ Ioo I.lo I.hi, Polynomial.eval (t : ℂ) p = 0 := by
    intro t ht
    have h1 := congrArg (fun u : IntervalAnalytic I => u.1 ⟨t, ht⟩) hpR
    have h2 : ∀ q : Polynomial ℂ,
        (Polynomial.aeval (IntervalAnalytic.coord I) q).1 ⟨t, ht⟩ = Polynomial.eval (t : ℂ) q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ => rw [map_add, Polynomial.eval_add]; exact congrArg₂ (· + ·) hq₁ hq₂
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
        have hpow : ∀ n : ℕ, ((IntervalAnalytic.coord I) ^ n).1 ⟨t, ht⟩ = (t : ℂ) ^ n := fun n => by
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [pow_succ, pow_succ]
            change ((IntervalAnalytic.coord I) ^ n).1 ⟨t, ht⟩ *
              (IntervalAnalytic.coord I).1 ⟨t, ht⟩ = _
            rw [ihn]; rfl
        change c * ((IntervalAnalytic.coord I) ^ k).1 ⟨t, ht⟩ = c * (t : ℂ) ^ k
        rw [hpow k]
    rw [h2 p] at h1; exact h1
  by_contra hp0
  let n : ℕ := p.natDegree + 1
  let pts : Fin n → ℂ := fun k => ((I.lo + (I.hi - I.lo) / ((k.val : ℝ) + 2) : ℝ) : ℂ)
  have hpts_mem : ∀ k : Fin n, I.lo + (I.hi - I.lo) / ((k.val : ℝ) + 2) ∈ Ioo I.lo I.hi := fun k => by
    have hba : 0 < I.hi - I.lo := sub_pos.mpr I.lt'
    have hd : (1 : ℝ) < (k.val : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
    exact ⟨by linarith [div_pos hba (by positivity : (0 : ℝ) < (k.val : ℝ) + 2)],
      by have : (I.hi - I.lo) / ((k.val : ℝ) + 2) < I.hi - I.lo := div_lt_self hba hd; linarith⟩
  have hpts_inj : Function.Injective pts := by
    intro k₁ k₂ h
    have h1 := Complex.ofReal_injective h
    have hba : 0 < I.hi - I.lo := sub_pos.mpr I.lt'
    have hd1 : (0 : ℝ) < (k₁.val : ℝ) + 2 := by positivity
    have hd2 : (0 : ℝ) < (k₂.val : ℝ) + 2 := by positivity
    have h2 : (I.hi - I.lo) / ((k₁.val : ℝ) + 2) = (I.hi - I.lo) / ((k₂.val : ℝ) + 2) := by linarith
    have h3 : (k₁.val : ℝ) + 2 = (k₂.val : ℝ) + 2 := by
      field_simp [hd1.ne', hd2.ne'] at h2; nlinarith
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  have hcard : n ≤ p.roots.card := by
    have hsub : (Finset.univ.image pts).val ≤ p.roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
      exact (Polynomial.mem_roots hp0).mpr (hval _ (hpts_mem k))
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = (Finset.univ.image pts).card := (Finset.card_image_of_injective _ hpts_inj).symm
      _ ≤ p.roots.card := Multiset.card_le_card hsub
  have hbound : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

private lemma sinh_log_add_sqrt_sq_add_one (s : ℝ) :
    Real.sinh (Real.log (s + Real.sqrt (s ^ 2 + 1))) = s := by
  have hsq : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hgt : |s| < Real.sqrt (s ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
  have hpos : 0 < s + Real.sqrt (s ^ 2 + 1) := by linarith [neg_abs_le s]
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos]
  have hinv : (s + Real.sqrt (s ^ 2 + 1))⁻¹ = Real.sqrt (s ^ 2 + 1) - s := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination hsq
  rw [hinv]; ring

/-- Polymorphic transcendence-degree transfer across a second-order linear oscillator `s' = c`,
`c' = λ s` (used to transfer `D`-transcendence between `s = sinh(2 J β)` and `β`). -/
private lemma isDAlgOver_rescaled_of_second_order_osc {L : Type*} [Field L] [Algebra ℂ L]
    [Differential L] (hconst : ∀ c : ℂ, (algebraMap ℂ L c)′ = 0)
    {x y s c : L} (hx : x′ = 1) (hs : s′ = c) (hc_ne : c ≠ 0)
    {lam : ℂ} (hc : c′ = algebraMap ℂ L lam * s)
    (hy_D : IsDAlgOver (IntermediateField.adjoin ℂ ({x} : Set L)) y) :
    @IsDAlgOver (IntermediateField.adjoin ℂ ({s} : Set L)) L _ _ _ (rescaledDifferential c⁻¹) y := by
  let _ := constComplexDiff
  have hDA_C : DifferentialAlgebra ℂ L :=
    ⟨fun a => by rw [hconst a, constComplexDiff_apply, map_zero]⟩
  let K_x : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({x} : Set L)
  let K_s : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({s} : Set L)
  have hKx_closed : IsDiffClosed K_x := by
    refine isDiffClosed_adjoin fun z hz => ?_
    rw [Set.mem_singleton_iff] at hz; rw [hz, hx]; exact K_x.one_mem
  let _ : Differential K_x := diffClosedDifferential K_x hKx_closed
  have hDA_Kx : DifferentialAlgebra K_x L := (diffClosedDifferentialAlgebra K_x hKx_closed).2
  have hCZ_Kx : CharZero K_x := charZero_of_injective_algebraMap (algebraMap ℂ K_x).injective
  let M_Kx : IntermediateField K_x L := diffFieldGen K_x y
  let M_C : IntermediateField ℂ L := M_Kx.restrictScalars ℂ
  have hM_trdeg : trdeg ℂ M_C < Cardinal.aleph0 := by
    have htr_rel : trdeg K_x M_Kx < Cardinal.aleph0 :=
      (isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 y).mp hy_D
    have hKx_trdeg : trdeg ℂ K_x ≤ 1 := by
      have h := trdeg_intermediateField_adjoin_le (K := ℂ) ({x} : Set L)
      rw [Cardinal.mk_singleton] at h; exact h
    have hKx_le : K_x ≤ M_C := fun z hz => M_Kx.algebraMap_mem ⟨z, hz⟩
    let _ : Algebra K_x M_C := (IntermediateField.inclusion hKx_le).toRingHom.toAlgebra
    have : IsScalarTower ℂ K_x M_C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [← trdeg_add_eq ℂ (↥K_x) (A := ↥M_C)]
    exact Cardinal.add_lt_aleph0 (hKx_trdeg.trans_lt (by simp)) htr_rel
  let K_sc : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({s, c} : Set L)
  have hKsc_trdeg : trdeg ℂ K_sc < Cardinal.aleph0 := by
    have h1 := trdeg_intermediateField_adjoin_le (K := ℂ) ({s, c} : Set L)
    exact h1.trans_lt (Set.toFinite _).lt_aleph0
  have hKsc_closed : IsDiffClosed K_sc := by
    refine isDiffClosed_adjoin ?_
    rintro z (rfl | rfl)
    · rw [hs]; exact IntermediateField.subset_adjoin ℂ _ (by simp)
    · rw [hc]
      exact K_sc.mul_mem (K_sc.algebraMap_mem lam) (IntermediateField.subset_adjoin ℂ _ (by simp))
  let E_C : IntermediateField ℂ L := M_C ⊔ K_sc
  have hM_closed : IsDiffClosed M_C := isDiffClosed_diffFieldGen (K := K_x) y
  have hE_closed_D : IsDiffClosed E_C := isDiffClosed_sup hM_closed hKsc_closed
  have hE_trdeg_C : trdeg ℂ E_C < Cardinal.aleph0 := trdeg_sup_lt_aleph0 hM_trdeg hKsc_trdeg
  have hKs_le_EC : K_s ≤ E_C := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
    exact (le_sup_right : K_sc ≤ E_C) (IntermediateField.subset_adjoin ℂ _ (by simp))
  let E_Ks : IntermediateField K_s L := {
    carrier := (E_C : Set L)
    zero_mem' := E_C.zero_mem
    one_mem' := E_C.one_mem
    add_mem' := fun hx hy => E_C.add_mem hx hy
    mul_mem' := fun hx hy => E_C.mul_mem hx hy
    inv_mem' := fun _ hx => E_C.inv_mem hx
    algebraMap_mem' := fun ⟨z, hz⟩ => hKs_le_EC hz
  }
  have hE_closed_delta : @IsDiffClosed K_s L _ _ _ (rescaledDifferential c⁻¹) E_Ks := by
    intro z hz
    change (rescaledDifferential c⁻¹).deriv z ∈ E_C
    rw [rescaledDifferential_apply]
    have hc_E : c ∈ E_C := (le_sup_right : K_sc ≤ E_C)
      (IntermediateField.subset_adjoin ℂ _ (by simp))
    exact E_C.mul_mem (E_C.inv_mem hc_E) (hE_closed_D z hz)
  have hE_trdeg_Ks : trdeg K_s E_Ks < Cardinal.aleph0 := by
    let _ : Algebra K_s E_C := (IntermediateField.inclusion hKs_le_EC).toRingHom.toAlgebra
    have : IsScalarTower ℂ K_s E_C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hadd := trdeg_add_eq ℂ (↥K_s) (A := ↥E_C)
    have hle : trdeg K_s E_C ≤ trdeg ℂ E_C := by rw [← hadd]; exact le_add_self
    exact hle.trans_lt hE_trdeg_C
  have hy_mem : y ∈ E_Ks := (le_sup_left : M_C ≤ E_C) (mem_diffFieldGen (K := K_x) y)
  exact @isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 K_s L _ _ _
    (rescaledDifferential c⁻¹) E_Ks hE_closed_delta hE_trdeg_Ks y hy_mem

/-- Physical high-temperature interval `(0, β_c(J))` with `β_c(J) = log(1 + √2) / (2 J)`. -/
@[expose] noncomputable def isingHighTempInterval {J : ℝ} (hJ : 0 < J) : OpenInterval :=
  ⟨0, Real.log (1 + Real.sqrt 2) / (2 * J),
    div_pos (Real.log_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]))
      (by positivity)⟩

/-- **Physical Inverse-Temperature Susceptibility `χ_+(β) = β * X(sinh(2 J β))` Differential
Transcendence Over `ℂ[β]`, `ℂ(β)`, and ALL `F_DA(β)`:**
For ANY coupling `J > 0` and critical inverse temperature `β_c = log(1 + √2) / (2 J) > 0`
(the exact solution of `sinh(2 J β_c) = 1`), if `X` is holomorphic on `Metric.ball 0 1` and
satisfies no nonzero ADE over `ℂ[s]`, then `χ_+(β) = β * X(sinh(2 J β))` is real-analytic on
`(0, β_c)` and is differentially transcendental over `ℂ(β)`, over `F_DA(0, β_c)`, AND satisfies
no concrete polynomial ADE over `ℂ[β]` on `(0, β_c)`. -/
public theorem chiPlus_dTrans_over_dAlgField_and_no_ADE
    {X : ℂ → ℂ} (hX_disk : DifferentiableOn ℂ X (Metric.ball (0 : ℂ) 1))
    (hno_ade : ∀ P : MvPolynomial (Option ℕ) ℂ, P ≠ 0 →
      ¬ ∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s P = 0)
    {J : ℝ} (hJ : 0 < J) :
    let Iβ : OpenInterval := isingHighTempInterval hJ
    let χ_plus : ℝ → ℂ := fun β => (β : ℂ) * X ((Real.sinh (2 * J * β) : ℝ) : ℂ)
    ∃ (hχ_an : AnalyticOnNhd ℝ χ_plus (Ioo Iβ.lo Iβ.hi)),
      (letI := intervalMeroDifferential Iβ;
        IsDTransOver (intervalRatFunc Iβ) (toIntervalMero Iβ χ_plus hχ_an)) ∧
      (letI := intervalMeroDifferential Iβ;
        IsDTransOver (intervalDAlgField Iβ) (toIntervalMero Iβ χ_plus hχ_an)) ∧
      ¬ SatisfiesAnalyticADEOn (Ioo Iβ.lo Iβ.hi) χ_plus := by
  classical
  intro Iβ χ_plus
  let _ := IntervalAnalytic.instDifferential Iβ
  let _ := intervalMeroDifferential Iβ
  have hDA : DifferentialAlgebra (IntervalAnalytic Iβ) (IntervalMero Iβ) :=
    fracFieldDifferentialAlgebra (IntervalAnalytic Iβ) (IntervalMero Iβ)
  have hβc : 0 < Iβ.hi := Iβ.lt'
  have hs_an : AnalyticOnNhd ℝ (fun β : ℝ => (Real.sinh (2 * J * β) : ℂ)) (Ioo Iβ.lo Iβ.hi) := by
    intro β _
    have hlin : AnalyticAt ℝ (fun t : ℝ => ((2 * J * t : ℝ) : ℂ)) β :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
    have hcomp : AnalyticAt ℝ (fun t : ℝ => Complex.sinh ((2 * J * t : ℝ) : ℂ)) β :=
      (Complex.differentiable_sinh.analyticAt _).restrictScalars.comp hlin
    simpa only [Complex.ofReal_sinh] using hcomp
  have hs_real_an : AnalyticOnNhd ℝ (fun β : ℝ => Real.sinh (2 * J * β)) (Ioo Iβ.lo Iβ.hi) :=
    fun β hβ => by
      have h := (Complex.reCLM.analyticAt _).comp (hs_an β hβ)
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using h
  have hs_range : ∀ β ∈ Ioo Iβ.lo Iβ.hi, Real.sinh (2 * J * β) ∈ Ioo (0 : ℝ) 1 := by
    intro β hβ
    have h1 : 0 < 2 * J * β := mul_pos (by positivity) hβ.1
    have h2 : 2 * J * β < Real.log (1 + Real.sqrt 2) := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * J)).mp hβ.2
      linarith
    refine ⟨?_, ?_⟩
    · rw [← Real.sinh_zero]; exact Real.sinh_lt_sinh.mpr h1
    · calc Real.sinh (2 * J * β) < Real.sinh (Real.log (1 + Real.sqrt 2)) :=
            Real.sinh_lt_sinh.mpr h2
        _ = 1 := by simpa [one_pow, one_add_one_eq_two] using sinh_log_add_sqrt_sq_add_one 1
  have hs_ball : ∀ β ∈ Ioo Iβ.lo Iβ.hi, ((Real.sinh (2 * J * β) : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    intro β hβ
    have hr := hs_range β hβ
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hY_an : AnalyticOnNhd ℝ (fun β : ℝ => X ((Real.sinh (2 * J * β) : ℝ) : ℂ)) (Ioo Iβ.lo Iβ.hi) :=
    fun β hβ =>
      AnalyticAt.comp (g := X) (f := fun t : ℝ => (Real.sinh (2 * J * t) : ℂ))
        ((hX_disk.analyticOnNhd Metric.isOpen_ball _ (hs_ball β hβ)).restrictScalars) (hs_an β hβ)
  have hχ_an : AnalyticOnNhd ℝ χ_plus (Ioo Iβ.lo Iβ.hi) := fun β hβ =>
    (Complex.ofRealCLM.analyticAt β).mul (hY_an β hβ)
  have hc_an : AnalyticOnNhd ℝ (fun β : ℝ => ((2 * J * Real.cosh (2 * J * β) : ℝ) : ℂ))
      (Ioo Iβ.lo Iβ.hi) := by
    intro β _
    have hlin : AnalyticAt ℝ (fun t : ℝ => ((2 * J * t : ℝ) : ℂ)) β :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
    have hcomp : AnalyticAt ℝ (fun t : ℝ => ((2 * J : ℝ) : ℂ) * Complex.cosh ((2 * J * t : ℝ) : ℂ)) β :=
      analyticAt_const.mul ((Complex.differentiable_cosh.analyticAt _).restrictScalars.comp hlin)
    have heq : (fun t : ℝ => ((2 * J : ℝ) : ℂ) * Complex.cosh ((2 * J * t : ℝ) : ℂ)) =
        fun t : ℝ => ((2 * J * Real.cosh (2 * J * t) : ℝ) : ℂ) := by
      ext t; rw [← Complex.ofReal_cosh, ← Complex.ofReal_mul]
    rwa [heq] at hcomp
  let sR : IntervalAnalytic Iβ := IntervalAnalytic.ofAnalytic Iβ _ hs_an
  let cR : IntervalAnalytic Iβ := IntervalAnalytic.ofAnalytic Iβ _ hc_an
  let sM : IntervalMero Iβ := algebraMap (IntervalAnalytic Iβ) (IntervalMero Iβ) sR
  let cM : IntervalMero Iβ := algebraMap (IntervalAnalytic Iβ) (IntervalMero Iβ) cR
  let YM : IntervalMero Iβ := toIntervalMero Iβ _ hY_an
  let χM : IntervalMero Iβ := toIntervalMero Iβ χ_plus hχ_an
  have hsR_deriv : sR′ = cR := by
    rw [show sR = IntervalAnalytic.ofAnalytic Iβ _ hs_an from rfl, IntervalAnalytic.deriv_ofAnalytic]
    refine IntervalAnalytic.ext_val fun ⟨β, _⟩ => ?_
    change deriv (fun t : ℝ => (Real.sinh (2 * J * t) : ℂ)) β =
      ((2 * J * Real.cosh (2 * J * β) : ℝ) : ℂ)
    have h1 : HasDerivAt (fun t : ℝ => Real.sinh (2 * J * t)) (Real.cosh (2 * J * β) * (2 * J)) β := by
      have hl : HasDerivAt (fun t : ℝ => 2 * J * t) (2 * J) β := by
        simpa using (hasDerivAt_id β).const_mul (2 * J)
      exact (Real.hasDerivAt_sinh _).comp β hl
    rw [h1.ofReal_comp.deriv]; push_cast; ring
  have hcR_deriv : cR′ = algebraMap ℂ (IntervalAnalytic Iβ) ((4 * J ^ 2 : ℝ) : ℂ) * sR := by
    rw [show cR = IntervalAnalytic.ofAnalytic Iβ _ hc_an from rfl, IntervalAnalytic.deriv_ofAnalytic]
    refine IntervalAnalytic.ext_val fun ⟨β, _⟩ => ?_
    change deriv (fun t : ℝ => ((2 * J * Real.cosh (2 * J * t) : ℝ) : ℂ)) β =
      ((4 * J ^ 2 : ℝ) : ℂ) * (Real.sinh (2 * J * β) : ℂ)
    have h1 : HasDerivAt (fun t : ℝ => 2 * J * Real.cosh (2 * J * t))
        (2 * J * (Real.sinh (2 * J * β) * (2 * J))) β := by
      have hl : HasDerivAt (fun t : ℝ => 2 * J * t) (2 * J) β := by
        simpa using (hasDerivAt_id β).const_mul (2 * J)
      exact ((Real.hasDerivAt_cosh _).comp β hl).const_mul (2 * J)
    rw [h1.ofReal_comp.deriv]; push_cast; ring
  have hsM_deriv : sM′ = cM := by
    rw [show sM = algebraMap _ _ sR from rfl, DifferentialAlgebra.deriv_algebraMap, hsR_deriv]
  have hcM_deriv : cM′ = algebraMap ℂ (IntervalMero Iβ) ((4 * J ^ 2 : ℝ) : ℂ) * sM := by
    rw [show cM = algebraMap _ _ cR from rfl, DifferentialAlgebra.deriv_algebraMap, hcR_deriv,
      RingHom.map_mul, IsScalarTower.algebraMap_apply ℂ (IntervalAnalytic Iβ) (IntervalMero Iβ)]
  have hcM_ne : cM ≠ 0 := by
    intro h0
    have hcR0 : cR = 0 := IsFractionRing.injective _ _ (by rw [RingHom.map_zero]; exact h0)
    have hm : Iβ.hi / 2 ∈ Ioo Iβ.lo Iβ.hi := ⟨half_pos hβc, half_lt_self hβc⟩
    have hv := congrArg (fun u : IntervalAnalytic Iβ => u.1 ⟨Iβ.hi / 2, hm⟩) hcR0
    change ((2 * J * Real.cosh (2 * J * (Iβ.hi / 2)) : ℝ) : ℂ) = 0 at hv
    have hpos : 0 < 2 * J * Real.cosh (2 * J * (Iβ.hi / 2)) :=
      mul_pos (by positivity) (Real.cosh_pos _)
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hv)
  let K_s : IntermediateField ℂ (IntervalMero Iβ) := IntermediateField.adjoin ℂ ({sM} : Set _)
  have hsM_trans : Function.Injective (Polynomial.aeval sM : Polynomial ℂ →ₐ[ℂ] IntervalMero Iβ) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hpR : Polynomial.aeval sR p = 0 := by
      apply IsFractionRing.injective (IntervalAnalytic Iβ) (IntervalMero Iβ)
      rw [RingHom.map_zero]
      have hcomp : algebraMap (IntervalAnalytic Iβ) (IntervalMero Iβ)
            (Polynomial.aeval sR p) = Polynomial.aeval sM p := by
        change ((IsScalarTower.toAlgHom ℂ (IntervalAnalytic Iβ) (IntervalMero Iβ)).comp
          (Polynomial.aeval sR)) p = _
        congr 1; ext; simp [sM]
      exact hcomp.trans hp
    have hval : ∀ β ∈ Ioo Iβ.lo Iβ.hi, Polynomial.eval ((Real.sinh (2 * J * β) : ℝ) : ℂ) p = 0 := by
      intro β hβ
      have h1 := congrArg (fun u : IntervalAnalytic Iβ => u.1 ⟨β, hβ⟩) hpR
      have h2 : ∀ q : Polynomial ℂ,
          (Polynomial.aeval sR q).1 ⟨β, hβ⟩ = Polynomial.eval ((Real.sinh (2 * J * β) : ℝ) : ℂ) q := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ h₁ h₂ => rw [map_add, Polynomial.eval_add]; exact congrArg₂ (· + ·) h₁ h₂
        | monomial k c =>
          rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
          have hpow : ∀ n : ℕ, (sR ^ n).1 ⟨β, hβ⟩ = ((Real.sinh (2 * J * β) : ℝ) : ℂ) ^ n := fun n => by
            induction n with
            | zero => rfl
            | succ n ihn =>
              rw [pow_succ, pow_succ]
              change (sR ^ n).1 ⟨β, hβ⟩ * sR.1 ⟨β, hβ⟩ = _
              rw [ihn]; rfl
          change c * (sR ^ k).1 ⟨β, hβ⟩ = c * ((Real.sinh (2 * J * β) : ℝ) : ℂ) ^ k
          rw [hpow k]
      rw [h2 p] at h1; exact h1
    by_contra hp0
    let n : ℕ := p.natDegree + 1
    let pts : Fin n → ℂ := fun k => ((Real.sinh (2 * J * (Iβ.hi / ((k.val : ℝ) + 2))) : ℝ) : ℂ)
    have hpts_inj : Function.Injective pts := by
      intro k₁ k₂ h
      have h1 := Real.sinh_injective (Complex.ofReal_injective h)
      have h2 : Iβ.hi / ((k₁.val : ℝ) + 2) = Iβ.hi / ((k₂.val : ℝ) + 2) :=
        mul_left_cancel₀ (by positivity : (2 * J : ℝ) ≠ 0) h1
      have hd1 : (0 : ℝ) < (k₁.val : ℝ) + 2 := by positivity
      have hd2 : (0 : ℝ) < (k₂.val : ℝ) + 2 := by positivity
      have h3 : (k₁.val : ℝ) + 2 = (k₂.val : ℝ) + 2 := by
        field_simp [hd1.ne', hd2.ne'] at h2; nlinarith [hβc]
      exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
    have hcard : n ≤ p.roots.card := by
      have hsub : (Finset.univ.image pts).val ≤ p.roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro z hz
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
        have hm : Iβ.hi / ((k.val : ℝ) + 2) ∈ Ioo Iβ.lo Iβ.hi :=
          ⟨div_pos hβc (by positivity), div_lt_self hβc (by linarith [Nat.cast_nonneg (α := ℝ) k.val])⟩
        exact (Polynomial.mem_roots hp0).mpr (hval _ hm)
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ = (Finset.univ.image pts).card := (Finset.card_image_of_injective _ hpts_inj).symm
        _ ≤ p.roots.card := Multiset.card_le_card hsub
    have hbound : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
    omega
  have hXk_an : ∀ k : ℕ, AnalyticOnNhd ℝ (fun β : ℝ =>
      iteratedDeriv k X ((Real.sinh (2 * J * β) : ℝ) : ℂ)) (Ioo Iβ.lo Iβ.hi) := by
    intro k β hβ
    exact AnalyticAt.comp (g := iteratedDeriv k X) (f := fun t : ℝ => (Real.sinh (2 * J * t) : ℂ))
      (((HoloRing.differentiableOn_iteratedDeriv_of_isOpen' Metric.isOpen_ball hX_disk k).analyticOnNhd
        Metric.isOpen_ball _ (hs_ball β hβ)).restrictScalars) (hs_an β hβ)
  have hdelta_jet : ∀ k : ℕ,
      @diffJet (IntervalMero Iβ) _ (rescaledDifferential cM⁻¹) YM k =
      toIntervalMero Iβ (fun β => iteratedDeriv k X ((Real.sinh (2 * J * β) : ℝ) : ℂ)) (hXk_an k) := by
    intro k
    induction k with
    | zero => simp [YM, toIntervalMero]
    | succ k ih =>
      rw [@diffJet_succ (IntervalMero Iβ) _ (rescaledDifferential cM⁻¹), ih, rescaledDifferential_apply]
      apply mul_left_cancel₀ hcM_ne
      rw [← mul_assoc, mul_inv_cancel₀ hcM_ne, one_mul]
      rw [toIntervalMero, toIntervalMero, DifferentialAlgebra.deriv_algebraMap,
        show cM = algebraMap _ _ cR from rfl, ← RingHom.map_mul]
      congr 1
      rw [IntervalAnalytic.deriv_ofAnalytic]
      refine IntervalAnalytic.ext_val fun ⟨β, hβ⟩ => ?_
      change deriv (fun t : ℝ => iteratedDeriv k X ((Real.sinh (2 * J * t) : ℝ) : ℂ)) β =
        ((2 * J * Real.cosh (2 * J * β) : ℝ) : ℂ) *
          iteratedDeriv (k + 1) X ((Real.sinh (2 * J * β) : ℝ) : ℂ)
      have hf_diff : HasDerivAt (iteratedDeriv k X)
          (iteratedDeriv (k + 1) X ((Real.sinh (2 * J * β) : ℝ) : ℂ))
          ((Real.sinh (2 * J * β) : ℝ) : ℂ) := by
        rw [iteratedDeriv_succ]
        exact ((HoloRing.differentiableOn_iteratedDeriv_of_isOpen' Metric.isOpen_ball hX_disk k).differentiableAt
          (Metric.isOpen_ball.mem_nhds (hs_ball β hβ))).hasDerivAt
      have hs_diff : HasDerivAt (fun t : ℝ => ((Real.sinh (2 * J * t) : ℝ) : ℂ))
          (((2 * J * Real.cosh (2 * J * β) : ℝ) : ℂ)) β := by
        have h1 : HasDerivAt (fun t : ℝ => Real.sinh (2 * J * t)) (Real.cosh (2 * J * β) * (2 * J)) β :=
          (Real.hasDerivAt_sinh _).comp β (by simpa using (hasDerivAt_id β).const_mul (2 * J))
        exact h1.ofReal_comp.congr_deriv (by push_cast; ring)
      have hchain := hf_diff.comp β hs_diff
      simpa only [Function.comp_def, mul_comm] using hchain.deriv
  have hY_delta_trans :
      @IsDTransOver K_s (IntervalMero Iβ) _ _ _ (rescaledDifferential cM⁻¹) YM := by
    rintro ⟨r, P, hP0, hPval⟩
    have hrat : ∀ z ∈ K_s, ∃ a b : Polynomial ℂ, b ≠ 0 ∧
        z = Polynomial.aeval sM a / Polynomial.aeval sM b := by
      let M : IntermediateField ℂ (IntervalMero Iβ) := {
        carrier := {x | ∃ a b : Polynomial ℂ, b ≠ 0 ∧
          x = Polynomial.aeval sM a / Polynomial.aeval sM b}
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          have hb₁0 : Polynomial.aeval sM b₁ ≠ 0 := fun h => hb₁ (hsM_trans (by simpa using h))
          have hb₂0 : Polynomial.aeval sM b₂ ≠ 0 := fun h => hb₂ (hsM_trans (by simpa using h))
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          simp only [map_add, map_mul]; field_simp [hb₁0, hb₂0]
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩; simp only [map_mul]; ring
        inv_mem' := by
          rintro _ ⟨a, b, hb, rfl⟩
          by_cases ha : a = 0
          · subst ha; exact ⟨0, 1, one_ne_zero, by simp⟩
          · exact ⟨b, a, ha, by simp [inv_div]⟩
        algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩
      }
      have hle : K_s ≤ M := by
        rw [IntermediateField.adjoin_le_iff]; rintro x hx; rw [Set.mem_singleton_iff] at hx
        rw [hx]; exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
      exact fun z hz => hle hz
    choose a b hb hab using fun m : Fin (r + 1) →₀ ℕ => hrat (P.coeff m).1 (P.coeff m).2
    let Den : Polynomial ℂ := ∏ m ∈ P.support, b m
    let Q : MvPolynomial (Option ℕ) ℂ :=
      ∑ m ∈ P.support,
        (Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ))
          (a m * ∏ k ∈ P.support.erase m, b k)) *
        MvPolynomial.monomial (m.mapDomain (fun i : Fin (r + 1) => some i.val)) (1 : ℂ)
    have hQ0 : Q ≠ 0 := by
      have hex : ∃ m ∈ P.support, True := by
        by_contra h; push Not at h; apply hP0; apply MvPolynomial.ext; intro m
        exact MvPolynomial.notMem_support_iff.mp (h m)
      obtain ⟨m₀, hm₀, _⟩ := hex
      have ham₀ : a m₀ ≠ 0 := by
        intro h0; have hc := hab m₀; rw [h0, map_zero, zero_div] at hc
        exact (MvPolynomial.mem_support_iff.mp hm₀) (Subtype.ext hc)
      let c₀ : Polynomial ℂ := a m₀ * ∏ k ∈ P.support.erase m₀, b k
      have hc₀ : c₀ ≠ 0 := mul_ne_zero ham₀ (Finset.prod_ne_zero_iff.mpr fun k _ => hb k)
      have hex_deg : ∃ d : ℕ, c₀.coeff d ≠ 0 := by
        by_contra h; push Not at h; apply hc₀; ext d; simpa using h d
      obtain ⟨d₀, hd₀⟩ := hex_deg
      intro hQz
      let mon : Option ℕ →₀ ℕ :=
        Finsupp.single none d₀ + m₀.mapDomain (fun i : Fin (r + 1) => some i.val)
      have hcoeff_mon : Q.coeff mon = c₀.coeff d₀ := by
        simp only [Q, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single m₀]
        · have hterm_coeff : ∀ (p : Polynomial ℂ) (m : Fin (r + 1) →₀ ℕ) (d : ℕ),
              ((Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ)) p) *
                MvPolynomial.monomial (m.mapDomain (fun j : Fin (r + 1) => some j.val)) (1 : ℂ)).coeff
                (Finsupp.single none d + m.mapDomain (fun j : Fin (r + 1) => some j.val)) = p.coeff d := by
            intro p m d
            induction p using Polynomial.induction_on' with
            | add p₁ p₂ h₁ h₂ =>
              rw [map_add (Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ))), add_mul,
                AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, h₁, h₂]
            | monomial k c =>
              rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, MvPolynomial.algebraMap_eq,
                MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
                MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
              by_cases hkd : k = d
              · subst hkd; simp
              · have hne : Finsupp.single (none : Option ℕ) k ≠ Finsupp.single none d := by
                  intro h; have h0 := congrArg (fun f => f none) h; simp at h0; exact hkd h0
                simp [hkd, hne]
          exact hterm_coeff c₀ m₀ d₀
        · intro m _ hmm₀
          have hzero : ∀ (p : Polynomial ℂ),
              ((Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ)) p) *
                MvPolynomial.monomial (m.mapDomain (fun j : Fin (r + 1) => some j.val)) (1 : ℂ)).coeff
                  mon = 0 := by
            intro p
            induction p using Polynomial.induction_on' with
            | add p₁ p₂ h₁ h₂ =>
              rw [map_add (Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ))), add_mul,
                AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero]
            | monomial k c =>
              rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
                MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
                MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
              have hne : Finsupp.single (none : Option ℕ) k +
                  m.mapDomain (fun j : Fin (r + 1) => some j.val) ≠ mon := by
                intro h; apply hmm₀; ext i
                have hi := congrArg (fun f => f (some i.val)) h
                have hinj : Function.Injective (fun j : Fin (r + 1) => (some j.val : Option ℕ)) :=
                  fun j₁ j₂ hj => Fin.ext (Option.some.inj hj)
                simpa [mon, Finsupp.single_apply, Finsupp.mapDomain_apply_of_injective hinj] using hi
              simp [hne]
          exact hzero _
        · intro h; exact absurd hm₀ h
      rw [hQz] at hcoeff_mon
      exact hd₀ (by simpa using hcoeff_mon.symm)
    let valR : Option ℕ → IntervalAnalytic Iβ := fun v => match v with
      | none => sR
      | some k => IntervalAnalytic.ofAnalytic Iβ _ (hXk_an k)
    let valM : Option ℕ → IntervalMero Iβ := fun v => algebraMap _ _ (valR v)
    have hQ_M : MvPolynomial.aeval valM Q = 0 := by
      have hterm : ∀ m ∈ P.support,
          MvPolynomial.aeval valM
            ((Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ))
                (a m * ∏ k ∈ P.support.erase m, b k)) *
              MvPolynomial.monomial (m.mapDomain (fun i : Fin (r + 1) => some i.val)) (1 : ℂ)) =
          Polynomial.aeval sM Den *
            ((P.coeff m : IntervalMero Iβ) *
              m.prod fun i e => @diffJet (IntervalMero Iβ) _ (rescaledDifferential cM⁻¹) YM i.val ^ e) := by
        intro m hm
        rw [map_mul, MvPolynomial.aeval_monomial, map_one, one_mul]
        have hpoly : MvPolynomial.aeval valM
              (Polynomial.aeval (MvPolynomial.X (R := ℂ) (none : Option ℕ))
                (a m * ∏ k ∈ P.support.erase m, b k)) =
            Polynomial.aeval sM (a m * ∏ k ∈ P.support.erase m, b k) := by
          change ((MvPolynomial.aeval valM).comp (Polynomial.aeval (MvPolynomial.X (R := ℂ) none))) _ = _
          congr 1; ext; simp [valM, valR, sM]
        rw [hpoly]
        have hprod : ((m.mapDomain (fun i : Fin (r + 1) => some i.val)).prod fun v e => valM v ^ e) =
            m.prod fun i e =>
              @diffJet (IntervalMero Iβ) _ (rescaledDifferential cM⁻¹) YM i.val ^ e := by
          rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          refine Finsupp.prod_congr fun i _ => ?_
          rw [hdelta_jet i.val]; rfl
        rw [hprod]
        have hD_split : Den = b m * ∏ k ∈ P.support.erase m, b k :=
          (Finset.mul_prod_erase P.support b hm).symm
        have hbm0 : Polynomial.aeval sM (b m) ≠ 0 := fun h => hb m (hsM_trans (by simpa using h))
        rw [hD_split, hab m, map_mul, map_mul]
        field_simp [hbm0]
      simp only [Q, map_sum]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum : ∑ m ∈ P.support, (P.coeff m : IntervalMero Iβ) *
            (m.prod fun i e => @diffJet (IntervalMero Iβ) _ (rescaledDifferential cM⁻¹) YM i.val ^ e) =
          MvPolynomial.aeval (fun i : Fin (r + 1) =>
            @diffJet (IntervalMero Iβ) _ (rescaledDifferential cM⁻¹) YM i.val) P := by
        conv_rhs => rw [P.as_sum]; rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_; rw [MvPolynomial.aeval_monomial]; rfl
      rw [hsum, hPval, mul_zero]
    have hQ_R : MvPolynomial.aeval valR Q = 0 := by
      apply IsFractionRing.injective (IntervalAnalytic Iβ) (IntervalMero Iβ)
      rw [RingHom.map_zero]
      have hcomp : algebraMap (IntervalAnalytic Iβ) (IntervalMero Iβ)
            (MvPolynomial.aeval valR Q) = MvPolynomial.aeval valM Q := by
        change ((IsScalarTower.toAlgHom ℂ (IntervalAnalytic Iβ) (IntervalMero Iβ)).comp
          (MvPolynomial.aeval valR)) Q = _
        congr 1; ext v; simp [valM]
      exact hcomp.trans hQ_M
    have hQ_real : ∀ s ∈ Ioo (0 : ℝ) 1, evalJet X (s : ℂ) Q = 0 := by
      intro s hs
      set β : ℝ := Real.log (s + Real.sqrt (s ^ 2 + 1)) / (2 * J)
      have hβ_mem : β ∈ Ioo Iβ.lo Iβ.hi := by
        have hsq_gt1 : 1 < Real.sqrt (s ^ 2 + 1) :=
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ < Real.sqrt (s ^ 2 + 1) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith [hs.1])
        have hlog_pos : 0 < Real.log (s + Real.sqrt (s ^ 2 + 1)) :=
          Real.log_pos (by linarith [hs.1])
        have hlog_lt : Real.log (s + Real.sqrt (s ^ 2 + 1)) < Real.log (1 + Real.sqrt 2) := by
          apply Real.log_lt_log (by linarith [hs.1])
          have hsq_lt : Real.sqrt (s ^ 2 + 1) < Real.sqrt 2 :=
            Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hs.1, hs.2])
          linarith [hs.2]
        exact ⟨div_pos hlog_pos (by positivity), div_lt_div_of_pos_right hlog_lt (by positivity)⟩
      have hs_eq : Real.sinh (2 * J * β) = s := by
        dsimp only [β]
        rw [mul_div_cancel₀ _ (by positivity : (2 * J : ℝ) ≠ 0), sinh_log_add_sqrt_sq_add_one]
      have heval : ∀ R : MvPolynomial (Option ℕ) ℂ,
          (MvPolynomial.aeval valR R).1 ⟨β, hβ_mem⟩ = evalJet X (s : ℂ) R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C c => simp [evalJet]
        | add R₁ R₂ h₁ h₂ =>
          rw [map_add, evalJet, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | mul_X R₁ v h₁ =>
          rw [map_mul, MvPolynomial.aeval_X, evalJet, map_mul, MvPolynomial.aeval_X]
          cases v with
          | none =>
            have hv : (valR none).1 ⟨β, hβ_mem⟩ = (s : ℂ) := by
              change (Real.sinh (2 * J * β) : ℂ) = (s : ℂ); rw [hs_eq]
            exact congrArg₂ (· * ·) h₁ hv
          | some k =>
            have hv : (valR (some k)).1 ⟨β, hβ_mem⟩ = iteratedDeriv k X (s : ℂ) := by
              change iteratedDeriv k X ((Real.sinh (2 * J * β) : ℝ) : ℂ) = _; rw [hs_eq]
            exact congrArg₂ (· * ·) h₁ hv
      have h0 := congrArg (fun u : IntervalAnalytic Iβ => u.1 ⟨β, hβ_mem⟩) hQ_R
      rw [heval Q] at h0; exact h0
    have hQ_diff : DifferentiableOn ℂ (fun s => evalJet X s Q) (Metric.ball (0 : ℂ) 1) := by
      induction Q using MvPolynomial.induction_on with
      | C c => simp [evalJet]
      | add R₁ R₂ h₁ h₂ =>
        have : (fun s => evalJet X s (R₁ + R₂)) = fun s => evalJet X s R₁ + evalJet X s R₂ := by
          ext s; simp [evalJet]
        rw [this]; exact h₁.add h₂
      | mul_X R₁ v h₁ =>
        have : (fun s => evalJet X s (R₁ * MvPolynomial.X v)) =
            fun s => evalJet X s R₁ * match v with | none => s | some k => iteratedDeriv k X s := by
          ext s; rw [evalJet, map_mul, MvPolynomial.aeval_X]; rfl
        rw [this]
        cases v with
        | none => exact h₁.mul differentiableOn_id
        | some k =>
          exact h₁.mul (HoloRing.differentiableOn_iteratedDeriv_of_isOpen' Metric.isOpen_ball hX_disk k)
    have hQ_ball : ∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s Q = 0 := by
      have han := hQ_diff.analyticOnNhd Metric.isOpen_ball
      have h12 : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        norm_num
      have hfreq : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), evalJet X z Q = 0 := by
        rw [Filter.frequently_iff]
        intro s hs
        rw [mem_nhdsWithin] at hs
        obtain ⟨U_s, hUs_open, h12_Us, hUs_sub⟩ := hs
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hUs_open ((1 / 2 : ℝ) : ℂ) h12_Us
        set ε : ℝ := min (δ / 2) (1 / 4)
        have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
        have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
        have hε_le_14 : ε ≤ 1 / 4 := min_le_right _ _
        refine ⟨((1 / 2 + ε : ℝ) : ℂ), hUs_sub ⟨hδ_sub ?_, ?_⟩, hQ_real _ ⟨by linarith, by linarith⟩⟩
        · rw [Metric.mem_ball, dist_eq_norm,
            show ((1 / 2 + ε : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = (ε : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
          exact hε_lt_δ
        · intro heq; have := Complex.ofReal_injective heq; linarith
      exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected h12 hfreq
    exact hno_ade Q hQ0 hQ_ball
  -- Step 4: Transcendence-degree tower: `Y` is `D`-transcendental over `ℂ(β)`!
  have hY_D_trans : IsDTransOver (intervalRatFunc Iβ) YM := fun hY_D_alg =>
    hY_delta_trans (isDAlgOver_rescaled_of_second_order_osc (interval_deriv_algebraMap_complex Iβ)
      (intervalCoord_deriv Iβ) hsM_deriv hcM_ne hcM_deriv hY_D_alg)
  -- Step 5: `χ_+(β) = β * Y(β)` inherits `D`-transcendence over `ℂ(β)`, `F_DA(β)`, and `ℂ[β]`!
  have hχ_eq : χM = intervalCoord Iβ * YM := by
    rw [show χM = toIntervalMero Iβ χ_plus hχ_an from rfl,
      show YM = toIntervalMero Iβ _ hY_an from rfl,
      intervalCoord, toIntervalMero, toIntervalMero, ← RingHom.map_mul]
    congr 1
  have hβ_ne : intervalCoord Iβ ≠ 0 := by
    intro h0
    have h1 : IntervalAnalytic.coord Iβ = 0 :=
      IsFractionRing.injective _ _ (by rw [RingHom.map_zero]; exact h0)
    have hm : Iβ.hi / 2 ∈ Ioo Iβ.lo Iβ.hi := ⟨half_pos hβc, half_lt_self hβc⟩
    have hv := congrArg (fun u : IntervalAnalytic Iβ => u.1 ⟨Iβ.hi / 2, hm⟩) h1
    change ((Iβ.hi / 2 : ℝ) : ℂ) = 0 at hv
    exact (half_pos hβc).ne' (Complex.ofReal_eq_zero.mp hv)
  have hχ_trans_Kβ : IsDTransOver (intervalRatFunc Iβ) χM := by
    let _ := constComplexDiff
    have hDA_C : DifferentialAlgebra ℂ (IntervalMero Iβ) :=
      ⟨fun c => by rw [interval_deriv_algebraMap_complex Iβ c, constComplexDiff_apply, map_zero]⟩
    let _ : Differential (intervalRatFunc Iβ) := diffClosedDifferential _ (intervalRatFunc_isDiffClosed Iβ)
    have hDA_Kβ : DifferentialAlgebra (intervalRatFunc Iβ) (IntervalMero Iβ) :=
      (diffClosedDifferentialAlgebra _ (intervalRatFunc_isDiffClosed Iβ)).2
    have hCZ_Kβ : CharZero (intervalRatFunc Iβ) :=
      charZero_of_injective_algebraMap (algebraMap ℂ (intervalRatFunc Iβ)).injective
    have hβ_alg : IsDAlgOver (intervalRatFunc Iβ) (intervalCoord Iβ) :=
      (dAlgSubfield (intervalRatFunc Iβ) (IntervalMero Iβ)).algebraMap_mem
        ⟨intervalCoord Iβ, IntermediateField.subset_adjoin ℂ _ rfl⟩
    rw [hχ_eq]
    exact dTrans_dAlg_mul hY_D_trans hβ_alg hβ_ne
  have hχ_trans_FDA : IsDTransOver (intervalDAlgField Iβ) χM := by
    let _ := constComplexDiff
    have hDA_C : DifferentialAlgebra ℂ (IntervalMero Iβ) :=
      ⟨fun c => by rw [interval_deriv_algebraMap_complex Iβ c, constComplexDiff_apply, map_zero]⟩
    let _ : Differential (intervalRatFunc Iβ) := diffClosedDifferential _ (intervalRatFunc_isDiffClosed Iβ)
    have hDA_Kβ : DifferentialAlgebra (intervalRatFunc Iβ) (IntervalMero Iβ) :=
      (diffClosedDifferentialAlgebra _ (intervalRatFunc_isDiffClosed Iβ)).2
    have hCZ_Kβ : CharZero (intervalRatFunc Iβ) :=
      charZero_of_injective_algebraMap (algebraMap ℂ (intervalRatFunc Iβ)).injective
    intro hdalg
    exact hχ_trans_Kβ ((isDAlgOver_dAlgSubfield_iff (K := intervalRatFunc Iβ) χM).mp hdalg)
  have hχ_no_poly_ADE : ¬ SatisfiesAnalyticADEOn (Ioo Iβ.lo Iβ.hi) χ_plus := by
    rintro ⟨r, P, hP0, hPval⟩
    apply hχ_trans_Kβ
    let toRat : Polynomial ℂ →+* intervalRatFunc Iβ := {
      toFun := fun q => ⟨Polynomial.aeval (intervalCoord Iβ) q, by
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ h₁ h₂ => rw [map_add]; exact (intervalRatFunc Iβ).add_mem h₁ h₂
        | monomial k c =>
          rw [Polynomial.aeval_monomial]
          exact (intervalRatFunc Iβ).mul_mem ((intervalRatFunc Iβ).algebraMap_mem c)
            (pow_mem (IntermediateField.subset_adjoin ℂ _ rfl) k)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun q₁ q₂ => Subtype.ext (map_mul _ q₁ q₂)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun q₁ q₂ => Subtype.ext (map_add _ q₁ q₂)
    }
    have htoRat_inj : Function.Injective toRat := fun q₁ q₂ h =>
      intervalCoord_transcendental Iβ (congrArg Subtype.val h)
    refine ⟨r, MvPolynomial.map toRat P, ?_, ?_⟩
    · intro h0; apply hP0; apply MvPolynomial.ext; intro m
      have := congrArg (fun Q => Q.coeff m) h0; rw [MvPolynomial.coeff_map] at this
      exact htoRat_inj (by simpa using this)
    · have hjet : ∀ k : ℕ, diffJet χM k =
          toIntervalMero Iβ (iteratedDeriv k χ_plus)
            (IntervalAnalytic.analyticOnNhd_iteratedDeriv χ_plus hχ_an k) := fun k => by
        rw [show χM = toIntervalMero Iβ χ_plus hχ_an from rfl, toIntervalMero,
          diffJet_algebraMap, IntervalAnalytic.diffJet_ofAnalytic]; rfl
      have hval_eval : ∀ (t : ℝ) (ht : t ∈ Ioo Iβ.lo Iβ.hi)
          (R : MvPolynomial (Fin (r + 1)) (Polynomial ℂ)),
          (MvPolynomial.eval₂ (Polynomial.aeval (IntervalAnalytic.coord Iβ)).toRingHom
            (fun i : Fin (r + 1) =>
              IntervalAnalytic.ofAnalytic Iβ (iteratedDeriv i.val χ_plus)
                (IntervalAnalytic.analyticOnNhd_iteratedDeriv χ_plus hχ_an i.val)) R).1 ⟨t, ht⟩ =
          MvPolynomial.eval₂ (Polynomial.aeval (t : ℂ)).toRingHom
            (fun i : Fin (r + 1) => iteratedDeriv i.val χ_plus t) R := by
        intro t ht R
        induction R using MvPolynomial.induction_on with
        | C q =>
          simp only [MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ h₁ h₂ => rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
          | monomial k c =>
            rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
            have hpow : ∀ n : ℕ, ((IntervalAnalytic.coord Iβ) ^ n).1 ⟨t, ht⟩ = (t : ℂ) ^ n := fun n => by
              induction n with
              | zero => rfl
              | succ n ihn =>
                rw [pow_succ, pow_succ]
                change ((IntervalAnalytic.coord Iβ) ^ n).1 ⟨t, ht⟩ *
                  (IntervalAnalytic.coord Iβ).1 ⟨t, ht⟩ = _
                rw [ihn]; rfl
            change c * ((IntervalAnalytic.coord Iβ) ^ k).1 ⟨t, ht⟩ = c * (t : ℂ) ^ k
            rw [hpow k]
        | add R₁ R₂ h₁ h₂ => rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]; exact congrArg₂ (· + ·) h₁ h₂
        | mul_X R₁ i h₁ =>
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
          exact congrArg₂ (· * ·) h₁ rfl
      have heval_R :
          MvPolynomial.eval₂ (Polynomial.aeval (IntervalAnalytic.coord Iβ)).toRingHom
            (fun i : Fin (r + 1) =>
              IntervalAnalytic.ofAnalytic Iβ (iteratedDeriv i.val χ_plus)
                (IntervalAnalytic.analyticOnNhd_iteratedDeriv χ_plus hχ_an i.val)) P = 0 := by
        refine IntervalAnalytic.ext_val fun ⟨t, ht⟩ => ?_
        rw [hval_eval t ht P, hPval t ht]; rfl
      have hlift : ∀ Q : MvPolynomial (Fin (r + 1)) (Polynomial ℂ),
          MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet χM i.val) (MvPolynomial.map toRat Q) =
          algebraMap (IntervalAnalytic Iβ) (IntervalMero Iβ)
            (MvPolynomial.eval₂ (Polynomial.aeval (IntervalAnalytic.coord Iβ)).toRingHom
              (fun i : Fin (r + 1) =>
                IntervalAnalytic.ofAnalytic Iβ (iteratedDeriv i.val χ_plus)
                  (IntervalAnalytic.analyticOnNhd_iteratedDeriv χ_plus hχ_an i.val)) Q) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C q =>
          simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
          change Polynomial.aeval (intervalCoord Iβ) q =
            algebraMap (IntervalAnalytic Iβ) (IntervalMero Iβ)
              (Polynomial.aeval (IntervalAnalytic.coord Iβ) q)
          change _ = ((IsScalarTower.toAlgHom ℂ (IntervalAnalytic Iβ) (IntervalMero Iβ)).comp
            (Polynomial.aeval (IntervalAnalytic.coord Iβ))) q
          symm; congr 1; ext; simp [intervalCoord]
        | add Q₁ Q₂ h₁ h₂ =>
          rw [RingHom.map_add, MvPolynomial.aeval_def, MvPolynomial.eval₂_add,
            ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def, MvPolynomial.eval₂_add,
            RingHom.map_add, h₁, h₂]
        | mul_X Q₁ i h₁ =>
          rw [RingHom.map_mul, MvPolynomial.map_X, MvPolynomial.aeval_def, MvPolynomial.eval₂_mul,
            MvPolynomial.eval₂_X, ← MvPolynomial.aeval_def,
            MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, RingHom.map_mul, h₁, hjet i.val]; rfl
      rw [hlift P, heval_R, RingHom.map_zero]
  exact ⟨hχ_an, hχ_trans_Kβ, hχ_trans_FDA, hχ_no_poly_ADE⟩

end InverseTemperatureChiPlus

/-! ## Section 2: Schwarz Real-Symmetry Reflection & Complex-Conjugation Calculus -/

section SchwarzAndConjugation

lemma hasDerivAt_conj_reflection {f : ℂ → ℂ} {z w : ℂ}
    (hf : HasDerivAt f w (starRingEnd ℂ z)) :
    HasDerivAt (fun u : ℂ => starRingEnd ℂ (f (starRingEnd ℂ u))) (starRingEnd ℂ w) z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hcont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  have hmap : Tendsto (starRingEnd ℂ) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    intro heq
    exact hu (by simpa using congrArg (starRingEnd ℂ) heq)
  have hcomp := (hcont.continuousAt (x := w)).tendsto.comp (hf.comp hmap)
  refine hcomp.congr fun u => ?_
  simp only [Function.comp_def, slope_def_field, map_div₀, map_sub, Complex.conj_conj]

lemma hasDerivAt_neg_conj_reflection {f : ℂ → ℂ} {z w : ℂ}
    (hf : HasDerivAt f w (-starRingEnd ℂ z)) :
    HasDerivAt (fun u : ℂ => starRingEnd ℂ (f (-starRingEnd ℂ u))) (-starRingEnd ℂ w) z := by
  have h1 : HasDerivAt (fun u : ℂ => f (-u)) (-w) (starRingEnd ℂ z) := by
    have := hf.comp (starRingEnd ℂ z) (hasDerivAt_neg (starRingEnd ℂ z))
    simpa [Function.comp_def] using this
  have h2 := hasDerivAt_conj_reflection h1
  simpa [map_neg] using h2

lemma differentiableOn_conj_reflection {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) :
    DifferentiableOn ℂ (fun u : ℂ => starRingEnd ℂ (f (starRingEnd ℂ u))) (starRingEnd ℂ '' V) := by
  rintro z ⟨v, hv, rfl⟩
  have hhd : HasDerivAt f (deriv f v) (starRingEnd ℂ (starRingEnd ℂ v)) := by
    rw [Complex.conj_conj]; exact (hf.differentiableAt (hV.mem_nhds hv)).hasDerivAt
  exact (hasDerivAt_conj_reflection hhd).differentiableAt.differentiableWithinAt

lemma differentiableOn_neg_conj_reflection {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) :
    DifferentiableOn ℂ (fun u : ℂ => starRingEnd ℂ (f (-starRingEnd ℂ u)))
      ((fun z => -starRingEnd ℂ z) '' V) := by
  rintro z ⟨v, hv, rfl⟩
  have hhd : HasDerivAt f (deriv f v) (-starRingEnd ℂ (-starRingEnd ℂ v)) := by
    simp only [map_neg, Complex.conj_conj, neg_neg]
    exact (hf.differentiableAt (hV.mem_nhds hv)).hasDerivAt
  exact (hasDerivAt_neg_conj_reflection hhd).differentiableAt.differentiableWithinAt

lemma iteratedDeriv_neg_conj_reflection {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) (r : ℕ) :
    ∀ z ∈ (fun u => -starRingEnd ℂ u) '' V,
      iteratedDeriv r (fun u : ℂ => starRingEnd ℂ (f (-starRingEnd ℂ u))) z =
        (-1 : ℂ) ^ r * starRingEnd ℂ (iteratedDeriv r f (-starRingEnd ℂ z)) := by
  have hV'_open : IsOpen ((fun u : ℂ => -starRingEnd ℂ u) '' V) := by
    have hinvol : (fun u : ℂ => -starRingEnd ℂ u) '' V = (fun u : ℂ => -starRingEnd ℂ u) ⁻¹' V := by
      ext z; constructor
      · rintro ⟨v, hv, rfl⟩; simpa [map_neg] using hv
      · intro hz; exact ⟨-starRingEnd ℂ z, hz, by simp [map_neg]⟩
    rw [hinvol]
    exact hV.preimage (Complex.continuous_conj.neg)
  induction r with
  | zero => intro z _; simp
  | succ r ih =>
    intro z hz
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv r (fun u : ℂ => starRingEnd ℂ (f (-starRingEnd ℂ u))) =ᶠ[𝓝 z]
        fun u => (-1 : ℂ) ^ r * starRingEnd ℂ (iteratedDeriv r f (-starRingEnd ℂ u)) := by
      filter_upwards [hV'_open.mem_nhds hz] with u hu
      exact ih u hu
    rw [hev.deriv_eq]
    obtain ⟨v, hv, rfl⟩ := hz
    have hv_eq : -starRingEnd ℂ (-starRingEnd ℂ v) = v := by simp [map_neg]
    have hdiff_r : HasDerivAt (iteratedDeriv r f) (deriv (iteratedDeriv r f) v)
        (-starRingEnd ℂ (-starRingEnd ℂ v)) := by
      rw [hv_eq]
      exact ((HoloRing.differentiableOn_iteratedDeriv_of_isOpen' hV hf r).differentiableAt
        (hV.mem_nhds hv)).hasDerivAt
    have hd := (hasDerivAt_neg_conj_reflection hdiff_r).const_mul ((-1 : ℂ) ^ r)
    rw [hd.deriv, hv_eq, pow_succ]
    ring

/-- **Schwarz Real-Symmetry on the Unit Disk:**
If `X` is holomorphic on `Metric.ball 0 1` and real-valued on `(0, 1)`, then
`X (starRingEnd ℂ s) = starRingEnd ℂ (X s)` for EVERY `s ∈ Metric.ball 0 1`. -/
public theorem real_symmetry_of_real_on_Ioo {X : ℂ → ℂ}
    (hX_disk : DifferentiableOn ℂ X (Metric.ball (0 : ℂ) 1))
    (hX_real : ∀ s ∈ Ioo (0 : ℝ) 1, (X (s : ℂ)).im = 0) :
    ∀ s ∈ Metric.ball (0 : ℂ) 1, X (starRingEnd ℂ s) = starRingEnd ℂ (X s) := by
  let g : ℂ → ℂ := fun z => starRingEnd ℂ (X (starRingEnd ℂ z))
  have himg_ball : starRingEnd ℂ '' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext z; constructor
    · rintro ⟨v, hv, rfl⟩
      simpa [Metric.mem_ball, dist_zero_right] using hv
    · intro hz
      exact ⟨starRingEnd ℂ z, by simpa [Metric.mem_ball, dist_zero_right] using hz,
        Complex.conj_conj z⟩
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := by
    rw [← himg_ball]; exact differentiableOn_conj_reflection Metric.isOpen_ball hX_disk
  have hdiff_sub : DifferentiableOn ℂ (fun z => g z - X z) (Metric.ball (0 : ℂ) 1) :=
    hg_diff.sub hX_disk
  have h12 : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), g z - X z = 0 := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin] at hs
    obtain ⟨U_s, hUs_open, h12_Us, hUs_sub⟩ := hs
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hUs_open ((1 / 2 : ℝ) : ℂ) h12_Us
    set ε : ℝ := min (δ / 2) (1 / 4)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
    have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hε_le_14 : ε ≤ 1 / 4 := min_le_right _ _
    refine ⟨((1 / 2 + ε : ℝ) : ℂ), hUs_sub ⟨hδ_sub ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show ((1 / 2 + ε : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = (ε : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      exact hε_lt_δ
    · intro heq; have := Complex.ofReal_injective heq; linarith
    · have him0 := hX_real (1 / 2 + ε) ⟨by linarith, by linarith⟩
      dsimp only [g]
      rw [Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr him0, sub_self]
  have hzero := (hdiff_sub.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected h12 hfreq
  intro s hs
  have h1 : g s = X s := sub_eq_zero.mp (hzero hs)
  have h2 := congrArg (starRingEnd ℂ) h1
  simpa [g] using h2

/-- **Lower-Half-Plane Natural Boundary Transfer (`Q1 → Q4` and `Q2 → Q3`):**
If `X` is real-symmetric on `Metric.ball 0 1` and admits no holomorphic continuation across
`exp(i θ)`, then `X` admits no holomorphic continuation across `exp(i (2π - θ))`. -/
public theorem no_continuation_two_pi_sub_of_real_symmetry {X : ℂ → ℂ}
    (hX_sym : ∀ s ∈ Metric.ball (0 : ℂ) 1, X (starRingEnd ℂ s) = starRingEnd ℂ (X s))
    {θ : ℝ}
    (hno : ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ), IsOpen V ∧ Complex.exp (Complex.I * (θ : ℂ)) ∈ V ∧
      DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z) :
    ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ), IsOpen V ∧
      Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) ∈ V ∧
      DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z := by
  rintro ⟨V, G, hV_open, hθ_V, hG_diff, hXG⟩
  apply hno
  let V' : Set ℂ := starRingEnd ℂ '' V
  let G' : ℂ → ℂ := fun z => starRingEnd ℂ (G (starRingEnd ℂ z))
  have hV'_open : IsOpen V' := by
    have hinvol : V' = starRingEnd ℂ ⁻¹' V := by
      ext z; constructor
      · rintro ⟨v, hv, rfl⟩; simpa using hv
      · intro hz; exact ⟨starRingEnd ℂ z, hz, Complex.conj_conj z⟩
    rw [hinvol]; exact hV_open.preimage Complex.continuous_conj
  have hconj_exp : starRingEnd ℂ (Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hrew : -Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hrew, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨V', G', hV'_open, ⟨_, hθ_V, hconj_exp⟩, differentiableOn_conj_reflection hV_open hG_diff, ?_⟩
  rintro z ⟨⟨v, hv, rfl⟩, hz_ball⟩
  have hv_ball : v ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz_ball
  dsimp only [G']
  rw [Complex.conj_conj, hX_sym v hv_ball, hXG v ⟨hv, hv_ball⟩]

end SchwarzAndConjugation

/-! ## Section 3: Second-Quadrant Global Dispersion Branch `isingGammaQ2`, Exact `ζ ↦ -star ζ`
    Symmetry, and Unconditional Q2 Bridge 1 (Proposition 2.1 Tail on Q2 Collars) -/

section SecondQuadrantDispersionAndBridge1

/-- The Q2 slit domain `Ω_slit^{Q2} = ℂ \ ([1, +∞) ∪ {-1 + i y : y ≥ 0})`, which is the exact
image of `isingSlitDomain` under the involution `ζ ↦ -starRingEnd ℂ ζ` and contains both the
entire open lower half-plane `{ζ.im < 0}` and the entire real interval `(-∞, 1) \ {-1}`. -/
@[expose] def isingSlitDomainQ2 : Set ℂ :=
  {ζ : ℂ | 1 - ζ ∈ Complex.slitPlane ∧ Complex.I * (ζ + 1) ∈ Complex.slitPlane}

lemma isingSlitDomainQ2_isOpen : IsOpen isingSlitDomainQ2 :=
  (Complex.isOpen_slitPlane.preimage (by fun_prop)).inter
    (Complex.isOpen_slitPlane.preimage (by fun_prop))

lemma conj_mem_slitPlane_iff (z : ℂ) : starRingEnd ℂ z ∈ Complex.slitPlane ↔ z ∈ Complex.slitPlane := by
  simp only [Complex.mem_slitPlane_iff, Complex.conj_re, Complex.conj_im, neg_ne_zero]

lemma neg_conj_mem_isingSlitDomainQ2_iff (ζ : ℂ) :
    -starRingEnd ℂ ζ ∈ isingSlitDomainQ2 ↔ ζ ∈ isingSlitDomain := by
  have h1 : 1 - (-starRingEnd ℂ ζ) = starRingEnd ℂ (ζ + 1) := by
    simp [map_add, add_comm]
  have h2 : Complex.I * (-starRingEnd ℂ ζ + 1) = starRingEnd ℂ (Complex.I * (ζ - 1)) := by
    simp only [map_mul, Complex.conj_I, map_sub, map_one]; ring
  simp only [isingSlitDomainQ2, isingSlitDomain, Set.mem_ofPred_eq, h1, h2, conj_mem_slitPlane_iff]

lemma neg_conj_mem_isingSlitDomain_iff (ζ : ℂ) :
    -starRingEnd ℂ ζ ∈ isingSlitDomain ↔ ζ ∈ isingSlitDomainQ2 := by
  have h := neg_conj_mem_isingSlitDomainQ2_iff (-starRingEnd ℂ ζ)
  simpa [map_neg] using h.symm

lemma mem_isingSlitDomainQ2_of_im_neg {ζ : ℂ} (him : ζ.im < 0) : ζ ∈ isingSlitDomainQ2 := by
  refine ⟨Or.inr ?_, Or.inl ?_⟩
  · simp; linarith
  · simp; linarith

/-- **Global Holomorphic Q2 Physical Ising Dispersion Branch `isingGammaQ2`:**
Defined directly via the exact reflection identity
`isingGammaQ2 ζ = starRingEnd ℂ (isingGamma (-starRingEnd ℂ ζ)) - Complex.I * Real.pi`,
manifestly holomorphic on `isingSlitDomainQ2`, agreeing identically with `isingGamma` throughout
the open lower half-plane `{ζ.im < 0}`, and continuing smoothly across `(-∞, -1)` and `(-1, 1)`! -/
@[expose] noncomputable def isingGammaQ2 (ζ : ℂ) : ℂ :=
  starRingEnd ℂ (isingGamma (-starRingEnd ℂ ζ)) - Complex.I * (Real.pi : ℂ)

lemma isingGammaQ2_neg_conj (ζ : ℂ) :
    isingGammaQ2 (-starRingEnd ℂ ζ) = starRingEnd ℂ (isingGamma ζ) - Complex.I * (Real.pi : ℂ) := by
  simp [isingGammaQ2, map_neg]

lemma differentiableOn_isingGammaQ2 : DifferentiableOn ℂ isingGammaQ2 isingSlitDomainQ2 := by
  have himg : (fun z => -starRingEnd ℂ z) '' isingSlitDomain = isingSlitDomainQ2 := by
    ext ζ; constructor
    · rintro ⟨v, hv, rfl⟩; exact (neg_conj_mem_isingSlitDomainQ2_iff v).mpr hv
    · intro hζ; exact ⟨-starRingEnd ℂ ζ, (neg_conj_mem_isingSlitDomain_iff ζ).mpr hζ, by simp [map_neg]⟩
  have h1 := differentiableOn_neg_conj_reflection isingSlitDomain_isOpen differentiableOn_isingGamma
  rw [himg] at h1
  exact h1.sub (differentiableOn_const _)

lemma cosh_isingGammaQ2 {ζ : ℂ} (hζ : ζ ∈ isingSlitDomainQ2) :
    Complex.cosh (isingGammaQ2 ζ) = ζ := by
  have hζ' : -starRingEnd ℂ ζ ∈ isingSlitDomain := (neg_conj_mem_isingSlitDomain_iff ζ).mpr hζ
  unfold isingGammaQ2
  have hsub : Complex.cosh (starRingEnd ℂ (isingGamma (-starRingEnd ℂ ζ)) - Complex.I * (Real.pi : ℂ)) =
      -Complex.cosh (starRingEnd ℂ (isingGamma (-starRingEnd ℂ ζ))) := by
    rw [Complex.cosh, Complex.cosh, sub_eq_add_neg, Complex.exp_add,
      show -(Complex.I * (Real.pi : ℂ)) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one,
      neg_add, neg_neg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    ring
  rw [hsub, Complex.cosh_conj, cosh_isingGamma hζ', map_neg, Complex.conj_conj, neg_neg]

lemma sinh_isingGammaQ2 (ζ : ℂ) :
    Complex.sinh (isingGammaQ2 ζ) = -starRingEnd ℂ (Complex.sinh (isingGamma (-starRingEnd ℂ ζ))) := by
  unfold isingGammaQ2
  rw [← Complex.sinh_conj, Complex.sinh, Complex.sinh]
  set w := starRingEnd ℂ (isingGamma (-starRingEnd ℂ ζ))
  have h1 : Complex.exp (w - Complex.I * (Real.pi : ℂ)) = -Complex.exp w := by
    rw [sub_eq_add_neg, Complex.exp_add,
      show -(Complex.I * (Real.pi : ℂ)) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  have h2 : Complex.exp (-(w - Complex.I * (Real.pi : ℂ))) = -Complex.exp (-w) := by
    rw [neg_sub, sub_eq_add_neg, Complex.exp_add,
      show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I, neg_one_mul]
  rw [h1, h2]; ring

lemma sinh_isingGammaQ2_ne_zero {ζ : ℂ} (hζ : ζ ∈ isingSlitDomainQ2) :
    Complex.sinh (isingGammaQ2 ζ) ≠ 0 := by
  rw [sinh_isingGammaQ2 ζ]
  have hne := sinh_isingGamma_ne_zero ((neg_conj_mem_isingSlitDomain_iff ζ).mpr hζ)
  intro h0
  exact hne ((starRingEnd ℂ).injective (by simpa using neg_eq_zero.mp h0))

lemma ising_pair_sinh_ne_zero_on_slitDomainQ2 {ζ₁ ζ₂ : ℂ}
    (h₁ : ζ₁ ∈ isingSlitDomainQ2) (h₂ : ζ₂ ∈ isingSlitDomainQ2) :
    Complex.sinh ((isingGammaQ2 ζ₁ + isingGammaQ2 ζ₂) / 2) ≠ 0 := by
  have h₁' := (neg_conj_mem_isingSlitDomain_iff ζ₁).mpr h₁
  have h₂' := (neg_conj_mem_isingSlitDomain_iff ζ₂).mpr h₂
  have hsum : (isingGammaQ2 ζ₁ + isingGammaQ2 ζ₂) / 2 =
      starRingEnd ℂ ((isingGamma (-starRingEnd ℂ ζ₁) + isingGamma (-starRingEnd ℂ ζ₂)) / 2) -
        Complex.I * (Real.pi : ℂ) := by
    unfold isingGammaQ2
    simp only [map_div₀, map_add, map_ofNat]
    ring
  rw [hsum]
  have hsh : Complex.sinh (starRingEnd ℂ ((isingGamma (-starRingEnd ℂ ζ₁) +
        isingGamma (-starRingEnd ℂ ζ₂)) / 2) - Complex.I * (Real.pi : ℂ)) =
      -starRingEnd ℂ (Complex.sinh ((isingGamma (-starRingEnd ℂ ζ₁) +
        isingGamma (-starRingEnd ℂ ζ₂)) / 2)) := by
    rw [← Complex.sinh_conj, Complex.sinh, Complex.sinh]
    set w := starRingEnd ℂ ((isingGamma (-starRingEnd ℂ ζ₁) + isingGamma (-starRingEnd ℂ ζ₂)) / 2)
    have h1 : Complex.exp (w - Complex.I * (Real.pi : ℂ)) = -Complex.exp w := by
      rw [sub_eq_add_neg, Complex.exp_add,
        show -(Complex.I * (Real.pi : ℂ)) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
    have h2 : Complex.exp (-(w - Complex.I * (Real.pi : ℂ))) = -Complex.exp (-w) := by
      rw [neg_sub, sub_eq_add_neg, Complex.exp_add,
        show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_pi_mul_I, neg_one_mul]
    rw [h1, h2]; ring
  rw [hsh]
  intro h0
  exact ising_pair_sinh_ne_zero_on_slitDomain h₁' h₂'
    ((starRingEnd ℂ).injective (by simpa using neg_eq_zero.mp h0))

/-- Injectivity of `Complex.cosh` on the physical strip `{0 < Re z ∧ -π < Im z < 0}`. -/
private lemma cosh_inj_on_physical_strip {z₁ z₂ : ℂ}
    (h1 : 0 < z₁.re ∧ -Real.pi < z₁.im ∧ z₁.im < 0)
    (h2 : 0 < z₂.re ∧ -Real.pi < z₂.im ∧ z₂.im < 0)
    (hcosh : Complex.cosh z₁ = Complex.cosh z₂) : z₁ = z₂ := by
  have hprod : (Complex.exp z₁ - Complex.exp z₂) * (Complex.exp (z₁ + z₂) - 1) = 0 := by
    rw [Complex.cosh, Complex.cosh] at hcosh
    have hmul := congrArg (fun u => u * (2 * Complex.exp z₁ * Complex.exp z₂)) hcosh
    have he1 : Complex.exp (-z₁) * Complex.exp z₁ = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have he2 : Complex.exp (-z₂) * Complex.exp z₂ = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [Complex.exp_add]
    have hstep : (Complex.exp z₁ + Complex.exp (-z₁)) * (Complex.exp z₁ * Complex.exp z₂) =
        (Complex.exp z₂ + Complex.exp (-z₂)) * (Complex.exp z₁ * Complex.exp z₂) := by
      linear_combination hmul
    linear_combination hstep - Complex.exp z₂ * he1 + Complex.exp z₁ * he2
  rcases mul_eq_zero.mp hprod with hexp | hsum
  · rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, sub_zero, mul_one, Complex.mul_re, Complex.re_ofNat] at him
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos, h1.2.1, h1.2.2, h2.2.1, h2.2.2]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith [Real.pi_pos, h1.2.1, h1.2.2, h2.2.1, h2.2.2]
    subst hk0; simpa using hk
  · exfalso
    rw [sub_eq_zero] at hsum
    have hnorm := congrArg norm hsum
    rw [Complex.norm_exp, norm_one, Complex.add_re] at hnorm
    have hgt : 1 < Real.exp (z₁.re + z₂.re) := Real.one_lt_exp_iff.mpr (add_pos h1.1 h2.1)
    linarith

/-- **Exact Agreement on the Open Lower Half-Plane:**
Whenever `ζ.im < 0`, `isingGammaQ2 ζ = isingGamma ζ`! -/
public theorem isingGammaQ2_eq_isingGamma_of_im_neg {ζ : ℂ} (him : ζ.im < 0) :
    isingGammaQ2 ζ = isingGamma ζ := by
  have hζ1 : ζ ∈ isingSlitDomain := by
    refine ⟨Or.inr (by simp; linarith), Or.inl (by simp; linarith)⟩
  have hζ2 : ζ ∈ isingSlitDomainQ2 := mem_isingSlitDomainQ2_of_im_neg him
  have hζ'_im : (-starRingEnd ℂ ζ).im < 0 := by simp [him]
  have hζ' : -starRingEnd ℂ ζ ∈ isingSlitDomain := (neg_conj_mem_isingSlitDomain_iff ζ).mpr hζ2
  have hp1 := isingGamma_re_pos_and_sinh_lb_of_im_neg hζ1 him
  have hp' := isingGamma_re_pos_and_sinh_lb_of_im_neg hζ' hζ'_im
  have hp2 : 0 < (isingGammaQ2 ζ).re ∧ -Real.pi < (isingGammaQ2 ζ).im ∧ (isingGammaQ2 ζ).im < 0 := by
    unfold isingGammaQ2
    refine ⟨by simpa using hp'.1, ?_, ?_⟩
    · simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul]
      linarith [hp'.2.2.1]
    · simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul]
      linarith [hp'.2.1]
  exact cosh_inj_on_physical_strip hp2 ⟨hp1.1, hp1.2.1, hp1.2.2.1⟩
    ((cosh_isingGammaQ2 hζ2).trans (cosh_isingGamma hζ1).symm)

/-- Q2 physical dispersion `isingDispQ2 s z = isingGammaQ2 (s + s⁻¹ - cos z)`. -/
@[expose] noncomputable def isingDispQ2 (s z : ℂ) : ℂ :=
  isingGammaQ2 (s + s⁻¹ - Complex.cos z)

/-- Open disk-side Q2 collar around `C ∈ (-C_max, -C_min)` (`0 < C_min < C_max < 2`),
defined as the exact image of `isingCollarOpen C_min C_max E₀` under `s ↦ -star s`. -/
@[expose] def isingCollarOpenQ2 (C_min C_max E₀ : ℝ) : Set ℂ :=
  (fun s => -starRingEnd ℂ s) '' isingCollarOpen C_min C_max E₀

/-- Closed disk-side Q2 collar around `C ∈ [-C_max, -C_min]`. -/
@[expose] def isingCollarBarQ2 (C_min C_max E₀ : ℝ) : Set ℂ :=
  (fun s => -starRingEnd ℂ s) '' isingCollarBar C_min C_max E₀

lemma mem_isingCollarOpenQ2_iff {C_min C_max E₀ : ℝ} {s : ℂ} :
    s ∈ isingCollarOpenQ2 C_min C_max E₀ ↔ -starRingEnd ℂ s ∈ isingCollarOpen C_min C_max E₀ := by
  constructor
  · rintro ⟨v, hv, rfl⟩; simpa [map_neg] using hv
  · intro hs; exact ⟨-starRingEnd ℂ s, hs, by simp [map_neg]⟩

lemma mem_isingCollarBarQ2_iff {C_min C_max E₀ : ℝ} {s : ℂ} :
    s ∈ isingCollarBarQ2 C_min C_max E₀ ↔ -starRingEnd ℂ s ∈ isingCollarBar C_min C_max E₀ := by
  constructor
  · rintro ⟨v, hv, rfl⟩; simpa [map_neg] using hv
  · intro hs; exact ⟨-starRingEnd ℂ s, hs, by simp [map_neg]⟩

lemma isingCollarOpenQ2_isOpen (C_min C_max E₀ : ℝ) : IsOpen (isingCollarOpenQ2 C_min C_max E₀) := by
  have heq : isingCollarOpenQ2 C_min C_max E₀ =
      (fun s => -starRingEnd ℂ s) ⁻¹' isingCollarOpen C_min C_max E₀ := by
    ext s; exact mem_isingCollarOpenQ2_iff
  rw [heq]; exact (isingCollarOpen_isOpen C_min C_max E₀).preimage Complex.continuous_conj.neg

lemma isingCollarOpenQ2_subset_bar (C_min C_max E₀ : ℝ) :
    isingCollarOpenQ2 C_min C_max E₀ ⊆ isingCollarBarQ2 C_min C_max E₀ := by
  intro s hs
  exact mem_isingCollarBarQ2_iff.mpr (isingCollarOpen_subset_bar C_min C_max E₀ (mem_isingCollarOpenQ2_iff.mp hs))

/-- Exact reflection identity for the physical prefactor `isingPrefactorAt (-star s) = -star (isingPrefactorAt s)`
on the open first quadrant `{0 < s.re ∧ 0 < s.im}`. -/
lemma isingPrefactorAt_neg_conj {s : ℂ} (hre : 0 < s.re) (him : 0 < s.im) :
    isingPrefactorAt (-starRingEnd ℂ s) = -starRingEnd ℂ (isingPrefactorAt s) := by
  have hslit : 1 - s ^ 4 ∈ Complex.slitPlane := by
    have hre4 : (1 - s ^ 4).re = 1 - ((s.re ^ 2 - s.im ^ 2) ^ 2 - 4 * s.re ^ 2 * s.im ^ 2) := by
      simp only [Complex.sub_re, Complex.one_re, pow_succ, pow_zero, one_mul,
        Complex.mul_re, Complex.mul_im]; ring
    have him4 : (1 - s ^ 4).im = -(4 * s.re * s.im * (s.re ^ 2 - s.im ^ 2)) := by
      simp only [Complex.sub_im, Complex.one_im, pow_succ, pow_zero, one_mul,
        Complex.mul_re, Complex.mul_im]; ring
    by_cases h0 : (1 - s ^ 4).im = 0
    · left; rw [him4, neg_eq_zero] at h0
      have hxy : 0 < 4 * s.re * s.im := by nlinarith
      have hsq : s.re ^ 2 - s.im ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hxy.ne'
      rw [hre4, hsq]; nlinarith [mul_pos (sq_pos_of_pos hre) (sq_pos_of_pos him)]
    · exact Or.inr h0
  have h1s4 : 1 - (-starRingEnd ℂ s) ^ 4 = starRingEnd ℂ (1 - s ^ 4) := by
    simp only [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, neg_sq, map_sub, map_one, map_pow]
  have harg : (1 - s ^ 4).arg ≠ Real.pi := by
    intro hpi
    rcases hslit with hpos | him0
    · have := Complex.arg_eq_pi_iff.mp hpi; linarith
    · exact him0 (Complex.arg_eq_pi_iff.mp hpi).2
  have hcpow : (starRingEnd ℂ (1 - s ^ 4)) ^ ((1 / 4 : ℝ) : ℂ) =
      starRingEnd ℂ ((1 - s ^ 4) ^ ((1 / 4 : ℝ) : ℂ)) := by
    have hne : 1 - s ^ 4 ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hne' : starRingEnd ℂ (1 - s ^ 4) ≠ 0 := by intro h; exact hne ((starRingEnd ℂ).injective (by simpa using h))
    rw [Complex.cpow_def_of_ne_zero hne', Complex.cpow_def_of_ne_zero hne, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.log_conj _ harg]
  unfold isingPrefactorAt
  rw [h1s4, hcpow, map_div₀, div_neg]

/-- `n`-fold periodic cube translation invariance on `angleCube n = [-π, π]^n`:
for any integrable function `f : (Fin n → ℝ) → ℂ` that is `2π`-periodic in every coordinate,
`∫ w in angleCube n, f (fun j => π - w j) = ∫ w in angleCube n, f w`. -/
private lemma integral_angleCube_pi_sub {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf_cont : Continuous f)
    (hf_per : ∀ (w : Fin n → ℝ) (i : Fin n), f (Function.update w i (w i + 2 * Real.pi)) = f w) :
    (∫ w : Fin n → ℝ in angleCube n, f (fun j => Real.pi - w j)) =
      ∫ w : Fin n → ℝ in angleCube n, f w := by
  induction n with
  | zero =>
    have hsub : (fun w : Fin 0 → ℝ => f (fun j => Real.pi - w j)) = f := by
      ext w; congr 1; ext j; exact Fin.elim0 j
    rw [hsub]
  | succ n ih =>
    -- Split `Fin (n + 1)` into `Fin 1` (coordinate 0) and `Fin n` (tail) via `Fin.cons`!
    let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have he_mp : MeasurePreserving e (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have he_img : e '' (Icc (-Real.pi) Real.pi ×ˢ angleCube n) = angleCube (n + 1) := by
      ext w; constructor
      · rintro ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩ i _
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [e, MeasurableEquiv.piFinSuccAbove] using hx
        · simpa [e, MeasurableEquiv.piFinSuccAbove] using hu j trivial
      · intro hw
        refine ⟨(w 0, fun j => w j.succ), ⟨hw 0 trivial, fun j _ => hw j.succ trivial⟩, ?_⟩
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
    have hpull : ∀ g : (Fin (n + 1) → ℝ) → ℂ, Continuous g →
        (∫ w in angleCube (n + 1), g w) =
          ∫ u in angleCube n, ∫ x in Icc (-Real.pi) Real.pi, g (Fin.cons x u) := by
      intro g hg
      rw [← he_img, he_mp.setIntegral_image_emb e.measurableEmbedding]
      have hint : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => g (e p))
          (Icc (-Real.pi) Real.pi ×ˢ angleCube n) (volume.prod volume) := by
        have hcomp : IsCompact (Icc (-Real.pi) Real.pi ×ˢ angleCube n) :=
          isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
        have he_cont : Continuous e := by
          refine continuous_pi fun i => Fin.cases ?_ (fun j => ?_) i
          · change Continuous (fun p : ℝ × (Fin n → ℝ) => p.1); exact continuous_fst
          · change Continuous (fun p : ℝ × (Fin n → ℝ) => p.2 j); exact (continuous_apply j).comp continuous_snd
        exact (hg.comp he_cont).continuousOn.integrableOn_compact hcomp
      have hint' : Integrable (fun p : ℝ × (Fin n → ℝ) => g (e p))
          ((volume.restrict (Icc (-Real.pi) Real.pi)).prod (volume.restrict (angleCube n))) := by
        rw [MeasureTheory.Measure.prod_restrict]; exact hint
      rw [← MeasureTheory.Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint']
      refine setIntegral_congr_fun (measurableSet_angleCube n) fun u _ => ?_
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      congr 1; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
    have hcont_ref : Continuous (fun w : Fin (n + 1) → ℝ => f (fun j => Real.pi - w j)) :=
      hf_cont.comp (continuous_pi fun j => continuous_const.sub (continuous_apply j))
    rw [hpull _ hcont_ref, hpull f hf_cont]
    -- Inner 1D integral: `∫_{-π}^π f(cons (π - x) (π - u)) dx = ∫_{-π}^π f(cons x (π - u)) dx`!
    have hinner : ∀ u : Fin n → ℝ,
        (∫ x in Icc (-Real.pi) Real.pi, f (fun j => Real.pi - (Fin.cons x u : Fin (n + 1) → ℝ) j)) =
          ∫ x in Icc (-Real.pi) Real.pi, f (Fin.cons x (fun j => Real.pi - u j)) := by
      intro u
      have harg : ∀ x : ℝ, (fun j : Fin (n + 1) => Real.pi - (Fin.cons x u : Fin (n + 1) → ℝ) j) =
          Fin.cons (Real.pi - x) (fun j => Real.pi - u j) := by
        intro x; ext i; refine Fin.cases rfl (fun j => rfl) i
      simp_rw [harg]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      let h1 : ℝ → ℂ := fun t => f (Fin.cons t (fun j => Real.pi - u j))
      have h1_per : Function.Periodic h1 (2 * Real.pi) := fun t => by
        dsimp only [h1]
        have hupd : (Fin.cons (t + 2 * Real.pi) (fun j => Real.pi - u j) : Fin (n + 1) → ℝ) =
            Function.update (Fin.cons t (fun j => Real.pi - u j) : Fin (n + 1) → ℝ) 0 (t + 2 * Real.pi) := by
          ext i; refine Fin.cases (by simp) (fun j => by simp) i
        rw [hupd]; exact hf_per _ 0
      have h1_int : IntervalIntegrable h1 volume 0 (2 * Real.pi) :=
        (hf_cont.comp (continuous_pi fun i => Fin.cases continuous_id (fun _ => continuous_const) i)).intervalIntegrable _ _
      calc (∫ x in (-Real.pi)..Real.pi, h1 (Real.pi - x))
          = ∫ t in (0 : ℝ)..(2 * Real.pi), h1 t := by
            have := intervalIntegral.integral_comp_sub_left h1 Real.pi (a := -Real.pi) (b := Real.pi)
            ring_nf at this ⊢; exact this
        _ = ∫ t in (-Real.pi)..(-Real.pi + 2 * Real.pi), h1 t := by
            have hper := h1_per.intervalIntegral_add_eq (-Real.pi) 0
            simpa using hper.symm
        _ = ∫ t in (-Real.pi)..Real.pi, h1 t := by congr 1; ring
    rw [setIntegral_congr_fun (measurableSet_angleCube n) fun u _ => hinner u]
    -- Apply IH to `F u := ∫ x in Icc (-π) π, f (Fin.cons x u)`!
    let F : (Fin n → ℝ) → ℂ := fun u => ∫ x in Icc (-Real.pi) Real.pi, f (Fin.cons x u)
    have hF_cont : Continuous F := by
      rw [continuous_iff_continuousAt]
      intro u₀
      have hcomp_prod : IsCompact (Metric.closedBall u₀ 1 ×ˢ Icc (-Real.pi) Real.pi) :=
        (isCompact_closedBall u₀ 1).prod isCompact_Icc
      have hcont_prod : Continuous (fun p : (Fin n → ℝ) × ℝ => f (Fin.cons p.2 p.1)) :=
        hf_cont.comp (continuous_pi fun i => Fin.cases continuous_snd
          (fun j => (continuous_apply j).comp continuous_fst) i)
      obtain ⟨M, hM⟩ := hcomp_prod.exists_bound_of_continuousOn hcont_prod.continuousOn
      have hcont_ball : ContinuousOn F (Metric.ball u₀ 1) := by
        refine MeasureTheory.continuousOn_of_dominated
          (μ := volume.restrict (Icc (-Real.pi) Real.pi)) (bound := fun _ => max M 0) ?_ ?_ ?_ ?_
        · intro u _
          exact (hf_cont.comp (continuous_pi fun i =>
            Fin.cases continuous_id (fun _ => continuous_const) i)).aestronglyMeasurable
        · intro u hu
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          exact (hM (u, x) ⟨Metric.ball_subset_closedBall hu, hx⟩).trans (le_max_left M 0)
        · exact integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
          exact (hf_cont.comp (continuous_pi fun i =>
            Fin.cases continuous_const (fun j => continuous_apply j) i)).continuousOn
      exact hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
    have hF_per : ∀ (u : Fin n → ℝ) (i : Fin n),
        F (Function.update u i (u i + 2 * Real.pi)) = F u := by
      intro u i
      dsimp only [F]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      have hupd : (Fin.cons x (Function.update u i (u i + 2 * Real.pi)) : Fin (n + 1) → ℝ) =
          Function.update (Fin.cons x u : Fin (n + 1) → ℝ) i.succ (u i + 2 * Real.pi) := by
        ext k; refine Fin.cases (by simp [Function.update, (Fin.succ_ne_zero i).symm]) (fun j => ?_) k
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update, hji, Fin.succ_inj]
      rw [hupd]; exact hf_per (Fin.cons x u) i.succ
    exact ih hF_cont hF_per

private lemma exp_int_mul_I_pi (k : ℤ) :
    Complex.exp ((k : ℂ) * (Complex.I * (Real.pi : ℂ))) = (-1 : ℂ) ^ k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, Complex.exp_add, show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
    have hih : Complex.exp ((m : ℂ) * ((Real.pi : ℂ) * Complex.I)) = (-1 : ℂ) ^ (m : ℤ) := by
      simpa [mul_comm Complex.I] using ih
    rw [hih, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  | pred m ih =>
    have hcast : (((-(m : ℤ) - 1 : ℤ) : ℂ) * (Complex.I * (Real.pi : ℂ))) =
        ((-(m : ℤ) : ℂ) * (Complex.I * (Real.pi : ℂ))) - ((Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hcast, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    have hih : Complex.exp ((-(m : ℤ) : ℂ) * (Complex.I * (Real.pi : ℂ))) = (-1 : ℂ) ^ (-(m : ℤ)) := by
      simpa using ih
    rw [hih, zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0), inv_neg, inv_one, mul_neg_one]

private lemma neg_one_zpow_odd_pow {k : ℤ} {n : ℕ} (hn : Odd n) :
    ((-1 : ℂ) ^ k) ^ n = (-1 : ℂ) ^ k := by
  rw [← zpow_natCast, ← _root_.zpow_mul]
  obtain ⟨m, rfl⟩ := hn
  have heq : k * ((2 * m + 1 : ℕ) : ℤ) = k + 2 * (k * (m : ℤ)) := by push_cast; ring
  rw [heq, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_mul,
    show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow, mul_one]

/-- **Exact Physical Site-Integral Reflection Identity (`s ↦ -star s`, `w ↦ π - w`):**
For every odd `n`, every `(M, N)`, and every `s ∈ isingCollarOpen C_min C_max E₀`,
`isingPhysicalSiteIntegral n M N (-star s) = (-1)^(M + N + 1) * star (isingPhysicalSiteIntegral n M N s)`. -/
public theorem isingPhysicalSiteIntegral_neg_conj {n : ℕ} (hn : Odd n) (M : ℤ) (N : ℕ)
    {C_min C_max E₀ : ℝ} {s : ℂ} (hs : s ∈ isingCollarOpen C_min C_max E₀) :
    isingPhysicalSiteIntegral n M N (-starRingEnd ℂ s) =
      (-1 : ℂ) ^ (M + (N : ℤ) + 1) * starRingEnd ℂ (isingPhysicalSiteIntegral n M N s) := by
  set s₂ : ℂ := -starRingEnd ℂ s
  have hσ2 : s₂ + s₂⁻¹ = -starRingEnd ℂ (s + s⁻¹) := by
    dsimp only [s₂]; simp only [map_add, map_inv₀, inv_neg]; ring
  have hσ_im_neg : (s + s⁻¹).im < 0 := by linarith [hs.2.2.2.2.1]
  have hσ2_im_neg : (s₂ + s₂⁻¹).im < 0 := by
    rw [hσ2, Complex.neg_im, Complex.conj_im, neg_neg]; exact hσ_im_neg
  have hdisp_ref : ∀ w : ℝ,
      isingDisp s₂ (w : ℂ) = starRingEnd ℂ (isingDisp s ((Real.pi - w : ℝ) : ℂ)) - Complex.I * (Real.pi : ℂ) := by
    intro w
    have hζ2_im : (s₂ + s₂⁻¹ - Complex.cos (w : ℂ)).im < 0 := by
      rw [Complex.sub_im, ← Complex.ofReal_cos, Complex.ofReal_im, sub_zero]; exact hσ2_im_neg
    have hζ_eq : s₂ + s₂⁻¹ - Complex.cos (w : ℂ) =
        -starRingEnd ℂ (s + s⁻¹ - Complex.cos ((Real.pi - w : ℝ) : ℂ)) := by
      rw [hσ2, ← Complex.ofReal_cos, ← Complex.ofReal_cos, Real.cos_pi_sub, map_sub,
        Complex.conj_ofReal, Complex.ofReal_neg]; ring
    unfold isingDisp
    rw [← isingGammaQ2_eq_isingGamma_of_im_neg hζ2_im, hζ_eq, isingGammaQ2_neg_conj]
  -- Define the integrand `g₁ w` at `s` and `g₂ w` at `s₂`, and check `g₂ w = (-1)^(M+N+1) * star (g₁ (π - w))`!
  let g₁ : (Fin n → ℝ) → ℂ := fun w =>
    isingSiteAmp n (fun t : ℝ => (t : ℂ)) (fun _ : ℝ => (1 : ℂ)) w s *
      ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp s (w j : ℂ) + Complex.I * (M : ℂ) * (w j : ℂ))
  let g₂ : (Fin n → ℝ) → ℂ := fun w =>
    isingSiteAmp n (fun t : ℝ => (t : ℂ)) (fun _ : ℝ => (1 : ℂ)) w s₂ *
      ∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp s₂ (w j : ℂ) + Complex.I * (M : ℂ) * (w j : ℂ))
  have hg_pt : ∀ w : Fin n → ℝ,
      g₂ w = (-1 : ℂ) ^ (M + (N : ℤ) + 1) * starRingEnd ℂ (g₁ (fun j => Real.pi - w j)) := by
    intro w
    let u : Fin n → ℝ := fun j => Real.pi - w j
    have hsinh_ref : ∀ j : Fin n,
        Complex.sinh (isingDisp s₂ (w j : ℂ)) = -starRingEnd ℂ (Complex.sinh (isingDisp s (u j : ℂ))) := by
      intro j
      rw [hdisp_ref (w j), ← Complex.sinh_conj, Complex.sinh, Complex.sinh]
      set γ := starRingEnd ℂ (isingDisp s (u j : ℂ))
      have h1 : Complex.exp (γ - Complex.I * (Real.pi : ℂ)) = -Complex.exp γ := by
        rw [sub_eq_add_neg, Complex.exp_add,
          show -(Complex.I * (Real.pi : ℂ)) = -((Real.pi : ℂ) * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
      have h2 : Complex.exp (-(γ - Complex.I * (Real.pi : ℂ))) = -Complex.exp (-γ) := by
        rw [neg_sub, sub_eq_add_neg, Complex.exp_add,
          show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
          Complex.exp_pi_mul_I, neg_one_mul]
      rw [h1, h2]; ring
    have h1body : (∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp s₂ (w j : ℂ)))⁻¹ * 1) =
        (-1 : ℂ) * starRingEnd ℂ (∏ j : Fin n, (2 * Real.pi * Complex.sinh (isingDisp s (u j : ℂ)))⁻¹ * 1) := by
      rw [map_prod]
      have hterm : ∀ j : Fin n,
          (2 * Real.pi * Complex.sinh (isingDisp s₂ (w j : ℂ)))⁻¹ * 1 =
          (-1 : ℂ) * starRingEnd ℂ ((2 * Real.pi * Complex.sinh (isingDisp s (u j : ℂ)))⁻¹ * 1) := by
        intro j
        rw [hsinh_ref j]
        simp only [mul_one, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
        rw [mul_neg, inv_neg]; ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hn.neg_one_pow]
    have hpair : (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        isingPairKernel (w p.1 : ℂ) (w p.2 : ℂ) (isingDisp s₂ (w p.1 : ℂ)) (isingDisp s₂ (w p.2 : ℂ)) ^ 2) =
        starRingEnd ℂ (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          isingPairKernel (u p.1 : ℂ) (u p.2 : ℂ) (isingDisp s (u p.1 : ℂ)) (isingDisp s (u p.2 : ℂ)) ^ 2) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun p _ => ?_
      unfold isingPairKernel
      rw [map_pow, map_div₀, div_pow, div_pow]
      congr 1
      · have hdiff : ((w p.1 : ℂ) - (w p.2 : ℂ)) / 2 = -(((u p.1 : ℂ) - (u p.2 : ℂ)) / 2) := by
          dsimp only [u]; push_cast; ring
        rw [hdiff, Complex.sin_neg, neg_sq, ← Complex.sin_conj]
        simp only [map_div₀, map_sub, Complex.conj_ofReal, map_ofNat]
      · have hsum : (isingDisp s₂ (w p.1 : ℂ) + isingDisp s₂ (w p.2 : ℂ)) / 2 =
            starRingEnd ℂ ((isingDisp s (u p.1 : ℂ) + isingDisp s (u p.2 : ℂ)) / 2) -
              Complex.I * (Real.pi : ℂ) := by
          rw [hdisp_ref (w p.1), hdisp_ref (w p.2)]
          simp only [map_div₀, map_add, map_ofNat]; ring
        rw [hsum, ← Complex.sinh_conj]
        set γp := starRingEnd ℂ ((isingDisp s (u p.1 : ℂ) + isingDisp s (u p.2 : ℂ)) / 2)
        have hsh : Complex.sinh (γp - Complex.I * (Real.pi : ℂ)) = -Complex.sinh γp := by
          rw [Complex.sinh, Complex.sinh]
          have h1 : Complex.exp (γp - Complex.I * (Real.pi : ℂ)) = -Complex.exp γp := by
            rw [sub_eq_add_neg, Complex.exp_add,
              show -(Complex.I * (Real.pi : ℂ)) = -((Real.pi : ℂ) * Complex.I) by ring,
              Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
          have h2 : Complex.exp (-(γp - Complex.I * (Real.pi : ℂ))) = -Complex.exp (-γp) := by
            rw [neg_sub, sub_eq_add_neg, Complex.exp_add,
              show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
              Complex.exp_pi_mul_I, neg_one_mul]
          rw [h1, h2]; ring
        rw [hsh, neg_sq]
    have hexp : (∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp s₂ (w j : ℂ) + Complex.I * (M : ℂ) * (w j : ℂ))) =
        (-1 : ℂ) ^ (M + (N : ℤ)) *
          starRingEnd ℂ (∏ j : Fin n, Complex.exp (-(N : ℂ) * isingDisp s (u j : ℂ) + Complex.I * (M : ℂ) * (u j : ℂ))) := by
      rw [map_prod]
      have hterm : ∀ j : Fin n,
          Complex.exp (-(N : ℂ) * isingDisp s₂ (w j : ℂ) + Complex.I * (M : ℂ) * (w j : ℂ)) =
          (-1 : ℂ) ^ (M + (N : ℤ)) *
            starRingEnd ℂ (Complex.exp (-(N : ℂ) * isingDisp s (u j : ℂ) + Complex.I * (M : ℂ) * (u j : ℂ))) := by
        intro j
        rw [← Complex.exp_conj, hdisp_ref (w j)]
        have harg : -(N : ℂ) * (starRingEnd ℂ (isingDisp s (u j : ℂ)) - Complex.I * (Real.pi : ℂ)) +
              Complex.I * (M : ℂ) * (w j : ℂ) =
            ((M + (N : ℤ) : ℤ) : ℂ) * (Complex.I * (Real.pi : ℂ)) +
              starRingEnd ℂ (-(N : ℂ) * isingDisp s (u j : ℂ) + Complex.I * (M : ℂ) * (u j : ℂ)) := by
          simp only [map_add, map_mul, map_neg, map_natCast, map_intCast, Complex.conj_I,
            Complex.conj_ofReal, u]
          push_cast; ring
        rw [harg, Complex.exp_add, exp_int_mul_I_pi]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        neg_one_zpow_odd_pow hn]
    dsimp only [g₁, g₂, isingSiteAmp]
    rw [h1body, hpair, hexp, map_mul, map_mul, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    ring
  -- Continuity and `2π`-periodicity of `g₁`!
  have hmem_slit : ∀ w : ℝ, s + s⁻¹ - Complex.cos (w : ℂ) ∈ isingSlitDomain := by
    intro w
    set ζ : ℂ := s + s⁻¹ - Complex.cos (w : ℂ)
    have him : ζ.im < 0 := by
      dsimp only [ζ]; rw [Complex.sub_im, ← Complex.ofReal_cos, Complex.ofReal_im, sub_zero]; exact hσ_im_neg
    exact ⟨Or.inr (by simp; linarith), Or.inl (by simp; linarith)⟩
  have hdisp_cont : Continuous (fun w : ℝ => isingDisp s (w : ℂ)) := by
    have hcont_arg : Continuous (fun w : ℝ => s + s⁻¹ - Complex.cos (w : ℂ)) := by fun_prop
    refine continuous_iff_continuousAt.mpr fun w => ?_
    exact ContinuousAt.comp (g := isingGamma) (f := fun t : ℝ => s + s⁻¹ - Complex.cos (t : ℂ))
      (differentiableOn_isingGamma.continuousOn.continuousAt
        (isingSlitDomain_isOpen.mem_nhds (hmem_slit w))) hcont_arg.continuousAt
  have hg₁_cont : Continuous g₁ := by
    dsimp only [g₁, isingSiteAmp]
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · refine continuous_finsetProd _ fun j _ => (Continuous.inv₀ ?_ ?_).mul continuous_const
      · exact continuous_const.mul (Complex.continuous_sinh.comp (hdisp_cont.comp (continuous_apply j)))
      · intro w
        exact mul_ne_zero (by positivity) (sinh_isingGamma_ne_zero (hmem_slit (w j)))
    · refine continuous_finsetProd _ fun p _ => Continuous.pow ?_ 2
      unfold isingPairKernel
      refine Continuous.div (Complex.continuous_sin.comp ?_) (Complex.continuous_sinh.comp ?_) ?_
      · exact ((Complex.continuous_ofReal.comp (continuous_apply p.1)).sub
          (Complex.continuous_ofReal.comp (continuous_apply p.2))).div_const 2
      · exact ((hdisp_cont.comp (continuous_apply p.1)).add
          (hdisp_cont.comp (continuous_apply p.2))).div_const 2
      · intro w
        exact ising_pair_sinh_ne_zero_on_slitDomain (hmem_slit (w p.1)) (hmem_slit (w p.2))
    · refine continuous_finsetProd _ fun j _ => Complex.continuous_exp.comp ?_
      exact (continuous_const.mul (hdisp_cont.comp (continuous_apply j))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j)))
  have hg₁_per : ∀ (w : Fin n → ℝ) (i : Fin n), g₁ (Function.update w i (w i + 2 * Real.pi)) = g₁ w := by
    intro w i
    have hdisp_upd : ∀ k : Fin n, isingDisp s ((Function.update w i (w i + 2 * Real.pi) k : ℝ) : ℂ) =
        isingDisp s (w k : ℂ) := by
      intro k; by_cases hki : k = i
      · subst hki; simp [isingDisp, Complex.cos_add_two_pi]
      · simp [Function.update, hki]
    have hsin_sq : ∀ k₁ k₂ : Fin n,
        Complex.sin (((Function.update w i (w i + 2 * Real.pi) k₁ : ℝ) -
          (Function.update w i (w i + 2 * Real.pi) k₂ : ℝ)) / 2 : ℂ) ^ 2 =
        Complex.sin (((w k₁ : ℂ) - (w k₂ : ℂ)) / 2) ^ 2 := by
      intro k₁ k₂
      by_cases h1 : k₁ = i <;> by_cases h2 : k₂ = i
      · subst h1 h2; simp
      · subst h1; simp only [Function.update_self, Function.update_of_ne h2]
        have hrew : ((w k₁ : ℂ) + (2 * Real.pi : ℂ) - (w k₂ : ℂ)) / 2 =
            ((w k₁ : ℂ) - (w k₂ : ℂ)) / 2 + (Real.pi : ℂ) := by ring
        push_cast; rw [hrew, Complex.sin_add_pi, neg_sq]
      · subst h2; simp only [Function.update_self, Function.update_of_ne h1]
        have hrew : ((w k₁ : ℂ) - ((w k₂ : ℂ) + (2 * Real.pi : ℂ))) / 2 =
            ((w k₁ : ℂ) - (w k₂ : ℂ)) / 2 - (Real.pi : ℂ) := by ring
        push_cast; rw [hrew, Complex.sin_sub_pi, neg_sq]
      · simp [Function.update, h1, h2]
    have hexp_upd : ∀ k : Fin n,
        Complex.exp (Complex.I * (M : ℂ) * ((Function.update w i (w i + 2 * Real.pi) k : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (M : ℂ) * (w k : ℂ)) := by
      intro k; by_cases hki : k = i
      · subst hki; simp only [Function.update_self, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        rw [mul_add, Complex.exp_add,
          show Complex.I * (M : ℂ) * (2 * (Real.pi : ℂ)) = (M : ℂ) * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · simp [Function.update, hki]
    dsimp only [g₁, isingSiteAmp, isingPairKernel]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun k _ => by rw [hdisp_upd k]
      · refine Finset.prod_congr rfl fun p _ => by
          rw [div_pow, div_pow, hdisp_upd p.1, hdisp_upd p.2, hsin_sq p.1 p.2]
    · refine Finset.prod_congr rfl fun k _ => by
        rw [Complex.exp_add, Complex.exp_add, hdisp_upd k, hexp_upd k]
  -- Assemble the integral identity via `Complex.conjCLE.integral_comp_comm` + `integral_angleCube_pi_sub`!
  unfold isingPhysicalSiteIntegral isingSiteIntegralOnContour
  change ((n.factorial : ℂ)⁻¹) * (∫ w in angleCube n, g₂ w) =
    (-1 : ℂ) ^ (M + (N : ℤ) + 1) * starRingEnd ℂ (((n.factorial : ℂ)⁻¹) * (∫ w in angleCube n, g₁ w))
  have hcube_comp : IsCompact (angleCube n) := isCompact_univ_pi fun _ => isCompact_Icc
  have hg₁_int : IntegrableOn g₁ (angleCube n) volume := hg₁_cont.continuousOn.integrableOn_compact hcube_comp
  have hg₁_ref_int : IntegrableOn (fun w => g₁ (fun j => Real.pi - w j)) (angleCube n) volume :=
    (hg₁_cont.comp (continuous_pi fun j => continuous_const.sub (continuous_apply j))).continuousOn.integrableOn_compact hcube_comp
  have hint_eq : (∫ w in angleCube n, g₂ w) =
      (-1 : ℂ) ^ (M + (N : ℤ) + 1) * starRingEnd ℂ (∫ w in angleCube n, g₁ w) := by
    calc (∫ w in angleCube n, g₂ w)
        = ∫ w in angleCube n, (-1 : ℂ) ^ (M + (N : ℤ) + 1) *
            starRingEnd ℂ (g₁ (fun j => Real.pi - w j)) := by
          refine setIntegral_congr_fun (measurableSet_angleCube n) fun w _ => hg_pt w
      _ = (-1 : ℂ) ^ (M + (N : ℤ) + 1) *
            ∫ w in angleCube n, Complex.conjCLE (g₁ (fun j => Real.pi - w j)) := by
          rw [MeasureTheory.integral_const_mul]; rfl
      _ = (-1 : ℂ) ^ (M + (N : ℤ) + 1) *
            Complex.conjCLE (∫ w in angleCube n, g₁ (fun j => Real.pi - w j)) := by
          congr 1
          exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hg₁_ref_int
      _ = (-1 : ℂ) ^ (M + (N : ℤ) + 1) * starRingEnd ℂ (∫ w in angleCube n, g₁ w) := by
          rw [integral_angleCube_pi_sub hg₁_cont hg₁_per]; rfl
  rw [hint_eq, map_mul, map_inv₀, map_natCast]; ring

/-- Lattice-site reflection identity for `isingLatticeSiteIntegral n q (-star s)`! -/
public theorem isingLatticeSiteIntegral_neg_conj {n : ℕ} (hn : Odd n) (q : ℤ × ℤ)
    {C_min C_max E₀ : ℝ} {s : ℂ} (hs : s ∈ isingCollarOpen C_min C_max E₀) :
    isingLatticeSiteIntegral n q (-starRingEnd ℂ s) =
      (-1 : ℂ) ^ (q.1 + q.2 + 1) * starRingEnd ℂ (isingLatticeSiteIntegral n q s) := by
  unfold isingLatticeSiteIntegral
  rw [isingPhysicalSiteIntegral_neg_conj hn (canonicalLatM q) (canonicalLatN q) hs]
  congr 1
  -- Show `canonicalLatM q + canonicalLatN q ≡ q.1 + q.2 (mod 2)`!
  have hpar : ∃ k : ℤ, canonicalLatM q + (canonicalLatN q : ℤ) + 1 = (q.1 + q.2 + 1) + 2 * k := by
    have habs_par : ∀ a : ℤ, ∃ t : ℤ, (a.natAbs : ℤ) = a + 2 * t := fun a => by
      rcases le_or_gt 0 a with ha | ha
      · exact ⟨0, by rw [Int.natAbs_of_nonneg ha]; ring⟩
      · exact ⟨-a, by rw [Int.ofNat_natAbs_of_nonpos ha.le]; ring⟩
    unfold canonicalLatM canonicalLatN latticeRadius
    split_ifs with h
    · rw [max_eq_right h]; obtain ⟨t, ht⟩ := habs_par q.2; exact ⟨t, by linarith⟩
    · push Not at h; rw [max_eq_left h.le]; obtain ⟨t, ht⟩ := habs_par q.1; exact ⟨t, by linarith⟩
  obtain ⟨k, hk⟩ := hpar
  rw [hk, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_mul,
    show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow, mul_one]

/-- Uniform `C^k` bounds for `isingPrefactorAt` on every compact Q2 collar `isingCollarBarQ2`. -/
lemma isingPrefactorAt_collarQ2_Ck_bounds {C_min C_max E₀ : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2) (hE₀ : 0 < E₀) (k : ℕ) :
    DifferentiableOn ℂ isingPrefactorAt (isingCollarOpenQ2 C_min C_max E₀) ∧
    ∃ M_b ≥ 0,
      (∀ r ≤ k, ContinuousOn (iteratedDeriv r isingPrefactorAt) (isingCollarBarQ2 C_min C_max E₀)) ∧
      (∀ r ≤ k, ∀ s ∈ isingCollarBarQ2 C_min C_max E₀, ‖iteratedDeriv r isingPrefactorAt s‖ ≤ M_b) := by
  let Q₁ : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im}
  let Q₂ : Set ℂ := (fun s => -starRingEnd ℂ s) '' Q₁
  have hQ₁_open : IsOpen Q₁ :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hQ₂_open : IsOpen Q₂ := by
    have hinvol : Q₂ = (fun s => -starRingEnd ℂ s) ⁻¹' Q₁ := by
      ext z; constructor
      · rintro ⟨v, hv, rfl⟩; simpa [map_neg] using hv
      · intro hz; exact ⟨-starRingEnd ℂ z, hz, by simp [map_neg]⟩
    rw [hinvol]; exact hQ₁_open.preimage Complex.continuous_conj.neg
  have hbar_sub : isingCollarBarQ2 C_min C_max E₀ ⊆ Q₂ := by
    rintro s ⟨v, hv, rfl⟩; exact ⟨v, ⟨hv.1, hv.2.1⟩, rfl⟩
  have hopen_sub : isingCollarOpenQ2 C_min C_max E₀ ⊆ Q₂ :=
    (isingCollarOpenQ2_subset_bar C_min C_max E₀).trans hbar_sub
  have hdiff_Q₂ : DifferentiableOn ℂ isingPrefactorAt Q₂ := by
    have heq : ∀ s ∈ Q₂, isingPrefactorAt s = -starRingEnd ℂ (isingPrefactorAt (-starRingEnd ℂ s)) := by
      rintro s ⟨v, hv, rfl⟩
      simp only [map_neg, Complex.conj_conj, neg_neg]
      exact isingPrefactorAt_neg_conj hv.1 hv.2
    exact (differentiableOn_neg_conj_reflection hQ₁_open isingPrefactorAt_firstQuadrant_differentiableOn).neg.congr heq
  obtain ⟨_, M_b, hMb, _, hb_bd⟩ := isingPrefactorAt_collar_Ck_bounds hC0 hC_le hC2 hE₀ k
  refine ⟨hdiff_Q₂.mono hopen_sub, M_b, hMb,
    fun r _ => (HoloRing.differentiableOn_iteratedDeriv_of_isOpen' hQ₂_open hdiff_Q₂ r).continuousOn.mono hbar_sub,
    fun r hr s hs => ?_⟩
  have hiter_eq : iteratedDeriv r isingPrefactorAt s =
      -((-1 : ℂ) ^ r * starRingEnd ℂ (iteratedDeriv r isingPrefactorAt (-starRingEnd ℂ s))) := by
    have hev : isingPrefactorAt =ᶠ[𝓝 s] fun z => -starRingEnd ℂ (isingPrefactorAt (-starRingEnd ℂ z)) := by
      filter_upwards [hQ₂_open.mem_nhds (hbar_sub hs)] with z hz
      obtain ⟨v, hv, rfl⟩ := hz
      simp only [map_neg, Complex.conj_conj, neg_neg]
      exact isingPrefactorAt_neg_conj hv.1 hv.2
    rw [hev.iteratedDeriv_eq r, iteratedDeriv_fun_neg,
      iteratedDeriv_neg_conj_reflection hQ₁_open isingPrefactorAt_firstQuadrant_differentiableOn r s (hbar_sub hs)]
  rw [hiter_eq, norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_conj]
  exact hb_bd r hr (-starRingEnd ℂ s) (mem_isingCollarBarQ2_iff.mp hs)

/-- **UNCONDITIONAL Q2 BRIDGE 1 (`prop21_physical_Q2_derive_eq4_and_eq5`):**
Transfers Proposition 2.1's exact physical tail `C^k` estimates (`hF_eq4` and `hF_eq5`) verbatim
from first-quadrant collars to second-quadrant collars `isingCollarBarQ2 C_min C_max E₀` via the
exact holomorphic reflection `F_Q2 n q s = (-1)^(q.1 + q.2 + 1) * star (F_ext n q (-star s))`! -/
public theorem prop21_physical_Q2_derive_eq4_and_eq5 {C_min C_max : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2) (k : ℕ) :
    ∃ E₀ > 0,
      ∃ (F_ext : ℕ → (ℤ × ℤ) → ℂ → ℂ) (B₁ : ℝ) (_hB₁ : 0 ≤ B₁) (c_γ : ℝ) (_hcγ : 0 ≤ c_γ)
        (C_many : ℝ) (_hCmany : 0 ≤ C_many) (C_few : ℕ → ℝ) (_hCfew : ∀ n, 0 ≤ C_few n),
        (∀ n, Odd n → ∀ q : ℤ × ℤ, ∀ s ∈ isingCollarOpenQ2 C_min C_max E₀,
          F_ext n q s = isingLatticeSiteIntegral n q s) ∧
        (∀ n q, DifferentiableOn ℂ (F_ext n q) (isingCollarOpenQ2 C_min C_max E₀)) ∧
        (∀ n r q, ContinuousOn (iteratedDeriv r (F_ext n q)) (isingCollarBarQ2 C_min C_max E₀)) ∧
        (∀ n, Odd n → ∀ r ≤ k, ∀ q : ℤ × ℤ, ∀ s ∈ isingCollarBarQ2 C_min C_max E₀,
          ‖iteratedDeriv r (F_ext n q) s‖ ≤
            C_many * (B₁ ^ n * ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / (n.factorial : ℝ)) *
              (1 + c_γ * (n : ℝ) * (latticeRadius q : ℝ)) ^ r *
              (1 + (latticeRadius q : ℝ)) ^ (-(n : ℝ) / 2)) ∧
        (∀ n, Odd n → ∀ r ≤ k, ∀ q : ℤ × ℤ, ∀ s ∈ isingCollarBarQ2 C_min C_max E₀,
          ‖iteratedDeriv r (F_ext n q) s‖ ≤
            C_few n * (1 + (latticeRadius q : ℝ)) ^ ((r : ℝ) - (n : ℝ) ^ 2 / 2)) := by
  obtain ⟨E₀, hE₀_pos, F₁, B₁, hB₁, c_γ, hcγ, C_many, hCmany, C_few, hCfew,
      hF₁_eq, hF₁_diff, hF₁_cont, hF₁_eq4, hF₁_eq5⟩ :=
    prop21_physical_derive_eq4_and_eq5 hC0 hC_le hC2 k
  let F₂ : ℕ → (ℤ × ℤ) → ℂ → ℂ := fun n q s =>
    (-1 : ℂ) ^ (q.1 + q.2 + 1) * starRingEnd ℂ (F₁ n q (-starRingEnd ℂ s))
  -- Note: `F₁ n q` is differentiable on `isingCollarOpen` and its derivatives are continuous on `isingCollarBar`.
  -- Actually `iteratedDeriv r (F₂ n q) s = (-1)^(q.1+q.2+1) * (-1)^r * star (iteratedDeriv r (F₁ n q) (-star s))`
  -- on `isingCollarOpenQ2`, and by density of `isingCollarOpenQ2`? Wait: `F₁ n q` is defined on a slightly
  -- larger open neighborhood in `prop21_physical_derive_eq4_and_eq5`, OR we check `iteratedDeriv` on `isingCollarBarQ2`!
  -- Wait: for `ising_prop21_prime_saddle_non_cancellation_capstone`, `hF_cont` is on `U_bar`,
  -- and we only need `ContinuousOn (iteratedDeriv r (F₂ n q)) (isingCollarBarQ2 C_min C_max E₀)`!
  -- Let's check: does `F₁ n q` have `iteratedDeriv r (F₂ n q)` matching at boundary points of `isingCollarBarQ2`?
  -- YES! Because `iteratedDeriv r (fun s => star (f (-star s))) s = (-1)^r * star (iteratedDeriv r f (-star s))`
  -- holds AT EVERY POINT `s` (even boundary points!), via `hasDerivAt_neg_conj_reflection` and `deriv_neg_conj_reflection`!
  have hderiv_all : ∀ (f : ℂ → ℂ) (z : ℂ),
      deriv (fun u : ℂ => starRingEnd ℂ (f (-starRingEnd ℂ u))) z =
        -starRingEnd ℂ (deriv f (-starRingEnd ℂ z)) := by
    intro f z
    by_cases hd : DifferentiableAt ℂ f (-starRingEnd ℂ z)
    · exact (hasDerivAt_neg_conj_reflection hd.hasDerivAt).deriv
    · have hnd : ¬ DifferentiableAt ℂ (fun u : ℂ => starRingEnd ℂ (f (-starRingEnd ℂ u))) z := by
        intro h
        apply hd
        have hback := hasDerivAt_neg_conj_reflection
          (f := fun u : ℂ => starRingEnd ℂ (f (-starRingEnd ℂ u))) (z := -starRingEnd ℂ z)
          (by
            have hz_eq : -starRingEnd ℂ (-starRingEnd ℂ z) = z := by simp [map_neg]
            rw [hz_eq]; exact h.hasDerivAt)
        have hfn : (fun u : ℂ => starRingEnd ℂ (starRingEnd ℂ (f (-starRingEnd ℂ (-starRingEnd ℂ u))))) = f := by
          ext u; simp [map_neg]
        rw [hfn] at hback
        exact hback.differentiableAt
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, map_zero, neg_zero]
  have hiter_all : ∀ (f : ℂ → ℂ) (r : ℕ) (z : ℂ),
      iteratedDeriv r (fun u : ℂ => starRingEnd ℂ (f (-starRingEnd ℂ u))) z =
        (-1 : ℂ) ^ r * starRingEnd ℂ (iteratedDeriv r f (-starRingEnd ℂ z)) := by
    intro f r
    induction r with
    | zero => intro z; simp
    | succ r ih =>
      intro z
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfn : iteratedDeriv r (fun u : ℂ => starRingEnd ℂ (f (-starRingEnd ℂ u))) =
          fun u => (-1 : ℂ) ^ r * starRingEnd ℂ (iteratedDeriv r f (-starRingEnd ℂ u)) := funext ih
      rw [hfn, deriv_const_mul_field, hderiv_all, pow_succ]; ring
  have hiter_F₂ : ∀ (n r : ℕ) (q : ℤ × ℤ) (s : ℂ),
      iteratedDeriv r (F₂ n q) s =
        (-1 : ℂ) ^ (q.1 + q.2 + 1) * ((-1 : ℂ) ^ r * starRingEnd ℂ (iteratedDeriv r (F₁ n q) (-starRingEnd ℂ s))) := by
    intro n r q s
    dsimp only [F₂]
    rw [iteratedDeriv_const_mul_field, hiter_all]
  refine ⟨E₀, hE₀_pos, F₂, B₁, hB₁, c_γ, hcγ, C_many, hCmany, C_few, hCfew, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn q s hs
    have hs1 : -starRingEnd ℂ s ∈ isingCollarOpen C_min C_max E₀ := mem_isingCollarOpenQ2_iff.mp hs
    dsimp only [F₂]
    rw [hF₁_eq n q (-starRingEnd ℂ s) hs1]
    have h := isingLatticeSiteIntegral_neg_conj hn q hs1
    simpa [map_neg] using h.symm
  · intro n q
    exact (differentiableOn_neg_conj_reflection (isingCollarOpen_isOpen C_min C_max E₀)
      (hF₁_diff n q)).const_mul _
  · intro n r q
    have hfn : iteratedDeriv r (F₂ n q) = fun s =>
        (-1 : ℂ) ^ (q.1 + q.2 + 1) *
          ((-1 : ℂ) ^ r * starRingEnd ℂ (iteratedDeriv r (F₁ n q) (-starRingEnd ℂ s))) :=
      funext (hiter_F₂ n r q)
    rw [hfn]
    refine continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn ?_))
    exact (hF₁_cont n r q).comp Complex.continuous_conj.neg.continuousOn fun s hs =>
      mem_isingCollarBarQ2_iff.mp hs
  · intro n hn r hr q s hs
    rw [hiter_F₂ n r q s, norm_mul, norm_mul, _root_.norm_zpow, norm_pow, norm_neg, norm_one,
      _root_.one_zpow, one_pow, one_mul, one_mul, Complex.norm_conj]
    exact hF₁_eq4 n hn r hr q (-starRingEnd ℂ s) (mem_isingCollarBarQ2_iff.mp hs)
  · intro n hn r hr q s hs
    rw [hiter_F₂ n r q s, norm_mul, norm_mul, _root_.norm_zpow, norm_pow, norm_neg, norm_one,
      _root_.one_zpow, one_pow, one_mul, one_mul, Complex.norm_conj]
    exact hF₁_eq5 n hn r hr q (-starRingEnd ℂ s) (mem_isingCollarBarQ2_iff.mp hs)

end SecondQuadrantDispersionAndBridge1

/-! ## Section 4: Unconditional Q2 Bridge 3 — Lower Odd Sectors `1 ≤ n < p` Holomorphic at `ζ ∈ Q2` -/

section SecondQuadrantBridge3

/-- Exact Q2 constrained `n`-particle integrand on the `(n - 1)`-torus, replacing `isingDisp`
by `isingDispQ2` so the integrand continues holomorphically across `(-∞, -1)` onto the Q2 arc
while agreeing identically with `isingConstrainedIntegrand` throughout `{0 < s.im ∧ ‖s‖ < 1}`. -/
@[expose] noncomputable def isingConstrainedIntegrandQ2 (n : ℕ) (s : ℂ)
    (z : Fin (n - 1) → ℂ) : ℂ :=
  let Z := liftTorusC n z
  let Γ := fun k : Fin n => isingDispQ2 s (Z k)
  let L := ∑ k : Fin n, Γ k
  (isingPrefactorAt s / (n.factorial : ℂ)) *
    ((2 * Real.pi : ℂ) ^ (-(n - 1 : ℕ) : ℤ)) *
    (Complex.cosh (L / 2) / Complex.sinh (L / 2)) *
    (∏ k : Fin n, (Complex.sinh (Γ k))⁻¹) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      isingPairKernel (Z p.1) (Z p.2) (Γ p.1) (Γ p.2) ^ 2)

lemma isingConstrainedIntegrandQ2_eq_of_im_neg (n : ℕ) {s : ℂ} (hσ_im : (s + s⁻¹).im < 0)
    (w : Fin (n - 1) → ℝ) :
    isingConstrainedIntegrandQ2 n s (fun a => (w a : ℂ)) =
      isingConstrainedIntegrand n s (fun a => (w a : ℂ)) := by
  have hdisp : ∀ k : Fin n,
      isingDispQ2 s (liftTorusC n (fun a => (w a : ℂ)) k) =
        isingDisp s (liftTorusC n (fun a => (w a : ℂ)) k) := by
    intro k
    have hlift_real : liftTorusC n (fun a => (w a : ℂ)) k = (liftTorus n w k : ℂ) := by
      unfold liftTorusC liftTorus; split_ifs <;> simp
    have him : (s + s⁻¹ - Complex.cos (liftTorusC n (fun a => (w a : ℂ)) k)).im < 0 := by
      rw [hlift_real, Complex.sub_im, ← Complex.ofReal_cos, Complex.ofReal_im, sub_zero]
      exact hσ_im
    exact isingGammaQ2_eq_isingGamma_of_im_neg him
  unfold isingConstrainedIntegrandQ2 isingConstrainedIntegrand
  simp only [hdisp]

lemma isingConstrainedIntegrandQ2_periodic (n : ℕ) (s : ℂ) (z : Fin (n - 1) → ℂ) (i : Fin (n - 1)) :
    isingConstrainedIntegrandQ2 n s (Function.update z i (z i + (2 * Real.pi : ℂ))) =
      isingConstrainedIntegrandQ2 n s z := by
  have hcos_eq : ∀ k : Fin n,
      Complex.cos (liftTorusC n (Function.update z i (z i + (2 * Real.pi : ℂ))) k) =
        Complex.cos (liftTorusC n z k) := by
    intro k
    rw [liftTorusC_update_shift]
    split_ifs
    · exact Complex.cos_add_two_pi _
    · rfl
    · exact Complex.cos_sub_two_pi _
  have hdisp_eq : ∀ k : Fin n,
      isingDispQ2 s (liftTorusC n (Function.update z i (z i + (2 * Real.pi : ℂ))) k) =
        isingDispQ2 s (liftTorusC n z k) := fun k => by
    unfold isingDispQ2; rw [hcos_eq k]
  have hsin_sq_eq : ∀ k₁ k₂ : Fin n,
      Complex.sin ((liftTorusC n (Function.update z i (z i + (2 * Real.pi : ℂ))) k₁ -
        liftTorusC n (Function.update z i (z i + (2 * Real.pi : ℂ))) k₂) / 2) ^ 2 =
      Complex.sin ((liftTorusC n z k₁ - liftTorusC n z k₂) / 2) ^ 2 := by
    intro k₁ k₂
    have hshift_int : ∀ k : Fin n, ∃ m : ℤ,
        liftTorusC n (Function.update z i (z i + (2 * Real.pi : ℂ))) k =
          liftTorusC n z k + (m : ℂ) * (2 * Real.pi : ℂ) := by
      intro k
      rw [liftTorusC_update_shift]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨-1, by simp; ring⟩
    obtain ⟨m₁, hm₁⟩ := hshift_int k₁
    obtain ⟨m₂, hm₂⟩ := hshift_int k₂
    rw [hm₁, hm₂]
    have harg : ((liftTorusC n z k₁ + (m₁ : ℂ) * (2 * Real.pi : ℂ)) -
        (liftTorusC n z k₂ + (m₂ : ℂ) * (2 * Real.pi : ℂ))) / 2 =
        (liftTorusC n z k₁ - liftTorusC n z k₂) / 2 + ((m₁ - m₂ : ℤ) : ℂ) * (Real.pi : ℂ) := by
      push_cast; ring
    rw [harg, sin_add_int_mul_pi_sq]
  unfold isingConstrainedIntegrandQ2 isingPairKernel
  simp only [hdisp_eq, div_pow, hsin_sq_eq]

lemma isingConstrainedIntegrandQ2_neg (n : ℕ) (s : ℂ) (z : Fin (n - 1) → ℂ) :
    isingConstrainedIntegrandQ2 n s (-z) = isingConstrainedIntegrandQ2 n s z := by
  have hdisp : ∀ k : Fin n, isingDispQ2 s (liftTorusC n (-z) k) = isingDispQ2 s (liftTorusC n z k) := by
    intro k; unfold isingDispQ2; rw [liftTorusC_neg, Complex.cos_neg]
  unfold isingConstrainedIntegrandQ2
  dsimp only
  simp_rw [hdisp]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold isingPairKernel
  rw [liftTorusC_neg, liftTorusC_neg, div_pow, div_pow]
  have hneg : ((-liftTorusC n z p.1 - -liftTorusC n z p.2) / 2) =
      -((liftTorusC n z p.1 - liftTorusC n z p.2) / 2) := by ring
  rw [hneg, Complex.sin_neg, neg_sq]

/-- Shifted Q2 torus coordinates `liftTorusQ2 n w k = liftTorus n w k + π`, mapping
`-C₁ - cos w_k` to `-(C₁ - cos u_k)`. -/
@[expose] noncomputable def liftTorusQ2 (n : ℕ) (w : Fin (n - 1) → ℝ) (k : Fin n) : ℝ :=
  liftTorus n w k + Real.pi

/-- Closed-torus Q2 homotopy `Φ^{Q2}_t(w)_a = w_a - i (t δ) B_a(liftTorusQ2 n w)` (opposite imaginary
shore, mapping into Q1's `isingTorusHomotopy` under `z ↦ star z + π`). -/
@[expose] noncomputable def isingTorusHomotopyQ2 (n : ℕ) (q t δ : ℝ)
    (w : Fin (n - 1) → ℝ) : Fin (n - 1) → ℂ := fun a =>
  (w a : ℂ) - Complex.I * ((t * δ : ℝ) : ℂ) *
    (torusDisplacementB n (isingAuxG q) (liftTorusQ2 n w) ⟨a.val, by omega⟩ : ℂ)

lemma isingTorusHomotopyQ2_zero (n : ℕ) (q δ : ℝ) (w : Fin (n - 1) → ℝ) :
    isingTorusHomotopyQ2 n q 0 δ w = fun a => (w a : ℂ) := by
  ext a; simp [isingTorusHomotopyQ2]

lemma liftTorusC_isingTorusHomotopyQ2 {n : ℕ} (hn : 1 ≤ n) (q t δ : ℝ)
    (w : Fin (n - 1) → ℝ) (k : Fin n) :
    liftTorusC n (isingTorusHomotopyQ2 n q t δ w) k =
      (liftTorus n w k : ℂ) - Complex.I * ((t * δ : ℝ) : ℂ) *
        (torusDisplacementB n (isingAuxG q) (liftTorusQ2 n w) k : ℂ) := by
  by_cases hlt : k.val < n - 1
  · simp [liftTorusC, liftTorus, isingTorusHomotopyQ2, hlt]
  · let last : Fin n := ⟨n - 1, by omega⟩
    have hk : k = last := Fin.ext (by have := k.isLt; dsimp [last]; omega)
    rw [hk]
    simp only [liftTorusC, liftTorus, last, lt_self_iff_false, ↓reduceDIte, isingTorusHomotopyQ2,
      Complex.ofReal_neg, Complex.ofReal_sum, sub_eq_add_neg]
    rw [Finset.sum_add_distrib, neg_add]
    congr 1
    have hpull : -(∑ x : Fin (n - 1),
        -(Complex.I * ((t * δ : ℝ) : ℂ) *
          (torusDisplacementB n (isingAuxG q) (liftTorusQ2 n w) ⟨x.val, by omega⟩ : ℂ))) =
        Complex.I * ((t * δ : ℝ) : ℂ) *
          (∑ x : Fin (n - 1),
            (torusDisplacementB n (isingAuxG q) (liftTorusQ2 n w) ⟨x.val, by omega⟩ : ℂ)) := by
      rw [Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum]
    rw [hpull]
    have hsumB := sum_torusDisplacementB_eq_zero (by omega : 0 < n) (isingAuxG q) (liftTorusQ2 n w)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)] at hsumB
    have hsum_eq : (∑ a : Fin (n - 1),
        (torusDisplacementB n (isingAuxG q) (liftTorusQ2 n w) ⟨a.val, by omega⟩ : ℂ)) =
        ∑ j ∈ Finset.univ.erase last,
          (torusDisplacementB n (isingAuxG q) (liftTorusQ2 n w) j : ℂ) := by
      refine Finset.sum_bij (fun a _ => ⟨a.val, by omega⟩)
        (fun a _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.val, by
          have hne : j ≠ last := (Finset.mem_erase.mp hj).1
          have := j.isLt; have : j.val ≠ n - 1 := fun e => hne (Fin.ext e); omega⟩,
          Finset.mem_univ _, by ext; rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, ← Complex.ofReal_sum]
    have hneg : ∑ j ∈ Finset.univ.erase last, torusDisplacementB n (isingAuxG q) (liftTorusQ2 n w) j =
        -torusDisplacementB n (isingAuxG q) (liftTorusQ2 n w) last := by linarith
    rw [hneg, Complex.ofReal_neg, mul_neg]

/-- **Golden Q2 Homotopy Reflection Identity:**
Under `s₁ = -star s` and `U_k = liftTorusQ2 n w k + i (t δ) B_k(liftTorusQ2 n w)`,
`s + s⁻¹ - cos (liftTorusC n (isingTorusHomotopyQ2 n q t δ w) k) = -star (s₁ + s₁⁻¹ - cos U_k)`! -/
lemma isingTorusHomotopyQ2_arg_eq_neg_conj {n : ℕ} (hn : 1 ≤ n) (q t δ : ℝ)
    (s : ℂ) (w : Fin (n - 1) → ℝ) (k : Fin n) :
    let s₁ : ℂ := -starRingEnd ℂ s
    let u : Fin n → ℝ := liftTorusQ2 n w
    let U_k : ℂ := (u k : ℂ) + Complex.I * ((t * δ : ℝ) : ℂ) *
      (torusDisplacementB n (isingAuxG q) u k : ℂ)
    s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopyQ2 n q t δ w) k) =
      -starRingEnd ℂ (s₁ + s₁⁻¹ - Complex.cos U_k) := by
  intro s₁ u U_k
  rw [liftTorusC_isingTorusHomotopyQ2 hn]
  have hZk : (liftTorus n w k : ℂ) - Complex.I * ((t * δ : ℝ) : ℂ) *
        (torusDisplacementB n (isingAuxG q) u k : ℂ) =
      starRingEnd ℂ U_k - (Real.pi : ℂ) := by
    dsimp only [U_k, u, liftTorusQ2]
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  have hcos : Complex.cos (starRingEnd ℂ U_k - (Real.pi : ℂ)) = -starRingEnd ℂ (Complex.cos U_k) := by
    rw [Complex.cos_sub_pi, Complex.cos_conj]
  have hσ : s + s⁻¹ = -starRingEnd ℂ (s₁ + s₁⁻¹) := by
    dsimp only [s₁]; simp only [map_add, map_inv₀, inv_neg, map_neg, Complex.conj_conj]; ring
  rw [hZk, hcos, hσ, map_sub]; ring

lemma isingTorusHomotopyQ2_shift {n : ℕ} (_hn : 1 ≤ n) (q t δ : ℝ)
    (w : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    isingTorusHomotopyQ2 n q t δ (Function.update w i (w i + 2 * Real.pi)) =
      Function.update (isingTorusHomotopyQ2 n q t δ w) i
        (isingTorusHomotopyQ2 n q t δ w i + (2 * Real.pi : ℂ)) := by
  have hg_eq : ∀ k : Fin n,
      isingAuxG q (liftTorusQ2 n (Function.update w i (w i + 2 * Real.pi)) k) =
        isingAuxG q (liftTorusQ2 n w k) := by
    intro k
    dsimp only [liftTorusQ2]
    rw [liftTorus_update_shift (n := n) w i (2 * Real.pi) k]
    split_ifs
    · rw [show liftTorus n w k + 2 * Real.pi + Real.pi = (liftTorus n w k + Real.pi) + 2 * Real.pi by ring]
      exact isingAuxG_periodic q _
    · rfl
    · rw [show liftTorus n w k - 2 * Real.pi + Real.pi = (liftTorus n w k + Real.pi) - 2 * Real.pi by ring]
      exact isingAuxG_sub_two_pi q _
  have hB_eq : ∀ k : Fin n,
      torusDisplacementB n (isingAuxG q) (liftTorusQ2 n (Function.update w i (w i + 2 * Real.pi))) k =
        torusDisplacementB n (isingAuxG q) (liftTorusQ2 n w) k := by
    intro k; unfold torusDisplacementB; simp only [hg_eq]
  ext a
  by_cases hai : a = i
  · subst hai
    simp only [isingTorusHomotopyQ2, Function.update_self, hB_eq]
    push_cast; ring
  · simp only [isingTorusHomotopyQ2, Function.update_of_ne hai, hB_eq]

lemma isingTorusHomotopyQ2_contDiff {n : ℕ} (_hn : 1 ≤ n) {q : ℝ} (hq : |q| < 1) (δ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (isingTorusHomotopyQ2 n q · δ)) := by
  have hlift_cd : ∀ k : Fin n, ContDiff ℝ ⊤ (fun w : Fin (n - 1) → ℝ => liftTorusQ2 n w k) := by
    intro k; unfold liftTorusQ2 liftTorus
    split_ifs with h
    · exact (contDiff_apply ℝ (fun _ : Fin (n - 1) => ℝ) (⟨k.val, h⟩ : Fin (n - 1))).add contDiff_const
    · exact (ContDiff.sum fun a _ => contDiff_apply ℝ (fun _ : Fin (n - 1) => ℝ) a).neg.add contDiff_const
  have hB_cd : ∀ k : Fin n, ContDiff ℝ ⊤
      (fun w : Fin (n - 1) → ℝ => torusDisplacementB n (isingAuxG q) (liftTorusQ2 n w) k) := by
    intro k; unfold torusDisplacementB
    exact ((ContDiff.sum fun j _ => (isingAuxG_contDiff hq).comp (hlift_cd j)).div_const _).sub
      ((isingAuxG_contDiff hq).comp (hlift_cd k))
  rw [contDiff_pi]
  intro a
  dsimp only [Function.uncurry, isingTorusHomotopyQ2]
  have hw_cd : ContDiff ℝ ⊤ (fun p : ℝ × (Fin (n - 1) → ℝ) => (p.2 a : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ (fun _ : Fin (n - 1) => ℝ) a).comp contDiff_snd)
  have ht_cd : ContDiff ℝ ⊤ (fun p : ℝ × (Fin (n - 1) → ℝ) => ((p.1 * δ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)
  have hb_cd : ContDiff ℝ ⊤ (fun p : ℝ × (Fin (n - 1) → ℝ) =>
      (torusDisplacementB n (isingAuxG q) (liftTorusQ2 n p.2) ⟨a.val, by omega⟩ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((hB_cd ⟨a.val, by omega⟩).comp contDiff_snd)
  exact hw_cd.sub ((contDiff_const.mul ht_cd).mul hb_cd)

lemma one_sub_pow4_mem_slitPlane_of_Ioo_Q2 {α : ℝ} (hα : α ∈ Ioo (Real.pi / 2) Real.pi) :
    1 - Complex.exp (Complex.I * (α : ℂ)) ^ 4 ∈ Complex.slitPlane := by
  set β : ℝ := Real.pi - α
  have hβ : β ∈ Ioo 0 (Real.pi / 2) := ⟨by dsimp [β]; linarith [hα.2], by dsimp [β]; linarith [hα.1]⟩
  have hexp : Complex.exp (Complex.I * (α : ℂ)) = -starRingEnd ℂ (Complex.exp (Complex.I * (β : ℂ))) := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hrew : -Complex.I * (β : ℂ) = Complex.I * (α : ℂ) - ((Real.pi : ℂ) * Complex.I) := by
      dsimp only [β]; push_cast; ring
    rw [hrew, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, neg_neg]
  have h1s4 : 1 - Complex.exp (Complex.I * (α : ℂ)) ^ 4 =
      starRingEnd ℂ (1 - Complex.exp (Complex.I * (β : ℂ)) ^ 4) := by
    rw [hexp]
    simp only [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, neg_sq, map_sub, map_one, map_pow]
  rw [h1s4, conj_mem_slitPlane_iff]
  exact one_sub_pow4_mem_slitPlane_of_Ioo hβ

/-- **Holomorphicity of `isingConstrainedSectorIntegral n` on Every Q2 Collar `isingCollarOpenQ2`:** -/
public theorem isingConstrainedSectorIntegral_differentiableOn_collarQ2
    {n : ℕ} (hn : 1 ≤ n) {C_min C_max E₀ : ℝ} (_hC_min : 0 < C_min) :
    DifferentiableOn ℂ (isingConstrainedSectorIntegral n) (isingCollarOpenQ2 C_min C_max E₀) := by
  let U : Set ℂ := isingCollarOpenQ2 C_min C_max E₀
  have hU_open : IsOpen U := isingCollarOpenQ2_isOpen C_min C_max E₀
  have hprops : ∀ s ∈ U, s ≠ 0 ∧ ‖s‖ < 1 ∧ (s + s⁻¹).im < 0 ∧ 1 - s ^ 4 ∈ Complex.slitPlane := by
    intro s hs
    have hs1 := mem_isingCollarOpenQ2_iff.mp hs
    have hne1 : -starRingEnd ℂ s ≠ 0 := isingCollarBar_ne_zero (isingCollarOpen_subset_bar _ _ _ hs1)
    have hne : s ≠ 0 := by intro h0; subst h0; simp at hne1
    have hnorm : ‖s‖ < 1 := by simpa [norm_neg, Complex.norm_conj] using hs1.2.2.1
    have hσ : s + s⁻¹ = -starRingEnd ℂ ((-starRingEnd ℂ s) + (-starRingEnd ℂ s)⁻¹) := by
      simp only [map_add, map_inv₀, inv_neg, map_neg, Complex.conj_conj]; ring
    have him : (s + s⁻¹).im < 0 := by
      rw [hσ, Complex.neg_im, Complex.conj_im, neg_neg]
      linarith [hs1.2.2.2.2.1]
    have hslit4 : 1 - s ^ 4 ∈ Complex.slitPlane := by
      refine Or.inl ?_
      have hn4 : ‖s ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hnorm (by norm_num)
      rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (s ^ 4)]
    exact ⟨hne, hnorm, him, hslit4⟩
  have heq : ∀ s ∈ U, isingConstrainedSectorIntegral n s =
      ∫ w in angleCube (n - 1), isingConstrainedIntegrandQ2 n s (fun a => (w a : ℂ)) := by
    intro s hs
    unfold isingConstrainedSectorIntegral
    exact setIntegral_congr_fun (measurableSet_angleCube _) fun w _ =>
      (isingConstrainedIntegrandQ2_eq_of_im_neg n (hprops s hs).2.2.1 w).symm
  have hslit_all : ∀ s ∈ U, ∀ w : Fin (n - 1) → ℝ, ∀ k : Fin n,
      s + s⁻¹ - Complex.cos (liftTorusC n (fun a => (w a : ℂ)) k) ∈ isingSlitDomainQ2 := by
    intro s hs w k
    have hlift : liftTorusC n (fun a => (w a : ℂ)) k = (liftTorus n w k : ℂ) := by
      unfold liftTorusC liftTorus; split_ifs <;> simp
    refine mem_isingSlitDomainQ2_of_im_neg ?_
    rw [hlift, Complex.sub_im, ← Complex.ofReal_cos, Complex.ofReal_im, sub_zero]
    exact (hprops s hs).2.2.1
  have hpole_all : ∀ s ∈ U, ∀ w : Fin (n - 1) → ℝ,
      Complex.sinh ((∑ k : Fin n, isingDispQ2 s (liftTorusC n (fun a => (w a : ℂ)) k)) / 2) ≠ 0 := by
    intro s hs w
    refine sinh_ne_zero_of_re_pos ?_
    rw [Complex.div_ofNat_re, Complex.re_sum]
    refine half_pos (Finset.sum_pos (fun k _ => ?_) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)))
    have hlift : liftTorusC n (fun a => (w a : ℂ)) k = (liftTorus n w k : ℂ) := by
      unfold liftTorusC liftTorus; split_ifs <;> simp
    have him : (s + s⁻¹ - Complex.cos (liftTorusC n (fun a => (w a : ℂ)) k)).im < 0 := by
      rw [hlift, Complex.sub_im, ← Complex.ofReal_cos, Complex.ofReal_im, sub_zero]
      exact (hprops s hs).2.2.1
    unfold isingDispQ2
    rw [isingGammaQ2_eq_isingGamma_of_im_neg him]
    have hsl1 : s + s⁻¹ - Complex.cos (liftTorusC n (fun a => (w a : ℂ)) k) ∈ isingSlitDomain :=
      ⟨Or.inr (by rw [Complex.add_im, Complex.one_im, add_zero]; exact him.ne),
       Or.inl (by rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
         Complex.sub_im, Complex.one_im, sub_zero]; exact neg_pos.mpr him)⟩
    exact (isingGamma_re_pos_and_sinh_lb_of_im_neg hsl1 him).1
  have hcube_comp : IsCompact (angleCube (n - 1)) := isCompact_univ_pi fun _ => isCompact_Icc
  have hliftC_cont : ∀ k : Fin n, Continuous (fun w : Fin (n - 1) → ℝ =>
      liftTorusC n (fun a => (w a : ℂ)) k) := by
    intro k; unfold liftTorusC; split_ifs with h
    · exact Complex.continuous_ofReal.comp (continuous_apply (⟨k.val, h⟩ : Fin (n - 1)))
    · exact (continuous_finsetSum _ fun a _ => Complex.continuous_ofReal.comp (continuous_apply a)).neg
  have hdiff_int : DifferentiableOn ℂ
      (fun s => ∫ w in angleCube (n - 1), isingConstrainedIntegrandQ2 n s (fun a => (w a : ℂ))) U := by
    refine differentiableOn_setIntegral_of_compact_holomorphic hcube_comp (measurableSet_angleCube _)
      hcube_comp.measure_lt_top.ne hU_open ?_ ?_
    · -- Joint continuity on `angleCube (n - 1) ×ˢ U`
      have hdisp_c : ∀ k : Fin n, ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
          isingDispQ2 p.2 (liftTorusC n (fun a => (p.1 a : ℂ)) k)) (angleCube (n - 1) ×ˢ U) := fun k =>
        differentiableOn_isingGammaQ2.continuousOn.comp
          ((continuous_snd.continuousOn.add
            (continuous_snd.continuousOn.inv₀ fun p (hp : p ∈ angleCube (n - 1) ×ˢ U) => (hprops p.2 hp.2).1)).sub
            (Complex.continuous_cos.comp ((hliftC_cont k).comp continuous_fst)).continuousOn)
          fun p (hp : p ∈ angleCube (n - 1) ×ˢ U) => hslit_all p.2 hp.2 p.1 k
      have hpref_c : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
          isingPrefactorAt p.2 / (n.factorial : ℂ)) (angleCube (n - 1) ×ˢ U) := by
        unfold isingPrefactorAt
        exact (((continuousOn_const.sub (continuous_snd.continuousOn.pow 4)).cpow_const
          fun p (hp : p ∈ angleCube (n - 1) ×ˢ U) => (hprops p.2 hp.2).2.2.2).div continuous_snd.continuousOn
          fun p (hp : p ∈ angleCube (n - 1) ×ˢ U) => (hprops p.2 hp.2).1).div_const _
      have hcoth_c : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
          Complex.cosh ((∑ k : Fin n, isingDispQ2 p.2 (liftTorusC n (fun a => (p.1 a : ℂ)) k)) / 2) /
          Complex.sinh ((∑ k : Fin n, isingDispQ2 p.2 (liftTorusC n (fun a => (p.1 a : ℂ)) k)) / 2))
          (angleCube (n - 1) ×ˢ U) :=
        (Complex.continuous_cosh.comp_continuousOn ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const 2)).div
          (Complex.continuous_sinh.comp_continuousOn ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const 2))
          fun p hp => hpole_all p.2 hp.2 p.1
      have h1b_c : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
          ∏ k : Fin n, (Complex.sinh (isingDispQ2 p.2 (liftTorusC n (fun a => (p.1 a : ℂ)) k)))⁻¹)
          (angleCube (n - 1) ×ˢ U) :=
        continuousOn_finsetProd _ fun k _ =>
          (Complex.continuous_sinh.comp_continuousOn (hdisp_c k)).inv₀ fun p hp =>
            sinh_isingGammaQ2_ne_zero (hslit_all p.2 hp.2 p.1 k)
      have hpair_c : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
          ∏ q' ∈ Finset.univ.filter (fun q' : Fin n × Fin n => q'.1 < q'.2),
            isingPairKernel (liftTorusC n (fun a => (p.1 a : ℂ)) q'.1)
              (liftTorusC n (fun a => (p.1 a : ℂ)) q'.2)
              (isingDispQ2 p.2 (liftTorusC n (fun a => (p.1 a : ℂ)) q'.1))
              (isingDispQ2 p.2 (liftTorusC n (fun a => (p.1 a : ℂ)) q'.2)) ^ 2)
          (angleCube (n - 1) ×ˢ U) :=
        continuousOn_finsetProd _ fun q' _ => ContinuousOn.pow (by
          unfold isingPairKernel
          refine ContinuousOn.div ?_ ?_ fun p hp =>
            ising_pair_sinh_ne_zero_on_slitDomainQ2 (hslit_all p.2 hp.2 p.1 q'.1) (hslit_all p.2 hp.2 p.1 q'.2)
          · exact (Complex.continuous_sin.comp
              ((((hliftC_cont q'.1).comp continuous_fst).sub
                ((hliftC_cont q'.2).comp continuous_fst)).div_const 2)).continuousOn
          · exact Complex.continuous_sinh.comp_continuousOn
              (((hdisp_c q'.1).add (hdisp_c q'.2)).div_const 2)) 2
      exact (((hpref_c.mul continuousOn_const).mul hcoth_c).mul h1b_c).mul hpair_c
    · -- Holomorphic in `s ∈ U` for fixed `w`
      intro w _
      have hdisp_d : ∀ k : Fin n, DifferentiableOn ℂ
          (fun s => isingDispQ2 s (liftTorusC n (fun a => (w a : ℂ)) k)) U := fun k =>
        differentiableOn_isingGammaQ2.comp
          ((differentiableOn_id.add (differentiableOn_id.inv fun s hs => (hprops s hs).1)).sub
            (differentiableOn_const _))
          fun s hs => hslit_all s hs w k
      have hpref_d : DifferentiableOn ℂ (fun s => isingPrefactorAt s / (n.factorial : ℂ)) U := by
        unfold isingPrefactorAt
        exact ((((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 4)).cpow_const
          fun s hs => (hprops s hs).2.2.2).div differentiableOn_id fun s hs => (hprops s hs).1).div_const _
      have hsum_d : DifferentiableOn ℂ
          (fun s => (∑ k : Fin n, isingDispQ2 s (liftTorusC n (fun a => (w a : ℂ)) k)) / 2) U :=
        (DifferentiableOn.fun_sum fun k _ => hdisp_d k).div_const 2
      have hcoth_d : DifferentiableOn ℂ (fun s =>
          Complex.cosh ((∑ k : Fin n, isingDispQ2 s (liftTorusC n (fun a => (w a : ℂ)) k)) / 2) /
          Complex.sinh ((∑ k : Fin n, isingDispQ2 s (liftTorusC n (fun a => (w a : ℂ)) k)) / 2)) U :=
        hsum_d.ccosh.div hsum_d.csinh fun s hs => hpole_all s hs w
      have h1b_d : DifferentiableOn ℂ (fun s =>
          ∏ k : Fin n, (Complex.sinh (isingDispQ2 s (liftTorusC n (fun a => (w a : ℂ)) k)))⁻¹) U :=
        differentiableOn_finsetProd' Finset.univ fun k _ =>
          (hdisp_d k).csinh.inv fun s hs => sinh_isingGammaQ2_ne_zero (hslit_all s hs w k)
      have hpair_d : DifferentiableOn ℂ (fun s =>
          ∏ q' ∈ Finset.univ.filter (fun q' : Fin n × Fin n => q'.1 < q'.2),
            isingPairKernel (liftTorusC n (fun a => (w a : ℂ)) q'.1)
              (liftTorusC n (fun a => (w a : ℂ)) q'.2)
              (isingDispQ2 s (liftTorusC n (fun a => (w a : ℂ)) q'.1))
              (isingDispQ2 s (liftTorusC n (fun a => (w a : ℂ)) q'.2)) ^ 2) U :=
        differentiableOn_finsetProd' _ fun q' _ => (by
          unfold isingPairKernel
          exact (differentiableOn_const _).div (((hdisp_d q'.1).add (hdisp_d q'.2)).div_const 2).csinh
            fun s hs => ising_pair_sinh_ne_zero_on_slitDomainQ2
              (hslit_all s hs w q'.1) (hslit_all s hs w q'.2) : DifferentiableOn ℂ _ U).pow 2
      exact (((hpref_d.mul (differentiableOn_const _)).mul hcoth_d).mul h1b_d).mul hpair_d
  exact hdiff_int.congr heq

/-- **Unified Q2 Band-Edge Non-Resonance Mean Bound (`isingAuxG_mean_strict_bound_Q2`):**
For EVERY prime `p`, EVERY odd `n ≥ 1` (BOTH `n < p` AND `n = p`!), and EVERY primitive `p`-th root
in Q2 (`α = 2π j / p ∈ Ioo (π/2) π`, `q₁ = -2 cos α - 1 ∈ (-1, 1)`), the mean auxiliary velocity
`|(∑ k, isingAuxG q₁ (liftTorusQ2 n w k)) / n|` is uniformly bounded by `1 - c_* < 1` on
`angleCube (n - 1)` — proved directly from `IsingTorsion.odd_nickel_band_edge_minus_one`! -/
public lemma isingAuxG_mean_strict_bound_Q2 {p n : ℕ} (hp : Nat.Prime p) (hn : Odd n)
    (j : ℤ) (_hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi) :
    let q₁ : ℝ := -2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1
    ∃ c_star : ℝ, 0 < c_star ∧ c_star ≤ 1 ∧ ∀ w ∈ angleCube (n - 1),
      |(∑ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w k)) / (n : ℝ)| ≤ 1 - c_star := by
  intro q₁
  set α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  have hn_pos : 0 < n := by obtain ⟨m, rfl⟩ := hn; omega
  have hcos_neg : Real.cos α < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα.1 (hα.2.trans (by linarith [Real.pi_pos]))
  have hcos_gt_neg1 : -1 < Real.cos α := by
    have h1 := Real.strictAntiOn_cos ⟨by linarith [hα.1, Real.pi_pos], hα.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hα.2
    simpa [Real.cos_pi] using h1
  have hq : |q₁| < 1 := abs_lt.mpr ⟨by dsimp [q₁]; linarith, by dsimp [q₁]; linarith⟩
  have h1q : 0 < 1 - q₁ ^ 2 := by nlinarith [abs_lt.mp hq]
  have hd_pos : 0 < Real.arccos q₁ := Real.arccos_pos.mpr (abs_lt.mp hq).2
  have hd_lt_pi : Real.arccos q₁ < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (by norm_num) (abs_lt.mp hq).1 (by linarith [(abs_lt.mp hq).2])
  have hpt_lt : ∀ w : Fin (n - 1) → ℝ,
      |(∑ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w k)) / (n : ℝ)| < 1 := by
    intro w
    have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hle1 : |(∑ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w k)) / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn_r_pos, div_le_one hn_r_pos]
      calc |∑ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w k)|
          ≤ ∑ k : Fin n, |isingAuxG q₁ (liftTorusQ2 n w k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ => isingAuxG_abs_le_one hq _
        _ = (n : ℝ) := by simp
    refine lt_of_le_of_ne hle1 fun heq => ?_
    have hchar : ∀ x : ℝ, (isingAuxG q₁ x = 1 → ∃ m : ℤ, x = Real.arccos q₁ + 2 * Real.pi * m) ∧
        (isingAuxG q₁ x = -1 → ∃ m : ℤ, x = -Real.arccos q₁ + 2 * Real.pi * m) := by
      intro x
      have hden_pos : 0 < 1 - q₁ * Real.cos x := one_sub_q_cos_pos hq x
      have hcos_eq : |isingAuxG q₁ x| = 1 → Real.cos x = q₁ := by
        intro habs
        have hsq : isingAuxG q₁ x ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
        unfold isingAuxG at hsq
        rw [div_pow, mul_pow, Real.sq_sqrt h1q.le, div_eq_one_iff_eq (pow_ne_zero 2 hden_pos.ne')] at hsq
        have hsc : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
        rw [hsc] at hsq
        have hzero : (Real.cos x - q₁) ^ 2 = 0 := by nlinarith
        linarith [sq_eq_zero_iff.mp hzero]
      constructor
      · intro h1
        have hc : Real.cos x = q₁ := hcos_eq (by rw [h1, abs_one])
        have hsin_pos : 0 < Real.sin x := by
          unfold isingAuxG at h1
          have hnum : Real.sqrt (1 - q₁ ^ 2) * Real.sin x = 1 - q₁ * Real.cos x :=
            (div_eq_one_iff_eq hden_pos.ne').mp h1
          nlinarith [Real.sqrt_pos.mpr h1q]
        have hcos_d : Real.cos x = Real.cos (Real.arccos q₁) := by
          rw [hc, Real.cos_arccos (abs_lt.mp hq).1.le (abs_lt.mp hq).2.le]
        rw [Real.cos_eq_cos_iff] at hcos_d
        obtain ⟨m, hm | hm⟩ := hcos_d
        · exact ⟨-m, by push_cast; linarith⟩
        · exfalso
          have hx_eq : x = 2 * (m : ℝ) * Real.pi - Real.arccos q₁ := by linarith
          have hsin_neg : Real.sin x < 0 := by
            rw [hx_eq, sub_eq_add_neg, add_comm,
              show 2 * (m : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by ring,
              Real.sin_add_int_mul_two_pi, Real.sin_neg]
            linarith [Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt_pi]
          linarith
      · intro hm1
        have hc : Real.cos x = q₁ := hcos_eq (by rw [hm1, abs_neg, abs_one])
        have hsin_neg : Real.sin x < 0 := by
          unfold isingAuxG at hm1
          have hnum : Real.sqrt (1 - q₁ ^ 2) * Real.sin x = -(1 - q₁ * Real.cos x) := by
            have := (div_eq_iff hden_pos.ne').mp hm1; linarith
          nlinarith [Real.sqrt_pos.mpr h1q]
        have hcos_d : Real.cos x = Real.cos (Real.arccos q₁) := by
          rw [hc, Real.cos_arccos (abs_lt.mp hq).1.le (abs_lt.mp hq).2.le]
        rw [Real.cos_eq_cos_iff] at hcos_d
        obtain ⟨m, hm | hm⟩ := hcos_d
        · exfalso
          have hx_eq : x = Real.arccos q₁ - (m : ℝ) * (2 * Real.pi) := by linarith
          have hsin_pos : 0 < Real.sin x := by
            rw [hx_eq, sub_eq_add_neg,
              show -((m : ℝ) * (2 * Real.pi)) = ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
              Real.sin_add_int_mul_two_pi]
            exact Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt_pi
          linarith
        · exact ⟨m, by linarith⟩
    -- All `isingAuxG q₁ (liftTorusQ2 n w k) = ±1` implies `liftTorus n w k = ±arccos q₁ - π + 2π m_k`!
    have hcontra : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        (∀ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w k) = sgn) → False := by
      intro sgn hsgn hall
      have hex_K : ∃ (K : ℤ) (θ₀ : ℝ),
          Real.cos θ₀ = -q₁ ∧ (n : ℝ) * θ₀ = 2 * Real.pi * (K : ℝ) := by
        rcases hsgn with rfl | rfl
        · choose m hm using fun k => (hchar _).1 (hall k)
          refine ⟨-(∑ k : Fin n, m k), Real.arccos q₁ - Real.pi, ?_, ?_⟩
          · rw [Real.cos_sub_pi, Real.cos_arccos (abs_lt.mp hq).1.le (abs_lt.mp hq).2.le]
          · have hsum := sum_liftTorus_eq_zero hn_pos w
            have hwk : ∀ k : Fin n, liftTorus n w k = (Real.arccos q₁ - Real.pi) + (2 * Real.pi) * (m k : ℝ) :=
              fun k => by have := hm k; dsimp only [liftTorusQ2] at this; linarith
            simp_rw [hwk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum] at hsum
            push_cast; linarith
        · choose m hm using fun k => (hchar _).2 (hall k)
          refine ⟨-(∑ k : Fin n, m k), -Real.arccos q₁ - Real.pi, ?_, ?_⟩
          · rw [Real.cos_sub_pi, Real.cos_neg,
              Real.cos_arccos (abs_lt.mp hq).1.le (abs_lt.mp hq).2.le]
          · have hsum := sum_liftTorus_eq_zero hn_pos w
            have hwk : ∀ k : Fin n, liftTorus n w k = (-Real.arccos q₁ - Real.pi) + (2 * Real.pi) * (m k : ℝ) :=
              fun k => by have := hm k; dsimp only [liftTorusQ2] at this; linarith
            simp_rw [hwk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum] at hsum
            push_cast; linarith
      obtain ⟨K, θ₀, hcos_θ₀, hnθ₀⟩ := hex_K
      have hθ₀_eq : θ₀ = 2 * Real.pi * (K : ℝ) / (n : ℝ) := by
        rw [eq_div_iff hn_r_pos.ne']; linarith
      let x : ℂ := Complex.exp (Complex.I * (θ₀ : ℂ))
      let z : ℂ := Complex.exp (Complex.I * (α : ℂ))
      have hx_pow : x ^ n = 1 := by
        dsimp only [x]
        rw [← Complex.exp_nat_mul, hθ₀_eq]
        have hmul : (n : ℂ) * (Complex.I * (((2 * Real.pi * (K : ℝ) / (n : ℝ) : ℝ) : ℂ))) =
            (K : ℂ) * (2 * Real.pi * Complex.I) := by
          have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          push_cast; field_simp [hnc]
        rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
      have hz_pow : z ^ p = 1 := by
        dsimp only [z, α]
        rw [← Complex.exp_nat_mul]
        have hmul : (p : ℂ) * (Complex.I * (((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ))) =
            (j : ℂ) * (2 * Real.pi * Complex.I) := by
          have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          push_cast; field_simp [hpc]
        rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
      have hsum_x : x + x⁻¹ = ((2 * Real.cos θ₀ : ℝ) : ℂ) := by
        dsimp only [x]
        rw [← Complex.exp_neg, show Complex.I * (θ₀ : ℂ) = (θ₀ : ℂ) * Complex.I by ring,
          show -((θ₀ : ℂ) * Complex.I) = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have hsum_z : z + z⁻¹ = ((2 * Real.cos α : ℝ) : ℂ) := by
        dsimp only [z]
        rw [← Complex.exp_neg, show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
          show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have heqn : 2 * (z + z⁻¹) = x + x⁻¹ - 2 := by
        rw [hsum_z, hsum_x, hcos_θ₀]
        have hq_def : q₁ = -2 * Real.cos α - 1 := rfl
        rw [hq_def]; push_cast; ring
      have hband := IsingTorsion.odd_nickel_band_edge_minus_one hn hp.pos hx_pow hz_pow heqn
      have hre0 := congrArg Complex.re hband.2
      rw [hsum_z, Complex.ofReal_re, Complex.zero_re] at hre0
      linarith only [hre0, hcos_neg]
    rcases eq_or_eq_neg_of_abs_eq heq with h1 | hm1
    · have hsum_eq : ∑ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w k) = (n : ℝ) :=
        (div_eq_one_iff_eq hn_r_pos.ne').mp h1
      have hall : ∀ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w k) = 1 := by
        intro k; by_contra hne
        have hlt : isingAuxG q₁ (liftTorusQ2 n w k) < 1 :=
          lt_of_le_of_ne ((le_abs_self _).trans (isingAuxG_abs_le_one hq _)) hne
        have hsum_lt : ∑ i : Fin n, isingAuxG q₁ (liftTorusQ2 n w i) < ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_lt_sum (fun i _ => (le_abs_self _).trans (isingAuxG_abs_le_one hq _))
            ⟨k, Finset.mem_univ k, hlt⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_lt
        linarith
      exact hcontra 1 (Or.inl rfl) hall
    · have hsum_eq : ∑ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w k) = -(n : ℝ) := by
        have := (div_eq_iff hn_r_pos.ne').mp hm1; linarith
      have hall : ∀ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w k) = -1 := by
        intro k; by_contra hne
        have hgt : -1 < isingAuxG q₁ (liftTorusQ2 n w k) :=
          lt_of_le_of_ne (neg_le_of_abs_le (isingAuxG_abs_le_one hq _)) (Ne.symm hne)
        have hsum_gt : ∑ _i : Fin n, (-1 : ℝ) < ∑ i : Fin n, isingAuxG q₁ (liftTorusQ2 n w i) :=
          Finset.sum_lt_sum (fun i _ => neg_le_of_abs_le (isingAuxG_abs_le_one hq _))
            ⟨k, Finset.mem_univ k, hgt⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one, hsum_eq] at hsum_gt
        exact lt_irrefl _ hsum_gt
      exact hcontra (-1) (Or.inr rfl) hall
  have hcomp : IsCompact (angleCube (n - 1)) := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (angleCube (n - 1)).Nonempty :=
    ⟨fun _ => 0, fun _ _ => ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have hcont : Continuous (fun w : Fin (n - 1) → ℝ =>
      |(∑ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w k)) / (n : ℝ)|) := by
    refine continuous_abs.comp ((continuous_finsetSum _ fun k _ => ?_).div_const _)
    have hlift_c : Continuous (fun w : Fin (n - 1) → ℝ => liftTorusQ2 n w k) := by
      unfold liftTorusQ2 liftTorus; split_ifs with h
      · exact (continuous_apply (⟨k.val, h⟩ : Fin (n - 1))).add continuous_const
      · exact ((continuous_finsetSum _ fun a _ => continuous_apply a).neg).add continuous_const
    exact (isingAuxG_contDiff hq).continuous.comp hlift_c
  obtain ⟨w₀, hw₀, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  set c_raw : ℝ := 1 - |(∑ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w₀ k)) / (n : ℝ)|
  have hc_raw : 0 < c_raw := sub_pos.mpr (hpt_lt w₀)
  refine ⟨min c_raw 1, lt_min hc_raw one_pos, min_le_right _ _, fun w hw => ?_⟩
  have hm : |(∑ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w k)) / (n : ℝ)| ≤
      |(∑ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w₀ k)) / (n : ℝ)| := hmax hw
  linarith [min_le_left c_raw 1]

private lemma mul_sinh_le_mul_of_nonpos_local {a u : ℝ} (h : a * u ≤ 0) :
    a * Real.sinh u ≤ a * u := by
  have hge : ∀ v : ℝ, 0 ≤ v → v ≤ Real.sinh v := by
    intro v hv
    have hftc : Real.sinh v - v = ∫ t : ℝ in (0 : ℝ)..v, (Real.cosh t - 1) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) v, HasDerivAt (fun s => Real.sinh s - s) (Real.cosh t - 1) t :=
        fun t _ => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
      have h' := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_cosh.sub continuous_const).intervalIntegrable 0 v)
      simpa using h'.symm
    have hnn : 0 ≤ ∫ t : ℝ in (0 : ℝ)..v, (Real.cosh t - 1) :=
      intervalIntegral.integral_nonneg hv fun t _ => sub_nonneg.mpr (Real.one_le_cosh t)
    linarith
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hle : Real.sinh u ≤ u := by
      have h1 := hge (-u) (by linarith)
      rw [Real.sinh_neg] at h1; linarith
    have ha0 : 0 ≤ a := by nlinarith
    nlinarith
  · simp
  · have ha0 : a ≤ 0 := by nlinarith
    nlinarith [hge u hu_pos.le]

private lemma isingAuxG_band_edge_sign_local {q c_star g_bar x : ℝ} (hq : |q| < 1)
    (hc0 : 0 < c_star) (_hc1 : c_star ≤ 1) (hbar : |g_bar| ≤ 1 - c_star)
    (hclose : |Real.cos x - q| ≤ (1 - |q|) * Real.sqrt (c_star / 2)) :
    Real.sin x * (g_bar - isingAuxG q x) ≤ -((1 - |q|) * c_star / 4) := by
  have h1q : 0 < 1 - q ^ 2 := by nlinarith [abs_lt.mp hq]
  have hden_pos : 0 < 1 - q * Real.cos x := one_sub_q_cos_pos hq x
  have hden_lb : 1 - |q| ≤ 1 - q * Real.cos x := by
    have : q * Real.cos x ≤ |q| := by
      calc q * Real.cos x ≤ |q * Real.cos x| := le_abs_self _
        _ = |q| * |Real.cos x| := abs_mul _ _
        _ ≤ |q| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg q)
        _ = |q| := mul_one _
    linarith
  have hid : 1 - isingAuxG q x ^ 2 = (Real.cos x - q) ^ 2 / (1 - q * Real.cos x) ^ 2 := by
    unfold isingAuxG
    rw [div_pow, mul_pow, Real.sq_sqrt h1q.le]
    have hsc : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
    rw [hsc]; field_simp [hden_pos.ne']; ring
  have hdiff_le : 1 - isingAuxG q x ^ 2 ≤ c_star / 2 := by
    rw [hid]
    have hnum : (Real.cos x - q) ^ 2 ≤ (1 - |q|) ^ 2 * (c_star / 2) := by
      have hsq : |Real.cos x - q| ^ 2 ≤ ((1 - |q|) * Real.sqrt (c_star / 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hclose 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (by linarith)] at hsq; exact hsq
    have hden_sq : (1 - |q|) ^ 2 ≤ (1 - q * Real.cos x) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hden_lb 2
    rw [div_le_iff₀ (pow_pos hden_pos 2)]
    nlinarith
  have hgx_lb : 1 - c_star / 2 ≤ |isingAuxG q x| := by
    have hsq_le : (1 - c_star / 2) ^ 2 ≤ |isingAuxG q x| ^ 2 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg (isingAuxG q x)]
  have hsin_lb : (1 - |q|) / 2 ≤ |Real.sin x| := by
    have hsq1 : Real.sqrt (1 - q ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - q ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
    have habs_g : |isingAuxG q x| =
        Real.sqrt (1 - q ^ 2) * |Real.sin x| / (1 - q * Real.cos x) := by
      unfold isingAuxG
      rw [abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr h1q), abs_of_pos hden_pos]
    have hmul : |isingAuxG q x| * (1 - q * Real.cos x) = Real.sqrt (1 - q ^ 2) * |Real.sin x| := by
      rw [habs_g, div_mul_cancel₀ _ hden_pos.ne']
    have h1 : (1 / 2) * (1 - |q|) ≤ |isingAuxG q x| * (1 - q * Real.cos x) :=
      mul_le_mul (by linarith) hden_lb (by linarith) (abs_nonneg _)
    have h2 : Real.sqrt (1 - q ^ 2) * |Real.sin x| ≤ |Real.sin x| :=
      mul_le_of_le_one_left (abs_nonneg _) hsq1
    linarith
  rcases le_or_gt 0 (isingAuxG q x) with hgp | hgn
  · have hgx : 1 - c_star / 2 ≤ isingAuxG q x := by rwa [abs_of_nonneg hgp] at hgx_lb
    have hsin_nn : 0 ≤ Real.sin x := by
      unfold isingAuxG at hgp
      have hnum : 0 ≤ Real.sqrt (1 - q ^ 2) * Real.sin x := by
        by_contra hlt; push Not at hlt
        have : Real.sqrt (1 - q ^ 2) * Real.sin x / (1 - q * Real.cos x) < 0 :=
          div_neg_of_neg_of_pos hlt hden_pos
        linarith
      exact nonneg_of_mul_nonneg_right hnum (Real.sqrt_pos.mpr h1q)
    have hsin_ge : (1 - |q|) / 2 ≤ Real.sin x := by rwa [abs_of_nonneg hsin_nn] at hsin_lb
    have hdiff : g_bar - isingAuxG q x ≤ -(c_star / 2) := by linarith [(abs_le.mp hbar).2]
    nlinarith
  · have hgx : isingAuxG q x ≤ -(1 - c_star / 2) := by
      rw [abs_of_neg hgn] at hgx_lb; linarith
    have hsin_neg : Real.sin x < 0 := by
      unfold isingAuxG at hgn
      have hnum : Real.sqrt (1 - q ^ 2) * Real.sin x < 0 :=
        (div_neg_iff.mp hgn).resolve_left (fun h => not_lt.mpr hden_pos.le h.2) |>.1
      nlinarith [Real.sqrt_pos.mpr h1q]
    have hsin_le : Real.sin x ≤ -((1 - |q|) / 2) := by
      rw [abs_of_neg hsin_neg] at hsin_lb; linarith
    have hdiff : c_star / 2 ≤ g_bar - isingAuxG q x := by linarith [(abs_le.mp hbar).1]
    nlinarith

private lemma isingGamma_re_pos_and_log_lb_of_re_gt_one_local {ζ : ℂ} (hre : 1 < ζ.re) :
    ζ ∈ isingSlitDomain ∧ 0 < (isingGamma ζ).re ∧ Real.log ζ.re ≤ (isingGamma ζ).re := by
  have hreal_cosh_re : ∀ z : ℂ, (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := fun z => by
    rw [Complex.cosh, Complex.div_ofNat_re, Complex.add_re, Complex.exp_re, Complex.exp_re,
      Complex.neg_re, Complex.neg_im, Real.cos_neg, Real.cosh_eq]
    ring
  have hmem : ∀ u : ℝ, ((ζ.re : ℂ) + ((u * ζ.im : ℝ) : ℂ) * Complex.I) ∈ isingSlitDomain := fun _ =>
    mem_isingSlitDomain_of_re_gt_neg_one (by simp; linarith) (Or.inr (by simp; linarith))
  have hζ : ζ ∈ isingSlitDomain := by simpa [Complex.re_add_im] using hmem 1
  let f : ℝ → ℝ := fun u => (isingGamma ((ζ.re : ℂ) + ((u * ζ.im : ℝ) : ℂ) * Complex.I)).re
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    have hmap : Continuous (fun u : ℝ => (ζ.re : ℂ) + ((u * ζ.im : ℝ) : ℂ) * Complex.I) := by fun_prop
    exact Complex.continuous_re.comp_continuousOn
      (differentiableOn_isingGamma.continuousOn.comp hmap.continuousOn fun u _ => hmem u)
  have hf0 : 0 < f 0 := by
    dsimp only [f]; simp only [zero_mul, Complex.ofReal_zero, add_zero]
    exact (isingGamma_of_real_gt_one hre).2
  have hf_ne0 : ∀ u ∈ Icc (0 : ℝ) 1, f u ≠ 0 := by
    intro u _ h0
    set z := (ζ.re : ℂ) + ((u * ζ.im : ℝ) : ℂ) * Complex.I
    have hz_re : z.re = ζ.re := by simp [z]
    have hcosh := congrArg Complex.re (cosh_isingGamma (hmem u))
    rw [hz_re, hreal_cosh_re] at hcosh
    have hfa : (isingGamma z).re = 0 := h0
    rw [hfa, Real.cosh_zero, one_mul] at hcosh
    linarith [Real.cos_le_one (isingGamma z).im]
  have hf1_pos : 0 < f 1 := by
    by_contra hle; push Not at hle
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' zero_le_one hf_cont ⟨hle, hf0.le⟩
    exact hf_ne0 u hu hfu
  have hre_pos : 0 < (isingGamma ζ).re := by
    have heq : ((ζ.re : ℂ) + ((1 * ζ.im : ℝ) : ℂ) * Complex.I) = ζ := by simp [Complex.re_add_im]
    simpa [f, heq] using hf1_pos
  have hlog : Real.log ζ.re ≤ (isingGamma ζ).re := by
    have hcosh := congrArg Complex.re (cosh_isingGamma hζ)
    rw [hreal_cosh_re] at hcosh
    have hle_cosh : ζ.re ≤ Real.cosh (isingGamma ζ).re := by
      rw [← hcosh]; exact mul_le_of_le_one_right (Real.cosh_pos _).le (Real.cos_le_one _)
    have hcosh_le_exp : Real.cosh (isingGamma ζ).re ≤ Real.exp (isingGamma ζ).re := by
      rw [Real.cosh_eq]
      have : Real.exp (-(isingGamma ζ).re) ≤ Real.exp (isingGamma ζ).re :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    calc Real.log ζ.re ≤ Real.log (Real.exp (isingGamma ζ).re) :=
          Real.log_le_log (by linarith) (hle_cosh.trans hcosh_le_exp)
      _ = (isingGamma ζ).re := Real.log_exp _
  exact ⟨hζ, hre_pos, hlog⟩

private lemma bridge3_Q2_chebyshev_lower_bound
    {n : ℕ} (hn_pos : 0 < n) {C₁0 q₁ η : ℝ} (hC10_pos : 0 < C₁0) (hC10_lt2 : C₁0 < 2)
    (hC10_q : q₁ = C₁0 - 1) (hq : |q₁| < 1) (hη_pos : 0 < η)
    {O_eq : Set (Fin (n - 1) → ℝ)} (hO_eq_open : IsOpen O_eq)
    (hE_eq_sub : ∀ w ∈ angleCube (n - 1),
      (∀ k : Fin n, q₁ ≤ Real.cos (liftTorusQ2 n w k)) →
      (∀ i k : Fin n, Real.cos (liftTorusQ2 n w i) = Real.cos (liftTorusQ2 n w k) ∧
        Real.sin (liftTorusQ2 n w i) = Real.sin (liftTorusQ2 n w k)) → w ∈ O_eq) :
    ∃ c_cheb > 0, ∀ w ∈ angleCube (n - 1), w ∉ O_eq →
      (∀ k : Fin n, q₁ + η ≤ Real.cos (liftTorusQ2 n w k)) →
      c_cheb ≤ -(∑ k : Fin n,
        (Real.sin (liftTorusQ2 n w k) / Real.sqrt (1 - (C₁0 - Real.cos (liftTorusQ2 n w k)) ^ 2)) *
          torusDisplacementB n (isingAuxG q₁) (liftTorusQ2 n w) k) := by
  have hq_lo : -1 < q₁ := (abs_lt.mp hq).1
  have hlift_cont : ∀ k : Fin n, Continuous (fun w : Fin (n - 1) → ℝ => liftTorusQ2 n w k) := by
    intro k; unfold liftTorusQ2 liftTorus; split_ifs with h
    · exact (continuous_apply (⟨k.val, h⟩ : Fin (n - 1))).add continuous_const
    · exact ((continuous_finsetSum _ fun a _ => continuous_apply a).neg).add continuous_const
  let K_int : Set (Fin (n - 1) → ℝ) :=
    (angleCube (n - 1) \ O_eq) ∩ {w | ∀ k : Fin n, q₁ + η ≤ Real.cos (liftTorusQ2 n w k)}
  have hK_int_comp : IsCompact K_int := by
    have hcl : IsClosed {w : Fin (n - 1) → ℝ | ∀ k : Fin n, q₁ + η ≤ Real.cos (liftTorusQ2 n w k)} := by
      have : {w : Fin (n - 1) → ℝ | ∀ k : Fin n, q₁ + η ≤ Real.cos (liftTorusQ2 n w k)} =
          ⋂ k : Fin n, {w | q₁ + η ≤ Real.cos (liftTorusQ2 n w k)} := by ext w; simp
      rw [this]
      exact isClosed_iInter fun k =>
        isClosed_le continuous_const (Real.continuous_cos.comp (hlift_cont k))
    exact ((isCompact_univ_pi fun _ => isCompact_Icc).diff hO_eq_open).inter_right hcl
  let cov : (Fin (n - 1) → ℝ) → ℝ := fun w =>
    -(∑ k : Fin n,
      (Real.sin (liftTorusQ2 n w k) / Real.sqrt (1 - (C₁0 - Real.cos (liftTorusQ2 n w k)) ^ 2)) *
        torusDisplacementB n (isingAuxG q₁) (liftTorusQ2 n w) k)
  have hcov_pos : ∀ w ∈ K_int, 0 < cov w := by
    intro w hw
    have hw_cube : w ∈ angleCube (n - 1) := hw.1.1
    have hw_notO : w ∉ O_eq := hw.1.2
    have hcos_ge : ∀ k : Fin n, q₁ + η ≤ Real.cos (liftTorusQ2 n w k) := hw.2
    let x' : Fin n → ℝ := fun k =>
      liftTorusQ2 n w k - 2 * Real.pi * (⌊(liftTorusQ2 n w k + Real.pi) / (2 * Real.pi)⌋ : ℝ)
    have hx'_props := fun k => principalAngle_props hq (liftTorusQ2 n w k)
    have hx'_mem : ∀ k : Fin n, x' k ∈ Ioo (-Real.arccos (C₁0 - 1)) (Real.arccos (C₁0 - 1)) :=
      fun k => by rw [← hC10_q]; exact (hx'_props k).2.2.2.2 (by linarith [hcos_ge k])
    have hx'_not_eq : ¬ ∀ i k : Fin n, x' i = x' k := by
      intro hall
      apply hw_notO
      refine hE_eq_sub w hw_cube (fun k => by linarith [hcos_ge k]) (fun i k => ?_)
      have hci : Real.cos (x' i) = Real.cos (x' k) := by rw [hall i k]
      have hsi : Real.sin (x' i) = Real.sin (x' k) := by rw [hall i k]
      exact ⟨by rw [← (hx'_props i).2.1, ← (hx'_props k).2.1]; exact hci,
        by rw [← (hx'_props i).2.2.1, ← (hx'_props k).2.2.1]; exact hsi⟩
    have hcov_eq : cov w = -(∑ k : Fin n,
        (Real.sin (x' k) / Real.sin (dispersionPhase C₁0 (x' k))) *
          torusDisplacementB n (isingAuxG q₁) x' k) := by
      dsimp only [cov]; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hx'_props k).2.2.1, dispersionPhase, Real.sin_arccos, (hx'_props k).2.1]
      congr 1
      unfold torusDisplacementB
      rw [(hx'_props k).2.2.2.1]
      congr 2
      exact Finset.sum_congr rfl fun i _ => ((hx'_props i).2.2.2.1).symm
    rw [hcov_eq]
    have hq' : |C₁0 - 1| < 1 := by rwa [← hC10_q]
    have hcov_pos' := chebyshev_velocity_covariance_pos_of_not_all_eq hn_pos
      (dispVelocity_strictMonoOn hC10_pos hC10_lt2) (isingAuxG_strictMonoOn hq') hx'_mem hx'_not_eq
    simpa [hC10_q] using hcov_pos'
  by_cases hne : K_int.Nonempty
  · have hcov_cont : ContinuousOn cov K_int := by
      refine ContinuousOn.neg (continuousOn_finsetSum _ fun k _ => ContinuousOn.mul ?_ ?_)
      · refine (Real.continuous_sin.comp (hlift_cont k)).continuousOn.div ?_ fun w hw => ?_
        · exact Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.sub ((continuousOn_const.sub
              (Real.continuous_cos.comp (hlift_cont k)).continuousOn).pow 2))
        · have h1 : -1 < C₁0 - Real.cos (liftTorusQ2 n w k) := by
            linarith [Real.cos_le_one (liftTorusQ2 n w k), hq_lo, hC10_q]
          have h2 : C₁0 - Real.cos (liftTorusQ2 n w k) < 1 := by linarith [hw.2 k, hC10_q]
          exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
      · unfold torusDisplacementB
        exact (((continuous_finsetSum _ fun i _ => (isingAuxG_contDiff hq).continuous.comp
          (hlift_cont i)).div_const _).sub
          ((isingAuxG_contDiff hq).continuous.comp (hlift_cont k))).continuousOn
    obtain ⟨w₀, hw₀, hmin⟩ := hK_int_comp.exists_isMinOn hne hcov_cont
    exact ⟨cov w₀, hcov_pos w₀ hw₀, fun w hw1 hw2 hw3 => hmin ⟨⟨hw1, hw2⟩, hw3⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, one_pos, fun w hw1 hw2 hw3 => by
      have hm : w ∈ K_int := ⟨⟨hw1, hw2⟩, hw3⟩
      rw [hne] at hm; exact False.elim hm⟩

/-- **Reusable Q2 Regions 1–3 Master Bound (`regions123_outside_Q2`):**
Outside ANY open set `O_eq` covering all equal-angle interior points, constructs explicit
`0 < δ < δ_max`, `r_C > 0`, `r_E > 0` such that Q2 slit containment (`isingSlitDomainQ2`) and
collective-pole non-vanishing (`sinh ((∑ k, isingDispQ2 s Z_k) / 2) ≠ 0`) hold for ALL
`w ∈ angleCube (n - 1) \ O_eq` whenever `t ∈ [0, 1]`, `|-(s + s⁻¹).re - C₁0| ≤ r_C`,
`0 ≤ -(s + s⁻¹).im ≤ r_E`, and `0 < -(s + s⁻¹).im + t * δ`!
Reused in BOTH Section 4 (`1 ≤ n < p`) AND Section 5 (`n = p`). -/
public lemma regions123_outside_Q2
    {n : ℕ} (hn1 : 1 ≤ n) {C₁0 q₁ c_star δ_max : ℝ}
    (hC10_pos : 0 < C₁0) (hC10_lt2 : C₁0 < 2) (hC10_q : q₁ = C₁0 - 1) (hq : |q₁| < 1)
    (hc_star_pos : 0 < c_star) (hc_star_le1 : c_star ≤ 1) (hδ_max_pos : 0 < δ_max)
    (hgbar_bd : ∀ w ∈ angleCube (n - 1),
      |(∑ k : Fin n, isingAuxG q₁ (liftTorusQ2 n w k)) / (n : ℝ)| ≤ 1 - c_star)
    {O_eq : Set (Fin (n - 1) → ℝ)} (hO_eq_open : IsOpen O_eq)
    (hE_eq_sub : ∀ w ∈ angleCube (n - 1),
      (∀ k : Fin n, q₁ ≤ Real.cos (liftTorusQ2 n w k)) →
      (∀ i k : Fin n, Real.cos (liftTorusQ2 n w i) = Real.cos (liftTorusQ2 n w k) ∧
        Real.sin (liftTorusQ2 n w i) = Real.sin (liftTorusQ2 n w k)) → w ∈ O_eq) :
    ∃ (δ r_C r_E : ℝ), 0 < δ ∧ δ < δ_max ∧ 0 < r_C ∧ 0 < r_E ∧
      ∀ s : ℂ, ∀ t ∈ Icc (0 : ℝ) 1,
        |-(s + s⁻¹).re - C₁0| ≤ r_C →
        0 ≤ -(s + s⁻¹).im → -(s + s⁻¹).im ≤ r_E →
        0 < -(s + s⁻¹).im + t * δ →
        ∀ w ∈ angleCube (n - 1), w ∉ O_eq →
          (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopyQ2 n q₁ t δ w) k) ∈
            isingSlitDomainQ2) ∧
          Complex.sinh ((∑ k : Fin n,
            isingDispQ2 s (liftTorusC n (isingTorusHomotopyQ2 n q₁ t δ w) k)) / 2) ≠ 0 := by
  have hn_pos : 0 < n := hn1
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hq_lo : -1 < q₁ := (abs_lt.mp hq).1
  have hq_hi : q₁ < 1 := (abs_lt.mp hq).2
  have hB_abs_le2 : ∀ w : Fin (n - 1) → ℝ, ∀ k : Fin n,
      |torusDisplacementB n (isingAuxG q₁) (liftTorusQ2 n w) k| ≤ 2 := by
    intro w k; unfold torusDisplacementB
    have hmean : |(∑ i : Fin n, isingAuxG q₁ (liftTorusQ2 n w i)) / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn_r_pos, div_le_one hn_r_pos]
      calc |∑ i : Fin n, isingAuxG q₁ (liftTorusQ2 n w i)|
          ≤ ∑ i : Fin n, |isingAuxG q₁ (liftTorusQ2 n w i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => isingAuxG_abs_le_one hq _
        _ = (n : ℝ) := by simp
    calc |(∑ i : Fin n, isingAuxG q₁ (liftTorusQ2 n w i)) / (n : ℝ) - isingAuxG q₁ (liftTorusQ2 n w k)|
        ≤ _ + _ := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hmean (isingAuxG_abs_le_one hq _)
      _ = 2 := by norm_num
  obtain ⟨c₁, hc1_eq, hc1_pos, η₁, hη1_pos, hη1_band, hη1_q, a_int, ha_int_eq, ha_int_gt, ha_int_le1⟩ :
      ∃ c₁ : ℝ, c₁ = (1 - |q₁|) * c_star / 4 ∧ 0 < c₁ ∧
      ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ (1 - |q₁|) * Real.sqrt (c_star / 2) ∧ η₁ ≤ (1 - q₁) / 4 ∧
      ∃ a_int : ℝ, a_int = (q₁ - 1) / 2 ∧ -1 < a_int ∧ a_int ≤ 1 - η₁ / 2 := by
    have h1q_pos : 0 < 1 - |q₁| := by linarith
    refine ⟨(1 - |q₁|) * c_star / 4, rfl, by positivity,
      min ((1 - |q₁|) * Real.sqrt (c_star / 2)) (min ((1 - q₁) / 4) (1 / 32)),
      lt_min (mul_pos h1q_pos (Real.sqrt_pos.mpr (by linarith)))
        (lt_min (by linarith) (by norm_num)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (q₁ - 1) / 2, rfl, by linarith, ?_⟩
    have hη_le : min ((1 - |q₁|) * Real.sqrt (c_star / 2)) (min ((1 - q₁) / 4) (1 / 32)) ≤ (1 - q₁) / 4 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  obtain ⟨M1_1, hM1_1_nn, _, _, hvt1⟩ :=
    isingGamma_vertical_taylor ha_int_gt ha_int_le1 (by linarith)
  obtain ⟨η, hη_pos, hη_le_η1, hη_le_32, hη_dom⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧ η ≤ 1 / 32 ∧
        4 * (n : ℝ) * M1_1 + 1 ≤ c₁ / (8 * Real.sqrt (2 * η)) := by
    refine ⟨min (η₁ / 2) (min (1 / 32) ((c₁ / (8 * (4 * (n : ℝ) * M1_1 + 1))) ^ 2 / 4)),
      lt_min (half_pos hη1_pos) (lt_min (by norm_num) (by positivity)),
      (min_le_left _ _).trans (half_le_self hη1_pos.le),
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    set η_val := min (η₁ / 2) (min (1 / 32) ((c₁ / (8 * (4 * (n : ℝ) * M1_1 + 1))) ^ 2 / 4))
    have h1 : η_val ≤ (c₁ / (8 * (4 * (n : ℝ) * M1_1 + 1))) ^ 2 / 4 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 2 * η_val ≤ (c₁ / (8 * (4 * (n : ℝ) * M1_1 + 1))) ^ 2 := by
      have : 0 ≤ (c₁ / (8 * (4 * (n : ℝ) * M1_1 + 1))) ^ 2 := sq_nonneg _
      linarith only [h1, this]
    have hsq : Real.sqrt (2 * η_val) ≤ c₁ / (8 * (4 * (n : ℝ) * M1_1 + 1)) := by
      calc Real.sqrt (2 * η_val) ≤ Real.sqrt ((c₁ / (8 * (4 * (n : ℝ) * M1_1 + 1))) ^ 2) :=
            Real.sqrt_le_sqrt h2
        _ = c₁ / (8 * (4 * (n : ℝ) * M1_1 + 1)) := Real.sqrt_sq (by positivity)
    have hden1 : 0 < 8 * (4 * (n : ℝ) * M1_1 + 1) := by positivity
    have hden2 : 0 < 8 * Real.sqrt (2 * η_val) := by
      have hη_v_pos : 0 < η_val := lt_min (half_pos hη1_pos) (lt_min (by norm_num) (by positivity))
      positivity
    rw [le_div_iff₀ hden2]
    have h3 := (le_div_iff₀ hden1).mp hsq
    linarith only [h3]
  have ha_int_le2 : a_int ≤ 1 - η / 2 := by linarith
  obtain ⟨M1_2, hM1_2_nn, M2_2, hM2_2_nn, hvt2⟩ :=
    isingGamma_vertical_taylor ha_int_gt ha_int_le2 (by linarith)
  obtain ⟨L_inv, hL_inv_pos, hL_inv⟩ :=
    inv_sqrt_one_sub_sq_lipschitz ha_int_gt ha_int_le2 (show 1 - η / 2 < 1 by linarith)
  obtain ⟨m_sqrt, hm_sqrt_pos, hsqrt_lb⟩ :
      ∃ m_sqrt : ℝ, 0 < m_sqrt ∧ ∀ x ∈ Icc a_int (1 - η / 2), m_sqrt ≤ Real.sqrt (1 - x ^ 2) := by
    refine ⟨Real.sqrt (min (1 - a_int ^ 2) (1 - (1 - η / 2) ^ 2)),
      Real.sqrt_pos.mpr (lt_min (by nlinarith) (by nlinarith)), fun x hx => Real.sqrt_le_sqrt ?_⟩
    rcases le_total x 0 with hx0 | hx0
    · exact (min_le_left _ _).trans (by nlinarith [hx.1])
    · exact (min_le_right _ _).trans (by nlinarith [hx.2])
  obtain ⟨c_cheb, hc_cheb_pos, hc_cheb_lb⟩ :=
    bridge3_Q2_chebyshev_lower_bound hn_pos hC10_pos hC10_lt2 hC10_q hq hη_pos hO_eq_open hE_eq_sub
  obtain ⟨δ, hδ_pos, hδ_lt_max, h4δ_le_half, h2δ_le_half, hδ_le_η16, hδ_le_C0, hδ_le_1q,
      hδ_le_log, hδ_le_c1, hδ_le_c2, hδ_le_c3⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < δ_max ∧ 4 * δ ≤ 1 / 2 ∧ 2 * δ ≤ 1 / 2 ∧ δ ≤ η / 16 ∧
        δ ≤ C₁0 / 32 ∧ δ ≤ (1 + q₁) / 32 ∧
        δ ≤ Real.log (1 + η / 2) / (8 * (n : ℝ) * M1_2 + 1) ∧
        δ ≤ c_cheb * m_sqrt / (64 * (n : ℝ) + 1) ∧
        δ ≤ c_cheb / (256 * (n : ℝ) * M2_2 + 1) ∧
        δ ≤ c_cheb / (64 * (n : ℝ) * L_inv + 1) := by
    let b1 : ℝ := min (δ_max / 2) (min (1 / 8) (min (η / 16) (min (C₁0 / 32) ((1 + q₁) / 32))))
    let b2 : ℝ := min (Real.log (1 + η / 2) / (8 * (n : ℝ) * M1_2 + 1))
      (min (c_cheb * m_sqrt / (64 * (n : ℝ) + 1))
        (min (c_cheb / (256 * (n : ℝ) * M2_2 + 1)) (c_cheb / (64 * (n : ℝ) * L_inv + 1))))
    have hlog_η_pos : 0 < Real.log (1 + η / 2) := Real.log_pos (by linarith)
    have hpos : 0 < min b1 b2 :=
      lt_min (lt_min (half_pos hδ_max_pos)
        (lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by linarith)))))
        (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
    have hle8 : min b1 b2 ≤ 1 / 8 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨min b1 b2, hpos,
      (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_max_pos)),
      by linarith, by linarith,
      (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_left _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_left _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨r_C, hrC_pos, hrC_C0, hrC_η, hrC_q, hrC_c⟩ :
      ∃ r_C : ℝ, 0 < r_C ∧ r_C ≤ C₁0 / 4 ∧ r_C ≤ η / 4 ∧ r_C ≤ (1 + q₁) / 4 ∧
        r_C ≤ c_cheb / (32 * (n : ℝ) * L_inv + 1) :=
    ⟨min (C₁0 / 4) (min (η / 4) (min ((1 + q₁) / 4) (c_cheb / (32 * (n : ℝ) * L_inv + 1)))),
      lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith) (by positivity))),
      min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨r_E, hrE_pos, hrE_η, hrE_half, hrE_M2⟩ :
      ∃ r_E : ℝ, 0 < r_E ∧ r_E ≤ η / 4 ∧ r_E ≤ 1 / 2 ∧ r_E ≤ 1 / (4 * M2_2 + 1) :=
    ⟨min (η / 4) (min (1 / 2) (1 / (4 * M2_2 + 1))),
      lt_min (by positivity) (lt_min (by norm_num) (by positivity)),
      min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ, r_C, r_E, hδ_pos, hδ_lt_max, hrC_pos, hrE_pos, ?_⟩
  intro s t ht hC_close hE_nn hE_le hEt_pos w hw_cube hwO
  -- Reflect to Q1 via `s₁ := -starRingEnd ℂ s` and `u := liftTorusQ2 n w`!
  let s₁ : ℂ := -starRingEnd ℂ s
  have hσ₁_eq : s₁ + s₁⁻¹ = -starRingEnd ℂ (s + s⁻¹) := by
    dsimp only [s₁]; simp only [map_add, map_inv₀, inv_neg]; ring
  have hσ₁_re : (s₁ + s₁⁻¹).re = -(s + s⁻¹).re := by
    rw [hσ₁_eq]; simp only [Complex.neg_re, Complex.conj_re]
  have hσ₁_im : -(s₁ + s₁⁻¹).im = -(s + s⁻¹).im := by
    rw [hσ₁_eq]; simp only [Complex.neg_im, Complex.conj_im, neg_neg]
  let C : ℝ := (s₁ + s₁⁻¹).re
  let E : ℝ := -(s₁ + s₁⁻¹).im
  have hC_sub_C0 : |C - C₁0| ≤ r_C := by rw [show C = -(s + s⁻¹).re from hσ₁_re]; exact hC_close
  have hE_nn' : 0 ≤ E := by rw [show E = -(s + s⁻¹).im from hσ₁_im]; exact hE_nn
  have hE_le' : E ≤ r_E := by rw [show E = -(s + s⁻¹).im from hσ₁_im]; exact hE_le
  have hEt_pos' : 0 < E + t * δ := by rw [show E = -(s + s⁻¹).im from hσ₁_im]; exact hEt_pos
  have htδ_nn : 0 ≤ t * δ := mul_nonneg ht.1 hδ_pos.le
  have htδ_le_δ : t * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le ht.2
  let x : Fin n → ℝ := liftTorusQ2 n w
  let B : Fin n → ℝ := torusDisplacementB n (isingAuxG q₁) x
  let y : Fin n → ℝ := fun k => t * δ * B k
  let ζk : Fin n → ℂ := fun k =>
    s₁ + s₁⁻¹ - Complex.cos ((x k : ℂ) + Complex.I * ((t * δ : ℝ) : ℂ) * (B k : ℂ))
  -- Exact bridge from `(∀ k, ζk k ∈ isingSlitDomain) ∧ 0 < ∑ k, (isingGamma (ζk k)).re` to Q2!
  suffices hQ1 : (∀ k : Fin n, ζk k ∈ isingSlitDomain) ∧ 0 < ∑ k : Fin n, (isingGamma (ζk k)).re by
    have harg_eq : ∀ k : Fin n,
        s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopyQ2 n q₁ t δ w) k) =
          -starRingEnd ℂ (ζk k) :=
      fun k => isingTorusHomotopyQ2_arg_eq_neg_conj hn1 q₁ t δ s w k
    refine ⟨fun k => by rw [harg_eq k]; exact (neg_conj_mem_isingSlitDomainQ2_iff (ζk k)).mpr (hQ1.1 k),
      sinh_ne_zero_of_re_pos ?_⟩
    rw [Complex.div_ofNat_re, Complex.re_sum]
    refine half_pos ?_
    have hre_eq : ∀ k : Fin n,
        (isingDispQ2 s (liftTorusC n (isingTorusHomotopyQ2 n q₁ t δ w) k)).re =
          (isingGamma (ζk k)).re := by
      intro k
      unfold isingDispQ2
      rw [harg_eq k]
      unfold isingGammaQ2
      have hinv : -starRingEnd ℂ (-starRingEnd ℂ (ζk k)) = ζk k := by simp
      rw [hinv]
      simp [Complex.sub_re, Complex.conj_re, Complex.mul_re]
    simp_rw [hre_eq]
    exact hQ1.2
  have hy_abs : ∀ k : Fin n, |y k| ≤ 2 * (t * δ) := fun k => by
    dsimp only [y]; rw [abs_mul, abs_of_nonneg htδ_nn]
    linarith only [mul_le_mul_of_nonneg_left (hB_abs_le2 w k) htδ_nn]
  have hy_le1 : ∀ k : Fin n, |y k| ≤ 1 := fun k => by linarith only [hy_abs k, htδ_le_δ, h2δ_le_half]
  have hζk_re : ∀ k : Fin n, (ζk k).re = C - Real.cos (x k) * Real.cosh (y k) := by
    intro k; dsimp only [ζk, C, y]
    rw [mul_assoc, ← Complex.ofReal_mul, Complex.sub_re, (cos_ofReal_add_I_mul_parts _ _).1]
  have hζk_im : ∀ k : Fin n, (ζk k).im = -E + Real.sin (x k) * Real.sinh (y k) := by
    intro k; dsimp only [ζk, E, y]
    rw [mul_assoc, ← Complex.ofReal_mul, Complex.sub_im, (cos_ofReal_add_I_mul_parts _ _).2]
    ring
  have hcosh_diff : ∀ k : Fin n, 0 ≤ Real.cosh (y k) - 1 ∧ Real.cosh (y k) - 1 ≤ 8 * (t * δ) ^ 2 := fun k => by
    have h := real_sinh_cosh_unit_bounds (hy_le1 k)
    have hsq : y k ^ 2 ≤ 4 * (t * δ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hy_abs k) 2
      rw [sq_abs] at this; linarith only [this]
    exact ⟨h.2.1, h.2.2.1.trans (by linarith only [hsq])⟩
  have hsq_8 : 8 * (t * δ) ^ 2 ≤ 2 * δ := by
    have h1 : (t * δ) ^ 2 ≤ δ * (1 / 4) := by nlinarith only [htδ_nn, htδ_le_δ, h2δ_le_half]
    linarith only [h1]
  have hcosh_le_q : ∀ k : Fin n, Real.cosh (y k) - 1 ≤ (1 + q₁) / 4 := fun k =>
    (hcosh_diff k).2.trans (by linarith only [hsq_8, hδ_le_1q, hq_lo])
  have hcosh_le_η : ∀ k : Fin n, Real.cosh (y k) - 1 ≤ η / 4 := fun k =>
    (hcosh_diff k).2.trans (by linarith only [hsq_8, hδ_le_η16, hη_pos])
  have hcosh_le_C0 : ∀ k : Fin n, Real.cosh (y k) - 1 ≤ C₁0 / 4 := fun k =>
    (hcosh_diff k).2.trans (by linarith only [hsq_8, hδ_le_C0, hC10_pos])
  have hζk_re_gt_neg1 : ∀ k : Fin n, -1 < (ζk k).re := by
    intro k; rw [hζk_re k]
    have hc1 : -Real.cosh (y k) ≤ -(Real.cos (x k) * Real.cosh (y k)) := by
      have : Real.cos (x k) * Real.cosh (y k) ≤ 1 * Real.cosh (y k) :=
        mul_le_mul_of_nonneg_right (Real.cos_le_one _) (Real.cosh_pos _).le
      linarith only [this]
    have hC_ge : C₁0 - C₁0 / 4 ≤ C := by linarith only [(abs_le.mp hC_sub_C0).1, hrC_C0]
    linarith only [hc1, hC_ge, hcosh_le_C0 k, hC10_pos]
  have hζk_re_ge_aint : ∀ k : Fin n, a_int ≤ (ζk k).re := by
    intro k; rw [hζk_re k]
    have hc1 : Real.cos (x k) * Real.cosh (y k) ≤ Real.cosh (y k) :=
      mul_le_of_le_one_left (Real.cosh_pos _).le (Real.cos_le_one _)
    have hC_ge : C₁0 - (1 + q₁) / 4 ≤ C := by linarith only [(abs_le.mp hC_sub_C0).1, hrC_q]
    have hcq := hcosh_le_q k
    rw [ha_int_eq]; linarith only [hc1, hC_ge, hcq, hC10_q]
  have hC_le_η4 : |C - C₁0| ≤ η / 4 := hC_sub_C0.trans hrC_η
  have hE_le_η4 : E ≤ η / 4 := hE_le'.trans hrE_η
  have hE_le_half : E ≤ 1 / 2 := hE_le'.trans hrE_half
  have hsinh_bd : ∀ k : Fin n, |Real.sinh (y k)| ≤ 4 * (t * δ) := fun k =>
    (real_sinh_cosh_unit_bounds (hy_le1 k)).1.trans (by linarith only [hy_abs k])
  have hζk_im_upper : ∀ k : Fin n, (ζk k).im ≤ 4 * (t * δ) := fun k => by
    rw [hζk_im k]
    have h1 : Real.sin (x k) * Real.sinh (y k) ≤ 4 * (t * δ) := by
      calc Real.sin (x k) * Real.sinh (y k) ≤ |Real.sin (x k) * Real.sinh (y k)| := le_abs_self _
        _ = |Real.sin (x k)| * |Real.sinh (y k)| := abs_mul _ _
        _ ≤ 1 * (4 * (t * δ)) := mul_le_mul (Real.abs_sin_le_one _) (hsinh_bd k) (abs_nonneg _) zero_le_one
        _ = 4 * (t * δ) := one_mul _
    linarith only [h1, hE_nn']
  have hζk_im_abs : ∀ k : Fin n, |(ζk k).im| ≤ E + 4 * (t * δ) := fun k => by
    rw [hζk_im k]
    have h1 : |Real.sin (x k)| * |Real.sinh (y k)| ≤ 4 * (t * δ) := by
      calc |Real.sin (x k)| * |Real.sinh (y k)|
          ≤ 1 * (4 * (t * δ)) := mul_le_mul (Real.abs_sin_le_one _) (hsinh_bd k) (abs_nonneg _) zero_le_one
        _ = 4 * (t * δ) := one_mul _
    calc |-E + Real.sin (x k) * Real.sinh (y k)|
        ≤ |-E| + |Real.sin (x k) * Real.sinh (y k)| := abs_add_le _ _
      _ = E + |Real.sin (x k)| * |Real.sinh (y k)| := by rw [abs_neg, abs_of_nonneg hE_nn', abs_mul]
      _ ≤ E + 4 * (t * δ) := by linarith only [h1]
  have hcos_cosh_bd : ∀ k : Fin n, |Real.cos (x k) * (Real.cosh (y k) - 1)| ≤ η / 4 := fun k => by
    rw [abs_mul, abs_of_nonneg (hcosh_diff k).1]
    exact (mul_le_mul (Real.abs_cos_le_one _) (hcosh_le_η k) (hcosh_diff k).1 zero_le_one).trans (by linarith only)
  by_cases hcase1 : ∃ k₀ : Fin n, |Real.cos (x k₀) - q₁| ≤ η
  · -- Region 1: Band-edge coercivity!
    have hband_im : ∀ k : Fin n, |Real.cos (x k) - q₁| ≤ η₁ → (ζk k).im ≤ -E - c₁ * (t * δ) := by
      intro k hk
      have hsign := isingAuxG_band_edge_sign_local hq hc_star_pos hc_star_le1
        (hgbar_bd w hw_cube) (hk.trans hη1_band)
      rw [← hc1_eq] at hsign
      have hmul : Real.sin (x k) * y k ≤ -(c₁ * (t * δ)) := by
        have hrew : Real.sin (x k) * y k = (t * δ) * (Real.sin (x k) * B k) := by dsimp [y]; ring
        rw [hrew]; dsimp [B, torusDisplacementB, x]
        have hm := mul_le_mul_of_nonneg_left hsign htδ_nn
        linarith only [hm]
      have hnn_c1 : 0 ≤ c₁ * (t * δ) := mul_nonneg hc1_pos.le htδ_nn
      have hle := mul_sinh_le_mul_of_nonpos_local (show Real.sin (x k) * y k ≤ 0 by linarith only [hmul, hnn_c1])
      rw [hζk_im k]; linarith only [hle, hmul]
    have hpart : ∀ k : Fin n, ζk k ∈ isingSlitDomain ∧ -4 * M1_1 * (t * δ) ≤ (isingGamma (ζk k)).re := by
      intro k
      have hnn_M1 : 0 ≤ M1_1 * (t * δ) := mul_nonneg hM1_1_nn htδ_nn
      by_cases h1 : |Real.cos (x k) - q₁| ≤ η₁
      · have him_neg : (ζk k).im < 0 := by
          have hbi := hband_im k h1
          rcases eq_or_lt_of_le hE_nn' with hE0 | hEp
          · have htδ_p : 0 < t * δ := by linarith only [hEt_pos', hE0]
            have hpos : 0 < c₁ * (t * δ) := mul_pos hc1_pos htδ_p
            linarith only [hbi, hE0, hpos]
          · have hnn : 0 ≤ c₁ * (t * δ) := mul_nonneg hc1_pos.le htδ_nn
            linarith only [hbi, hEp, hnn]
        have hmem : ζk k ∈ isingSlitDomain :=
          mem_isingSlitDomain_of_re_gt_neg_one (hζk_re_gt_neg1 k) (Or.inl him_neg)
        exact ⟨hmem, by linarith only [(isingGamma_re_pos_and_sinh_lb_of_im_neg hmem him_neg).1, hnn_M1]⟩
      · push Not at h1
        have hne : Real.cos (x k) ≠ q₁ := fun h => by rw [h, sub_self, abs_zero] at h1; linarith only [h1, hη1_pos]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hcos_lt : Real.cos (x k) < q₁ - η₁ := by
            rw [abs_of_neg (sub_neg.mpr hlt)] at h1; linarith only [h1]
          have hre_gt1 : 1 < (ζk k).re := by
            rw [hζk_re k]
            have hrew : C - Real.cos (x k) * Real.cosh (y k) =
                (C - C₁0) + (1 + q₁ - Real.cos (x k)) - Real.cos (x k) * (Real.cosh (y k) - 1) := by
              rw [hC10_q]; ring
            rw [hrew]; linarith only [hcos_lt, (abs_le.mp hC_le_η4).1, (abs_le.mp (hcos_cosh_bd k)).2, hη_le_η1, hη_pos]
          have hres := isingGamma_re_pos_and_log_lb_of_re_gt_one_local hre_gt1
          exact ⟨hres.1, by linarith only [hres.2.1, hnn_M1]⟩
        · have hcos_gt : q₁ + η₁ < Real.cos (x k) := by
            rw [abs_of_pos (sub_pos.mpr hgt)] at h1; linarith only [h1]
          have hre_le : (ζk k).re ≤ 1 - η₁ / 2 := by
            rw [hζk_re k]
            have hrew : C - Real.cos (x k) * Real.cosh (y k) =
                (C - C₁0) + (1 + q₁ - Real.cos (x k)) - Real.cos (x k) * (Real.cosh (y k) - 1) := by
              rw [hC10_q]; ring
            rw [hrew]; linarith only [hcos_gt, (abs_le.mp hC_le_η4).2, (abs_le.mp (hcos_cosh_bd k)).1, hη_le_η1]
          have hmem : ζk k ∈ isingSlitDomain :=
            mem_isingSlitDomain_of_re_gt_neg_one (hζk_re_gt_neg1 k) (Or.inr (by linarith only [hre_le, hη1_pos]))
          rcases lt_or_ge (ζk k).im 0 with him_neg | him_nn
          · exact ⟨hmem, by linarith only [(isingGamma_re_pos_and_sinh_lb_of_im_neg hmem him_neg).1, hnn_M1]⟩
          · have him_le1 : |(ζk k).im| ≤ 1 := by
              rw [abs_of_nonneg him_nn]; linarith only [hζk_im_upper k, htδ_le_δ, hδ_le_η16, hη_le_32]
            have hvt := hvt1 (ζk k).re ⟨hζk_re_ge_aint k, hre_le⟩ (ζk k).im him_le1
            rw [Complex.re_add_im] at hvt
            have habs : |(isingGamma (ζk k)).re| ≤ M1_1 * (4 * (t * δ)) :=
              hvt.2.1.trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg him_nn]; exact hζk_im_upper k) hM1_1_nn)
            exact ⟨hmem, by linarith only [(abs_le.mp habs).1]⟩
    obtain ⟨k₀, hk₀⟩ := hcase1
    have hk₀_im_le : (ζk k₀).im ≤ -E - c₁ * (t * δ) := hband_im k₀ (hk₀.trans hη_le_η1)
    have hk₀_im_neg : (ζk k₀).im < 0 := by
      rcases eq_or_lt_of_le hE_nn' with hE0 | hEp
      · have htδ_p : 0 < t * δ := by linarith only [hEt_pos', hE0]
        have hpos : 0 < c₁ * (t * δ) := mul_pos hc1_pos htδ_p
        linarith only [hk₀_im_le, hE0, hpos]
      · have hnn : 0 ≤ c₁ * (t * δ) := mul_nonneg hc1_pos.le htδ_nn
        linarith only [hk₀_im_le, hEp, hnn]
    have hk₀_close : ‖ζk k₀ - 1‖ ≤ 2 * η := by
      have hre_sub : |(ζk k₀ - 1).re| ≤ (3 / 2) * η := by
        rw [Complex.sub_re, Complex.one_re, hζk_re k₀]
        have hrew : C - Real.cos (x k₀) * Real.cosh (y k₀) - 1 =
            (C - C₁0) + (q₁ - Real.cos (x k₀)) - Real.cos (x k₀) * (Real.cosh (y k₀) - 1) := by
          rw [hC10_q]; ring
        rw [hrew]
        calc |(C - C₁0) + (q₁ - Real.cos (x k₀)) - Real.cos (x k₀) * (Real.cosh (y k₀) - 1)|
            ≤ |(C - C₁0) + (q₁ - Real.cos (x k₀))| + |Real.cos (x k₀) * (Real.cosh (y k₀) - 1)| := abs_sub _ _
          _ ≤ |C - C₁0| + |q₁ - Real.cos (x k₀)| + η / 4 := by
              linarith only [abs_add_le (C - C₁0) (q₁ - Real.cos (x k₀)), hcos_cosh_bd k₀]
          _ ≤ η / 4 + η + η / 4 := by rw [abs_sub_comm q₁]; linarith only [hC_le_η4, hk₀]
          _ = (3 / 2) * η := by ring
      have him_sub : |(ζk k₀ - 1).im| ≤ η / 2 := by
        rw [Complex.sub_im, Complex.one_im, sub_zero]
        exact (hζk_im_abs k₀).trans (by linarith only [hE_le_η4, htδ_le_δ, hδ_le_η16])
      calc ‖ζk k₀ - 1‖ ≤ |(ζk k₀ - 1).re| + |(ζk k₀ - 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (3 / 2) * η + η / 2 := add_le_add hre_sub him_sub
        _ = 2 * η := by ring
    have hlb_k₀ := (isingGamma_endpoint_re_lb (hpart k₀).1 hk₀_im_neg
      (hk₀_close.trans (by linarith only [hη_le_32]))).2
    have hk₀_re_lb : (E + c₁ * (t * δ)) / (8 * Real.sqrt (2 * η)) ≤ (isingGamma (ζk k₀)).re := by
      have habs_im : E + c₁ * (t * δ) ≤ |(ζk k₀).im| := by rw [abs_of_neg hk₀_im_neg]; linarith only [hk₀_im_le]
      calc (E + c₁ * (t * δ)) / (8 * Real.sqrt (2 * η))
          ≤ |(ζk k₀).im| / (8 * Real.sqrt (2 * η)) :=
            div_le_div_of_nonneg_right habs_im (by positivity)
        _ ≤ |(ζk k₀).im| / (8 * Real.sqrt ‖ζk k₀ - 1‖) := by
            have hsqrt_pos : 0 < Real.sqrt ‖ζk k₀ - 1‖ :=
              Real.sqrt_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (isingSlitDomain_ne_one (hpart k₀).1)))
            exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk₀_close) (by norm_num))
        _ ≤ (isingGamma (ζk k₀)).re := hlb_k₀
    refine ⟨fun k => (hpart k).1, ?_⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hrest : -4 * (n : ℝ) * M1_1 * (t * δ) ≤
        ∑ k ∈ Finset.univ.erase k₀, (isingGamma (ζk k)).re := by
      calc -4 * (n : ℝ) * M1_1 * (t * δ)
          ≤ ((n - 1 : ℕ) : ℝ) * (-4 * M1_1 * (t * δ)) := by
            have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            have hm := mul_le_mul_of_nonneg_right hle (mul_nonneg hM1_1_nn htδ_nn)
            linarith only [hm]
        _ = ∑ _k ∈ Finset.univ.erase k₀, (-4 * M1_1 * (t * δ)) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.univ.erase k₀, (isingGamma (ζk k)).re :=
            Finset.sum_le_sum fun k _ => (hpart k).2
    have hsplit : (E + c₁ * (t * δ)) / (8 * Real.sqrt (2 * η)) =
        E / (8 * Real.sqrt (2 * η)) + (c₁ / (8 * Real.sqrt (2 * η))) * (t * δ) := by ring
    have hdom_mul : (4 * (n : ℝ) * M1_1 + 1) * (t * δ) ≤
        (c₁ / (8 * Real.sqrt (2 * η))) * (t * δ) :=
      mul_le_mul_of_nonneg_right hη_dom htδ_nn
    have hpos_comb : 0 < E / (8 * Real.sqrt (2 * η)) + t * δ := by
      rcases eq_or_lt_of_le hE_nn' with hE0 | hEp
      · have htδ_p : 0 < t * δ := by linarith only [hEt_pos', hE0]
        rw [← hE0, zero_div]; linarith only [htδ_p]
      · have hdiv_p : 0 < E / (8 * Real.sqrt (2 * η)) := div_pos hEp (by positivity)
        linarith only [hdiv_p, htδ_nn]
    linarith only [hk₀_re_lb, hrest, hsplit, hdom_mul, hpos_comb]
  · push Not at hcase1
    by_cases hcase2 : ∃ k₀ : Fin n, Real.cos (x k₀) < q₁ - η
    · -- Region 2: Exterior dominance!
      have hpart2 : ∀ k : Fin n, ζk k ∈ isingSlitDomain ∧ -4 * M1_2 * δ ≤ (isingGamma (ζk k)).re := by
        intro k
        have hnn_M12 : 0 ≤ M1_2 * δ := mul_nonneg hM1_2_nn hδ_pos.le
        have hne : Real.cos (x k) ≠ q₁ := fun h => by
          have hc1 := hcase1 k; rw [h, sub_self, abs_zero] at hc1; linarith only [hc1, hη_pos]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hcos_lt : Real.cos (x k) < q₁ - η := by
            have hc1 := hcase1 k; rw [abs_of_neg (sub_neg.mpr hlt)] at hc1; linarith only [hc1]
          have hre_gt1 : 1 < (ζk k).re := by
            rw [hζk_re k]
            have hrew : C - Real.cos (x k) * Real.cosh (y k) =
                (C - C₁0) + (1 + q₁ - Real.cos (x k)) - Real.cos (x k) * (Real.cosh (y k) - 1) := by
              rw [hC10_q]; ring
            rw [hrew]; linarith only [hcos_lt, (abs_le.mp hC_le_η4).1, (abs_le.mp (hcos_cosh_bd k)).2, hη_pos]
          have hres := isingGamma_re_pos_and_log_lb_of_re_gt_one_local hre_gt1
          exact ⟨hres.1, by linarith only [hres.2.1, hnn_M12]⟩
        · have hcos_gt : q₁ + η < Real.cos (x k) := by
            have hc1 := hcase1 k; rw [abs_of_pos (sub_pos.mpr hgt)] at hc1; linarith only [hc1]
          have hre_le : (ζk k).re ≤ 1 - η / 2 := by
            rw [hζk_re k]
            have hrew : C - Real.cos (x k) * Real.cosh (y k) =
                (C - C₁0) + (1 + q₁ - Real.cos (x k)) - Real.cos (x k) * (Real.cosh (y k) - 1) := by
              rw [hC10_q]; ring
            rw [hrew]; linarith only [hcos_gt, (abs_le.mp hC_le_η4).2, (abs_le.mp (hcos_cosh_bd k)).1]
          have hmem : ζk k ∈ isingSlitDomain :=
            mem_isingSlitDomain_of_re_gt_neg_one (hζk_re_gt_neg1 k) (Or.inr (by linarith only [hre_le, hη_pos]))
          rcases lt_or_ge (ζk k).im 0 with him_neg | him_nn
          · exact ⟨hmem, by linarith only [(isingGamma_re_pos_and_sinh_lb_of_im_neg hmem him_neg).1, hnn_M12]⟩
          · have him_le1 : |(ζk k).im| ≤ 1 := by
              rw [abs_of_nonneg him_nn]; linarith only [hζk_im_upper k, htδ_le_δ, h2δ_le_half]
            have hvt := hvt2 (ζk k).re ⟨hζk_re_ge_aint k, hre_le⟩ (ζk k).im him_le1
            rw [Complex.re_add_im] at hvt
            have habs : |(isingGamma (ζk k)).re| ≤ M1_2 * (4 * δ) :=
              hvt.2.1.trans (mul_le_mul_of_nonneg_left
                (by rw [abs_of_nonneg him_nn]; linarith only [hζk_im_upper k, htδ_le_δ]) hM1_2_nn)
            exact ⟨hmem, by linarith only [(abs_le.mp habs).1]⟩
      obtain ⟨k₀, hk₀⟩ := hcase2
      have hk₀_re_ge : 1 + η / 2 ≤ (ζk k₀).re := by
        rw [hζk_re k₀]
        have hrew : C - Real.cos (x k₀) * Real.cosh (y k₀) =
            (C - C₁0) + (1 + q₁ - Real.cos (x k₀)) - Real.cos (x k₀) * (Real.cosh (y k₀) - 1) := by
          rw [hC10_q]; ring
        rw [hrew]; linarith only [hk₀, (abs_le.mp hC_le_η4).1, (abs_le.mp (hcos_cosh_bd k₀)).2]
      have hk₀_lb : Real.log (1 + η / 2) ≤ (isingGamma (ζk k₀)).re :=
        (Real.log_le_log (by linarith only [hη_pos]) hk₀_re_ge).trans
          (isingGamma_re_pos_and_log_lb_of_re_gt_one_local (by linarith only [hk₀_re_ge, hη_pos])).2.2
      refine ⟨fun k => (hpart2 k).1, ?_⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hrest : -4 * (n : ℝ) * M1_2 * δ ≤
          ∑ k ∈ Finset.univ.erase k₀, (isingGamma (ζk k)).re := by
        calc -4 * (n : ℝ) * M1_2 * δ
            ≤ ((n - 1 : ℕ) : ℝ) * (-4 * M1_2 * δ) := by
              have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
              have hm := mul_le_mul_of_nonneg_right hle (mul_nonneg hM1_2_nn hδ_pos.le)
              linarith only [hm]
          _ = ∑ _k ∈ Finset.univ.erase k₀, (-4 * M1_2 * δ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.univ.erase k₀, (isingGamma (ζk k)).re :=
              Finset.sum_le_sum fun k _ => (hpart2 k).2
      have hlog_pos : 0 < Real.log (1 + η / 2) := Real.log_pos (by linarith only [hη_pos])
      have hδ_small : 4 * (n : ℝ) * M1_2 * δ ≤ Real.log (1 + η / 2) / 2 := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ) * M1_2 + 1)).mp hδ_le_log
        linarith only [h1, hδ_pos]
      linarith only [hk₀_lb, hrest, hlog_pos, hδ_small]
    · -- Region 3: Interior Chebyshev velocity covariance!
      push Not at hcase2
      have hcos_ge : ∀ k : Fin n, q₁ + η ≤ Real.cos (x k) := fun k => by
        have h1 := hcase1 k; have h2 := hcase2 k
        rcases le_or_gt q₁ (Real.cos (x k)) with hge | hlt
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at h1; linarith only [h1]
        · rw [abs_of_neg (sub_neg.mpr hlt)] at h1; linarith only [h1, h2]
      have hcov_w := hc_cheb_lb w hw_cube hwO hcos_ge
      have hE_le_M2 : E ≤ 1 / (4 * M2_2 + 1) := hE_le'.trans hrE_M2
      have hy_le1' : ∀ k : Fin n, |y k| ≤ 1 := fun k => by linarith only [hy_abs k, htδ_le_δ, h4δ_le_half]
      have hterm : ∀ k : Fin n, ζk k ∈ isingSlitDomain ∧
          (E / 2) - (t * δ) * (Real.sin (x k) * B k / Real.sqrt (1 - (C₁0 - Real.cos (x k)) ^ 2)) -
            (3 * c_cheb / (8 * (n : ℝ))) * (t * δ) ≤ (isingGamma (ζk k)).re := by
        intro k
        have hre_le : (ζk k).re ≤ 1 - η / 2 := by
          rw [hζk_re k]
          have hrew : C - Real.cos (x k) * Real.cosh (y k) =
              (C - C₁0) + (1 + q₁ - Real.cos (x k)) - Real.cos (x k) * (Real.cosh (y k) - 1) := by
            rw [hC10_q]; ring
          rw [hrew]; linarith only [(abs_le.mp hC_le_η4).2, (abs_le.mp (hcos_cosh_bd k)).1, hcos_ge k]
        have hre_mem : (ζk k).re ∈ Icc a_int (1 - η / 2) := ⟨hζk_re_ge_aint k, hre_le⟩
        have hx0_mem : C₁0 - Real.cos (x k) ∈ Icc a_int (1 - η / 2) :=
          ⟨by rw [ha_int_eq]; linarith only [Real.cos_le_one (x k), hq_lo, hC10_q],
            by linarith only [hcos_ge k, hC10_q, hη_pos]⟩
        have him_le1 : |(ζk k).im| ≤ 1 := by
          calc |(ζk k).im| ≤ E + 4 * (t * δ) := hζk_im_abs k
            _ ≤ 1 / 2 + 1 / 2 := by linarith only [hE_le_half, htδ_le_δ, h4δ_le_half]
            _ = 1 := by norm_num
        have hvt := hvt2 (ζk k).re hre_mem (ζk k).im him_le1
        rw [Complex.re_add_im] at hvt
        refine ⟨hvt.1, ?_⟩
        have htayl : -(ζk k).im / Real.sqrt (1 - (ζk k).re ^ 2) - M2_2 * (ζk k).im ^ 2 ≤
            (isingGamma (ζk k)).re := by
          rw [neg_div]; linarith only [(abs_le.mp hvt.2.2).1]
        have him_sq : (ζk k).im ^ 2 ≤ 2 * E ^ 2 + 32 * (t * δ) ^ 2 := by
          have h1 : |(ζk k).im| ^ 2 ≤ (E + 4 * (t * δ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hζk_im_abs k) 2
          rw [sq_abs] at h1
          have h2 : 0 ≤ (E - 4 * (t * δ)) ^ 2 := sq_nonneg (E - 4 * (t * δ))
          nlinarith only [h1, h2]
        have hM2_E : 2 * M2_2 * E ^ 2 ≤ E / 2 := by
          have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M2_2 + 1)).mp hE_le_M2
          have hm := mul_le_mul_of_nonneg_left h2 hE_nn'
          have hm' : 2 * (2 * M2_2 * E ^ 2) + E ^ 2 ≤ E := by linear_combination hm
          linarith only [hm', sq_nonneg E]
        have hM2_tδ : 32 * M2_2 * (t * δ) ^ 2 ≤ (c_cheb / (8 * (n : ℝ))) * (t * δ) := by
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * (n : ℝ) * M2_2 + 1)).mp hδ_le_c2
          have h2 : 32 * M2_2 * δ ≤ c_cheb / (8 * (n : ℝ)) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ))]; linarith only [h1, hδ_pos]
          have hm1 := mul_le_mul_of_nonneg_left htδ_le_δ (mul_nonneg (by positivity : (0 : ℝ) ≤ 32 * M2_2) htδ_nn)
          have hm2 := mul_le_mul_of_nonneg_right h2 htδ_nn
          linarith only [hm1, hm2]
        have hM2_tot : M2_2 * (ζk k).im ^ 2 ≤ E / 2 + (c_cheb / (8 * (n : ℝ))) * (t * δ) := by
          have hm := mul_le_mul_of_nonneg_left him_sq hM2_2_nn
          linarith only [hm, hM2_E, hM2_tδ]
        have hsq_re_pos : 0 < Real.sqrt (1 - (ζk k).re ^ 2) :=
          lt_of_lt_of_le hm_sqrt_pos (hsqrt_lb _ hre_mem)
        have hsq_re_le1 : Real.sqrt (1 - (ζk k).re ^ 2) ≤ 1 := by
          calc Real.sqrt (1 - (ζk k).re ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith only [sq_nonneg (ζk k).re])
            _ = 1 := Real.sqrt_one
        have hE_term : E ≤ E / Real.sqrt (1 - (ζk k).re ^ 2) :=
          (le_div_iff₀ hsq_re_pos).mpr (mul_le_of_le_one_right hE_nn' hsq_re_le1)
        set s_k : ℝ := Real.sin (x k) * Real.sinh (y k)
        set s0_k : ℝ := (t * δ) * (Real.sin (x k) * B k)
        have hs_diff : |s_k - s0_k| ≤ 8 * (t * δ) ^ 2 := by
          have hrew : s_k - s0_k = Real.sin (x k) * (Real.sinh (y k) - y k) := by dsimp [s_k, s0_k, y]; ring
          rw [hrew, abs_mul]
          have h1 := (real_sinh_cosh_unit_bounds (hy_le1' k)).2.2.2
          have h2 : y k ^ 2 ≤ 4 * (t * δ) ^ 2 := by
            have hpow := pow_le_pow_left₀ (abs_nonneg _) (hy_abs k) 2
            rw [sq_abs] at hpow; linarith only [hpow]
          calc |Real.sin (x k)| * |Real.sinh (y k) - y k|
              ≤ 1 * (2 * y k ^ 2) := mul_le_mul (Real.abs_sin_le_one _) h1 (abs_nonneg _) zero_le_one
            _ ≤ 8 * (t * δ) ^ 2 := by linarith only [h2]
        have herr1 : |(s0_k - s_k) / Real.sqrt (1 - (ζk k).re ^ 2)| ≤
            (c_cheb / (8 * (n : ℝ))) * (t * δ) := by
          rw [abs_div, abs_sub_comm, abs_of_pos hsq_re_pos]
          have h1 : 8 * (t * δ) ^ 2 / Real.sqrt (1 - (ζk k).re ^ 2) ≤ (8 * δ / m_sqrt) * (t * δ) := by
            have hdiv : 8 * (t * δ) ^ 2 / Real.sqrt (1 - (ζk k).re ^ 2) ≤ 8 * (t * δ) ^ 2 / m_sqrt :=
              div_le_div_of_nonneg_left (by positivity) hm_sqrt_pos (hsqrt_lb _ hre_mem)
            refine hdiv.trans ?_
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm_sqrt_pos]
            have hm := mul_le_mul_of_nonneg_right htδ_le_δ htδ_nn
            linarith only [hm]
          have h2 : 8 * δ / m_sqrt ≤ c_cheb / (8 * (n : ℝ)) := by
            have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (n : ℝ) + 1)).mp hδ_le_c1
            rw [div_le_div_iff₀ hm_sqrt_pos (by positivity : (0 : ℝ) < 8 * (n : ℝ))]
            have h4 : 0 ≤ c_cheb * m_sqrt := mul_nonneg hc_cheb_pos.le hm_sqrt_pos.le
            linarith only [h3, hδ_pos, h4]
          exact ((div_le_div_of_nonneg_right hs_diff hsq_re_pos.le).trans h1).trans
            (mul_le_mul_of_nonneg_right h2 htδ_nn)
        have herr2 : |s0_k * (1 / Real.sqrt (1 - (C₁0 - Real.cos (x k)) ^ 2) -
            1 / Real.sqrt (1 - (ζk k).re ^ 2))| ≤ (c_cheb / (8 * (n : ℝ))) * (t * δ) := by
          rw [abs_mul]
          have hs0_bd : |s0_k| ≤ 2 * (t * δ) := by
            dsimp only [s0_k]; rw [abs_mul, abs_of_nonneg htδ_nn, abs_mul]
            calc (t * δ) * (|Real.sin (x k)| * |B k|)
                ≤ (t * δ) * (1 * 2) := mul_le_mul_of_nonneg_left
                  (mul_le_mul (Real.abs_sin_le_one _) (hB_abs_le2 w k) (abs_nonneg _) zero_le_one) htδ_nn
              _ = 2 * (t * δ) := by ring
          have hre_diff : |(C₁0 - Real.cos (x k)) - (ζk k).re| ≤ r_C + 8 * (t * δ) ^ 2 := by
            rw [hζk_re k]
            have hrew : C₁0 - Real.cos (x k) - (C - Real.cos (x k) * Real.cosh (y k)) =
                (C₁0 - C) + Real.cos (x k) * (Real.cosh (y k) - 1) := by ring
            rw [hrew]
            calc |(C₁0 - C) + Real.cos (x k) * (Real.cosh (y k) - 1)|
                ≤ |C₁0 - C| + |Real.cos (x k) * (Real.cosh (y k) - 1)| := abs_add_le _ _
              _ ≤ r_C + 8 * (t * δ) ^ 2 := by
                  rw [abs_sub_comm, abs_mul, abs_of_nonneg (hcosh_diff k).1]
                  have h1 : |Real.cos (x k)| * (Real.cosh (y k) - 1) ≤ 1 * (8 * (t * δ) ^ 2) :=
                    mul_le_mul (Real.abs_cos_le_one _) (hcosh_diff k).2 (hcosh_diff k).1 zero_le_one
                  linarith only [hC_sub_C0, h1]
          have hlip := (hL_inv _ hx0_mem _ hre_mem).trans
            (mul_le_mul_of_nonneg_left hre_diff hL_inv_pos.le)
          have hL_rC : 2 * L_inv * r_C ≤ c_cheb / (16 * (n : ℝ)) := by
            have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (n : ℝ) * L_inv + 1)).mp hrC_c
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (n : ℝ))]; linarith only [h2, hrC_pos]
          have hL_δ : 16 * L_inv * (t * δ) ^ 2 ≤ c_cheb / (16 * (n : ℝ)) := by
            have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (n : ℝ) * L_inv + 1)).mp hδ_le_c3
            have hsq_le : (t * δ) ^ 2 ≤ δ / 4 := by
              have hm := mul_le_mul_of_nonneg_right htδ_le_δ htδ_nn
              have hm2 := mul_le_mul_of_nonneg_left (show t * δ ≤ 1 / 4 by linarith only [htδ_le_δ, h4δ_le_half]) hδ_pos.le
              linarith only [hm, hm2]
            have hm3 := mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ 16 * L_inv)
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (n : ℝ))]
            have hm4 := mul_le_mul_of_nonneg_right hm3 (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ))
            linarith only [h1, hδ_pos, hm4]
          calc |s0_k| * |1 / Real.sqrt (1 - (C₁0 - Real.cos (x k)) ^ 2) - 1 / Real.sqrt (1 - (ζk k).re ^ 2)|
              ≤ (2 * (t * δ)) * (L_inv * (r_C + 8 * (t * δ) ^ 2)) :=
                mul_le_mul hs0_bd hlip (abs_nonneg _) (by positivity)
            _ = (2 * L_inv * r_C + 16 * L_inv * (t * δ) ^ 2) * (t * δ) := by ring
            _ ≤ (c_cheb / (16 * (n : ℝ)) + c_cheb / (16 * (n : ℝ))) * (t * δ) :=
                mul_le_mul_of_nonneg_right (add_le_add hL_rC hL_δ) htδ_nn
            _ = (c_cheb / (8 * (n : ℝ))) * (t * δ) := by ring
        have hdecomp : -(ζk k).im / Real.sqrt (1 - (ζk k).re ^ 2) =
            E / Real.sqrt (1 - (ζk k).re ^ 2) -
              (t * δ) * (Real.sin (x k) * B k / Real.sqrt (1 - (C₁0 - Real.cos (x k)) ^ 2)) +
              (s0_k - s_k) / Real.sqrt (1 - (ζk k).re ^ 2) +
              s0_k * (1 / Real.sqrt (1 - (C₁0 - Real.cos (x k)) ^ 2) -
                1 / Real.sqrt (1 - (ζk k).re ^ 2)) := by
          rw [hζk_im k]; dsimp only [s_k, s0_k]; ring
        rw [hdecomp] at htayl
        have h3 : 3 * c_cheb / (8 * (n : ℝ)) * (t * δ) =
            c_cheb / (8 * (n : ℝ)) * (t * δ) + c_cheb / (8 * (n : ℝ)) * (t * δ) +
              c_cheb / (8 * (n : ℝ)) * (t * δ) := by ring
        linarith only [htayl, hM2_tot, hE_term, (abs_le.mp herr1).1, (abs_le.mp herr2).1, h3]
      refine ⟨fun k => (hterm k).1, ?_⟩
      have hsum_lb := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hterm k).2
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at hsum_lb
      set cov_w : ℝ := -(∑ k : Fin n,
        (Real.sin (x k) / Real.sqrt (1 - (C₁0 - Real.cos (x k)) ^ 2)) * B k)
      have hcov_rew : -(∑ k : Fin n, Real.sin (x k) * B k / Real.sqrt (1 - (C₁0 - Real.cos (x k)) ^ 2)) =
          cov_w := by
        dsimp only [cov_w]; congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      have hsum_simp : (n : ℝ) * (E / 2) -
          (t * δ) * (∑ k : Fin n, Real.sin (x k) * B k / Real.sqrt (1 - (C₁0 - Real.cos (x k)) ^ 2)) -
          (n : ℝ) * (3 * c_cheb / (8 * (n : ℝ)) * (t * δ)) =
          (n : ℝ) * E / 2 + (cov_w - 3 * c_cheb / 8) * (t * δ) := by
        have h1 : ∑ k : Fin n, Real.sin (x k) * B k / Real.sqrt (1 - (C₁0 - Real.cos (x k)) ^ 2) =
            -cov_w := by linarith only [hcov_rew]
        rw [h1]; field_simp [hn_r_pos.ne']; ring
      rw [hsum_simp] at hsum_lb
      have hpos_rhs : 0 < (n : ℝ) * E / 2 + (5 * c_cheb / 8) * (t * δ) := by
        rcases eq_or_lt_of_le hE_nn' with hE0 | hEp
        · have htδ_p : 0 < t * δ := by linarith only [hEt_pos', hE0]
          have hc_p : 0 < (5 * c_cheb / 8) * (t * δ) := mul_pos (by positivity) htδ_p
          rw [← hE0, mul_zero, zero_div, zero_add]; exact hc_p
        · have hnE_p : 0 < (n : ℝ) * E / 2 := by positivity
          have hc_nn : 0 ≤ (5 * c_cheb / 8) * (t * δ) := mul_nonneg (by positivity) htδ_nn
          linarith only [hnE_p, hc_nn]
      have hcov_mul : (5 * c_cheb / 8) * (t * δ) ≤ (cov_w - 3 * c_cheb / 8) * (t * δ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hcov_w]) htδ_nn
      linarith only [hsum_lb, hpos_rhs, hcov_mul]

/-- **Q2 Region 4 (Equal-Angle Torsion Tube for `1 ≤ n < p` at `ζ ∈ Q2`):** -/
private lemma bridge3_Q2_region4_equal_angle_tube
    {p n : ℕ} (hp : Nat.Prime p) (hn : Odd n) (hnp : n < p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi)
    {c_star : ℝ} (hc_star_pos : 0 < c_star)
    (hgbar_bd : ∀ w ∈ angleCube (n - 1),
      |(∑ k : Fin n, isingAuxG (-2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1)
        (liftTorusQ2 n w k)) / (n : ℝ)| ≤ 1 - c_star) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
    let q₁ : ℝ := -2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1
    ∃ (O_eq : Set (Fin (n - 1) → ℝ)) (r_eq : ℝ),
      IsOpen O_eq ∧ 0 < r_eq ∧
      (∀ w ∈ angleCube (n - 1),
        (∀ k : Fin n, q₁ ≤ Real.cos (liftTorusQ2 n w k)) →
        (∀ i k : Fin n, Real.cos (liftTorusQ2 n w i) = Real.cos (liftTorusQ2 n w k) ∧
          Real.sin (liftTorusQ2 n w i) = Real.sin (liftTorusQ2 n w k)) → w ∈ O_eq) ∧
      (∀ s ∈ Metric.ball ζ r_eq, ∀ t ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < r_eq →
        ∀ w ∈ O_eq,
          (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopyQ2 n q₁ t δ w) k) ∈
            isingSlitDomainQ2) ∧
          Complex.sinh ((∑ k : Fin n,
            isingDispQ2 s (liftTorusC n (isingTorusHomotopyQ2 n q₁ t δ w) k)) / 2) ≠ 0) ∧
      IsOpen {pr : (ℂ × ℝ) × (Fin (n - 1) → ℝ) | pr.1.1 ≠ 0 ∧
        (∀ k : Fin n, pr.1.1 + pr.1.1⁻¹ -
          Complex.cos (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 pr.1.2 pr.2) k) ∈ isingSlitDomainQ2) ∧
        Complex.sinh ((∑ k : Fin n,
          isingDispQ2 pr.1.1 (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 pr.1.2 pr.2) k)) / 2) ≠ 0} := by
  intro ζ q₁
  set α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  set C₁0 : ℝ := -2 * Real.cos α
  have hn_pos : 0 < n := by obtain ⟨m, rfl⟩ := hn; omega
  have hn1 : 1 ≤ n := hn_pos
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hcos_neg : Real.cos α < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα.1 (hα.2.trans (by linarith [Real.pi_pos]))
  have hcos_gt_neg1 : -1 < Real.cos α := by
    have h1 := Real.strictAntiOn_cos ⟨by linarith [hα.1, Real.pi_pos], hα.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hα.2
    simpa [Real.cos_pi] using h1
  have hq : |q₁| < 1 := abs_lt.mpr ⟨by dsimp [q₁]; linarith, by dsimp [q₁]; linarith⟩
  have hq_lo : -1 < q₁ := (abs_lt.mp hq).1
  have hq_hi : q₁ < 1 := (abs_lt.mp hq).2
  have hζ_eq : ζ = Complex.exp ((α : ℂ) * Complex.I) := by dsimp only [ζ, α]; congr 1; push_cast; ring
  have hζ_ne0 : ζ ≠ 0 := by rw [hζ_eq]; exact Complex.exp_ne_zero _
  have hζ_sum : ζ + ζ⁻¹ = ((-C₁0 : ℝ) : ℂ) := by
    rw [hζ_eq, ← Complex.exp_neg, show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    dsimp [C₁0]; push_cast; ring
  have hlift_cont : ∀ k : Fin n, Continuous (fun w : Fin (n - 1) → ℝ => liftTorusQ2 n w k) := by
    intro k; unfold liftTorusQ2 liftTorus; split_ifs with h
    · exact (continuous_apply (⟨k.val, h⟩ : Fin (n - 1))).add continuous_const
    · exact ((continuous_finsetSum _ fun a _ => continuous_apply a).neg).add continuous_const
  have hliftC_cont : ∀ k : Fin n, Continuous (fun z : Fin (n - 1) → ℂ => liftTorusC n z k) := by
    intro k; unfold liftTorusC; split_ifs with h
    · exact continuous_apply (⟨k.val, h⟩ : Fin (n - 1))
    · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
  let E_eq : Set (Fin (n - 1) → ℝ) :=
    {w ∈ angleCube (n - 1) |
      (∀ k : Fin n, q₁ ≤ Real.cos (liftTorusQ2 n w k)) ∧
      (∀ i k : Fin n, Real.cos (liftTorusQ2 n w i) = Real.cos (liftTorusQ2 n w k) ∧
        Real.sin (liftTorusQ2 n w i) = Real.sin (liftTorusQ2 n w k))}
  have hE_eq_comp : IsCompact E_eq := by
    have hcl1 : IsClosed {w : Fin (n - 1) → ℝ | ∀ k : Fin n, q₁ ≤ Real.cos (liftTorusQ2 n w k)} := by
      have : {w : Fin (n - 1) → ℝ | ∀ k : Fin n, q₁ ≤ Real.cos (liftTorusQ2 n w k)} =
          ⋂ k : Fin n, {w | q₁ ≤ Real.cos (liftTorusQ2 n w k)} := by ext w; simp
      rw [this]
      exact isClosed_iInter fun k =>
        isClosed_le continuous_const (Real.continuous_cos.comp (hlift_cont k))
    have hcl2 : IsClosed {w : Fin (n - 1) → ℝ |
        ∀ i k : Fin n, Real.cos (liftTorusQ2 n w i) = Real.cos (liftTorusQ2 n w k) ∧
          Real.sin (liftTorusQ2 n w i) = Real.sin (liftTorusQ2 n w k)} := by
      have : {w : Fin (n - 1) → ℝ |
          ∀ i k : Fin n, Real.cos (liftTorusQ2 n w i) = Real.cos (liftTorusQ2 n w k) ∧
            Real.sin (liftTorusQ2 n w i) = Real.sin (liftTorusQ2 n w k)} =
          ⋂ i : Fin n, ⋂ k : Fin n,
            ({w | Real.cos (liftTorusQ2 n w i) = Real.cos (liftTorusQ2 n w k)} ∩
              {w | Real.sin (liftTorusQ2 n w i) = Real.sin (liftTorusQ2 n w k)}) := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun k =>
        (isClosed_eq (Real.continuous_cos.comp (hlift_cont i))
          (Real.continuous_cos.comp (hlift_cont k))).inter
        (isClosed_eq (Real.continuous_sin.comp (hlift_cont i))
          (Real.continuous_sin.comp (hlift_cont k)))
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right (hcl1.inter hcl2)
  let W_good : Set ((ℂ × ℝ) × (Fin (n - 1) → ℝ)) :=
    {pr | pr.1.1 ≠ 0 ∧
      (∀ k : Fin n, pr.1.1 + pr.1.1⁻¹ -
        Complex.cos (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 pr.1.2 pr.2) k) ∈ isingSlitDomainQ2) ∧
      Complex.sinh ((∑ k : Fin n,
        isingDispQ2 pr.1.1 (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 pr.1.2 pr.2) k)) / 2) ≠ 0}
  have hΦ_joint_cont : Continuous (fun pr : (ℂ × ℝ) × (Fin (n - 1) → ℝ) =>
      isingTorusHomotopyQ2 n q₁ 1 pr.1.2 pr.2) := by
    have h_eq : (fun pr : (ℂ × ℝ) × (Fin (n - 1) → ℝ) => isingTorusHomotopyQ2 n q₁ 1 pr.1.2 pr.2) =
        fun pr => isingTorusHomotopyQ2 n q₁ pr.1.2 1 pr.2 := by
      ext pr a; simp [isingTorusHomotopyQ2]
    rw [h_eq]
    exact (isingTorusHomotopyQ2_contDiff hn1 hq 1).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hW_good_open : IsOpen W_good := by
    let S0 : Set ((ℂ × ℝ) × (Fin (n - 1) → ℝ)) := {pr | pr.1.1 ≠ 0}
    have hS0 : IsOpen S0 := isOpen_ne.preimage (continuous_fst.comp continuous_fst)
    have hσ_cont : ContinuousOn (fun pr : (ℂ × ℝ) × (Fin (n - 1) → ℝ) => pr.1.1 + pr.1.1⁻¹) S0 :=
      (continuous_fst.comp continuous_fst).continuousOn.add
        ((continuous_fst.comp continuous_fst).continuousOn.inv₀ fun _ hp => hp)
    let S1 : Set ((ℂ × ℝ) × (Fin (n - 1) → ℝ)) :=
      S0 ∩ {pr | ∀ k : Fin n, pr.1.1 + pr.1.1⁻¹ -
        Complex.cos (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 pr.1.2 pr.2) k) ∈ isingSlitDomainQ2}
    have hS1 : IsOpen S1 := by
      have heq : S1 = ⋂ k : Fin n, (S0 ∩ (fun pr : (ℂ × ℝ) × (Fin (n - 1) → ℝ) =>
          pr.1.1 + pr.1.1⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 pr.1.2 pr.2) k)) ⁻¹'
          isingSlitDomainQ2) := by
        ext pr; simp [S1]
        constructor
        · rintro ⟨h0, hk⟩ k; exact ⟨h0, hk k⟩
        · intro h; exact ⟨(h ⟨0, hn_pos⟩).1, fun k => (h k).2⟩
      rw [heq]
      exact isOpen_iInter_of_finite fun k =>
        (hσ_cont.sub (Complex.continuous_cos.comp ((hliftC_cont k).comp hΦ_joint_cont)).continuousOn).isOpen_inter_preimage
          hS0 isingSlitDomainQ2_isOpen
    have hsinh_cont : ContinuousOn (fun pr : (ℂ × ℝ) × (Fin (n - 1) → ℝ) =>
        Complex.sinh ((∑ k : Fin n,
          isingDispQ2 pr.1.1 (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 pr.1.2 pr.2) k)) / 2)) S1 :=
      Complex.continuous_sinh.comp_continuousOn
        ((continuousOn_finsetSum _ fun k _ =>
          differentiableOn_isingGammaQ2.continuousOn.comp
            ((hσ_cont.mono fun _ (hp : _ ∈ S1) => hp.1).sub
              (Complex.continuous_cos.comp ((hliftC_cont k).comp hΦ_joint_cont)).continuousOn)
            fun pr (hp : pr ∈ S1) => hp.2 k).div_const (2 : ℂ))
    have hW_eq : W_good = S1 ∩ (fun pr : (ℂ × ℝ) × (Fin (n - 1) → ℝ) =>
        Complex.sinh ((∑ k : Fin n,
          isingDispQ2 pr.1.1 (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 pr.1.2 pr.2) k)) / 2)) ⁻¹' {z | z ≠ 0} := by
      ext pr; simp [W_good, S1, S0, and_assoc]
    rw [hW_eq]
    exact hsinh_cont.isOpen_inter_preimage hS1 isOpen_ne
  have hE_eq_in_W : ∀ w ∈ E_eq, ((ζ, (0 : ℝ)), w) ∈ W_good := by
    intro w hw
    have hw_cube : w ∈ angleCube (n - 1) := hw.1
    have hcos_ge : ∀ k : Fin n, q₁ ≤ Real.cos (liftTorusQ2 n w k) := hw.2.1
    have hall_cs : ∀ i k : Fin n, Real.cos (liftTorusQ2 n w i) = Real.cos (liftTorusQ2 n w k) ∧
        Real.sin (liftTorusQ2 n w i) = Real.sin (liftTorusQ2 n w k) := hw.2.2
    have hcos_gt : ∀ k : Fin n, q₁ < Real.cos (liftTorusQ2 n w k) := by
      intro k
      refine lt_of_le_of_ne (hcos_ge k) fun heq => ?_
      have hg_all : ∀ i : Fin n, isingAuxG q₁ (liftTorusQ2 n w i) = isingAuxG q₁ (liftTorusQ2 n w k) := by
        intro i; unfold isingAuxG; rw [(hall_cs i k).1, (hall_cs i k).2]
      have hg_sq1 : isingAuxG q₁ (liftTorusQ2 n w k) ^ 2 = 1 := by
        have h1q : 0 < 1 - q₁ ^ 2 := by nlinarith [hq_lo, hq_hi]
        have hden : 0 < 1 - q₁ * Real.cos (liftTorusQ2 n w k) := one_sub_q_cos_pos hq _
        unfold isingAuxG; rw [div_pow, mul_pow, Real.sq_sqrt h1q.le]
        have hsc : Real.sin (liftTorusQ2 n w k) ^ 2 = 1 - Real.cos (liftTorusQ2 n w k) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (liftTorusQ2 n w k)]
        rw [hsc, ← heq]; field_simp [hden.ne']
      have habs1 : |isingAuxG q₁ (liftTorusQ2 n w k)| = 1 := by
        have : |isingAuxG q₁ (liftTorusQ2 n w k)| ^ 2 = 1 := by rw [sq_abs, hg_sq1]
        nlinarith [abs_nonneg (isingAuxG q₁ (liftTorusQ2 n w k))]
      have hmean : |(∑ i : Fin n, isingAuxG q₁ (liftTorusQ2 n w i)) / (n : ℝ)| = 1 := by
        simp_rw [hg_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hn_r_pos.ne']
        exact habs1
      linarith [hgbar_bd w hw_cube]
    have harg0 : ∀ k : Fin n,
        ζ + ζ⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 0 w) k) =
          -(((C₁0 - Real.cos (liftTorusQ2 n w k) : ℝ) : ℂ)) := by
      intro k
      have h0k : liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 0 w) k = (liftTorus n w k : ℂ) := by
        rw [liftTorusC_isingTorusHomotopyQ2 hn1]; simp
      rw [h0k, hζ_sum, ← Complex.ofReal_cos]
      have hc : Real.cos (liftTorusQ2 n w k) = -Real.cos (liftTorus n w k) := by
        unfold liftTorusQ2; exact Real.cos_add_pi _
      rw [show Real.cos (liftTorus n w k) = -Real.cos (liftTorusQ2 n w k) by linarith]
      push_cast; ring
    have harg_Ioo : ∀ k : Fin n, -1 < C₁0 - Real.cos (liftTorusQ2 n w k) ∧
        C₁0 - Real.cos (liftTorusQ2 n w k) < 1 := fun k =>
      ⟨by linarith [Real.cos_le_one (liftTorusQ2 n w k), hq_lo],
       by have hq_def : q₁ = C₁0 - 1 := rfl; linarith [hcos_gt k]⟩
    have hslit : ∀ k : Fin n,
        ζ + ζ⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 0 w) k) ∈ isingSlitDomainQ2 := by
      intro k
      rw [harg0 k]
      set r_k : ℝ := C₁0 - Real.cos (liftTorusQ2 n w k)
      have hconj_r : -(r_k : ℂ) = -starRingEnd ℂ (r_k : ℂ) := by simp
      rw [hconj_r, neg_conj_mem_isingSlitDomainQ2_iff]
      exact mem_isingSlitDomain_of_re_gt_neg_one
        (by rw [Complex.ofReal_re]; exact (harg_Ioo k).1)
        (Or.inr (by rw [Complex.ofReal_re]; exact (harg_Ioo k).2.ne))
    refine ⟨hζ_ne0, hslit, ?_⟩
    set k₀ : Fin n := ⟨0, hn_pos⟩
    set x₀ : ℝ := liftTorus n w k₀
    set φ : ℝ := Real.arccos (C₁0 - Real.cos (liftTorusQ2 n w k₀))
    have hdisp_eq : ∀ k : Fin n,
        isingDispQ2 ζ (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 0 w) k) =
          Complex.I * ((φ - Real.pi : ℝ) : ℂ) := by
      intro k
      unfold isingDispQ2
      rw [harg0 k]
      set r_k : ℝ := C₁0 - Real.cos (liftTorusQ2 n w k)
      have h1 : isingGammaQ2 (-(r_k : ℂ)) = starRingEnd ℂ (isingGamma (r_k : ℂ)) - Complex.I * (Real.pi : ℂ) := by
        unfold isingGammaQ2
        have hrr : -starRingEnd ℂ (-(r_k : ℂ)) = (r_k : ℂ) := by simp [map_neg]
        rw [hrr]
      rw [h1, isingGamma_of_real_Ioo (harg_Ioo k).1 (harg_Ioo k).2]
      rw [(hall_cs k k₀).1]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      dsimp only [φ]; push_cast; ring
    have hsum_eq : (∑ k : Fin n,
        isingDispQ2 ζ (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 0 w) k)) / 2 =
        (((n : ℝ) * (φ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I := by
      simp_rw [hdisp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum_eq, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    intro hzero
    have hsin0 : Real.sin ((n : ℝ) * (φ - Real.pi) / 2) = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right Complex.I_ne_zero)
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨m, hm⟩ := hsin0
    set ψ : ℝ := Real.pi - φ
    have hψ_eq : ψ = 2 * Real.pi * ((-m : ℤ) : ℝ) / (n : ℝ) := by
      rw [eq_div_iff hn_r_pos.ne']; dsimp [ψ]; push_cast; linarith
    have hall_cs_orig : ∀ i k : Fin n,
        Real.cos (liftTorus n w i) = Real.cos (liftTorus n w k) ∧
        Real.sin (liftTorus n w i) = Real.sin (liftTorus n w k) := by
      intro i k
      have hci := (hall_cs i k).1
      have hsi := (hall_cs i k).2
      unfold liftTorusQ2 at hci hsi
      rw [Real.cos_add_pi, Real.cos_add_pi] at hci
      rw [Real.sin_add_pi, Real.sin_add_pi] at hsi
      exact ⟨by linarith, by linarith⟩
    have hex_shift : ∀ k : Fin n, ∃ r : ℤ, liftTorus n w k = x₀ + 2 * Real.pi * (r : ℝ) := by
      intro k
      have hcos_eq := (hall_cs_orig k k₀).1
      have hsin_eq := (hall_cs_orig k k₀).2
      rw [Real.cos_eq_cos_iff] at hcos_eq
      obtain ⟨r, hr | hr⟩ := hcos_eq
      · exact ⟨-r, by push_cast; linarith⟩
      · have hsin_neg : Real.sin (liftTorus n w k) = -Real.sin x₀ := by
          have hk_eq : liftTorus n w k = -x₀ + (r : ℝ) * (2 * Real.pi) := by linarith
          rw [hk_eq, Real.sin_add_int_mul_two_pi, Real.sin_neg]
        have hsin_x0_0 : Real.sin x₀ = 0 := by linarith
        rw [Real.sin_eq_zero_iff] at hsin_x0_0
        obtain ⟨u, hu⟩ := hsin_x0_0
        exact ⟨r - u, by push_cast; linarith⟩
    choose r hr using hex_shift
    have hsum_w := sum_liftTorus_eq_zero hn_pos w
    simp_rw [hr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum_w
    set K : ℤ := -(∑ k : Fin n, r k)
    have hx0_eq : x₀ = 2 * Real.pi * (K : ℝ) / (n : ℝ) := by
      rw [eq_div_iff hn_r_pos.ne']; dsimp [K]; push_cast; linarith
    have hcoll : Real.cos (2 * Real.pi * (K : ℝ) / (n : ℝ)) +
        Real.cos (2 * Real.pi * ((-m : ℤ) : ℝ) / (n : ℝ)) =
        2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) := by
      rw [← hx0_eq, ← hψ_eq]
      dsimp only [ψ, φ]
      rw [Real.cos_pi_sub, Real.cos_arccos (harg_Ioo k₀).1.le (harg_Ioo k₀).2.le]
      have hcos_k0 : Real.cos (liftTorusQ2 n w k₀) = -Real.cos x₀ := by
        unfold liftTorusQ2; exact Real.cos_add_pi x₀
      rw [hcos_k0]; dsimp only [C₁0, α]; ring
    exact no_all_equal_stationary_pole_lt_prime hp hn hnp j hj K (-m) hcoll
  obtain ⟨U_eq, hU_eq_open, hζ0_Ueq, O_eq, hO_eq_open, hE_eq_sub, hUeq_Oeq_sub⟩ :=
    compact_tube_open hW_good_open hE_eq_comp hE_eq_in_W
  obtain ⟨r_eq, hr_eq_pos, hr_eq_ball⟩ := Metric.isOpen_iff.mp hU_eq_open (ζ, (0 : ℝ)) hζ0_Ueq
  refine ⟨O_eq, r_eq, hO_eq_open, hr_eq_pos, fun w hw h1 h2 => hE_eq_sub ⟨hw, h1, h2⟩, ?_, hW_good_open⟩
  intro s hs t ht δ hδ0 hδ_lt w hw
  have hmem : ((s, t * δ), w) ∈ W_good := by
    refine hUeq_Oeq_sub ⟨hr_eq_ball ?_, hw⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt (Metric.mem_ball.mp hs) ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ht.1 hδ0.le)]
    exact (mul_le_of_le_one_left hδ0.le ht.2).trans_lt hδ_lt
  have hΦ_eq : isingTorusHomotopyQ2 n q₁ t δ w = isingTorusHomotopyQ2 n q₁ 1 (t * δ) w := by
    ext a; simp [isingTorusHomotopyQ2]
  rw [hΦ_eq]
  exact ⟨hmem.2.1, hmem.2.2⟩

/-- **Q2 Bridge 3 Unconditional Homotopy-Domain Construction (`bridge3_Q2_lower_sector_homotopy_data`):**
For EVERY odd prime `p`, primitive Q2 `p`-th root `ζ = exp(2π i j / p)` (`α = 2π j / p ∈ (π/2, π)`),
and EVERY odd lower sector `1 ≤ n < p`, unconditionally constructs an open ball `V_n = Metric.ball ζ r_s`
and jointly continuous, `s`-holomorphic deformed integrand `G_n` whose integral over `angleCube (n - 1)`
agrees with `isingConstrainedSectorIntegral n s` on `Metric.ball 0 1 ∩ V_n`! -/
public theorem bridge3_Q2_lower_sector_homotopy_data
    {p n : ℕ} (hp : Nat.Prime p) (hn : Odd n) (hnp : n < p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
    ∃ (V_n : Set ℂ) (G_n : (Fin (n - 1) → ℝ) → ℂ → ℂ),
      IsOpen V_n ∧ ζ ∈ V_n ∧
      ContinuousOn (Function.uncurry G_n) (angleCube (n - 1) ×ˢ V_n) ∧
      (∀ w ∈ angleCube (n - 1), DifferentiableOn ℂ (G_n w) V_n) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) 1 ∩ V_n,
        isingConstrainedSectorIntegral n s = ∫ w in angleCube (n - 1), G_n w s) := by
  intro ζ
  let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  let C₁0 : ℝ := -2 * Real.cos α
  let q₁ : ℝ := -2 * Real.cos α - 1
  have hC10_q : q₁ = C₁0 - 1 := rfl
  have hn_pos : 0 < n := by obtain ⟨m, rfl⟩ := hn; omega
  have hn1 : 1 ≤ n := hn_pos
  have hcos_neg : Real.cos α < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα.1 (hα.2.trans (by linarith [Real.pi_pos]))
  have hcos_gt_neg1 : -1 < Real.cos α := by
    have h1 := Real.strictAntiOn_cos ⟨by linarith [hα.1, Real.pi_pos], hα.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hα.2
    simpa [Real.cos_pi] using h1
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  have hC10_pos : 0 < C₁0 := by dsimp [C₁0]; linarith
  have hC10_lt2 : C₁0 < 2 := by dsimp [C₁0]; linarith
  have hq : |q₁| < 1 := abs_lt.mpr ⟨by dsimp [q₁]; linarith, by dsimp [q₁]; linarith⟩
  have hζ_eq : ζ = Complex.exp ((α : ℂ) * Complex.I) := by dsimp [ζ, α]; congr 1; push_cast; ring
  have hζ_ne0 : ζ ≠ 0 := by rw [hζ_eq]; exact Complex.exp_ne_zero _
  have hζ_im : 0 < ζ.im := by rw [hζ_eq, Complex.exp_ofReal_mul_I_im]; exact hsin_pos
  have hζ_sum : ζ + ζ⁻¹ = ((-C₁0 : ℝ) : ℂ) := by
    rw [hζ_eq, ← Complex.exp_neg,
      show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    dsimp [C₁0]; push_cast; ring
  have hζ_slit4 : 1 - ζ ^ 4 ∈ Complex.slitPlane := by
    have h : ζ = Complex.exp (Complex.I * (α : ℂ)) := by rw [hζ_eq]; congr 1; ring
    rw [h]; exact one_sub_pow4_mem_slitPlane_of_Ioo_Q2 hα
  -- Step 1: Uniform strict mean bound `|g_bar(w)| ≤ 1 - c_*`!
  obtain ⟨c_star, hc_star_pos, hc_star_le1, hgbar_bd⟩ :=
    isingAuxG_mean_strict_bound_Q2 hp hn j hj hα
  -- Step 2: Equal-angle tube `(O_eq, r_eq)` + Regions 1–3 master bound `(δ, r_C, r_E)`!
  obtain ⟨O_eq, r_eq, hO_eq_open, hr_eq_pos, hE_eq_sub, hO_eq_good, hW_good_open⟩ :=
    bridge3_Q2_region4_equal_angle_tube hp hn hnp j hj hα hc_star_pos hgbar_bd
  obtain ⟨δ, r_C, r_E, hδ_pos, hδ_lt_eq, hrC_pos, hrE_pos, hout⟩ :=
    regions123_outside_Q2 hn1 hC10_pos hC10_lt2 hC10_q hq hc_star_pos hc_star_le1 hr_eq_pos
      hgbar_bd hO_eq_open hE_eq_sub
  have hmaster : ∀ s ∈ Metric.ball ζ r_eq, ∀ t ∈ Icc (0 : ℝ) 1,
      |-(s + s⁻¹).re - C₁0| ≤ r_C → 0 ≤ -(s + s⁻¹).im → -(s + s⁻¹).im ≤ r_E →
      0 < -(s + s⁻¹).im + t * δ → ∀ w ∈ angleCube (n - 1),
        (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopyQ2 n q₁ t δ w) k) ∈
          isingSlitDomainQ2) ∧
        Complex.sinh ((∑ k : Fin n,
          isingDispQ2 s (liftTorusC n (isingTorusHomotopyQ2 n q₁ t δ w) k)) / 2) ≠ 0 := by
    intro s hs t ht hC hE0 hE1 hEt w hw
    by_cases hwO : w ∈ O_eq
    · exact hO_eq_good s hs t ht δ hδ_pos hδ_lt_eq w hwO
    · exact hout s t ht hC hE0 hE1 hEt w hw hwO
  -- Step 3: Openness of `1 - s^4 ∈ slitPlane`, endpoint tube at `t = 1`, and collar neighborhood `U_hom`!
  have hU_slit4_open : IsOpen {s : ℂ | 1 - s ^ 4 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub (continuous_id.pow 4))
  obtain ⟨r_slit4, hr_slit4_pos, hr_slit4_sub⟩ := Metric.isOpen_iff.mp hU_slit4_open ζ hζ_slit4
  let W_end : Set (ℂ × (Fin (n - 1) → ℝ)) :=
    (fun pr : ℂ × (Fin (n - 1) → ℝ) => ((pr.1, δ), pr.2)) ⁻¹'
      {pr : (ℂ × ℝ) × (Fin (n - 1) → ℝ) | pr.1.1 ≠ 0 ∧
        (∀ k : Fin n, pr.1.1 + pr.1.1⁻¹ -
          Complex.cos (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 pr.1.2 pr.2) k) ∈ isingSlitDomainQ2) ∧
        Complex.sinh ((∑ k : Fin n,
          isingDispQ2 pr.1.1 (liftTorusC n (isingTorusHomotopyQ2 n q₁ 1 pr.1.2 pr.2) k)) / 2) ≠ 0}
  have hW_end_open : IsOpen W_end :=
    hW_good_open.preimage ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have hζ_end_in : ∀ w ∈ angleCube (n - 1), (ζ, w) ∈ W_end := by
    intro w hw
    have hm := hmaster ζ (Metric.mem_ball_self hr_eq_pos) 1 ⟨zero_le_one, le_rfl⟩
      (by rw [hζ_sum, Complex.ofReal_re, neg_neg, sub_self, abs_zero]; exact hrC_pos.le)
      (by rw [hζ_sum, Complex.ofReal_im, neg_zero])
      (by rw [hζ_sum, Complex.ofReal_im, neg_zero]; exact hrE_pos.le)
      (by rw [hζ_sum, Complex.ofReal_im, neg_zero, zero_add, one_mul]; exact hδ_pos) w hw
    exact ⟨hζ_ne0, hm.1, hm.2⟩
  have hcube_comp : IsCompact (angleCube (n - 1)) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨U_end, hU_end_open, hζ_Uend, O_end, _, hcube_Oend, hUend_sub⟩ :=
    compact_tube_open hW_end_open hcube_comp hζ_end_in
  obtain ⟨r_end, hr_end_pos, hr_end_sub⟩ := Metric.isOpen_iff.mp hU_end_open ζ hζ_Uend
  let U_hom : Set ℂ := ({s : ℂ | 0 < s.im} ∩
      ({s : ℂ | s ≠ 0} ∩ (fun s : ℂ => |-(s + s⁻¹).re - C₁0|) ⁻¹' Iio r_C)) ∩
      ({s : ℂ | s ≠ 0} ∩ (fun s : ℂ => |(s + s⁻¹).im|) ⁻¹' Iio r_E)
  have hU_hom_open : IsOpen U_hom := by
    have h0 : IsOpen {s : ℂ | s ≠ 0} := isOpen_ne
    have h1 : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
    have hσ : ContinuousOn (fun s : ℂ => s + s⁻¹) {s : ℂ | s ≠ 0} :=
      continuousOn_id.add (continuousOn_id.inv₀ fun _ h => h)
    have h2 : IsOpen ({s : ℂ | s ≠ 0} ∩ (fun s : ℂ => |-(s + s⁻¹).re - C₁0|) ⁻¹' Iio r_C) :=
      (continuous_abs.comp_continuousOn
        (((Complex.continuous_re.comp_continuousOn hσ).neg).sub continuousOn_const)).isOpen_inter_preimage
        h0 isOpen_Iio
    have h3 : IsOpen ({s : ℂ | s ≠ 0} ∩ (fun s : ℂ => |(s + s⁻¹).im|) ⁻¹' Iio r_E) :=
      (continuous_abs.comp_continuousOn
        (Complex.continuous_im.comp_continuousOn hσ)).isOpen_inter_preimage h0 isOpen_Iio
    exact (h1.inter h2).inter h3
  have hζ_Uhom : ζ ∈ U_hom := ⟨⟨hζ_im, hζ_ne0, by
      show |-(ζ + ζ⁻¹).re - C₁0| < r_C
      rw [hζ_sum, Complex.ofReal_re, neg_neg, sub_self, abs_zero]; exact hrC_pos⟩,
    hζ_ne0, by
      show |(ζ + ζ⁻¹).im| < r_E
      rw [hζ_sum, Complex.ofReal_im, abs_zero]; exact hrE_pos⟩
  obtain ⟨r_hom, hr_hom_pos, hr_hom_sub⟩ := Metric.isOpen_iff.mp hU_hom_open ζ hζ_Uhom
  set r_s : ℝ := min r_slit4 (min r_end (min r_hom r_eq))
  have hr_s_pos : 0 < r_s := lt_min hr_slit4_pos (lt_min hr_end_pos (lt_min hr_hom_pos hr_eq_pos))
  have hrs_slit4 : r_s ≤ r_slit4 := min_le_left _ _
  have hrs_end : r_s ≤ r_end := (min_le_right _ _).trans (min_le_left _ _)
  have hrs_hom : r_s ≤ r_hom := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrs_eq : r_s ≤ r_eq := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  -- Step 4: Construct `G_n w s` on `V_n = Metric.ball ζ r_s` and apply Piola invariance!
  let Φ : ℝ → (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℂ) := fun t => isingTorusHomotopyQ2 n q₁ t δ
  let V_n : Set ℂ := Metric.ball ζ r_s
  let G_n : (Fin (n - 1) → ℝ) → ℂ → ℂ := fun w s =>
    isingConstrainedIntegrandQ2 n s (Φ 1 w) * Matrix.det (torusJac (Φ 1) w)
  have hVn_ne0 : ∀ s ∈ V_n, s ≠ 0 := fun s hs => (hr_hom_sub (Metric.ball_subset_ball hrs_hom hs)).1.2.1
  have hVn_slit4 : ∀ s ∈ V_n, 1 - s ^ 4 ∈ Complex.slitPlane := fun s hs =>
    hr_slit4_sub (Metric.ball_subset_ball hrs_slit4 hs)
  have hVn_end : ∀ s ∈ V_n, ∀ w ∈ angleCube (n - 1),
      (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (Φ 1 w) k) ∈ isingSlitDomainQ2) ∧
      Complex.sinh ((∑ k : Fin n, isingDispQ2 s (liftTorusC n (Φ 1 w) k)) / 2) ≠ 0 := by
    intro s hs w hw
    have hmem : (s, w) ∈ W_end := hUend_sub ⟨hr_end_sub (Metric.ball_subset_ball hrs_end hs), hcube_Oend hw⟩
    exact ⟨hmem.2.1, hmem.2.2⟩
  have hliftC_cont : ∀ k : Fin n, Continuous (fun z : Fin (n - 1) → ℂ => liftTorusC n z k) := by
    intro k; unfold liftTorusC; split_ifs with h
    · exact continuous_apply (⟨k.val, h⟩ : Fin (n - 1))
    · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
  have hΦ1_cont : Continuous (Φ 1) :=
    ((isingTorusHomotopyQ2_contDiff hn1 hq δ).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hdet_cont : Continuous (fun w : Fin (n - 1) → ℝ => Matrix.det (torusJac (Φ 1) w)) := by
    have hJ_c : ∀ a b : Fin (n - 1), Continuous (fun w : Fin (n - 1) → ℝ => torusJac (Φ 1) w a b) := fun a b => by
      have hφa : ContDiff ℝ 2 (fun w => Φ 1 w a) :=
        ((contDiff_apply ℝ (fun _ : Fin (n - 1) => ℂ) a).comp
          ((isingTorusHomotopyQ2_contDiff hn1 hq δ).comp (contDiff_const.prodMk contDiff_id))).of_le (by simp)
      exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single b (1 : ℝ))).continuous.comp
        (hφa.continuous_fderiv (by norm_num))
    have heq : (fun w => Matrix.det (torusJac (Φ 1) w)) = fun w =>
        ∑ σ : Equiv.Perm (Fin (n - 1)), (Equiv.Perm.sign σ : ℂ) * ∏ a : Fin (n - 1), torusJac (Φ 1) w a (σ a) := by
      ext w; rw [← Matrix.det_transpose, Matrix.det_apply']; simp [Matrix.transpose_apply]
    rw [heq]
    exact continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (continuous_finsetProd _ fun a _ => hJ_c a (σ a))
  have hGn_cont : ContinuousOn (Function.uncurry G_n) (angleCube (n - 1) ×ˢ V_n) := by
    have hdisp_c : ∀ k : Fin n, ContinuousOn (fun pr : (Fin (n - 1) → ℝ) × ℂ =>
        isingDispQ2 pr.2 (liftTorusC n (Φ 1 pr.1) k)) (angleCube (n - 1) ×ˢ V_n) := fun k =>
      differentiableOn_isingGammaQ2.continuousOn.comp
        ((continuous_snd.continuousOn.add
          (continuous_snd.continuousOn.inv₀ fun pr (hpr : pr ∈ angleCube (n - 1) ×ˢ V_n) => hVn_ne0 pr.2 hpr.2)).sub
          (Complex.continuous_cos.comp ((hliftC_cont k).comp (hΦ1_cont.comp continuous_fst))).continuousOn)
        fun pr (hpr : pr ∈ angleCube (n - 1) ×ˢ V_n) => (hVn_end pr.2 hpr.2 pr.1 hpr.1).1 k
    have hpref_c : ContinuousOn (fun pr : (Fin (n - 1) → ℝ) × ℂ =>
        isingPrefactorAt pr.2 / (n.factorial : ℂ)) (angleCube (n - 1) ×ˢ V_n) := by
      unfold isingPrefactorAt
      exact (((continuousOn_const.sub (continuous_snd.continuousOn.pow 4)).cpow_const
        fun pr (hpr : pr ∈ angleCube (n - 1) ×ˢ V_n) => hVn_slit4 pr.2 hpr.2).div continuous_snd.continuousOn
        fun pr (hpr : pr ∈ angleCube (n - 1) ×ˢ V_n) => hVn_ne0 pr.2 hpr.2).div_const _
    have hcoth_c : ContinuousOn (fun pr : (Fin (n - 1) → ℝ) × ℂ =>
        Complex.cosh ((∑ k : Fin n, isingDispQ2 pr.2 (liftTorusC n (Φ 1 pr.1) k)) / 2) /
        Complex.sinh ((∑ k : Fin n, isingDispQ2 pr.2 (liftTorusC n (Φ 1 pr.1) k)) / 2))
        (angleCube (n - 1) ×ˢ V_n) :=
      (Complex.continuous_cosh.comp_continuousOn ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const 2)).div
        (Complex.continuous_sinh.comp_continuousOn ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const 2))
        fun pr hpr => (hVn_end pr.2 hpr.2 pr.1 hpr.1).2
    have h1b_c : ContinuousOn (fun pr : (Fin (n - 1) → ℝ) × ℂ =>
        ∏ k : Fin n, (Complex.sinh (isingDispQ2 pr.2 (liftTorusC n (Φ 1 pr.1) k)))⁻¹)
        (angleCube (n - 1) ×ˢ V_n) :=
      continuousOn_finsetProd _ fun k _ =>
        (Complex.continuous_sinh.comp_continuousOn (hdisp_c k)).inv₀ fun pr hpr =>
          sinh_isingGammaQ2_ne_zero ((hVn_end pr.2 hpr.2 pr.1 hpr.1).1 k)
    have hpair_c : ContinuousOn (fun pr : (Fin (n - 1) → ℝ) × ℂ =>
        ∏ q' ∈ Finset.univ.filter (fun q' : Fin n × Fin n => q'.1 < q'.2),
          isingPairKernel (liftTorusC n (Φ 1 pr.1) q'.1) (liftTorusC n (Φ 1 pr.1) q'.2)
            (isingDispQ2 pr.2 (liftTorusC n (Φ 1 pr.1) q'.1))
            (isingDispQ2 pr.2 (liftTorusC n (Φ 1 pr.1) q'.2)) ^ 2)
        (angleCube (n - 1) ×ˢ V_n) :=
      continuousOn_finsetProd _ fun q' _ => ContinuousOn.pow (by
        unfold isingPairKernel
        refine ContinuousOn.div ?_ ?_ fun pr hpr =>
          ising_pair_sinh_ne_zero_on_slitDomainQ2
            ((hVn_end pr.2 hpr.2 pr.1 hpr.1).1 q'.1) ((hVn_end pr.2 hpr.2 pr.1 hpr.1).1 q'.2)
        · exact (Complex.continuous_sin.comp
            ((((hliftC_cont q'.1).comp (hΦ1_cont.comp continuous_fst)).sub
              ((hliftC_cont q'.2).comp (hΦ1_cont.comp continuous_fst))).div_const 2)).continuousOn
        · exact Complex.continuous_sinh.comp_continuousOn (((hdisp_c q'.1).add (hdisp_c q'.2)).div_const 2)) 2
    exact ((((hpref_c.mul continuousOn_const).mul hcoth_c).mul h1b_c).mul hpair_c).mul
      (hdet_cont.comp continuous_fst).continuousOn
  have hGn_hol : ∀ w ∈ angleCube (n - 1), DifferentiableOn ℂ (G_n w) V_n := by
    intro w hw
    have hdisp_d : ∀ k : Fin n, DifferentiableOn ℂ (fun s =>
        isingDispQ2 s (liftTorusC n (Φ 1 w) k)) V_n := fun k =>
      differentiableOn_isingGammaQ2.comp
        ((differentiableOn_id.add (differentiableOn_id.inv hVn_ne0)).sub (differentiableOn_const _))
        fun s hs => (hVn_end s hs w hw).1 k
    have hpref_d : DifferentiableOn ℂ (fun s => isingPrefactorAt s / (n.factorial : ℂ)) V_n := by
      unfold isingPrefactorAt
      exact ((((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 4)).cpow_const
        hVn_slit4).div differentiableOn_id hVn_ne0).div_const _
    have hsum_d : DifferentiableOn ℂ (fun s =>
        (∑ k : Fin n, isingDispQ2 s (liftTorusC n (Φ 1 w) k)) / 2) V_n :=
      (DifferentiableOn.fun_sum fun k _ => hdisp_d k).div_const 2
    have hcoth_d : DifferentiableOn ℂ (fun s =>
        Complex.cosh ((∑ k : Fin n, isingDispQ2 s (liftTorusC n (Φ 1 w) k)) / 2) /
        Complex.sinh ((∑ k : Fin n, isingDispQ2 s (liftTorusC n (Φ 1 w) k)) / 2)) V_n :=
      hsum_d.ccosh.div hsum_d.csinh fun s hs => (hVn_end s hs w hw).2
    have h1b_d : DifferentiableOn ℂ (fun s =>
        ∏ k : Fin n, (Complex.sinh (isingDispQ2 s (liftTorusC n (Φ 1 w) k)))⁻¹) V_n :=
      differentiableOn_finsetProd' Finset.univ fun k _ =>
        (hdisp_d k).csinh.inv fun s hs => sinh_isingGammaQ2_ne_zero ((hVn_end s hs w hw).1 k)
    have hpair_d : DifferentiableOn ℂ (fun s =>
        ∏ q' ∈ Finset.univ.filter (fun q' : Fin n × Fin n => q'.1 < q'.2),
          isingPairKernel (liftTorusC n (Φ 1 w) q'.1) (liftTorusC n (Φ 1 w) q'.2)
            (isingDispQ2 s (liftTorusC n (Φ 1 w) q'.1))
            (isingDispQ2 s (liftTorusC n (Φ 1 w) q'.2)) ^ 2) V_n :=
      differentiableOn_finsetProd' _ fun q' _ => (by
        unfold isingPairKernel
        exact (differentiableOn_const _).div (((hdisp_d q'.1).add (hdisp_d q'.2)).div_const 2).csinh
          fun s hs => ising_pair_sinh_ne_zero_on_slitDomainQ2
            ((hVn_end s hs w hw).1 q'.1) ((hVn_end s hs w hw).1 q'.2) : DifferentiableOn ℂ _ V_n).pow 2
    exact ((((hpref_d.mul (differentiableOn_const _)).mul hcoth_d).mul h1b_d).mul hpair_d).mul
      (differentiableOn_const _)
  refine ⟨V_n, G_n, Metric.isOpen_ball, Metric.mem_ball_self hr_s_pos, hGn_cont, hGn_hol, ?_⟩
  intro s hs
  have hU := hr_hom_sub (Metric.ball_subset_ball hrs_hom hs.2)
  have hnorm : ‖s‖ < 1 := mem_ball_zero_iff.mp hs.1
  have hσ_im_neg : (s + s⁻¹).im < 0 := im_add_inv_neg_of_norm_lt_one_im_pos hU.1.1 hnorm
  have hE_pos : 0 < -(s + s⁻¹).im := neg_pos.mpr hσ_im_neg
  have hE_le : -(s + s⁻¹).im ≤ r_E := by linarith [(abs_lt.mp hU.2.2).1]
  have hhom_good : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ angleCube (n - 1),
      (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (Φ t w) k) ∈ isingSlitDomainQ2) ∧
      Complex.sinh ((∑ k : Fin n, isingDispQ2 s (liftTorusC n (Φ t w) k)) / 2) ≠ 0 := fun t ht w hw =>
    hmaster s (Metric.ball_subset_ball hrs_eq hs.2) t ht hU.1.2.2.le hE_pos.le hE_le
      (add_pos_of_pos_of_nonneg hE_pos (mul_nonneg ht.1 hδ_pos.le)) w hw
  let U_s : Set (Fin (n - 1) → ℂ) :=
    {z | (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n z k) ∈ isingSlitDomainQ2) ∧
      Complex.sinh ((∑ k : Fin n, isingDispQ2 s (liftTorusC n z k)) / 2) ≠ 0}
  have hUs_open : IsOpen U_s := by
    let S1 : Set (Fin (n - 1) → ℂ) :=
      {z | ∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n z k) ∈ isingSlitDomainQ2}
    have h1 : IsOpen S1 := by
      have heq : S1 = ⋂ k : Fin n, {z | s + s⁻¹ - Complex.cos (liftTorusC n z k) ∈ isingSlitDomainQ2} := by
        ext z; simp [S1]
      rw [heq]
      exact isOpen_iInter_of_finite fun k =>
        isingSlitDomainQ2_isOpen.preimage (continuous_const.sub (Complex.continuous_cos.comp (hliftC_cont k)))
    have h2_c : ContinuousOn (fun z : Fin (n - 1) → ℂ =>
        Complex.sinh ((∑ k : Fin n, isingDispQ2 s (liftTorusC n z k)) / 2)) S1 :=
      Complex.continuous_sinh.comp_continuousOn
        ((continuousOn_finsetSum _ fun k _ =>
          differentiableOn_isingGammaQ2.continuousOn.comp
            (continuous_const.sub (Complex.continuous_cos.comp (hliftC_cont k))).continuousOn
            fun z (hz : z ∈ S1) => hz k).div_const 2)
    exact h2_c.isOpen_inter_preimage h1 isOpen_ne
  have hF_c1 : ContDiffOn ℂ 1 (isingConstrainedIntegrandQ2 n s) U_s := by
    have hlift_c1 : ∀ k : Fin n, ContDiff ℂ 1 (fun z : Fin (n - 1) → ℂ => liftTorusC n z k) := by
      intro k; unfold liftTorusC; split_ifs with h
      · exact contDiff_apply ℂ (fun _ : Fin (n - 1) => ℂ) (⟨k.val, h⟩ : Fin (n - 1))
      · exact (ContDiff.sum fun a _ => contDiff_apply ℂ (fun _ : Fin (n - 1) => ℂ) a).neg
    have hgam_c1 : ContDiffOn ℂ 1 isingGammaQ2 isingSlitDomainQ2 :=
      ((differentiableOn_isingGammaQ2.analyticOnNhd isingSlitDomainQ2_isOpen).contDiffOn
        isingSlitDomainQ2_isOpen.uniqueDiffOn).of_le le_top
    have hdisp_c1 : ∀ k : Fin n, ContDiffOn ℂ 1 (fun z => isingDispQ2 s (liftTorusC n z k)) U_s := fun k =>
      hgam_c1.comp ((contDiff_const.sub ((Complex.contDiff_cos.of_le le_top).comp (hlift_c1 k))).contDiffOn)
        fun z hz => hz.1 k
    have hsum_c1 : ContDiffOn ℂ 1 (fun z => (∑ k : Fin n, isingDispQ2 s (liftTorusC n z k)) / 2) U_s :=
      (ContDiffOn.sum fun k _ => hdisp_c1 k).div contDiffOn_const fun _ _ => two_ne_zero
    have hcoth_c1 : ContDiffOn ℂ 1 (fun z =>
        Complex.cosh ((∑ k : Fin n, isingDispQ2 s (liftTorusC n z k)) / 2) /
        Complex.sinh ((∑ k : Fin n, isingDispQ2 s (liftTorusC n z k)) / 2)) U_s :=
      ((Complex.contDiff_cosh.of_le le_top).comp_contDiffOn hsum_c1).div
        ((Complex.contDiff_sinh.of_le le_top).comp_contDiffOn hsum_c1) fun z hz => hz.2
    have h1b_c1 : ContDiffOn ℂ 1 (fun z =>
        ∏ k : Fin n, (Complex.sinh (isingDispQ2 s (liftTorusC n z k)))⁻¹) U_s :=
      contDiffOn_finsetProd Finset.univ fun k _ =>
        ((Complex.contDiff_sinh.of_le le_top).comp_contDiffOn (hdisp_c1 k)).inv
          fun z hz => sinh_isingGammaQ2_ne_zero (hz.1 k)
    have hpair_c1 : ContDiffOn ℂ 1 (fun z =>
        ∏ q' ∈ Finset.univ.filter (fun q' : Fin n × Fin n => q'.1 < q'.2),
          isingPairKernel (liftTorusC n z q'.1) (liftTorusC n z q'.2)
            (isingDispQ2 s (liftTorusC n z q'.1)) (isingDispQ2 s (liftTorusC n z q'.2)) ^ 2) U_s :=
      contDiffOn_finsetProd _ fun q' _ => (by
        unfold isingPairKernel
        exact ((Complex.contDiff_sin.of_le le_top).comp_contDiffOn
          ((((hlift_c1 q'.1).sub (hlift_c1 q'.2)).contDiffOn).div contDiffOn_const fun _ _ => two_ne_zero)).div
          ((Complex.contDiff_sinh.of_le le_top).comp_contDiffOn
            (((hdisp_c1 q'.1).add (hdisp_c1 q'.2)).div contDiffOn_const fun _ _ => two_ne_zero))
          fun z hz => ising_pair_sinh_ne_zero_on_slitDomainQ2 (hz.1 q'.1) (hz.1 q'.2) : ContDiffOn ℂ 1 _ U_s).pow 2
    exact (((contDiffOn_const.mul hcoth_c1).mul h1b_c1).mul hpair_c1)
  have hpiola := torus_homotopy_integral_eq_of_piola hUs_open hF_c1
    (fun z i => isingConstrainedIntegrandQ2_periodic n s z i)
    ((isingTorusHomotopyQ2_contDiff hn1 hq δ).of_le (by simp))
    (fun t w i => isingTorusHomotopyQ2_shift hn1 q₁ t δ w i)
    (fun t ht w hw => hhom_good t ht w hw)
  unfold isingConstrainedSectorIntegral
  calc ∫ w in angleCube (n - 1), isingConstrainedIntegrand n s (fun a => (w a : ℂ))
      = ∫ w in angleCube (n - 1), isingConstrainedIntegrandQ2 n s (fun a => (w a : ℂ)) :=
        setIntegral_congr_fun (measurableSet_angleCube _) fun w _ =>
          (isingConstrainedIntegrandQ2_eq_of_im_neg n hσ_im_neg w).symm
    _ = ∫ w in angleCube (n - 1), isingConstrainedIntegrandQ2 n s (Φ 0 w) * Matrix.det (torusJac (Φ 0) w) :=
        setIntegral_congr_fun (measurableSet_angleCube _) fun w _ => by
          have h0 : Φ 0 = fun v a => (v a : ℂ) := funext fun v => isingTorusHomotopyQ2_zero n q₁ δ v
          rw [h0, det_torusJac_of_eq_ofReal_nhd EventuallyEq.rfl, mul_one]
    _ = ∫ w in angleCube (n - 1), G_n w s := hpiola

/-- **Q2 BRIDGE 3 FULLY DISCHARGED (100% UNCONDITIONAL):**
Directly instantiates `IsingEndToEnd.lower_sectors_holomorphic_at_prime_root` for the physical
constrained lower-sector integrals `isingConstrainedSectorIntegral n` (`1 ≤ n < p`, `n` odd)
on the Q2 collar `isingCollarOpenQ2 C_min C_max E₀` (`isingCollarBarQ2 C_min C_max E₀`) for EVERY
prime `p` and primitive Q2 `p`-th root `ζ = exp(2π i j / p)` (`2π j / p ∈ (π/2, π)`). -/
public theorem bridge3_Q2_lower_sectors_holomorphic_unconditional
    {p : ℕ} (hp : Nat.Prime p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi)
    {C_min C_max E₀ : ℝ} (hC_min : 0 < C_min) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
    let U : Set ℂ := isingCollarOpenQ2 C_min C_max E₀
    let U_bar : Set ℂ := isingCollarBarQ2 C_min C_max E₀
    let S_low : Finset ℕ := (Finset.Ico 1 p).filter Odd
    let L_low : ℂ → ℂ := fun s => ∑ n ∈ S_low, isingConstrainedSectorIntegral n s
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
  intro ζ U U_bar S_low L_low
  have hex : ∀ n : ℕ, ∃ (V_n : Set ℂ) (G_n : (Fin (n - 1) → ℝ) → ℂ → ℂ),
      n ∈ S_low →
        IsOpen V_n ∧ ζ ∈ V_n ∧
        ContinuousOn (Function.uncurry G_n) (angleCube (n - 1) ×ˢ V_n) ∧
        (∀ w ∈ angleCube (n - 1), DifferentiableOn ℂ (G_n w) V_n) ∧
        (∀ s ∈ Metric.ball (0 : ℂ) 1 ∩ V_n,
          isingConstrainedSectorIntegral n s = ∫ w in angleCube (n - 1), G_n w s) := by
    intro n
    by_cases hn : n ∈ S_low
    · have hmem := Finset.mem_filter.mp hn
      have hnp : n < p := (Finset.mem_Ico.mp hmem.1).2
      obtain ⟨V_n, G_n, h1, h2, h3, h4, h5⟩ :=
        bridge3_Q2_lower_sector_homotopy_data hp hmem.2 hnp j hj hα
      exact ⟨V_n, G_n, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨Set.univ, fun _ _ => 0, fun h => False.elim (hn h)⟩
  choose V_n G_n hVG using hex
  exact lower_sectors_holomorphic_at_prime_root hp j hj (U := U) (U_bar := U_bar)
    (isingCollarOpenQ2_isOpen C_min C_max E₀)
    isingConstrainedSectorIntegral V_n G_n
    (fun n hn => isingConstrainedSectorIntegral_differentiableOn_collarQ2
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1 hC_min)
    (fun n hn => (hVG n hn).1)
    (fun n hn => (hVG n hn).2.1)
    (fun n hn => (hVG n hn).2.2.1)
    (fun n hn => (hVG n hn).2.2.2.1)
    (fun n hn s hs => (hVG n hn).2.2.2.2 s ⟨by
      have hs1 := mem_isingCollarOpenQ2_iff.mp hs.1
      rw [Metric.mem_ball, dist_zero_right]
      simpa [norm_neg, Complex.norm_conj] using hs1.2.2.1, hs.2⟩)

end SecondQuadrantBridge3

/-! ## Section 5: Unconditional Q2 Bridge 2 — Prime-Sector Cutoff Homotopy, Polar Saddle
    Decomposition & Order-`(p^2 - 1)/2` Logarithmic Blowup at `ζ ∈ Q2` -/

section SecondQuadrantBridge2

private lemma isCompact_zeroSumSphere_local (p : ℕ) :
    IsCompact (Set.univ : Set (ZeroSumSphere p)) := by
  have _ : CompactSpace (ZeroSumSphere p) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : zeroSumSubspace p) 1)
  exact isCompact_univ

private lemma differentiableOn_iteratedDeriv_of_isOpen_local {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) U := by
  intro m
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    exact ih.deriv hU z hz

/-- **Exact Q2-to-Q1 Local Saddle Conjugation Identity (`isingDispQ2_ray_conj_identity`):**
For any real `α`, `β = π - α`, `ζ₂ = exp(i α)`, `ζ₁ = exp(i β)`, and any complex `ε, z : ℂ`:
1. `ζ₂ = -starRingEnd ℂ ζ₁`;
2. `(1 - ε) * ζ₂ = -starRingEnd ℂ ((1 - starRingEnd ℂ ε) * ζ₁)`;
3. `((1 - ε) * ζ₂) + ((1 - ε) * ζ₂)⁻¹ - cos(α + z) = -starRingEnd ℂ (((1 - star ε) * ζ₁) + ((1 - star ε) * ζ₁)⁻¹ - cos(β - star z))`;
4. `isingDispQ2 ((1 - ε) * ζ₂) ((α : ℂ) + z) = starRingEnd ℂ (isingDispRay ζ₁ (starRingEnd ℂ ε) ((β : ℂ) - starRingEnd ℂ z)) - I * π`! -/
lemma isingDispQ2_ray_conj_identity (α : ℝ) (ε z : ℂ) :
    let β : ℝ := Real.pi - α
    let ζ₂ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let ζ₁ : ℂ := Complex.exp (Complex.I * (β : ℂ))
    ζ₂ = -starRingEnd ℂ ζ₁ ∧
    (1 - ε) * ζ₂ = -starRingEnd ℂ ((1 - starRingEnd ℂ ε) * ζ₁) ∧
    (((1 - ε) * ζ₂) + ((1 - ε) * ζ₂)⁻¹ - Complex.cos ((α : ℂ) + z)) =
      -starRingEnd ℂ ((((1 - starRingEnd ℂ ε) * ζ₁) + ((1 - starRingEnd ℂ ε) * ζ₁)⁻¹ -
        Complex.cos ((β : ℂ) - starRingEnd ℂ z))) ∧
    isingDispQ2 ((1 - ε) * ζ₂) ((α : ℂ) + z) =
      starRingEnd ℂ (isingDispRay ζ₁ (starRingEnd ℂ ε) ((β : ℂ) - starRingEnd ℂ z)) -
        Complex.I * (Real.pi : ℂ) := by
  intro β ζ₂ ζ₁
  have hζ : ζ₂ = -starRingEnd ℂ ζ₁ := by
    dsimp only [ζ₁, ζ₂]
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hrew : -Complex.I * (β : ℂ) = Complex.I * (α : ℂ) - (Real.pi : ℂ) * Complex.I := by
      dsimp only [β]; push_cast; ring
    rw [hrew, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, neg_neg]
  have hs : (1 - ε) * ζ₂ = -starRingEnd ℂ ((1 - starRingEnd ℂ ε) * ζ₁) := by
    rw [hζ]; simp only [map_mul, map_sub, map_one, Complex.conj_conj]; ring
  have hcos : Complex.cos ((α : ℂ) + z) =
      -starRingEnd ℂ (Complex.cos ((β : ℂ) - starRingEnd ℂ z)) := by
    rw [← Complex.cos_conj]
    simp only [map_sub, Complex.conj_ofReal, Complex.conj_conj]
    have hrew : (α : ℂ) + z = -((β : ℂ) - z) + (Real.pi : ℂ) := by
      dsimp only [β]; push_cast; ring
    rw [hrew, Complex.cos_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi, Real.sin_pi, Complex.cos_neg]
    push_cast; ring
  have harg : (((1 - ε) * ζ₂) + ((1 - ε) * ζ₂)⁻¹ - Complex.cos ((α : ℂ) + z)) =
      -starRingEnd ℂ ((((1 - starRingEnd ℂ ε) * ζ₁) + ((1 - starRingEnd ℂ ε) * ζ₁)⁻¹ -
        Complex.cos ((β : ℂ) - starRingEnd ℂ z))) := by
    rw [hs, hcos]
    simp only [inv_neg, ← map_inv₀, map_sub, map_add]
    ring
  refine ⟨hζ, hs, harg, ?_⟩
  unfold isingDispQ2 isingDispRay isingDisp
  rw [harg, isingGammaQ2_neg_conj]

/-- **Angle-Polymorphic Q1 Polydisk & 1D Saddle Taylor Remainder Bound:**
For ANY real angle `β ∈ Ioo 0 (Real.pi / 2)` (no rationality `2π j / p` needed!), constructs
explicit polydisk radii `ρ_ε, ρ_w > 0` (`r_e = ρ_ε / 2`, `r_w = ρ_w / 2`) and Taylor constant
`M_rem ≥ 0` on `isingDispRay (exp(i β))` around `(ε = 0, w = β)`. -/
private lemma isingDisp_Q1_angle_taylor_bound {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2)) :
    let ζ₁ : ℂ := Complex.exp (Complex.I * (β : ℂ))
    let D₁ : ℂ := Complex.I * (Real.cos β : ℂ) / (Real.sin β : ℂ)
    ∃ (ρ_ε ρ_w M_rem : ℝ), 0 < ρ_ε ∧ 0 < ρ_w ∧ 0 ≤ M_rem ∧
      (∀ {ε z : ℂ}, ‖ε‖ ≤ ρ_ε → ‖z‖ ≤ ρ_w →
        (1 - ε) * ζ₁ ≠ 0 ∧
        (((1 - ε) * ζ₁) + ((1 - ε) * ζ₁)⁻¹ - Complex.cos ((β : ℂ) + z)) ∈ isingSlitDomain) ∧
      (∀ ε ∈ Ioo (0 : ℝ) (ρ_ε / 2), ∀ u : ℝ, |u| ≤ ρ_w / 2 →
        ‖isingDispRay ζ₁ (ε : ℂ) ((β : ℂ) + (u : ℂ)) -
          (-Complex.I * (β : ℂ) + 2 * (ε : ℂ) + Complex.I * (u : ℂ) + D₁ * (u : ℂ) ^ 2)‖ ≤
          M_rem * (ε ^ 2 + ε * |u| + |u| ^ 3)) := by
  intro ζ₁ D₁
  have hc_lt1 : Real.cos β < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hβ.1.le, by linarith [hβ.2, Real.pi_pos]⟩ hβ.1
    simpa [Real.cos_zero] using h
  set ρ_ε : ℝ := min (1 / 2) ((1 - Real.cos β) / 16)
  set ρ_w : ℝ := min 1 ((1 - Real.cos β) / 16)
  have hρε_pos : 0 < ρ_ε := lt_min (by norm_num) (by linarith)
  have hρw_pos : 0 < ρ_w := lt_min one_pos (by linarith)
  have hρε_half : ρ_ε ≤ 1 / 2 := min_le_left _ _
  have hpolydisk : 3 * ρ_ε + Real.exp ρ_w * ρ_w < (1 - Real.cos β) / 2 := by
    have he1 : Real.exp ρ_w < 3 :=
      (Real.exp_le_exp.mpr (min_le_left 1 _)).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have h1 : ρ_ε ≤ (1 - Real.cos β) / 16 := min_le_right _ _
    have h2 : ρ_w ≤ (1 - Real.cos β) / 16 := min_le_right _ _
    nlinarith
  have hslit_poly : ∀ {ε z : ℂ}, ‖ε‖ ≤ ρ_ε → ‖z‖ ≤ ρ_w →
      (1 - ε) * ζ₁ ≠ 0 ∧
      (((1 - ε) * ζ₁) + ((1 - ε) * ζ₁)⁻¹ - Complex.cos ((β : ℂ) + z)) ∈ isingSlitDomain := by
    intro ε z hε hz
    have h := isingPolydisk_mem_slitDomain hβ hρε_pos.le hρε_half hρw_pos.le hpolydisk hε hz
    exact ⟨h.1, h.2.2⟩
  set r_e : ℝ := ρ_ε / 2
  set r_w : ℝ := ρ_w / 2
  have hre_pos : 0 < r_e := half_pos hρε_pos
  have hrw_pos : 0 < r_w := half_pos hρw_pos
  have hre_lt : r_e < ρ_ε := half_lt_self hρε_pos
  have hrw_lt : r_w < ρ_w := half_lt_self hρw_pos
  have hcl_norm : ∀ {x : ℂ} {r : ℝ}, x ∈ Metric.closedBall (0 : ℂ) r → ‖x‖ ≤ r := fun h => by
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  have hf_ε_diff : DifferentiableOn ℂ (fun ε => isingDispRay ζ₁ ε (β : ℂ)) (Metric.ball (0 : ℂ) ρ_ε) := by
    intro ε hε
    have hε' : ‖ε‖ ≤ ρ_ε := (mem_ball_zero_iff.mp hε).le
    have hs := hslit_poly hε' (by rw [norm_zero]; exact hρw_pos.le)
    have h1 : DifferentiableAt ℂ (fun t : ℂ => (1 - t) * ζ₁) ε := by fun_prop
    have harg : DifferentiableAt ℂ (fun t : ℂ => (1 - t) * ζ₁ + ((1 - t) * ζ₁)⁻¹ - Complex.cos (β : ℂ)) ε :=
      (h1.add (h1.inv hs.1)).sub_const _
    exact ((differentiableOn_isingGamma.differentiableAt
      (isingSlitDomain_isOpen.mem_nhds (by simpa using hs.2))).comp ε harg).differentiableWithinAt
  have hf_w_diff : DifferentiableOn ℂ (fun z => isingDispRay ζ₁ 0 ((β : ℂ) + z)) (Metric.ball (0 : ℂ) ρ_w) := by
    intro z hz
    have hz' : ‖z‖ ≤ ρ_w := (mem_ball_zero_iff.mp hz).le
    have hs := hslit_poly (by rw [norm_zero]; exact hρε_pos.le) hz'
    have harg : DifferentiableAt ℂ
        (fun w : ℂ => (1 - (0 : ℂ)) * ζ₁ + ((1 - (0 : ℂ)) * ζ₁)⁻¹ - Complex.cos ((β : ℂ) + w)) z := by
      fun_prop
    exact ((differentiableOn_isingGamma.differentiableAt
      (isingSlitDomain_isOpen.mem_nhds hs.2)).comp z harg).differentiableWithinAt
  have han_ε := hf_ε_diff.analyticOnNhd Metric.isOpen_ball
  have han_w := hf_w_diff.analyticOnNhd Metric.isOpen_ball
  have hd2_ε_cont : ContinuousOn (iteratedDeriv 2 (fun ε => isingDispRay ζ₁ ε (β : ℂ)))
      (Metric.closedBall (0 : ℂ) r_e) := fun z hz => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (han_ε z (Metric.closedBall_subset_ball hre_lt hz)).deriv.deriv.continuousAt.continuousWithinAt
  have hd3_w_cont : ContinuousOn (iteratedDeriv 3 (fun z => isingDispRay ζ₁ 0 ((β : ℂ) + z)))
      (Metric.closedBall (0 : ℂ) r_w) := fun z hz => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact (han_w z (Metric.closedBall_subset_ball hrw_lt hz)).deriv.deriv.deriv.continuousAt.continuousWithinAt
  obtain ⟨M_ee, hMee⟩ := (isCompact_closedBall (0 : ℂ) r_e).exists_bound_of_continuousOn hd2_ε_cont
  obtain ⟨M_3, hM3⟩ := (isCompact_closedBall (0 : ℂ) r_w).exists_bound_of_continuousOn hd3_w_cont
  let G_ew : ℂ × ℂ → ℂ := fun pr =>
    -(-ζ₁ + ((1 - pr.1) ^ 2)⁻¹ * ζ₁⁻¹) * Complex.cosh (isingDispRay ζ₁ pr.1 ((β : ℂ) + pr.2)) *
      Complex.sin ((β : ℂ) + pr.2) / Complex.sinh (isingDispRay ζ₁ pr.1 ((β : ℂ) + pr.2)) ^ 3
  have hGew_cont : ContinuousOn G_ew (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by
    have hdisp_c : ContinuousOn (fun pr : ℂ × ℂ => isingDispRay ζ₁ pr.1 ((β : ℂ) + pr.2))
        (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by
      refine differentiableOn_isingGamma.continuousOn.comp ?_
        fun pr (hpr : pr ∈ Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) =>
          (hslit_poly ((hcl_norm hpr.1).trans hre_lt.le) ((hcl_norm hpr.2).trans hrw_lt.le)).2
      have h1 : ContinuousOn (fun pr : ℂ × ℂ => (1 - pr.1) * ζ₁)
          (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by fun_prop
      have h2 : ContinuousOn (fun pr : ℂ × ℂ => ((1 - pr.1) * ζ₁)⁻¹)
          (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) :=
        h1.inv₀ fun pr (hpr : pr ∈ Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) =>
          (hslit_poly ((hcl_norm hpr.1).trans hre_lt.le) ((hcl_norm hpr.2).trans hrw_lt.le)).1
      exact (h1.add h2).sub (Complex.continuous_cos.comp (continuous_const.add continuous_snd)).continuousOn
    have h1m_ne : ∀ pr ∈ Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w, 1 - pr.1 ≠ 0 := by
      intro pr hpr
      exact left_ne_zero_of_mul (hslit_poly ((hcl_norm hpr.1).trans hre_lt.le) ((hcl_norm hpr.2).trans hrw_lt.le)).1
    have ha : ContinuousOn (fun pr : ℂ × ℂ => -(-ζ₁ + ((1 - pr.1) ^ 2)⁻¹ * ζ₁⁻¹))
        (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) :=
      (continuousOn_const.add (((((continuousOn_const.sub continuous_fst.continuousOn).pow 2).inv₀
        fun pr hpr => pow_ne_zero 2 (h1m_ne pr hpr)).mul continuousOn_const))).neg
    exact ((ha.mul (Complex.continuous_cosh.comp_continuousOn hdisp_c)).mul
      (Complex.continuous_sin.comp (continuous_const.add continuous_snd)).continuousOn).div
      ((Complex.continuous_sinh.comp_continuousOn hdisp_c).pow 3)
      fun pr (hpr : pr ∈ Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) =>
        pow_ne_zero 3 (sinh_isingGamma_ne_zero
          (hslit_poly ((hcl_norm hpr.1).trans hre_lt.le) ((hcl_norm hpr.2).trans hrw_lt.le)).2)
  obtain ⟨M_ew, hMew⟩ :=
    ((isCompact_closedBall (0 : ℂ) r_e).prod (isCompact_closedBall (0 : ℂ) r_w)).exists_bound_of_continuousOn hGew_cont
  set M1 : ℝ := max M_ee 0
  set M2 : ℝ := max M_ew 0
  set M3 : ℝ := max M_3 0
  set M_rem : ℝ := 3 * max M1 (max M2 M3)
  have hM_nn : 0 ≤ max M1 (max M2 M3) := le_trans (le_max_right M_ee 0) (le_max_left _ _)
  have hsix := isingDisp_saddle_six_derivatives hβ
  have hval0 : isingDispRay ζ₁ 0 (β : ℂ) = -Complex.I * (β : ℂ) := hsix.1
  have hd_ε0 : deriv (fun ε => isingDispRay ζ₁ ε (β : ℂ)) 0 = 2 := hsix.2.1.deriv
  have hd_w0 : deriv (fun z => isingDispRay ζ₁ 0 ((β : ℂ) + z)) 0 = Complex.I := by
    have hlin : HasDerivAt (fun z : ℂ => (β : ℂ) + z) 1 (0 : ℂ) := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add (β : ℂ)
    have hw0 : HasDerivAt (fun w => isingDispRay ζ₁ 0 w) Complex.I ((β : ℂ) + (0 : ℂ)) := by
      rw [add_zero]; exact hsix.2.2.1
    exact (by simpa [Function.comp_def] using hw0.comp (0 : ℂ) hlin :
      HasDerivAt (fun z : ℂ => isingDispRay ζ₁ 0 ((β : ℂ) + z)) Complex.I 0).deriv
  have hd_ww0 : iteratedDeriv 2 (fun z => isingDispRay ζ₁ 0 ((β : ℂ) + z)) 0 = 2 * D₁ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun z => isingDispRay ζ₁ 0 ((β : ℂ) + z)) =ᶠ[𝓝 (0 : ℂ)]
        fun z => deriv (fun w => isingDispRay ζ₁ 0 w) ((β : ℂ) + z) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρw_pos] with z hz
      have hlin : HasDerivAt (fun u : ℂ => (β : ℂ) + u) 1 z := by
        simpa using (hasDerivAt_id z).const_add (β : ℂ)
      have hz' : ‖z‖ ≤ ρ_w := (mem_ball_zero_iff.mp hz).le
      have hdiff_az : DifferentiableAt ℂ (fun w => isingDispRay ζ₁ 0 w) ((β : ℂ) + z) := by
        have hs := hslit_poly (by rw [norm_zero]; exact hρε_pos.le) hz'
        have harg : DifferentiableAt ℂ (fun w : ℂ => (1 - (0 : ℂ)) * ζ₁ + ((1 - (0 : ℂ)) * ζ₁)⁻¹ - Complex.cos w)
            ((β : ℂ) + z) := (differentiableAt_const _).sub Complex.differentiableAt_cos
        change DifferentiableAt ℂ
          (isingGamma ∘ fun w : ℂ => (1 - (0 : ℂ)) * ζ₁ + ((1 - (0 : ℂ)) * ζ₁)⁻¹ - Complex.cos w)
          ((β : ℂ) + z)
        exact DifferentiableAt.comp ((β : ℂ) + z)
          (differentiableOn_isingGamma.differentiableAt (isingSlitDomain_isOpen.mem_nhds hs.2)) harg
      simpa [Function.comp_def] using (hdiff_az.hasDerivAt.comp z hlin).deriv
    rw [hev.deriv_eq]
    have hlin : HasDerivAt (fun z : ℂ => (β : ℂ) + z) 1 (0 : ℂ) := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add (β : ℂ)
    have hww0 : HasDerivAt (fun w => deriv (fun z => isingDispRay ζ₁ 0 z) w) (2 * D₁) ((β : ℂ) + (0 : ℂ)) := by
      rw [add_zero]; exact hsix.2.2.2.1
    simpa [Function.comp_def] using (hww0.comp (0 : ℂ) hlin).deriv
  refine ⟨ρ_ε, ρ_w, max M1 (max M2 M3), hρε_pos, hρw_pos, hM_nn, hslit_poly, ?_⟩
  intro ε hε t ht
  have hε_le_re : |ε| ≤ r_e := by rw [abs_of_pos hε.1]; exact hε.2.le
  have ht_le_rw : |t| ≤ r_w := ht
  have hp1 : ‖isingDispRay ζ₁ (ε : ℂ) (β : ℂ) - (-Complex.I * (β : ℂ)) - 2 * (ε : ℂ)‖ ≤ M1 * ε ^ 2 := by
    have h := ftc_taylor_order2_bound hρε_pos hre_pos hre_lt (le_max_right M_ee 0) hf_ε_diff
      (fun z hz => (hMee z hz).trans (le_max_left _ _)) hε_le_re
    rw [hval0, hd_ε0, sq_abs] at h; exact h
  have hp2 : ‖isingDispRay ζ₁ 0 ((β : ℂ) + (t : ℂ)) - (-Complex.I * (β : ℂ)) -
      Complex.I * (t : ℂ) - D₁ * (t : ℂ) ^ 2‖ ≤ M3 * |t| ^ 3 := by
    have h := ftc_taylor_order3_bound hρw_pos hrw_pos hrw_lt (le_max_right M_3 0) hf_w_diff
      (fun z hz => (hM3 z hz).trans (le_max_left _ _)) ht_le_rw
    rw [show (β : ℂ) + (0 : ℂ) = (β : ℂ) by ring, hval0, hd_w0, hd_ww0] at h
    simpa [mul_div_cancel_left₀ D₁ (two_ne_zero : (2 : ℂ) ≠ 0)] using h
  have hp3 : ‖(isingDispRay ζ₁ (ε : ℂ) ((β : ℂ) + (t : ℂ)) - isingDispRay ζ₁ 0 ((β : ℂ) + (t : ℂ))) -
      (isingDispRay ζ₁ (ε : ℂ) (β : ℂ) - isingDispRay ζ₁ 0 (β : ℂ))‖ ≤ M2 * (ε * |t|) := by
    let dEpsG : ℂ → ℂ → ℂ := fun e z =>
      (-ζ₁ + ((1 - e) ^ 2)⁻¹ * ζ₁⁻¹) / Complex.sinh (isingDispRay ζ₁ e ((β : ℂ) + z))
    have hftc_e : ∀ z : ℂ, ‖z‖ ≤ r_w →
        isingDispRay ζ₁ (ε : ℂ) ((β : ℂ) + z) - isingDispRay ζ₁ 0 ((β : ℂ) + z) =
          ∫ s : ℝ in (0 : ℝ)..1, dEpsG ((s * ε : ℝ) : ℂ) z * (ε : ℂ) := by
      intro z hz
      have hse_mem : ∀ s ∈ Icc (0 : ℝ) 1, ((s * ε : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r_e := by
        intro s hs
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hs.1, abs_of_pos hε.1]
        exact (mul_le_of_le_one_left hε.1.le hs.2).trans hε.2.le
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun v : ℝ => isingDispRay ζ₁ ((v * ε : ℝ) : ℂ) ((β : ℂ) + z))
            (dEpsG ((s * ε : ℝ) : ℂ) z * (ε : ℂ)) s := by
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        have hs_poly := hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)
        have h1m_ne : 1 - ((s * ε : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul hs_poly.1
        have hζ_ne : ζ₁ ≠ 0 := right_ne_zero_of_mul hs_poly.1
        have h1 : HasDerivAt (fun v : ℝ => (1 - ((v * ε : ℝ) : ℂ)) * ζ₁) (-(ε : ℂ) * ζ₁) s := by
          have hl : HasDerivAt (fun v : ℝ => ((v * ε : ℝ) : ℂ)) (ε : ℂ) s := by
            simpa using ((hasDerivAt_id s).mul_const ε).ofReal_comp
          exact ((hl.const_sub (1 : ℂ)).mul_const ζ₁).congr_deriv (by ring)
        have h2 : HasDerivAt (fun v : ℝ => ((1 - ((v * ε : ℝ) : ℂ)) * ζ₁)⁻¹)
            ((((1 - ((s * ε : ℝ) : ℂ)) ^ 2)⁻¹ * ζ₁⁻¹) * (ε : ℂ)) s :=
          (h1.inv hs_poly.1).congr_deriv (by field_simp [h1m_ne, hζ_ne])
        have harg := (h1.add h2).sub_const (Complex.cos ((β : ℂ) + z))
        exact ((hasDerivAt_isingGamma hs_poly.2).comp s harg).congr_deriv (by
          dsimp only [dEpsG, isingDispRay, isingDisp]; ring)
      have hint : IntervalIntegrable (fun s : ℝ => dEpsG ((s * ε : ℝ) : ℂ) z * (ε : ℂ)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
        have h1m : ∀ s ∈ Icc (0 : ℝ) 1, 1 - ((s * ε : ℝ) : ℂ) ≠ 0 := fun s hs =>
          left_ne_zero_of_mul (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).1
        have hnum : ContinuousOn (fun s : ℝ => -ζ₁ + ((1 - ((s * ε : ℝ) : ℂ)) ^ 2)⁻¹ * ζ₁⁻¹) (Icc 0 1) :=
          continuousOn_const.add (((((continuousOn_const.sub (by fun_prop)).pow 2).inv₀
            fun s hs => pow_ne_zero 2 (h1m s hs)).mul continuousOn_const))
        have hdisp : ContinuousOn (fun s : ℝ => isingDispRay ζ₁ ((s * ε : ℝ) : ℂ) ((β : ℂ) + z)) (Icc 0 1) := by
          refine differentiableOn_isingGamma.continuousOn.comp ?_ fun s hs =>
            (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).2
          have ha : ContinuousOn (fun s : ℝ => (1 - ((s * ε : ℝ) : ℂ)) * ζ₁) (Icc 0 1) := by fun_prop
          exact (ha.add (ha.inv₀ fun s hs =>
            (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).1)).sub
            continuousOn_const
        exact (hnum.div (Complex.continuous_sinh.comp_continuousOn hdisp) fun s hs =>
          sinh_isingGamma_ne_zero
            (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).2).mul
          continuousOn_const
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
    have hdiff_dEps : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖dEpsG ((s * ε : ℝ) : ℂ) (t : ℂ) - dEpsG ((s * ε : ℝ) : ℂ) 0‖ ≤ M2 * |t| := by
      intro s hs
      set e : ℂ := ((s * ε : ℝ) : ℂ)
      have he_cl : e ∈ Metric.closedBall (0 : ℂ) r_e := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hs.1, abs_of_pos hε.1]
        exact (mul_le_of_le_one_left hε.1.le hs.2).trans hε.2.le
      have hut_mem : ∀ u ∈ Icc (0 : ℝ) 1, ((u * t : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r_w := by
        intro u hu
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_left (abs_nonneg t) hu.2).trans ht_le_rw
      have hftc_w : dEpsG e (t : ℂ) - dEpsG e 0 =
          ∫ u : ℝ in (0 : ℝ)..1, G_ew (e, ((u * t : ℝ) : ℂ)) * (t : ℂ) := by
        have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun v : ℝ => dEpsG e ((v * t : ℝ) : ℂ))
              (G_ew (e, ((u * t : ℝ) : ℂ)) * (t : ℂ)) u := by
          intro u hu
          rw [uIcc_of_le zero_le_one] at hu
          have hsl := (hslit_poly ((hcl_norm he_cl).trans hre_lt.le)
            ((hcl_norm (hut_mem u hu)).trans hrw_lt.le)).2
          have hsh_ne := sinh_isingGamma_ne_zero hsl
          have hlin : HasDerivAt (fun v : ℝ => (β : ℂ) + ((v * t : ℝ) : ℂ)) (t : ℂ) u := by
            simpa using (((hasDerivAt_id u).mul_const t).ofReal_comp).const_add (β : ℂ)
          have hcos : HasDerivAt (fun v : ℝ => (1 - e) * ζ₁ + ((1 - e) * ζ₁)⁻¹ -
              Complex.cos ((β : ℂ) + ((v * t : ℝ) : ℂ)))
              (Complex.sin ((β : ℂ) + ((u * t : ℝ) : ℂ)) * (t : ℂ)) u :=
            (((Complex.hasDerivAt_cos _).scomp u hlin).const_sub ((1 - e) * ζ₁ + ((1 - e) * ζ₁)⁻¹)).congr_deriv
              (by simp [smul_eq_mul]; ring)
          have hgam : HasDerivAt (fun v : ℝ => isingDispRay ζ₁ e ((β : ℂ) + ((v * t : ℝ) : ℂ)))
              ((Complex.sin ((β : ℂ) + ((u * t : ℝ) : ℂ)) * (t : ℂ)) /
                Complex.sinh (isingDispRay ζ₁ e ((β : ℂ) + ((u * t : ℝ) : ℂ)))) u :=
            ((hasDerivAt_isingGamma hsl).scomp u hcos).congr_deriv
              (by simp [smul_eq_mul, isingDispRay, isingDisp, div_eq_mul_inv])
          have hsh : HasDerivAt (fun v : ℝ => Complex.sinh (isingDispRay ζ₁ e ((β : ℂ) + ((v * t : ℝ) : ℂ))))
              (((Complex.sin ((β : ℂ) + ((u * t : ℝ) : ℂ)) * (t : ℂ)) /
                Complex.sinh (isingDispRay ζ₁ e ((β : ℂ) + ((u * t : ℝ) : ℂ)))) *
                Complex.cosh (isingDispRay ζ₁ e ((β : ℂ) + ((u * t : ℝ) : ℂ)))) u := by
            simpa [Function.comp_def, smul_eq_mul] using (Complex.hasDerivAt_sinh _).scomp u hgam
          exact ((hasDerivAt_const u _).div hsh hsh_ne).congr_deriv (by
            dsimp only [G_ew, isingDispRay, isingDisp]; field_simp [hsh_ne]; ring)
        have hint : IntervalIntegrable (fun u : ℝ => G_ew (e, ((u * t : ℝ) : ℂ)) * (t : ℂ)) volume 0 1 :=
          ContinuousOn.intervalIntegrable_of_Icc zero_le_one
            ((hGew_cont.comp (continuousOn_const.prodMk
              (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).continuousOn)
              fun u hu => ⟨he_cl, hut_mem u hu⟩).mul continuousOn_const)
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
      rw [hftc_w]
      have hbd : ∀ u ∈ uIoc (0 : ℝ) 1, ‖G_ew (e, ((u * t : ℝ) : ℂ)) * (t : ℂ)‖ ≤ M2 * |t| := by
        intro u hu
        rw [uIoc_of_le zero_le_one] at hu
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((hMew _ ⟨he_cl, hut_mem u ⟨hu.1.le, hu.2⟩⟩).trans (le_max_left _ _)) (abs_nonneg t)
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have ht_norm : ‖(t : ℂ)‖ ≤ r_w := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht_le_rw
    have h0_norm : ‖(0 : ℂ)‖ ≤ r_w := by rw [norm_zero]; exact hrw_pos.le
    have hsub_int : (isingDispRay ζ₁ (ε : ℂ) ((β : ℂ) + (t : ℂ)) - isingDispRay ζ₁ 0 ((β : ℂ) + (t : ℂ))) -
        (isingDispRay ζ₁ (ε : ℂ) (β : ℂ) - isingDispRay ζ₁ 0 (β : ℂ)) =
        ∫ s : ℝ in (0 : ℝ)..1, (dEpsG ((s * ε : ℝ) : ℂ) (t : ℂ) - dEpsG ((s * ε : ℝ) : ℂ) 0) * (ε : ℂ) := by
      have ht_rw := hftc_e (t : ℂ) ht_norm
      have h0_rw := hftc_e 0 h0_norm
      simp only [add_zero] at h0_rw
      rw [ht_rw, h0_rw]
      have hint_z : ∀ z : ℂ, ‖z‖ ≤ r_w →
          IntervalIntegrable (fun s : ℝ => dEpsG ((s * ε : ℝ) : ℂ) z * (ε : ℂ)) volume 0 1 := by
        intro z hz
        have hse_mem : ∀ s ∈ Icc (0 : ℝ) 1, ((s * ε : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r_e := by
          intro s hs
          rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hs.1, abs_of_pos hε.1]
          exact (mul_le_of_le_one_left hε.1.le hs.2).trans hε.2.le
        refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
        have h1m : ∀ s ∈ Icc (0 : ℝ) 1, 1 - ((s * ε : ℝ) : ℂ) ≠ 0 := fun s hs =>
          left_ne_zero_of_mul (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).1
        have hnum : ContinuousOn (fun s : ℝ => -ζ₁ + ((1 - ((s * ε : ℝ) : ℂ)) ^ 2)⁻¹ * ζ₁⁻¹) (Icc 0 1) :=
          continuousOn_const.add (((((continuousOn_const.sub (by fun_prop)).pow 2).inv₀
            fun s hs => pow_ne_zero 2 (h1m s hs)).mul continuousOn_const))
        have hdisp : ContinuousOn (fun s : ℝ => isingDispRay ζ₁ ((s * ε : ℝ) : ℂ) ((β : ℂ) + z)) (Icc 0 1) := by
          refine differentiableOn_isingGamma.continuousOn.comp ?_ fun s hs =>
            (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).2
          have ha : ContinuousOn (fun s : ℝ => (1 - ((s * ε : ℝ) : ℂ)) * ζ₁) (Icc 0 1) := by fun_prop
          exact (ha.add (ha.inv₀ fun s hs =>
            (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).1)).sub
            continuousOn_const
        exact (hnum.div (Complex.continuous_sinh.comp_continuousOn hdisp) fun s hs =>
          sinh_isingGamma_ne_zero
            (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).2).mul
          continuousOn_const
      rw [← intervalIntegral.integral_sub (hint_z (t : ℂ) ht_norm) (hint_z 0 h0_norm)]
      exact intervalIntegral.integral_congr fun s _ => by ring
    rw [hsub_int]
    have hbd_s : ∀ s ∈ uIoc (0 : ℝ) 1,
        ‖(dEpsG ((s * ε : ℝ) : ℂ) (t : ℂ) - dEpsG ((s * ε : ℝ) : ℂ) 0) * (ε : ℂ)‖ ≤ M2 * (ε * |t|) := by
      intro s hs
      rw [uIoc_of_le zero_le_one] at hs
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
      have h1 := mul_le_mul_of_nonneg_right (hdiff_dEps s ⟨hs.1.le, hs.2⟩) hε.1.le
      linarith only [h1]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd_s
  -- Combine the 3 pieces by triangle inequality!
  have hsplit : isingDispRay ζ₁ (ε : ℂ) ((β : ℂ) + (t : ℂ)) -
      (-Complex.I * (β : ℂ) + 2 * (ε : ℂ) + Complex.I * (t : ℂ) + D₁ * (t : ℂ) ^ 2) =
      (isingDispRay ζ₁ (ε : ℂ) (β : ℂ) - (-Complex.I * (β : ℂ)) - 2 * (ε : ℂ)) +
      ((isingDispRay ζ₁ (ε : ℂ) ((β : ℂ) + (t : ℂ)) - isingDispRay ζ₁ 0 ((β : ℂ) + (t : ℂ))) -
        (isingDispRay ζ₁ (ε : ℂ) (β : ℂ) - (-Complex.I * (β : ℂ)))) +
      (isingDispRay ζ₁ 0 ((β : ℂ) + (t : ℂ)) - (-Complex.I * (β : ℂ)) -
        Complex.I * (t : ℂ) - D₁ * (t : ℂ) ^ 2) := by ring
  rw [hval0] at hp3
  rw [hsplit]
  calc ‖_ + _ + _‖
      ≤ ‖isingDispRay ζ₁ (ε : ℂ) (β : ℂ) - (-Complex.I * (β : ℂ)) - 2 * (ε : ℂ)‖ +
        ‖(isingDispRay ζ₁ (ε : ℂ) ((β : ℂ) + (t : ℂ)) - isingDispRay ζ₁ 0 ((β : ℂ) + (t : ℂ))) -
          (isingDispRay ζ₁ (ε : ℂ) (β : ℂ) - (-Complex.I * (β : ℂ)))‖ +
        ‖isingDispRay ζ₁ 0 ((β : ℂ) + (t : ℂ)) - (-Complex.I * (β : ℂ)) -
          Complex.I * (t : ℂ) - D₁ * (t : ℂ) ^ 2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ M1 * ε ^ 2 + M2 * (ε * |t|) + M3 * |t| ^ 3 := add_le_add (add_le_add hp1 hp3) hp2
    _ ≤ max M1 (max M2 M3) * (ε ^ 2 + ε * |t| + |t| ^ 3) := by
        have h1 : M1 ≤ max M1 (max M2 M3) := le_max_left _ _
        have h2 : M2 ≤ max M1 (max M2 M3) := (le_max_left _ _).trans (le_max_right _ _)
        have h3 : M3 ≤ max M1 (max M2 M3) := (le_max_right _ _).trans (le_max_right _ _)
        have hnn1 : 0 ≤ ε ^ 2 := sq_nonneg ε
        have hnn2 : 0 ≤ ε * |t| := mul_nonneg hε.1.le (abs_nonneg t)
        have hnn3 : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
        nlinarith only [h1, h2, h3, hnn1, hnn2, hnn3]

/-- Complexified Q2 Morse denominator `L^{Q2}_C(ε, r, ω) = ∑_k γ_{Q2}((1 - ε) ζ, α + r ω_k) + i p α`
as a holomorphic function of `(ε, r) ∈ ℂ × ℂ`. -/
@[expose] noncomputable def isingMorseDenomCQ2 (p : ℕ) (j : ℤ) (ε r : ℂ)
    (ω : ZeroSumSphere p) : ℂ :=
  let α : ℝ := 2 * Real.pi * j / p
  let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  (∑ k : Fin p, isingDispQ2 ((1 - ε) * ζ) ((α : ℂ) + r * (ω.1.1 k : ℂ))) +
    Complex.I * (p : ℂ) * (α : ℂ)

@[expose] noncomputable def isingMorseDenomQ2 (p : ℕ) (j : ℤ) (ε r : ℝ)
    (ω : ZeroSumSphere p) : ℂ :=
  isingMorseDenomCQ2 p j (ε : ℂ) (r : ℂ) ω

@[expose] noncomputable def isingMorseRemQ2 (p : ℕ) (j : ℤ) (ε r : ℝ)
    (ω : ZeroSumSphere p) : ℂ :=
  let α : ℝ := 2 * Real.pi * j / p
  let D : ℂ := Complex.I * (Real.cos α : ℂ) / (Real.sin α : ℂ)
  isingMorseDenomQ2 p j ε r ω - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)

/-- Analytic Q2 local saddle amplitude `A^{Q2}(ε, r, ω)` in polar zero-sum coordinates `(r, ω)`. -/
@[expose] noncomputable def isingSaddleLocalAmpQ2 (p : ℕ) (j : ℤ) (ε r : ℂ)
    (ω : ZeroSumSphere p) : ℂ :=
  let α : ℝ := 2 * Real.pi * j / p
  let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  let Γ : Fin p → ℂ := fun k => isingDispQ2 ((1 - ε) * ζ) ((α : ℂ) + r * (ω.1.1 k : ℂ))
  (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ((1 - ε) * ζ) / (p.factorial : ℂ)) *
    (((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) / (Real.sqrt p : ℂ)) *
    (∏ k : Fin p, (Complex.sinh (Γ k))⁻¹) *
    (∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
      (complexSinc (r * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
        (2 * Complex.sinh ((Γ q'.1 + Γ q'.2) / 2))) ^ 2)

lemma isingSaddleLocalAmpQ2_at_zero {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ)
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi) (ω : ZeroSumSphere p) :
    isingSaddleLocalAmpQ2 p j 0 0 ω * (vandermondeSq p (fun k => ω.1.1 k) : ℂ) =
      isingMorseAngularPrefactor p j ω := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  set β : ℝ := Real.pi - α
  have hβ : β ∈ Ioo 0 (Real.pi / 2) := ⟨by dsimp [β]; linarith [hα.2], by dsimp [β]; linarith [hα.1]⟩
  set ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  set u : ℂ := (Real.sin α : ℂ)
  have hval0 : isingDispQ2 ζ (α : ℂ) = -Complex.I * (α : ℂ) := by
    have hconj := (isingDispQ2_ray_conj_identity α 0 0).2.2.2
    simp only [sub_zero, one_mul, add_zero, map_zero] at hconj
    rw [hconj, (isingDisp_saddle_six_derivatives hβ).1]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    dsimp only [β]; push_cast; ring
  have hsh0 : Complex.sinh (isingDispQ2 ζ (α : ℂ)) = -Complex.I * u := by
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
  unfold isingSaddleLocalAmpQ2 isingMorseAngularPrefactor
  dsimp only
  simp only [sub_zero, one_mul, zero_mul, add_zero, zero_div, complexSinc_zero]
  change (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ζ / (p.factorial : ℂ)) *
      (((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) / (Real.sqrt p : ℂ)) *
      (∏ _k : Fin p, (Complex.sinh (isingDispQ2 ζ (α : ℂ)))⁻¹) *
      (∏ _q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
        ((1 : ℂ) / (2 * Complex.sinh ((isingDispQ2 ζ (α : ℂ) + isingDispQ2 ζ (α : ℂ)) / 2))) ^ 2) *
      (vandermondeSq p (fun k => ω.1.1 k) : ℂ) =
    (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ζ / (p.factorial : ℂ)) *
      ((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ) / (Real.sqrt p : ℂ)) *
      (((-Complex.I * u) ^ p)⁻¹ * ((-2 * Complex.I * u) ^ (p * (p - 1)))⁻¹) *
      (vandermondeSq p (fun k => ω.1.1 k) : ℂ)
  rw [hsh0, hval0, hsh_half]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_strictPairs_fin,
    one_div, inv_pow, ← pow_mul, h2pairs]
  have h2u : (2 : ℂ) * (-Complex.I * u) = -2 * Complex.I * u := by ring
  rw [h2u]; ring

lemma deriv_isingMorseDenomCQ2_at_zero {p : ℕ} (j : ℤ)
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi) (ω : ZeroSumSphere p) :
    deriv (fun e : ℂ => isingMorseDenomCQ2 p j e 0 ω) 0 = 2 * (p : ℂ) := by
  set α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  set β : ℝ := Real.pi - α
  have hβ : β ∈ Ioo 0 (Real.pi / 2) := ⟨by dsimp [β]; linarith [hα.2], by dsimp [β]; linarith [hα.1]⟩
  set ζ₂ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  set ζ₁ : ℂ := Complex.exp (Complex.I * (β : ℂ))
  have hd1 : HasDerivAt (fun e : ℂ => isingDispRay ζ₁ e (β : ℂ)) 2 (starRingEnd ℂ (0 : ℂ)) := by
    simpa only [map_zero] using (isingDisp_saddle_six_derivatives hβ).2.1
  have hd2 : HasDerivAt (fun e : ℂ => isingDispQ2 ((1 - e) * ζ₂) (α : ℂ)) 2 0 := by
    have hr := (hasDerivAt_conj_reflection hd1).sub_const (Complex.I * (Real.pi : ℂ))
    have heq : (fun e : ℂ => starRingEnd ℂ (isingDispRay ζ₁ (starRingEnd ℂ e) (β : ℂ)) -
        Complex.I * (Real.pi : ℂ)) = fun e => isingDispQ2 ((1 - e) * ζ₂) (α : ℂ) := by
      ext e
      have h := (isingDispQ2_ray_conj_identity α e 0).2.2.2
      simpa only [add_zero, map_zero, sub_zero] using h.symm
    rw [heq, map_ofNat (starRingEnd ℂ) 2] at hr
    exact hr
  have hsum : HasDerivAt (fun e : ℂ => isingMorseDenomCQ2 p j e 0 ω) (∑ _k : Fin p, (2 : ℂ)) 0 := by
    unfold isingMorseDenomCQ2
    simp only [zero_mul, add_zero]
    exact (HasDerivAt.fun_sum fun _ _ => hd2).add_const _
  rw [hsum.deriv]; simp [mul_comm]

/-- **Q2 Morse Denominator Decomposition, Quadratic Remainder Bound `C_R`, Non-Vanishing,
Outer Annulus Lower Bound & Quadratic Model Integrability:** -/
public theorem isingMorse_Q2_denom_and_angular_data
    {p : ℕ} (hp : Nat.Prime p) (_hp5 : 5 ≤ p) (j : ℤ) (_hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let D : ℂ := Complex.I * (Real.cos α : ℂ) / (Real.sin α : ℂ)
    ∃ (ε₀ r₁ C_R : ℝ), 0 < ε₀ ∧ 0 < r₁ ∧ 0 ≤ C_R ∧
      Integrable (isingMorseAngularPrefactor p j) (zeroSumSphereMeasure p) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        isingMorseDenomQ2 p j ε r ω =
          2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 + isingMorseRemQ2 p j ε r ω) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        ‖isingMorseRemQ2 p j ε r ω‖ ≤ C_R * (ε ^ 2 + ε * r + r ^ 3)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        isingMorseDenomQ2 p j ε r ω ≠ 0) ∧
      (∀ r_star ∈ Ioo (0 : ℝ) r₁, ∃ c_away > 0,
        ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc r_star r₁, ∀ ω : ZeroSumSphere p,
          c_away ≤ ‖isingMorseDenomQ2 p j ε r ω‖) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀,
        Integrable (Function.uncurry fun (ω : ZeroSumSphere p) (r : ℝ) =>
          ((-2 * (p : ℂ)) ^ ((p ^ 2 - 3) / 2 + 1) * (((p ^ 2 - 3) / 2 + 1).factorial : ℂ)) *
            (isingMorseAngularPrefactor p j ω * (r : ℂ) ^ (2 * ((p ^ 2 - 3) / 2) + 1) /
              (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ ((p ^ 2 - 3) / 2 + 2)))
          ((zeroSumSphereMeasure p).prod ((volume : Measure ℝ).restrict (Ioc 0 r₁)))) := by
  intro α D
  set β : ℝ := Real.pi - α
  have hβ : β ∈ Ioo 0 (Real.pi / 2) := ⟨by dsimp [β]; linarith [hα.2], by dsimp [β]; linarith [hα.1]⟩
  set ζ₂ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  set ζ₁ : ℂ := Complex.exp (Complex.I * (β : ℂ))
  set D₁ : ℂ := Complex.I * (Real.cos β : ℂ) / (Real.sin β : ℂ)
  have hcos_neg : Real.cos α < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα.1 (hα.2.trans (by linarith [Real.pi_pos]))
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  have hcos_β : Real.cos β = -Real.cos α := by dsimp [β]; exact Real.cos_pi_sub α
  have hsin_β : Real.sin β = Real.sin α := by dsimp [β]; exact Real.sin_pi_sub α
  obtain ⟨ρ_ε, ρ_w, M_rem, hρε_pos, hρw_pos, hMrem_nn, _, h1d_β⟩ := isingDisp_Q1_angle_taylor_bound hβ
  set C_R : ℝ := (p : ℝ) * M_rem
  have hCR_nn : 0 ≤ C_R := mul_nonneg (Nat.cast_nonneg p) hMrem_nn
  set d_im : ℝ := Real.cos α / Real.sin α
  have hd_im_neg : d_im < 0 := div_neg_of_neg_of_pos hcos_neg hsin_pos
  set c_L : ℝ := min (2 * (p : ℝ)) |d_im| / 2
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hcL_pos : 0 < c_L := div_pos (lt_min (by positivity) (abs_pos.mpr hd_im_neg.ne)) two_pos
  set ε₀ : ℝ := min (ρ_ε / 2) (c_L / (8 * (C_R + 1)))
  set r₁ : ℝ := min (ρ_w / 2) (c_L / (8 * (C_R + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hρε_pos) (by positivity)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hρw_pos) (by positivity)
  have hω_le1 : ∀ (ω : ZeroSumSphere p) (k : Fin p), |ω.1.1 k| ≤ 1 := fun ω k => by
    calc |ω.1.1.ofLp k| = ‖ω.1.1.ofLp k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ω.1.1‖ := PiLp.norm_apply_le _ k
      _ = ‖ω.1‖ := rfl
      _ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hR_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
      ‖isingMorseRemQ2 p j ε r ω‖ ≤ C_R * (ε ^ 2 + ε * r + r ^ 3) := by
    intro ε hε r hr ω
    have hsum_ω : ∑ k : Fin p, (ω.1.1 k : ℂ) = 0 := by
      have h0 : ∑ k : Fin p, ω.1.1.ofLp k = 0 := (mem_zeroSumSubspace_iff p ω.1.1).mp ω.1.2
      exact_mod_cast h0
    have hsum_ω2 : ∑ k : Fin p, (ω.1.1 k : ℂ) ^ 2 = 1 := by
      have h1 : ∑ k : Fin p, (ω.1.1 k) ^ 2 = 1 := by
        have hn : ‖ω.1.1‖ ^ 2 = 1 := by
          have : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
          change ‖ω.1‖ ^ 2 = 1; rw [this, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hn
        exact (Finset.sum_congr rfl fun k _ =>
          show (ω.1.1.ofLp k) ^ 2 = ‖ω.1.1.ofLp k‖ ^ 2 by rw [Real.norm_eq_abs, sq_abs]).trans hn
      exact_mod_cast h1
    have hrew : isingMorseRemQ2 p j ε r ω =
        ∑ k : Fin p,
          (isingDispQ2 (((1 - ε : ℝ) : ℂ) * ζ₂) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ)) -
            (-Complex.I * (α : ℂ) + 2 * (ε : ℂ) + Complex.I * ((r * ω.1.1 k : ℝ) : ℂ) +
              D * ((r * ω.1.1 k : ℝ) : ℂ) ^ 2)) := by
      unfold isingMorseRemQ2 isingMorseDenomQ2 isingMorseDenomCQ2
      dsimp only
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_mul, mul_pow,
        ← Finset.mul_sum, hsum_ω, hsum_ω2, mul_zero, mul_one, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    rw [hrew]
    calc ‖∑ k : Fin p, _‖
        ≤ ∑ k : Fin p, ‖isingDispQ2 (((1 - ε : ℝ) : ℂ) * ζ₂) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ)) -
            (-Complex.I * (α : ℂ) + 2 * (ε : ℂ) + Complex.I * ((r * ω.1.1 k : ℝ) : ℂ) +
              D * ((r * ω.1.1 k : ℝ) : ℂ) ^ 2)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin p, (M_rem * (ε ^ 2 + ε * r + r ^ 3)) := Finset.sum_le_sum fun k _ => ?_
      _ = C_R * (ε ^ 2 + ε * r + r ^ 3) := by simp [C_R]; ring
    set tk : ℝ := r * ω.1.1 k
    have htk_le : |tk| ≤ r := by
      dsimp [tk]; rw [abs_mul, abs_of_nonneg hr.1]
      exact mul_le_of_le_one_right hr.1 (hω_le1 ω k)
    have hconj_eq :
        isingDispQ2 (((1 - ε : ℝ) : ℂ) * ζ₂) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ)) -
          (-Complex.I * (α : ℂ) + 2 * (ε : ℂ) + Complex.I * (tk : ℂ) + D * (tk : ℂ) ^ 2) =
        starRingEnd ℂ (isingDispRay ζ₁ (ε : ℂ) ((β : ℂ) + ((-tk : ℝ) : ℂ)) -
          (-Complex.I * (β : ℂ) + 2 * (ε : ℂ) + Complex.I * ((-tk : ℝ) : ℂ) + D₁ * ((-tk : ℝ) : ℂ) ^ 2)) := by
      have hid : isingDispQ2 ((1 - (ε : ℂ)) * ζ₂) ((α : ℂ) + (tk : ℂ)) =
          starRingEnd ℂ (isingDispRay ζ₁ (starRingEnd ℂ (ε : ℂ)) ((β : ℂ) - starRingEnd ℂ (tk : ℂ))) -
            Complex.I * (Real.pi : ℂ) :=
        (isingDispQ2_ray_conj_identity α (ε : ℂ) (tk : ℂ)).2.2.2
      have h1 : (((1 - ε : ℝ) : ℂ) * ζ₂) = (1 - (ε : ℂ)) * ζ₂ := by push_cast; rfl
      have h2 : (r : ℂ) * (ω.1.1 k : ℂ) = (tk : ℂ) := by dsimp [tk]; push_cast; rfl
      have hsub_tk : (β : ℂ) - (tk : ℂ) = (β : ℂ) + ((-tk : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, hid, Complex.conj_ofReal, Complex.conj_ofReal, hsub_tk]
      have hD_conj : D = starRingEnd ℂ D₁ := by
        have hu_ne : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
        dsimp only [D, D₁]; rw [hcos_β, hsin_β]
        simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast; field_simp [hu_ne]
      rw [hD_conj]
      simp only [map_sub, map_add, map_mul, map_neg, map_pow, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      have hntk : ((-tk : ℝ) : ℂ) = -(tk : ℂ) := Complex.ofReal_neg tk
      have hβ_c : (β : ℂ) = (Real.pi : ℂ) - (α : ℂ) := by dsimp only [β]; push_cast; rfl
      rw [hntk, hβ_c]; ring
    rw [hconj_eq, Complex.norm_conj]
    have h1 := h1d_β ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ (-tk)
      (by rw [abs_neg]; exact htk_le.trans (hr.2.trans (min_le_left _ _)))
    rw [abs_neg] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hMrem_nn)
    have h3 : |tk| ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (abs_nonneg tk) htk_le 3
    have h2' : ε * |tk| ≤ ε * r := mul_le_mul_of_nonneg_left htk_le hε.1.le
    linarith only [h2', h3]
  have hL0_lb : ∀ ε : ℝ, 0 < ε → ∀ r : ℝ,
      c_L * (ε + r ^ 2) ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
    intro ε hε r
    have hD_eq : D = Complex.I * (d_im : ℂ) := by dsimp only [D, d_im]; push_cast; ring
    have hre : (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2).re = 2 * (p : ℝ) * ε := by
      rw [hD_eq]; simp [Complex.mul_re, Complex.mul_im, sq]
    have him : |(2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2).im| = |d_im| * r ^ 2 := by
      rw [hD_eq]; simp [Complex.mul_re, Complex.mul_im, sq, abs_mul]
    have h1 : 2 * (p : ℝ) * ε ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
      rw [← abs_of_pos (mul_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ)) hε), ← hre]
      exact Complex.abs_re_le_norm _
    have h2 : |d_im| * r ^ 2 ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
      rw [← him]; exact Complex.abs_im_le_norm _
    have hm1 : min (2 * (p : ℝ)) |d_im| ≤ 2 * (p : ℝ) := min_le_left _ _
    have hm2 : min (2 * (p : ℝ)) |d_im| ≤ |d_im| := min_le_right _ _
    dsimp only [c_L]; nlinarith only [h1, h2, hm1, hm2, hε, sq_nonneg r]
  have hL_lb : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
      (c_L / 2) * (ε + r ^ 2) ≤ ‖isingMorseDenomQ2 p j ε r ω‖ := by
    intro ε hε r hr ω
    have hdec : isingMorseDenomQ2 p j ε r ω =
        2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 + isingMorseRemQ2 p j ε r ω := by
      unfold isingMorseRemQ2; dsimp only; ring
    rw [hdec]
    have h0 := hL0_lb ε hε.1 r
    have hR := hR_bd ε hε r hr ω
    have hCR_ε : C_R * ε ≤ c_L / 8 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C_R + 1))).mp
        (hε.2.le.trans (min_le_right _ _))
      nlinarith only [hε.1, h1]
    have hCR_r : C_R * r ≤ c_L / 8 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C_R + 1))).mp
        (hr.2.trans (min_le_right _ _))
      nlinarith only [hr.1, h1]
    have hR_small : ‖isingMorseRemQ2 p j ε r ω‖ ≤ (c_L / 2) * (ε + r ^ 2) := by
      refine hR.trans ?_
      have h_e2 : C_R * ε ^ 2 ≤ (c_L / 8) * ε := by nlinarith only [hε.1, hCR_ε]
      have h_er : C_R * (ε * r) ≤ (c_L / 8) * ε := by nlinarith only [hε.1, hCR_r]
      have h_r3 : C_R * r ^ 3 ≤ (c_L / 8) * r ^ 2 := by nlinarith only [sq_nonneg r, hCR_r]
      nlinarith only [h_e2, h_er, h_r3, hε.1, sq_nonneg r, hcL_pos]
    have htri := norm_sub_le (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 + isingMorseRemQ2 p j ε r ω)
      (isingMorseRemQ2 p j ε r ω)
    rw [add_sub_cancel_right] at htri
    linarith only [h0, hR_small, htri]
  refine ⟨ε₀, r₁, C_R, hε₀_pos, hr₁_pos, hCR_nn, isingMorseAngularPrefactor_integrable p j,
    fun _ _ _ _ _ => by unfold isingMorseRemQ2; dsimp only; ring,
    hR_bd,
    fun ε hε r hr ω => norm_pos_iff.mp (lt_of_lt_of_le (by have := hε.1; positivity) (hL_lb ε hε r hr ω)),
    fun r_star hr_s => ⟨(c_L / 2) * r_star ^ 2, by have := hr_s.1; positivity, fun ε hε r hr ω => by
      have h1 : r_star ^ 2 ≤ ε + r ^ 2 := by
        have : r_star ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr_s.1.le hr.1 2
        linarith only [hε.1, this]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hL_lb ε hε r ⟨hr_s.1.le.trans hr.1, hr.2⟩ ω)⟩,
    fun ε hε => ?_⟩
  -- Model integrability on `ZeroSumSphere p × Ioc 0 r₁`: continuous on compact `ZeroSumSphere p × Icc 0 r₁`!
  have hc0_c : Continuous (isingMorseAngularPrefactor p j) := by
    unfold isingMorseAngularPrefactor
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    unfold vandermondeSq
    refine (continuous_finsetProd _ fun q' _ => ?_).pow 2
    have hc : ∀ k : Fin p, Continuous (fun ω : ZeroSumSphere p => ω.1.1.ofLp k) := fun k =>
      (PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) k).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact (hc q'.2).sub (hc q'.1)
  have hmod_c : ContinuousOn (Function.uncurry fun (ω : ZeroSumSphere p) (r : ℝ) =>
      ((-2 * (p : ℂ)) ^ ((p ^ 2 - 3) / 2 + 1) * (((p ^ 2 - 3) / 2 + 1).factorial : ℂ)) *
        (isingMorseAngularPrefactor p j ω * (r : ℂ) ^ (2 * ((p ^ 2 - 3) / 2) + 1) /
          (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ ((p ^ 2 - 3) / 2 + 2)))
      (Set.univ ×ˢ Icc (0 : ℝ) r₁) := by
    refine continuousOn_const.mul (ContinuousOn.div
      ((hc0_c.comp continuous_fst).continuousOn.mul
        ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.pow _))
      ((continuousOn_const.add (continuousOn_const.mul
        ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.pow 2))).pow _)
      fun pr _ => pow_ne_zero _ (norm_pos_iff.mp ?_))
    exact lt_of_lt_of_le (mul_pos hcL_pos (add_pos_of_pos_of_nonneg hε.1 (sq_nonneg pr.2)))
      (hL0_lb ε hε.1 pr.2)
  have hcompact : IsCompact ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) :=
    (isCompact_zeroSumSphere_local p).prod isCompact_Icc
  have _ : IsFiniteMeasure ((zeroSumSphereMeasure p).prod ((volume : Measure ℝ).restrict (Ioc 0 r₁))) := by
    refine ⟨?_⟩
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
  obtain ⟨M_m, hM_m⟩ := hcompact.exists_bound_of_continuousOn hmod_c
  have hmeas : MeasurableSet ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Ioc (0 : ℝ) r₁) :=
    MeasurableSet.univ.prod measurableSet_Ioc
  have hae : ∀ᵐ pr ∂((zeroSumSphereMeasure p).prod ((volume : Measure ℝ).restrict (Ioc 0 r₁))),
      pr ∈ (Set.univ : Set (ZeroSumSphere p)) ×ˢ Ioc (0 : ℝ) r₁ := by
    rw [← Measure.restrict_univ (μ := zeroSumSphereMeasure p), Measure.prod_restrict]
    exact ae_restrict_mem hmeas
  refine (integrable_const (max M_m 0)).mono' ?_ ?_
  · rw [← Measure.restrict_univ (μ := zeroSumSphereMeasure p), Measure.prod_restrict]
    exact (hmod_c.mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)).aestronglyMeasurable hmeas
  · filter_upwards [hae] with pr hpr
    exact (hM_m pr ⟨trivial, Ioc_subset_Icc_self hpr.2⟩).trans (le_max_left _ _)

/-- **Q2 Saddle Distance Equivalence (`saddleDistSq_near_saddle_Q2`):** -/
lemma saddleDistSq_near_saddle_Q2 {p : ℕ} (hp1 : 1 ≤ p) (j : ℤ)
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let w_star : Fin (p - 1) → ℝ := fun _ => α
    ∃ ρ_max > 0, ∀ w ∈ angleCube (p - 1), saddleDistSq p α w ≤ ρ_max →
      let t := liftToZeroSum p hp1 (w - w_star)
      (∀ k : Fin p, |t.1.ofLp k| ≤ 1 / 2) ∧
      (1 / 2) * ‖t‖ ^ 2 ≤ saddleDistSq p α w ∧
      saddleDistSq p α w ≤ ‖t‖ ^ 2 := by
  intro α w_star
  set δ_ang : ℝ := min (1 / 2) (min ((α - Real.pi / 2) / 2) ((Real.pi - α) / 2))
  have hδ_pos : 0 < δ_ang :=
    lt_min (by norm_num) (lt_min (half_pos (sub_pos.mpr hα.1)) (half_pos (sub_pos.mpr hα.2)))
  have hδ_lt_pi_sub : δ_ang < Real.pi - α :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (sub_pos.mpr hα.2))
  have hδ_lt_pi2 : δ_ang < Real.pi / 2 := hδ_lt_pi_sub.trans (by linarith [hα.1])
  have hδ_lt_1 : δ_ang < 1 := (min_le_left _ _).trans_lt (by norm_num)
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
      set u : ℝ := w a - α + 2 * Real.pi
      have hu_ge : Real.pi - α ≤ u := by dsimp [u]; linarith [hwa_Icc.1]
      have hu_lt_pi : u < Real.pi := by dsimp [u]; linarith
      have hδ_lt_u : δ_ang < u := hδ_lt_pi_sub.trans_le hu_ge
      have hcos_lt : Real.cos u < Real.cos δ_ang :=
        Real.strictAntiOn_cos ⟨hδ_pos.le, by linarith [hδ_lt_pi2, Real.pi_pos]⟩
          ⟨by linarith [hδ_pos, hδ_lt_u], hu_lt_pi.le⟩ hδ_lt_u
      rw [show Real.cos u = Real.cos (w a - α) from Real.cos_add_two_pi (w a - α)] at hcos_lt
      linarith
    have hle_pi : w a - α ≤ Real.pi := by linarith [hwa_Icc.2, hα.1, Real.pi_pos]
    have habs_le_δ : |w a - α| ≤ δ_ang := by
      by_contra hgt; push Not at hgt
      have h1 := Real.strictAntiOn_cos
        ⟨hδ_pos.le, by linarith [hδ_lt_pi2, Real.pi_pos]⟩
        ⟨abs_nonneg _, abs_le.mpr ⟨hge_neg_pi, hle_pi⟩⟩ hgt
      rw [Real.cos_abs] at h1; linarith
    have h1 : (w a - α) ^ 2 / 2 ≤ 2 * (1 - Real.cos (w a - α)) :=
      (two_mul_one_sub_cos_bounds (habs_le_δ.trans hδ_lt_1.le)).1
    have h2 : (w a - α) ^ 2 ≤ (1 / (2 * (p : ℝ))) ^ 2 := by
      have hle := hta.trans (min_le_left _ _)
      have h8 : 2 * (1 / (8 * (p : ℝ) ^ 2)) = (1 / (2 * (p : ℝ))) ^ 2 := by ring
      linarith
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

/-- Q2 prime-sector cutoff torus homotopy `Φ^{Q2}_t(w) = w - i t δ χ(w) B(liftTorusQ2 p w)` on `𝕋^{p-1}`:
smooth, `2π`-equivariant, odd (`Φ_t(-w) = -Φ_t(w)`), tangent to the zero-sum hyperplane,
equal to `ofReal` on an open neighborhood of both physical saddles `S_+ ∪ S_-`, and equal to
`isingTorusHomotopyQ2 p q₁ t δ` outside `{ρ_+ < ρ₂} ∪ {ρ_- < ρ₂}`! -/
@[expose] noncomputable def primeTorusHomotopyQ2 (p : ℕ) (q₁ α ρ₁ ρ₂ t δ : ℝ)
    (w : Fin (p - 1) → ℝ) : Fin (p - 1) → ℂ := fun a =>
  (w a : ℂ) - Complex.I * ((t * δ * saddleCutoff p α ρ₁ ρ₂ w : ℝ) : ℂ) *
    (torusDisplacementB p (isingAuxG q₁) (liftTorusQ2 p w) ⟨a.val, by omega⟩ : ℂ)

lemma primeTorusHomotopyQ2_eq_unscaled (p : ℕ) (q₁ α ρ₁ ρ₂ t δ : ℝ) (w : Fin (p - 1) → ℝ) :
    primeTorusHomotopyQ2 p q₁ α ρ₁ ρ₂ t δ w =
      isingTorusHomotopyQ2 p q₁ 1 (t * δ * saddleCutoff p α ρ₁ ρ₂ w) w := by
  ext a; simp [primeTorusHomotopyQ2, isingTorusHomotopyQ2]

lemma primeTorusHomotopyQ2_eq_of_cutoff_one (p : ℕ) (q₁ α ρ₁ ρ₂ t δ : ℝ) {w : Fin (p - 1) → ℝ}
    (hχ : saddleCutoff p α ρ₁ ρ₂ w = 1) :
    primeTorusHomotopyQ2 p q₁ α ρ₁ ρ₂ t δ w = isingTorusHomotopyQ2 p q₁ t δ w := by
  ext a; simp [primeTorusHomotopyQ2, isingTorusHomotopyQ2, hχ]

lemma primeTorusHomotopyQ2_zero (p : ℕ) (q₁ α ρ₁ ρ₂ δ : ℝ) (w : Fin (p - 1) → ℝ) :
    primeTorusHomotopyQ2 p q₁ α ρ₁ ρ₂ 0 δ w = fun a => (w a : ℂ) := by
  ext a; simp [primeTorusHomotopyQ2]

lemma primeTorusHomotopyQ2_shift {p : ℕ} (hp : 1 ≤ p) (q₁ α ρ₁ ρ₂ t δ : ℝ)
    (w : Fin (p - 1) → ℝ) (i : Fin (p - 1)) :
    primeTorusHomotopyQ2 p q₁ α ρ₁ ρ₂ t δ (Function.update w i (w i + 2 * Real.pi)) =
      Function.update (primeTorusHomotopyQ2 p q₁ α ρ₁ ρ₂ t δ w) i
        (primeTorusHomotopyQ2 p q₁ α ρ₁ ρ₂ t δ w i + (2 * Real.pi : ℂ)) := by
  rw [primeTorusHomotopyQ2_eq_unscaled, primeTorusHomotopyQ2_eq_unscaled, saddleCutoff_periodic]
  exact isingTorusHomotopyQ2_shift hp q₁ 1 (t * δ * saddleCutoff p α ρ₁ ρ₂ w) w i

lemma primeTorusHomotopyQ2_contDiff {p : ℕ} (_hp : 1 ≤ p) {q₁ : ℝ} (hq : |q₁| < 1)
    (α ρ₁ ρ₂ δ : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (fun t => primeTorusHomotopyQ2 p q₁ α ρ₁ ρ₂ t δ)) := by
  rw [contDiff_pi]
  intro a
  have hlift_c : ∀ k : Fin p, ContDiff ℝ ⊤ (fun v : Fin (p - 1) → ℝ => liftTorusQ2 p v k) := by
    intro k; unfold liftTorusQ2 liftTorus; split_ifs with h
    · exact (contDiff_apply ℝ (fun _ : Fin (p - 1) => ℝ) (⟨k.val, h⟩ : Fin (p - 1))).add contDiff_const
    · exact (ContDiff.sum fun c _ => contDiff_apply ℝ (fun _ : Fin (p - 1) => ℝ) c).neg.add contDiff_const
  have hB_c : ContDiff ℝ ⊤ (fun v : Fin (p - 1) → ℝ =>
      torusDisplacementB p (isingAuxG q₁) (liftTorusQ2 p v) ⟨a.val, by omega⟩) := by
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
      (torusDisplacementB p (isingAuxG q₁) (liftTorusQ2 p pr.2) ⟨a.val, by omega⟩ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hB_c.comp contDiff_snd)
  exact ((h1.of_le le_top).sub (((contDiff_const.of_le le_top).mul h2).mul (h3.of_le le_top))).of_le
    (by simp)

lemma primeTorusHomotopyQ2_neg {p : ℕ} (q₁ α ρ₁ ρ₂ t δ : ℝ) (w : Fin (p - 1) → ℝ) :
    primeTorusHomotopyQ2 p q₁ α ρ₁ ρ₂ t δ (-w) = -primeTorusHomotopyQ2 p q₁ α ρ₁ ρ₂ t δ w := by
  have hg_neg : ∀ k : Fin p, isingAuxG q₁ (liftTorusQ2 p (-w) k) = -isingAuxG q₁ (liftTorusQ2 p w k) := by
    intro k
    have hlift : liftTorusQ2 p (-w) k = -liftTorusQ2 p w k + 2 * Real.pi := by
      unfold liftTorusQ2 liftTorus; split_ifs
      · simp; ring
      · simp [Finset.sum_neg_distrib]; ring
    rw [hlift, isingAuxG_periodic, isingAuxG_neg]
  have hB : ∀ k : Fin p,
      torusDisplacementB p (isingAuxG q₁) (liftTorusQ2 p (-w)) k =
        -torusDisplacementB p (isingAuxG q₁) (liftTorusQ2 p w) k := fun k => by
    unfold torusDisplacementB
    simp_rw [hg_neg, Finset.sum_neg_distrib]; ring
  ext a
  simp only [primeTorusHomotopyQ2, Pi.neg_apply, saddleCutoff_neg, hB, Complex.ofReal_neg]
  ring

/-- **Q2 Region 4a (Non-Saddle Equal-Angle Tube at `n = p`):** -/
private lemma prime_region4a_Q2_nonsaddle_tube {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (j : ℤ) (_hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi)
    {c_star ρ₂ : ℝ} (_hc_star_pos : 0 < c_star) (hρ₂_pos : 0 < ρ₂)
    (hgbar_bd : ∀ w ∈ angleCube (p - 1),
      |(∑ k : Fin p, isingAuxG (-2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1)
        (liftTorusQ2 p w k)) / (p : ℝ)| ≤ 1 - c_star) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let q₁ : ℝ := -2 * Real.cos α - 1
    ∃ (O_eq_ns : Set (Fin (p - 1) → ℝ)) (r_eq : ℝ),
      IsOpen O_eq_ns ∧ 0 < r_eq ∧
      (∀ w ∈ angleCube (p - 1),
        (∀ k : Fin p, q₁ ≤ Real.cos (liftTorusQ2 p w k)) →
        (∀ i k : Fin p, Real.cos (liftTorusQ2 p w i) = Real.cos (liftTorusQ2 p w k) ∧
          Real.sin (liftTorusQ2 p w i) = Real.sin (liftTorusQ2 p w k)) →
        ρ₂ ≤ saddleDistSq p α w → ρ₂ ≤ saddleDistSq p (-α) w → w ∈ O_eq_ns) ∧
      (∀ s ∈ Metric.ball ζ r_eq, ∀ τ : ℝ, 0 ≤ τ → τ < r_eq → ∀ w ∈ O_eq_ns,
        (∀ k : Fin p, s + s⁻¹ - Complex.cos (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k) ∈
          isingSlitDomainQ2) ∧
        Complex.sinh ((∑ k : Fin p,
          isingDispQ2 s (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k)) / 2) ≠ 0) := by
  intro α ζ q₁
  set C₁0 : ℝ := -2 * Real.cos α
  have hp_pos : 0 < p := hp.pos
  have hp1 : 1 ≤ p := hp_pos
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hcos_neg : Real.cos α < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα.1 (hα.2.trans (by linarith [Real.pi_pos]))
  have hcos_gt_neg1 : -1 < Real.cos α := by
    have h1 := Real.strictAntiOn_cos ⟨by linarith [hα.1, Real.pi_pos], hα.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hα.2
    simpa [Real.cos_pi] using h1
  have hq : |q₁| < 1 := abs_lt.mpr ⟨by dsimp [q₁]; linarith, by dsimp [q₁]; linarith⟩
  have hq_lo : -1 < q₁ := (abs_lt.mp hq).1
  have hq_hi : q₁ < 1 := (abs_lt.mp hq).2
  have hζ_eq : ζ = Complex.exp ((α : ℂ) * Complex.I) := by dsimp only [ζ]; congr 1; ring
  have hζ_ne0 : ζ ≠ 0 := by rw [hζ_eq]; exact Complex.exp_ne_zero _
  have hζ_sum : ζ + ζ⁻¹ = ((-C₁0 : ℝ) : ℂ) := by
    rw [hζ_eq, ← Complex.exp_neg, show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    dsimp [C₁0]; push_cast; ring
  have hlift_cont : ∀ k : Fin p, Continuous (fun w : Fin (p - 1) → ℝ => liftTorusQ2 p w k) := by
    intro k; unfold liftTorusQ2 liftTorus; split_ifs with h
    · exact (continuous_apply (⟨k.val, h⟩ : Fin (p - 1))).add continuous_const
    · exact ((continuous_finsetSum _ fun a _ => continuous_apply a).neg).add continuous_const
  have hliftC_cont : ∀ k : Fin p, Continuous (fun z : Fin (p - 1) → ℂ => liftTorusC p z k) := by
    intro k; unfold liftTorusC; split_ifs with h
    · exact continuous_apply (⟨k.val, h⟩ : Fin (p - 1))
    · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
  let E_eq_ns : Set (Fin (p - 1) → ℝ) :=
    {w ∈ angleCube (p - 1) |
      (∀ k : Fin p, q₁ ≤ Real.cos (liftTorusQ2 p w k)) ∧
      (∀ i k : Fin p, Real.cos (liftTorusQ2 p w i) = Real.cos (liftTorusQ2 p w k) ∧
        Real.sin (liftTorusQ2 p w i) = Real.sin (liftTorusQ2 p w k)) ∧
      ρ₂ ≤ saddleDistSq p α w ∧ ρ₂ ≤ saddleDistSq p (-α) w}
  have hE_comp : IsCompact E_eq_ns := by
    have hcl1 : IsClosed {w : Fin (p - 1) → ℝ | ∀ k : Fin p, q₁ ≤ Real.cos (liftTorusQ2 p w k)} := by
      have : {w : Fin (p - 1) → ℝ | ∀ k : Fin p, q₁ ≤ Real.cos (liftTorusQ2 p w k)} =
          ⋂ k : Fin p, {w | q₁ ≤ Real.cos (liftTorusQ2 p w k)} := by ext w; simp
      rw [this]
      exact isClosed_iInter fun k =>
        isClosed_le continuous_const (Real.continuous_cos.comp (hlift_cont k))
    have hcl2 : IsClosed {w : Fin (p - 1) → ℝ |
        ∀ i k : Fin p, Real.cos (liftTorusQ2 p w i) = Real.cos (liftTorusQ2 p w k) ∧
          Real.sin (liftTorusQ2 p w i) = Real.sin (liftTorusQ2 p w k)} := by
      have : {w : Fin (p - 1) → ℝ |
          ∀ i k : Fin p, Real.cos (liftTorusQ2 p w i) = Real.cos (liftTorusQ2 p w k) ∧
            Real.sin (liftTorusQ2 p w i) = Real.sin (liftTorusQ2 p w k)} =
          ⋂ i : Fin p, ⋂ k : Fin p,
            ({w | Real.cos (liftTorusQ2 p w i) = Real.cos (liftTorusQ2 p w k)} ∩
              {w | Real.sin (liftTorusQ2 p w i) = Real.sin (liftTorusQ2 p w k)}) := by ext w; simp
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
        ({w : Fin (p - 1) → ℝ | ∀ k : Fin p, q₁ ≤ Real.cos (liftTorusQ2 p w k)} ∩
          {w : Fin (p - 1) → ℝ |
            ∀ i k : Fin p, Real.cos (liftTorusQ2 p w i) = Real.cos (liftTorusQ2 p w k) ∧
              Real.sin (liftTorusQ2 p w i) = Real.sin (liftTorusQ2 p w k)} ∩
          {w : Fin (p - 1) → ℝ | ρ₂ ≤ saddleDistSq p α w ∧ ρ₂ ≤ saddleDistSq p (-α) w}) := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E_eq_ns]; tauto
    rw [hE_eq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ((hcl1.inter hcl2).inter hcl3)
  let W_good : Set ((ℂ × ℝ) × (Fin (p - 1) → ℝ)) :=
    {pr | pr.1.1 ≠ 0 ∧
      (∀ k : Fin p, pr.1.1 + pr.1.1⁻¹ -
        Complex.cos (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 pr.1.2 pr.2) k) ∈ isingSlitDomainQ2) ∧
      Complex.sinh ((∑ k : Fin p,
        isingDispQ2 pr.1.1 (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 pr.1.2 pr.2) k)) / 2) ≠ 0}
  have hΦ_joint_cont : Continuous (fun pr : (ℂ × ℝ) × (Fin (p - 1) → ℝ) =>
      isingTorusHomotopyQ2 p q₁ 1 pr.1.2 pr.2) := by
    have h_eq : (fun pr : (ℂ × ℝ) × (Fin (p - 1) → ℝ) => isingTorusHomotopyQ2 p q₁ 1 pr.1.2 pr.2) =
        fun pr => isingTorusHomotopyQ2 p q₁ pr.1.2 1 pr.2 := by
      ext pr a; simp [isingTorusHomotopyQ2]
    rw [h_eq]
    exact (isingTorusHomotopyQ2_contDiff hp1 hq 1).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hW_good_open : IsOpen W_good := by
    let S0 : Set ((ℂ × ℝ) × (Fin (p - 1) → ℝ)) := {pr | pr.1.1 ≠ 0}
    have hS0 : IsOpen S0 := isOpen_ne.preimage (continuous_fst.comp continuous_fst)
    have hσ_cont : ContinuousOn (fun pr : (ℂ × ℝ) × (Fin (p - 1) → ℝ) => pr.1.1 + pr.1.1⁻¹) S0 :=
      (continuous_fst.comp continuous_fst).continuousOn.add
        ((continuous_fst.comp continuous_fst).continuousOn.inv₀ fun _ hpr => hpr)
    let S1 : Set ((ℂ × ℝ) × (Fin (p - 1) → ℝ)) :=
      S0 ∩ {pr | ∀ k : Fin p, pr.1.1 + pr.1.1⁻¹ -
        Complex.cos (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 pr.1.2 pr.2) k) ∈ isingSlitDomainQ2}
    have hS1 : IsOpen S1 := by
      have heq : S1 = ⋂ k : Fin p, (S0 ∩ (fun pr : (ℂ × ℝ) × (Fin (p - 1) → ℝ) =>
          pr.1.1 + pr.1.1⁻¹ - Complex.cos (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 pr.1.2 pr.2) k)) ⁻¹'
          isingSlitDomainQ2) := by
        ext pr; simp [S1]
        constructor
        · rintro ⟨h0, hk⟩ k; exact ⟨h0, hk k⟩
        · intro h; exact ⟨(h ⟨0, hp_pos⟩).1, fun k => (h k).2⟩
      rw [heq]
      exact isOpen_iInter_of_finite fun k =>
        (hσ_cont.sub (Complex.continuous_cos.comp ((hliftC_cont k).comp hΦ_joint_cont)).continuousOn).isOpen_inter_preimage
          hS0 isingSlitDomainQ2_isOpen
    have hsinh_cont : ContinuousOn (fun pr : (ℂ × ℝ) × (Fin (p - 1) → ℝ) =>
        Complex.sinh ((∑ k : Fin p,
          isingDispQ2 pr.1.1 (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 pr.1.2 pr.2) k)) / 2)) S1 :=
      Complex.continuous_sinh.comp_continuousOn
        ((continuousOn_finsetSum _ fun k _ =>
          differentiableOn_isingGammaQ2.continuousOn.comp
            ((hσ_cont.mono fun _ (hpr : _ ∈ S1) => hpr.1).sub
              (Complex.continuous_cos.comp ((hliftC_cont k).comp hΦ_joint_cont)).continuousOn)
            fun pr (hpr : pr ∈ S1) => hpr.2 k).div_const (2 : ℂ))
    have hW_eq : W_good = S1 ∩ (fun pr : (ℂ × ℝ) × (Fin (p - 1) → ℝ) =>
        Complex.sinh ((∑ k : Fin p,
          isingDispQ2 pr.1.1 (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 pr.1.2 pr.2) k)) / 2)) ⁻¹' {z | z ≠ 0} := by
      ext pr; simp [W_good, S1, S0, and_assoc]
    rw [hW_eq]
    exact hsinh_cont.isOpen_inter_preimage hS1 isOpen_ne
  have hE_in_W : ∀ w ∈ E_eq_ns, ((ζ, (0 : ℝ)), w) ∈ W_good := by
    intro w hw
    have hw_cube : w ∈ angleCube (p - 1) := hw.1
    have hcos_ge : ∀ k : Fin p, q₁ ≤ Real.cos (liftTorusQ2 p w k) := hw.2.1
    have hall_cs : ∀ i k : Fin p, Real.cos (liftTorusQ2 p w i) = Real.cos (liftTorusQ2 p w k) ∧
        Real.sin (liftTorusQ2 p w i) = Real.sin (liftTorusQ2 p w k) := hw.2.2.1
    have hdist_pos : ρ₂ ≤ saddleDistSq p α w := hw.2.2.2.1
    have hdist_neg : ρ₂ ≤ saddleDistSq p (-α) w := hw.2.2.2.2
    have hcos_gt : ∀ k : Fin p, q₁ < Real.cos (liftTorusQ2 p w k) := by
      intro k; refine lt_of_le_of_ne (hcos_ge k) fun heq => ?_
      have hg_all : ∀ i : Fin p, isingAuxG q₁ (liftTorusQ2 p w i) = isingAuxG q₁ (liftTorusQ2 p w k) := fun i => by
        unfold isingAuxG; rw [(hall_cs i k).1, (hall_cs i k).2]
      have hg_sq1 : isingAuxG q₁ (liftTorusQ2 p w k) ^ 2 = 1 := by
        have h1q : 0 < 1 - q₁ ^ 2 := by nlinarith [hq_lo, hq_hi]
        have hden : 0 < 1 - q₁ * Real.cos (liftTorusQ2 p w k) := one_sub_q_cos_pos hq _
        unfold isingAuxG; rw [div_pow, mul_pow, Real.sq_sqrt h1q.le]
        have hsc : Real.sin (liftTorusQ2 p w k) ^ 2 = 1 - Real.cos (liftTorusQ2 p w k) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (liftTorusQ2 p w k)]
        rw [hsc, ← heq]; field_simp [hden.ne']
      have habs1 : |isingAuxG q₁ (liftTorusQ2 p w k)| = 1 := by
        have : |isingAuxG q₁ (liftTorusQ2 p w k)| ^ 2 = 1 := by rw [sq_abs, hg_sq1]
        nlinarith [abs_nonneg (isingAuxG q₁ (liftTorusQ2 p w k))]
      have hmean : |(∑ i : Fin p, isingAuxG q₁ (liftTorusQ2 p w i)) / (p : ℝ)| = 1 := by
        simp_rw [hg_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hp_r_pos.ne']
        exact habs1
      linarith [hgbar_bd w hw_cube]
    have harg0 : ∀ k : Fin p,
        ζ + ζ⁻¹ - Complex.cos (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 0 w) k) =
          -(((C₁0 - Real.cos (liftTorusQ2 p w k) : ℝ) : ℂ)) := by
      intro k
      have h0k : liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 0 w) k = (liftTorus p w k : ℂ) := by
        rw [liftTorusC_isingTorusHomotopyQ2 hp1]; simp
      rw [h0k, hζ_sum, ← Complex.ofReal_cos]
      have hc : Real.cos (liftTorusQ2 p w k) = -Real.cos (liftTorus p w k) := by
        unfold liftTorusQ2; exact Real.cos_add_pi _
      rw [show Real.cos (liftTorus p w k) = -Real.cos (liftTorusQ2 p w k) by linarith]
      push_cast; ring
    have harg_Ioo : ∀ k : Fin p, -1 < C₁0 - Real.cos (liftTorusQ2 p w k) ∧
        C₁0 - Real.cos (liftTorusQ2 p w k) < 1 := fun k =>
      ⟨by linarith [Real.cos_le_one (liftTorusQ2 p w k), hq_lo],
       by have hq_def : q₁ = C₁0 - 1 := rfl; linarith [hcos_gt k]⟩
    have hslit : ∀ k : Fin p,
        ζ + ζ⁻¹ - Complex.cos (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 0 w) k) ∈ isingSlitDomainQ2 := by
      intro k
      rw [harg0 k]
      set r_k : ℝ := C₁0 - Real.cos (liftTorusQ2 p w k)
      have hconj_r : -(r_k : ℂ) = -starRingEnd ℂ (r_k : ℂ) := by simp
      rw [hconj_r, neg_conj_mem_isingSlitDomainQ2_iff]
      exact mem_isingSlitDomain_of_re_gt_neg_one
        (by rw [Complex.ofReal_re]; exact (harg_Ioo k).1)
        (Or.inr (by rw [Complex.ofReal_re]; exact (harg_Ioo k).2.ne))
    refine ⟨hζ_ne0, hslit, ?_⟩
    set k₀ : Fin p := ⟨0, hp_pos⟩
    set x₀ : ℝ := liftTorus p w k₀
    set φ : ℝ := Real.arccos (C₁0 - Real.cos (liftTorusQ2 p w k₀))
    have hdisp_eq : ∀ k : Fin p,
        isingDispQ2 ζ (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 0 w) k) =
          Complex.I * ((φ - Real.pi : ℝ) : ℂ) := by
      intro k
      unfold isingDispQ2
      rw [harg0 k]
      set r_k : ℝ := C₁0 - Real.cos (liftTorusQ2 p w k)
      have h1 : isingGammaQ2 (-(r_k : ℂ)) = starRingEnd ℂ (isingGamma (r_k : ℂ)) - Complex.I * (Real.pi : ℂ) := by
        unfold isingGammaQ2
        have hrr : -starRingEnd ℂ (-(r_k : ℂ)) = (r_k : ℂ) := by simp [map_neg]
        rw [hrr]
      rw [h1, isingGamma_of_real_Ioo (harg_Ioo k).1 (harg_Ioo k).2]
      rw [(hall_cs k k₀).1]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      dsimp only [φ]; push_cast; ring
    have hsum_eq : (∑ k : Fin p, isingDispQ2 ζ (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 0 w) k)) / 2 =
        (((p : ℝ) * (φ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I := by
      simp_rw [hdisp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum_eq, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    intro hzero
    have hsin0 : Real.sin ((p : ℝ) * (φ - Real.pi) / 2) = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right Complex.I_ne_zero)
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨m, hm⟩ := hsin0
    set ψ : ℝ := Real.pi - φ
    have hψ_eq : ψ = 2 * Real.pi * ((-m : ℤ) : ℝ) / (p : ℝ) := by
      rw [eq_div_iff hp_r_pos.ne']; dsimp [ψ]; push_cast; linarith
    have hall_cs_orig : ∀ i k : Fin p,
        Real.cos (liftTorus p w i) = Real.cos (liftTorus p w k) ∧
        Real.sin (liftTorus p w i) = Real.sin (liftTorus p w k) := by
      intro i k
      have hci := (hall_cs i k).1
      have hsi := (hall_cs i k).2
      unfold liftTorusQ2 at hci hsi
      rw [Real.cos_add_pi, Real.cos_add_pi] at hci
      rw [Real.sin_add_pi, Real.sin_add_pi] at hsi
      exact ⟨by linarith, by linarith⟩
    have hex_shift : ∀ k : Fin p, ∃ r : ℤ, liftTorus p w k = x₀ + 2 * Real.pi * (r : ℝ) := by
      intro k
      have hcos_eq := (hall_cs_orig k k₀).1
      have hsin_eq := (hall_cs_orig k k₀).2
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
    have hcoll : Real.cos x₀ + Real.cos ψ = 2 * Real.cos α := by
      dsimp only [ψ, φ]
      rw [Real.cos_pi_sub, Real.cos_arccos (harg_Ioo k₀).1.le (harg_Ioo k₀).2.le]
      have hcos_k0 : Real.cos (liftTorusQ2 p w k₀) = -Real.cos x₀ := by
        unfold liftTorusQ2; exact Real.cos_add_pi x₀
      rw [hcos_k0]; dsimp only [C₁0]; ring
    let xC : ℂ := Complex.exp (Complex.I * (x₀ : ℂ))
    let yC : ℂ := Complex.exp (Complex.I * (ψ : ℂ))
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
      rw [htrace α, htrace x₀, add_assoc, htrace ψ]
      have hC : ((Real.cos x₀ : ℂ) + (Real.cos ψ : ℂ)) = 2 * (Real.cos α : ℂ) := by exact_mod_cast hcoll
      linear_combination -2 * hC
    have htors := IsingTorsion.odd_nickel_torsion hp_odd hp_pos
      (hpow K x₀ hx0_eq) (hpow (-m) ψ hψ_eq) (hpow j α rfl) heqn
    have hcs_x : ∀ k : Fin p,
        (Real.cos x₀ = Real.cos α ∧ Real.sin x₀ = Real.sin α → Real.cos (liftTorus p w k - α) = 1) ∧
        (Real.cos x₀ = Real.cos α ∧ Real.sin x₀ = -Real.sin α → Real.cos (liftTorus p w k - (-α)) = 1) := by
      intro k
      constructor
      · rintro ⟨hc, hs⟩
        rw [Real.cos_sub, (hall_cs_orig k k₀).1, (hall_cs_orig k k₀).2, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
      · rintro ⟨hc, hs⟩
        rw [sub_neg_eq_add, Real.cos_add, (hall_cs_orig k k₀).1, (hall_cs_orig k k₀).2, hc, hs]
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

/-- **Q2 Region 4b (Physical Saddle Ball Coercivity + Cutoff Annulus Separation at `n = p`):**
Proved cleanly via the exact reflection to `β = π - α ∈ Ioo 0 (π / 2)`! -/
private lemma prime_region4b_Q2_saddle_ball {p : ℕ} (hp : Nat.Prime p) (_hp5 : 5 ≤ p) (j : ℤ)
    (_hj : ¬ ((p : ℤ) ∣ j)) (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi)
    {r_req : ℝ} (hr_req : 0 < r_req) :
    let hp1 : 1 ≤ p := by omega
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let q₁ : ℝ := -2 * Real.cos α - 1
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
            Complex.cos (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k) ∈ isingSlitDomainQ2) ∧
          Complex.sinh ((∑ k : Fin p,
            isingDispQ2 (((1 - ε : ℝ) : ℂ) * ζ)
              (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k)) / 2) ≠ 0) ∧
      (∀ w ∈ angleCube (p - 1), saddleDistSq p α w ≤ ρ₂ →
        r₁ ≤ ‖liftToZeroSum p hp1 (w - w_star)‖ →
        ∀ τ ∈ Icc (0 : ℝ) δ_max,
          (∀ k : Fin p, ζ + ζ⁻¹ -
            Complex.cos (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k) ∈ isingSlitDomainQ2) ∧
          Complex.sinh ((∑ k : Fin p,
            isingDispQ2 ζ (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k)) / 2) ≠ 0) := by
  intro hp1 α ζ₂ q₁ w_star
  set β : ℝ := Real.pi - α
  have hβ : β ∈ Ioo 0 (Real.pi / 2) := ⟨by dsimp [β]; linarith [hα.2], by dsimp [β]; linarith [hα.1]⟩
  set ζ₁ : ℂ := Complex.exp (Complex.I * (β : ℂ))
  set C₁0 : ℝ := 2 * Real.cos β
  set c : ℝ := Real.cos β
  set u : ℝ := Real.sin β
  have hp_pos : 0 < p := hp.pos
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hβ.1, Real.pi_pos], hβ.2⟩
  have hu_pos : 0 < u := Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith only [hβ.2, Real.pi_pos])
  have hc_lt1 : c < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hβ.1.le, by linarith only [hβ.2, Real.pi_pos]⟩ hβ.1
    simpa [Real.cos_zero] using h
  have hcos_β_eq : Real.cos β = -Real.cos α := by dsimp [β]; exact Real.cos_pi_sub α
  have hq_eq : q₁ = 2 * Real.cos β - 1 := by dsimp [q₁]; rw [hcos_β_eq]; ring
  have hq : |q₁| < 1 := abs_lt.mpr ⟨by rw [hq_eq]; linarith only [hc_pos], by rw [hq_eq]; linarith only [hc_lt1]⟩
  have hq_lt_c : q₁ < c := by rw [hq_eq]; dsimp [c]; linarith only [hc_lt1]
  have hζ₁_eq : ζ₁ = Complex.exp ((β : ℂ) * Complex.I) := by dsimp only [ζ₁]; congr 1; ring
  have hζ₁_ne0 : ζ₁ ≠ 0 := by rw [hζ₁_eq]; exact Complex.exp_ne_zero _
  -- Step 1: Polydisk & 1D Taylor bound at `β ∈ Ioo 0 (π / 2)`!
  obtain ⟨ρ_ε, ρ_w, M_rem, hρε_pos, hρw_pos, hMrem_nn, hslit_poly, h1d_β⟩ :=
    isingDisp_Q1_angle_taylor_bound hβ
  set r_e : ℝ := ρ_ε / 2
  set r_w : ℝ := ρ_w / 2
  have hre_pos : 0 < r_e := half_pos hρε_pos
  have hrw_pos : 0 < r_w := half_pos hρw_pos
  set C_R : ℝ := (p : ℝ) * M_rem
  have hCR_nn : 0 ≤ C_R := mul_nonneg (Nat.cast_nonneg p) hMrem_nn
  -- Step 1b: Continuous `∂_ε γ` at `β` near `(0, 0)` equals `2` → `Re (∂_ε γ) > 1` on `ball (0, 0) r_de`!
  let dEpsG : ℂ × ℂ → ℂ := fun pr =>
    (-ζ₁ + ((1 - pr.1) ^ 2)⁻¹ * ζ₁⁻¹) / Complex.sinh (isingDispRay ζ₁ pr.1 ((β : ℂ) + pr.2))
  have hdEps_cont : ContinuousOn dEpsG (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by
    have hcl : ∀ {x : ℂ} {r : ℝ}, x ∈ Metric.closedBall (0 : ℂ) r → ‖x‖ ≤ r := fun h => by
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hdisp_c : ContinuousOn (fun pr : ℂ × ℂ => isingDispRay ζ₁ pr.1 ((β : ℂ) + pr.2))
        (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by
      refine differentiableOn_isingGamma.continuousOn.comp ?_
        fun pr (hpr : pr ∈ Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) =>
          (hslit_poly ((hcl hpr.1).trans (half_le_self hρε_pos.le))
            ((hcl hpr.2).trans (half_le_self hρw_pos.le))).2
      have h1 : ContinuousOn (fun pr : ℂ × ℂ => (1 - pr.1) * ζ₁)
          (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by fun_prop
      exact (h1.add (h1.inv₀ fun pr (hpr : pr ∈ Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) =>
        (hslit_poly ((hcl hpr.1).trans (half_le_self hρε_pos.le))
          ((hcl hpr.2).trans (half_le_self hρw_pos.le))).1)).sub
        (Complex.continuous_cos.comp (continuous_const.add continuous_snd)).continuousOn
    have hnum_c : ContinuousOn (fun pr : ℂ × ℂ => -ζ₁ + ((1 - pr.1) ^ 2)⁻¹ * ζ₁⁻¹)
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
    have hsix := isingDisp_saddle_six_derivatives hβ
    have hval0 : isingDispRay ζ₁ 0 (β : ℂ) = -Complex.I * (β : ℂ) := hsix.1
    have hsh0 : Complex.sinh (isingDispRay ζ₁ 0 ((β : ℂ) + 0)) = -Complex.I * (u : ℂ) := by
      rw [add_zero, hval0, show -Complex.I * (β : ℂ) = -((β : ℂ) * Complex.I) by ring,
        Complex.sinh_neg, Complex.sinh_mul_I, ← Complex.ofReal_sin]; ring
    have hdiff : -ζ₁ + ζ₁⁻¹ = -2 * Complex.I * (u : ℂ) := by
      rw [hζ₁_eq, ← Complex.exp_neg, show -((β : ℂ) * Complex.I) = ((-β : ℝ) : ℂ) * Complex.I by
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
  obtain ⟨r_de, hrde_pos, hrde_sub⟩ := Metric.mem_nhds_iff.mp
    ((Complex.continuous_re.continuousAt.comp hcont_at0).eventually (Ioi_mem_nhds hdEps_re_at0))
  -- Step 1c: Uniform bound `M_w` on `∂_w γ(0, β + z)` on `closedBall 0 r_w`!
  let dWG : ℂ → ℂ := fun z =>
    Complex.sin ((β : ℂ) + z) / Complex.sinh (isingDispRay ζ₁ 0 ((β : ℂ) + z))
  have hdW_cont : ContinuousOn dWG (Metric.closedBall (0 : ℂ) r_w) := by
    have hcl : ∀ {x : ℂ} {r : ℝ}, x ∈ Metric.closedBall (0 : ℂ) r → ‖x‖ ≤ r := fun h => by
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hdisp_c : ContinuousOn (fun z : ℂ => isingDispRay ζ₁ 0 ((β : ℂ) + z))
        (Metric.closedBall (0 : ℂ) r_w) :=
      differentiableOn_isingGamma.continuousOn.comp
        (continuousOn_const.sub (Complex.continuous_cos.comp (continuous_const.add continuous_id)).continuousOn)
        fun z (hz : z ∈ Metric.closedBall (0 : ℂ) r_w) =>
          (hslit_poly (by rw [norm_zero]; exact hρε_pos.le) ((hcl hz).trans (half_le_self hρw_pos.le))).2
    exact (Complex.continuous_sin.comp (continuous_const.add continuous_id)).continuousOn.div
      (Complex.continuous_sinh.comp_continuousOn hdisp_c)
      fun z (hz : z ∈ Metric.closedBall (0 : ℂ) r_w) =>
        sinh_isingGamma_ne_zero (hslit_poly (by rw [norm_zero]; exact hρε_pos.le)
          ((hcl hz).trans (half_le_self hρw_pos.le))).2
  obtain ⟨M_w_raw, hMw_raw⟩ := (isCompact_closedBall (0 : ℂ) r_w).exists_bound_of_continuousOn hdW_cont
  set M_w : ℝ := max M_w_raw 0
  have hMw_nn : 0 ≤ M_w := le_max_right _ _
  have hMw_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) r_w, ‖dWG z‖ ≤ M_w := fun z hz =>
    (hMw_raw z hz).trans (le_max_left _ _)
  -- Step 1d: Strict local monotonicity constants `g₀, v₀ > 0` at `β ∈ Ioo 0 (π / 2)`!
  have hg'_at_β : 0 < isingAuxGDeriv q₁ β := by
    unfold isingAuxGDeriv
    have h1q : 0 < 1 - q₁ ^ 2 := by nlinarith only [abs_lt.mp hq]
    have hden : 0 < 1 - q₁ * Real.cos β := one_sub_q_cos_pos hq β
    exact div_pos (mul_pos (Real.sqrt_pos.mpr h1q) (sub_pos.mpr hq_lt_c)) (sq_pos_of_pos hden)
  have hg'_cont : Continuous (isingAuxGDeriv q₁) := by
    unfold isingAuxGDeriv
    exact (continuous_const.mul (Real.continuous_cos.sub continuous_const)).div
      ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).pow 2)
      fun x => pow_ne_zero 2 (one_sub_q_cos_pos hq x).ne'
  set g₀ : ℝ := isingAuxGDeriv q₁ β / 2
  have hg₀_pos : 0 < g₀ := half_pos hg'_at_β
  obtain ⟨r_g, hrg_pos, hrg_sub⟩ := Metric.mem_nhds_iff.mp
    (hg'_cont.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hg'_at_β)))
  let V_fn : ℝ → ℝ := fun x => Real.sin x / Real.sqrt (1 - (C₁0 - Real.cos x) ^ 2)
  let V'_fn : ℝ → ℝ := fun x =>
    C₁0 * (1 - Real.cos x * (C₁0 - Real.cos x)) / (Real.sqrt (1 - (C₁0 - Real.cos x) ^ 2)) ^ 3
  have hV'_at_β : 0 < V'_fn β := by
    dsimp only [V'_fn]
    have h1 : C₁0 - Real.cos β = c := by dsimp [C₁0, c]; ring
    rw [h1]
    exact div_pos (mul_pos (by dsimp [C₁0]; linarith only [hc_pos]) (by nlinarith only [hc_pos, hc_lt1]))
      (pow_pos (Real.sqrt_pos.mpr (by nlinarith only [hc_pos, hc_lt1])) 3)
  set v₀ : ℝ := V'_fn β / 2
  have hv₀_pos : 0 < v₀ := half_pos hV'_at_β
  have hopen_band : IsOpen {x : ℝ | -1 < C₁0 - Real.cos x ∧ C₁0 - Real.cos x < 1 ∧ v₀ < V'_fn x} := by
    have h1 : IsOpen {x : ℝ | -1 < C₁0 - Real.cos x ∧ C₁0 - Real.cos x < 1} :=
      (isOpen_lt continuous_const (continuous_const.sub Real.continuous_cos)).inter
        (isOpen_lt (continuous_const.sub Real.continuous_cos) continuous_const)
    have hV'_cont : ContinuousOn V'_fn {x : ℝ | -1 < C₁0 - Real.cos x ∧ C₁0 - Real.cos x < 1} := by
      refine ContinuousOn.div ?_ ?_ fun x hx => pow_ne_zero 3 (Real.sqrt_pos.mpr (by nlinarith only [hx.1, hx.2])).ne'
      · exact (continuous_const.mul (continuous_const.sub
          (Real.continuous_cos.mul (continuous_const.sub Real.continuous_cos)))).continuousOn
      · exact (Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_const.sub Real.continuous_cos).pow 2))).continuousOn.pow 3
    have hband_eq : {x : ℝ | -1 < C₁0 - Real.cos x ∧ C₁0 - Real.cos x < 1 ∧ v₀ < V'_fn x} =
        {x : ℝ | -1 < C₁0 - Real.cos x ∧ C₁0 - Real.cos x < 1} ∩ V'_fn ⁻¹' Ioi v₀ := by
      ext x; simp [and_assoc]
    rw [hband_eq]
    exact hV'_cont.isOpen_inter_preimage h1 isOpen_Ioi
  have hβ_in_band : β ∈ {x : ℝ | -1 < C₁0 - Real.cos x ∧ C₁0 - Real.cos x < 1 ∧ v₀ < V'_fn x} := by
    have h1 : C₁0 - Real.cos β = c := by dsimp [C₁0, c]; ring
    exact ⟨by rw [h1]; linarith only [hc_pos], by rw [h1]; exact hc_lt1, half_lt_self hV'_at_β⟩
  obtain ⟨r_v, hrv_pos, hrv_sub⟩ := Metric.isOpen_iff.mp hopen_band β hβ_in_band
  -- Step 2: Choose opaque `r₂ > 0`!
  obtain ⟨ρ_max, hρmax_pos, hnear⟩ := saddleDistSq_near_saddle_Q2 hp1 j hα
  obtain ⟨r₂, hr₂_pos, hr₂_le_4req, hr₂_le_ρmax, hr₂_le_rw2, hr₂_le_rde2,
      hr₂_le_rg2, hr₂_le_rv2, hr₂_le_β2, hr₂_le_pi2β, hr₂_le_half, hr₂_le_pi, hr₂_le_CR,
      hr₂_le_sep⟩ :
      ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ 4 * r_req ∧ r₂ ≤ Real.sqrt (2 * ρ_max) ∧
        r₂ ≤ r_w / 2 ∧ r₂ ≤ r_de / 2 ∧ r₂ ≤ r_g / 2 ∧ r₂ ≤ r_v / 2 ∧
        r₂ ≤ β / 2 ∧ r₂ ≤ (Real.pi / 2 - β) / 2 ∧ r₂ ≤ 1 / 2 ∧
        r₂ ≤ Real.sqrt (Real.pi * u / (4 * c)) ∧ r₂ ≤ c / (4 * u * (C_R + 1)) ∧
        r₂ ≤ Real.sqrt (1 - Real.cos β) := by
    refine ⟨min (min (min (4 * r_req) (Real.sqrt (2 * ρ_max))) (min (r_w / 2) (r_de / 2)))
        (min (min (r_g / 2) (min (r_v / 2) (min (β / 2) ((Real.pi / 2 - β) / 2))))
          (min (min (1 / 2) (Real.sqrt (Real.pi * u / (4 * c))))
            (min (c / (4 * u * (C_R + 1))) (Real.sqrt (1 - Real.cos β))))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine lt_min (lt_min (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
        (lt_min (half_pos hrw_pos) (half_pos hrde_pos)))
        (lt_min (lt_min (half_pos hrg_pos)
          (lt_min (half_pos hrv_pos) (lt_min (half_pos hβ.1) (half_pos (sub_pos.mpr hβ.2)))))
        (lt_min (lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
          (lt_min (by positivity) (Real.sqrt_pos.mpr (by linarith only [hc_lt1])))))
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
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
  have hr₂_sep : r₂ ^ 2 ≤ 1 - Real.cos β := by
    calc r₂ ^ 2 ≤ (Real.sqrt (1 - Real.cos β)) ^ 2 := pow_le_pow_left₀ hr₂_pos.le hr₂_le_sep 2
      _ = 1 - Real.cos β := Real.sq_sqrt (by linarith only [hc_lt1])
  -- Step 3: Compact bounds on `[β - r₂, β + r₂]`!
  obtain ⟨Lg_raw, hLg_raw⟩ := (isCompact_Icc (a := β - r₂) (b := β + r₂)).exists_bound_of_continuousOn hg'_cont.continuousOn
  set L_g : ℝ := max Lg_raw 1
  have hLg_pos : 0 < L_g := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hIcc_in_band : ∀ x ∈ Icc (β - r₂) (β + r₂), -1 < C₁0 - Real.cos x ∧ C₁0 - Real.cos x < 1 ∧ v₀ < V'_fn x :=
    fun x hx => hrv_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hx.1, hr₂_le_rv2, hrv_pos], by linarith only [hx.2, hr₂_le_rv2, hrv_pos]⟩)
  have hIcc_in_rg : ∀ x ∈ Icc (β - r₂) (β + r₂), g₀ < isingAuxGDeriv q₁ x :=
    fun x hx => hrg_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hx.1, hr₂_le_rg2, hrg_pos], by linarith only [hx.2, hr₂_le_rg2, hrv_pos, hrg_pos]⟩)
  have hne_loc : (Icc (β - r₂) (β + r₂)).Nonempty := ⟨β, by linarith only [hr₂_pos], by linarith only [hr₂_pos]⟩
  obtain ⟨x_lo, hx_lo, hmin_loc⟩ := (isCompact_Icc (a := β - r₂) (b := β + r₂)).exists_isMinOn hne_loc
    (continuous_const.sub Real.continuous_cos).continuousOn
  obtain ⟨x_hi, hx_hi, hmax_loc⟩ := (isCompact_Icc (a := β - r₂) (b := β + r₂)).exists_isMaxOn hne_loc
    (continuous_const.sub Real.continuous_cos).continuousOn
  set a_loc : ℝ := (C₁0 - Real.cos x_lo - 1) / 2
  set b_loc : ℝ := (C₁0 - Real.cos x_hi + 1) / 2
  have ha_loc_gt : -1 < a_loc := by have h := (hIcc_in_band x_lo hx_lo).1; dsimp only [a_loc]; linarith only [h]
  have hb_loc_lt : b_loc < 1 := by have h := (hIcc_in_band x_hi hx_hi).2.1; dsimp only [b_loc]; linarith only [h]
  have hab_loc : a_loc ≤ b_loc := by
    have h : C₁0 - Real.cos x_lo ≤ C₁0 - Real.cos x_hi := hmin_loc hx_hi
    dsimp only [a_loc, b_loc]; linarith only [h]
  set margin_loc : ℝ := min ((C₁0 - Real.cos x_lo + 1) / 2) ((1 - (C₁0 - Real.cos x_hi)) / 2)
  have hmargin_pos : 0 < margin_loc :=
    lt_min (by linarith only [(hIcc_in_band x_lo hx_lo).1]) (by linarith only [(hIcc_in_band x_hi hx_hi).2.1])
  have hmargin_lo : ∀ x ∈ Icc (β - r₂) (β + r₂), a_loc + margin_loc ≤ C₁0 - Real.cos x := fun x hx => by
    have hmin : C₁0 - Real.cos x_lo ≤ C₁0 - Real.cos x := hmin_loc hx
    have hm : margin_loc ≤ (C₁0 - Real.cos x_lo + 1) / 2 := min_le_left _ _
    dsimp only [a_loc]; linarith only [hmin, hm]
  have hmargin_hi : ∀ x ∈ Icc (β - r₂) (β + r₂), C₁0 - Real.cos x + margin_loc ≤ b_loc := fun x hx => by
    have hmax : C₁0 - Real.cos x ≤ C₁0 - Real.cos x_hi := hmax_loc hx
    have hm : margin_loc ≤ (1 - (C₁0 - Real.cos x_hi)) / 2 := min_le_right _ _
    dsimp only [b_loc]; linarith only [hmax, hm]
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
  obtain ⟨δ_max, hδmax_pos, hδ_rw8, hδ_rde8, hδ_quarter, hδ_margin, hδ_cov, hδ_ann⟩ :
      ∃ δ_max : ℝ, 0 < δ_max ∧ δ_max ≤ r_w / 8 ∧ δ_max ≤ r_de / 8 ∧ δ_max ≤ 1 / 4 ∧
        δ_max ≤ Real.sqrt (margin_loc / 8) ∧ δ_max ≤ v₀ * g₀ / (2 * (C_err + 1)) ∧
        δ_max ≤ c * r₁ ^ 2 / (8 * (p : ℝ) * u * (M_w + 1)) := by
    refine ⟨min (min (r_w / 8) (r_de / 8))
        (min (min (1 / 4) (Real.sqrt (margin_loc / 8)))
          (min (v₀ * g₀ / (2 * (C_err + 1))) (c * r₁ ^ 2 / (8 * (p : ℝ) * u * (M_w + 1))))),
      lt_min (lt_min (by positivity) (by positivity))
        (lt_min (lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
          (lt_min (by positivity) (by positivity))),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  set ε_max : ℝ := min r_e (r_de / 2)
  have hεmax_pos : 0 < ε_max := lt_min hre_pos (half_pos hrde_pos)
  have hε_re : ε_max ≤ r_e := min_le_left _ _
  have hε_rde2 : ε_max ≤ r_de / 2 := min_le_right _ _
  have hnear_ρ₂ : ∀ w ∈ angleCube (p - 1), saddleDistSq p α w ≤ ρ₂ →
      ‖liftToZeroSum p hp1 (w - w_star)‖ ≤ r₂ ∧
      ∀ k : Fin p, |liftTorus p (w - w_star) k| ≤ 1 / 2 := by
    intro w hw hdist
    have hn := hnear w hw (hdist.trans hρ₂_le_ρmax)
    refine ⟨?_, hn.1⟩
    have hsq : ‖liftToZeroSum p hp1 (w - w_star)‖ ^ 2 ≤ r₂ ^ 2 := by
      have h21 := hn.2.1; dsimp only [ρ₂] at hdist; linarith only [h21, hdist]
    nlinarith only [norm_nonneg (liftToZeroSum p hp1 (w - w_star)), hr₂_pos, hsq]
  have hV_hasDeriv : ∀ x ∈ Icc (β - r₂) (β + r₂), HasDerivAt V_fn (V'_fn x) x := by
    intro x hx
    have hbd := hIcc_in_band x hx
    have hf_pos : 0 < 1 - (C₁0 - Real.cos x) ^ 2 := by nlinarith only [hbd.1, hbd.2.1]
    have hf_deriv : HasDerivAt (fun t => 1 - (C₁0 - Real.cos t) ^ 2)
        (-2 * (C₁0 - Real.cos x) * Real.sin x) x := by
      have h1 : HasDerivAt (fun t => C₁0 - Real.cos t) (Real.sin x) x := by
        simpa using (Real.hasDerivAt_cos x).const_sub C₁0
      exact ((h1.pow 2).const_sub 1).congr_deriv (by ring)
    have hsqrt_d : HasDerivAt (fun t => Real.sqrt (1 - (C₁0 - Real.cos t) ^ 2))
        ((-(C₁0 - Real.cos x) * Real.sin x) / Real.sqrt (1 - (C₁0 - Real.cos x) ^ 2)) x :=
      (hf_deriv.sqrt hf_pos.ne').congr_deriv (by ring)
    refine ((Real.hasDerivAt_sin x).div hsqrt_d (Real.sqrt_pos.mpr hf_pos).ne').congr_deriv ?_
    dsimp only [V'_fn]
    have hsq : Real.sqrt (1 - (C₁0 - Real.cos x) ^ 2) ^ 2 = 1 - (C₁0 - Real.cos x) ^ 2 := Real.sq_sqrt hf_pos.le
    have hne : Real.sqrt (1 - (C₁0 - Real.cos x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
    have hsc : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith only [Real.sin_sq_add_cos_sq x]
    field_simp [hne]; rw [hsq, hsc]; ring
  have hg_mono_lip : ∀ x ∈ Icc (β - r₂) (β + r₂), ∀ y ∈ Icc (β - r₂) (β + r₂),
      (y ≤ x → g₀ * (x - y) ≤ isingAuxG q₁ x - isingAuxG q₁ y ∧
        v₀ * (x - y) ≤ V_fn x - V_fn y) ∧
      |isingAuxG q₁ x - isingAuxG q₁ y| ≤ L_g * |x - y| := by
    intro x hx y hy
    have hg_ftc : ∀ a b : ℝ, isingAuxG q₁ b - isingAuxG q₁ a = ∫ t : ℝ in a..b, isingAuxGDeriv q₁ t :=
      fun a b => (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => isingAuxG_hasDerivAt hq t)
        (hg'_cont.intervalIntegrable a b)).symm
    constructor
    · intro hyx
      have hsub : Icc y x ⊆ Icc (β - r₂) (β + r₂) := fun t ht => ⟨hy.1.trans ht.1, ht.2.trans hx.2⟩
      constructor
      · rw [hg_ftc y x]
        calc g₀ * (x - y) = ∫ _t : ℝ in y..x, g₀ := by simp [mul_comm]
          _ ≤ ∫ t : ℝ in y..x, isingAuxGDeriv q₁ t :=
            intervalIntegral.integral_mono_on hyx intervalIntegrable_const
              (hg'_cont.intervalIntegrable y x) fun t ht => (hIcc_in_rg t (hsub ht)).le
      · have hV'_c : ContinuousOn V'_fn (Icc (β - r₂) (β + r₂)) := by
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
    · rw [hg_ftc y x]
      have hbd : ∀ t ∈ uIoc y x, ‖isingAuxGDeriv q₁ t‖ ≤ L_g := fun t ht => by
        have ht_in : t ∈ Icc (β - r₂) (β + r₂) := by
          rw [Set.mem_uIoc] at ht
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hy.1.trans h1.le, h2.trans hx.2⟩
          · exact ⟨hx.1.trans h1.le, h2.trans hy.2⟩
        exact (hLg_raw t ht_in).trans (le_max_left _ _)
      simpa [Real.norm_eq_abs, mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  -- Common reflection identity for `isingTorusHomotopyQ2 p q₁ 1 τ w` near `w_star`!
  have hrefl_arg : ∀ (w : Fin (p - 1) → ℝ) (ε τ : ℝ) (k : Fin p),
      let t₁ : ℝ := -liftTorus p (w - w_star) k
      let x₁ : Fin p → ℝ := fun i => β - liftTorus p (w - w_star) i
      let y₁ : ℝ := τ * torusDisplacementB p (isingAuxG q₁) x₁ k
      (((1 - ε : ℝ) : ℂ) * ζ₂) + (((1 - ε : ℝ) : ℂ) * ζ₂)⁻¹ -
          Complex.cos (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k) =
        -starRingEnd ℂ ((((1 - ε : ℝ) : ℂ) * ζ₁) + (((1 - ε : ℝ) : ℂ) * ζ₁)⁻¹ -
          Complex.cos ((β : ℂ) + ((t₁ : ℂ) + Complex.I * (y₁ : ℂ)))) := by
    intro w ε τ k t₁ x₁ y₁
    have h1 := isingTorusHomotopyQ2_arg_eq_neg_conj hp1 q₁ 1 τ (((1 - ε : ℝ) : ℂ) * ζ₂) w k
    rw [h1]
    congr 1; congr 1; congr 1
    · have hs1 : -starRingEnd ℂ (((1 - ε : ℝ) : ℂ) * ζ₂) = ((1 - ε : ℝ) : ℂ) * ζ₁ := by
        have hζ_c : ζ₂ = -starRingEnd ℂ ζ₁ := (isingDispQ2_ray_conj_identity α 0 0).1
        rw [hζ_c]; simp [map_mul, map_neg]
      rw [hs1]
    · have hshift : ∀ i : Fin p, ∃ m_i : ℤ, liftTorusQ2 p w i = -(x₁ i) + (m_i : ℝ) * (2 * Real.pi) := by
        intro i
        have hw_lt : liftTorusQ2 p w i = liftTorus p (w_star + (w - w_star)) i + Real.pi := by
          have hw_eq : w = w_star + (w - w_star) := by ext a; simp
          unfold liftTorusQ2; rw [← hw_eq]
        rw [hw_lt, liftTorus_add_const_saddle hp1 j (w - w_star) i]
        split_ifs
        · exact ⟨1, by dsimp [x₁, β, α]; push_cast; ring⟩
        · exact ⟨1 - j, by dsimp [x₁, β, α]; push_cast; ring⟩
      have hg_neg : ∀ i : Fin p, isingAuxG q₁ (liftTorusQ2 p w i) = -isingAuxG q₁ (x₁ i) := by
        intro i
        obtain ⟨m_i, hm_i⟩ := hshift i
        rw [hm_i]; unfold isingAuxG
        rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.sin_neg, Real.cos_neg]
        ring
      have hB_neg : torusDisplacementB p (isingAuxG q₁) (liftTorusQ2 p w) k =
          -torusDisplacementB p (isingAuxG q₁) x₁ k := by
        unfold torusDisplacementB; simp_rw [hg_neg, Finset.sum_neg_distrib]; ring
      obtain ⟨m_k, hm_k⟩ := hshift k
      rw [one_mul, hB_neg, hm_k]
      have harg_c : ((-(x₁ k) + (m_k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) +
            Complex.I * (τ : ℂ) * ((-torusDisplacementB p (isingAuxG q₁) x₁ k : ℝ) : ℂ) =
          -(((β : ℂ) + ((t₁ : ℂ) + Complex.I * (y₁ : ℂ)))) + (m_k : ℂ) * (2 * Real.pi : ℂ) := by
        dsimp only [x₁, t₁, y₁]; push_cast; ring
      rw [harg_c, Complex.cos_add_int_mul_two_pi, Complex.cos_neg]
  refine ⟨r₁, r₂, ρ₁, ρ₂, δ_max, ε_max, hr₁_pos, rfl, rfl, rfl, hr₁_le_req, hδmax_pos, hεmax_pos,
    hnear_ρ₂, ?_, ?_, ?_⟩
  · -- (1) Small ball `‖liftToZeroSum v‖ ≤ r₁` lies in `angleCube (p-1)`, has `ρ_+ < ρ₁`, `ρ₂ < ρ_-`, and `w a > 0`!
    intro v hv
    have hv_k : ∀ k : Fin p, |liftTorus p v k| ≤ r₁ := fun k => by
      calc |liftTorus p v k| = ‖(liftToZeroSum p hp1 v).1.ofLp k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(liftToZeroSum p hp1 v).1‖ := PiLp.norm_apply_le _ k
        _ ≤ r₁ := hv
    have hr₁_le_β2 : r₁ ≤ (Real.pi - α) / 2 := by dsimp [r₁, β] at *; linarith only [hr₂_le_β2, hβ.1]
    have hr₁_le_αpi2 : r₁ ≤ (α - Real.pi / 2) / 2 := by dsimp [r₁, β] at *; linarith only [hr₂_le_pi2β, hβ.2]
    have hw_pos : ∀ a : Fin (p - 1), 0 < (w_star + v) a := fun a => by
      have ha : |v a| ≤ r₁ := by simpa [liftTorus, a.isLt] using hv_k ⟨a.val, by omega⟩
      simp only [Pi.add_apply, w_star]; linarith only [(abs_le.mp ha).1, hr₁_le_αpi2, hα.1, Real.pi_pos]
    have hw_cube : w_star + v ∈ angleCube (p - 1) := fun a _ => by
      have ha : |v a| ≤ r₁ := by simpa [liftTorus, a.isLt] using hv_k ⟨a.val, by omega⟩
      simp only [Pi.add_apply, w_star]
      exact ⟨by linarith only [(abs_le.mp ha).1, hr₁_le_αpi2, hα.1, Real.pi_pos],
        by linarith only [(abs_le.mp ha).2, hr₁_le_β2, hα.2]⟩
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
      have hsq1 : ‖liftToZeroSum p hp1 v‖ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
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
      set ang : ℝ := 2 * Real.pi - ((w_star + v) ⟨0, by omega⟩ + α)
      have hang_gt : β < ang := by
        dsimp [ang, β]; simp only [w_star]
        linarith only [(abs_le.mp ha0).2, hr₁_le_β2, hα.2]
      have hang_lt_pi : ang < Real.pi := by
        dsimp [ang]; simp only [w_star]
        linarith only [(abs_le.mp ha0).1, hr₁_le_αpi2, hα.1]
      have hcos_eq_ang : Real.cos ((w_star + v) ⟨0, by omega⟩ - -α) = Real.cos ang := by
        dsimp only [ang]
        rw [sub_neg_eq_add, show 2 * Real.pi - ((w_star + v) ⟨0, by omega⟩ + α) =
          -(((w_star + v) ⟨0, by omega⟩ + α)) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
      have hcos_lt : Real.cos ((w_star + v) ⟨0, by omega⟩ - -α) < Real.cos β := by
        rw [hcos_eq_ang]
        exact Real.strictAntiOn_cos ⟨hβ.1.le, by linarith only [hβ.2, Real.pi_pos]⟩
          ⟨by linarith only [hβ.1, hang_gt], hang_lt_pi.le⟩ hang_gt
      have hρ2_le : ρ₂ < 2 * (1 - Real.cos β) := by dsimp [ρ₂]; nlinarith only [hr₂_sep, hr₂_pos]
      linarith only [hk0, hcos_lt, hρ2_le]
    exact ⟨hw_cube, hρ1_lt, hρ2_neg, hw_pos⟩
  · -- (2) Ray coercivity (`ε ∈ Ioo 0 ε_max`, `τ ∈ Icc 0 δ_max`, `r ≤ r₂`)!
    intro w hw hdist ε hε τ hτ
    have hr_le : ‖liftToZeroSum p hp1 (w - w_star)‖ ≤ r₂ := (hnear_ρ₂ w hw hdist).1
    let t₁ : Fin p → ℝ := fun k => -liftTorus p (w - w_star) k
    let x₁ : Fin p → ℝ := fun k => β + t₁ k
    let r : ℝ := ‖liftToZeroSum p hp1 (w - w_star)‖
    have ht₁_le : ∀ k : Fin p, |t₁ k| ≤ r := fun k => by
      dsimp [t₁]; rw [abs_neg]
      calc |liftTorus p (w - w_star) k| = ‖(liftToZeroSum p hp1 (w - w_star)).1.ofLp k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(liftToZeroSum p hp1 (w - w_star)).1‖ := PiLp.norm_apply_le _ k
        _ = r := rfl
    have hsum_t₁ : ∑ k : Fin p, t₁ k = 0 := by
      dsimp [t₁]; rw [Finset.sum_neg_distrib, sum_liftTorus_eq_zero hp1 (w - w_star), neg_zero]
    have hsum_t₁2 : ∑ k : Fin p, (t₁ k) ^ 2 = r ^ 2 := by
      dsimp only [r]; change _ = ‖(liftToZeroSum p hp1 (w - w_star)).1‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [t₁]; rw [neg_sq, Real.norm_eq_abs, sq_abs]; rfl
    let y₁ : Fin p → ℝ := fun k => τ * torusDisplacementB p (isingAuxG q₁) x₁ k
    let z₁ : Fin p → ℂ := fun k => (t₁ k : ℂ) + Complex.I * (y₁ k : ℂ)
    have hB_le2 : ∀ k : Fin p, |torusDisplacementB p (isingAuxG q₁) x₁ k| ≤ 2 := fun k => by
      unfold torusDisplacementB
      have hm : |(∑ i : Fin p, isingAuxG q₁ (x₁ i)) / (p : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hp_r_pos, div_le_one hp_r_pos]
        calc |∑ i : Fin p, isingAuxG q₁ (x₁ i)|
            ≤ ∑ i : Fin p, |isingAuxG q₁ (x₁ i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ => isingAuxG_abs_le_one hq _
          _ = (p : ℝ) := by simp
      calc |(∑ i : Fin p, isingAuxG q₁ (x₁ i)) / (p : ℝ) - isingAuxG q₁ (x₁ k)|
          ≤ _ + _ := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hm (isingAuxG_abs_le_one hq _)
        _ = 2 := by norm_num
    have hy₁_2τ : ∀ k : Fin p, |y₁ k| ≤ 2 * τ := fun k => by
      dsimp only [y₁]; rw [abs_mul, abs_of_nonneg hτ.1]
      linarith only [mul_le_mul_of_nonneg_left (hB_le2 k) hτ.1]
    have hτ_le_rw8 : τ ≤ r_w / 8 := hτ.2.trans hδ_rw8
    have hτ_le_rde8 : τ ≤ r_de / 8 := hτ.2.trans hδ_rde8
    have hz₁_norm_rw : ∀ k : Fin p, ‖z₁ k‖ ≤ r_w := fun k => by
      calc ‖(t₁ k : ℂ) + Complex.I * (y₁ k : ℂ)‖
          ≤ ‖(t₁ k : ℂ)‖ + ‖Complex.I * (y₁ k : ℂ)‖ := norm_add_le _ _
        _ = |t₁ k| + |y₁ k| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ r₂ + 2 * τ := add_le_add ((ht₁_le k).trans hr_le) (hy₁_2τ k)
        _ ≤ r_w := by linarith only [hr₂_le_rw2, hτ_le_rw8, hτ.1]
    have hz₁_norm_rde : ∀ k : Fin p, ‖z₁ k‖ < r_de := fun k => by
      calc ‖(t₁ k : ℂ) + Complex.I * (y₁ k : ℂ)‖
          ≤ ‖(t₁ k : ℂ)‖ + ‖Complex.I * (y₁ k : ℂ)‖ := norm_add_le _ _
        _ = |t₁ k| + |y₁ k| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ r₂ + 2 * τ := add_le_add ((ht₁_le k).trans hr_le) (hy₁_2τ k)
        _ < r_de := by linarith only [hr₂_le_rde2, hτ_le_rde8, hrde_pos]
    have hε_le_re : ε ≤ r_e := hε.2.le.trans hε_re
    have hε_lt_rde : ε < r_de := hε.2.trans_le (by linarith only [hε_rde2, hrde_pos])
    have hslit1_k : ∀ k : Fin p,
        (((1 - ε : ℝ) : ℂ) * ζ₁) + (((1 - ε : ℝ) : ℂ) * ζ₁)⁻¹ -
          Complex.cos ((β : ℂ) + z₁ k) ∈ isingSlitDomain := by
      intro k
      have h1 : ‖(ε : ℂ)‖ ≤ ρ_ε := by
        rw [Complex.norm_real, Real.norm_of_nonneg hε.1.le]; dsimp [r_e] at hε_le_re; linarith only [hε_le_re, hρε_pos]
      have h2 : ‖z₁ k‖ ≤ ρ_w := by have := hz₁_norm_rw k; dsimp [r_w] at this; linarith only [this, hρw_pos]
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using (hslit_poly h1 h2).2
    have hslit2_k : ∀ k : Fin p,
        (((1 - ε : ℝ) : ℂ) * ζ₂) + (((1 - ε : ℝ) : ℂ) * ζ₂)⁻¹ -
          Complex.cos (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k) ∈ isingSlitDomainQ2 := fun k => by
      rw [hrefl_arg w ε τ k]
      exact (neg_conj_mem_isingSlitDomainQ2_iff _).mpr (hslit1_k k)
    refine ⟨hslit2_k, sinh_ne_zero_of_re_pos ?_⟩
    rw [Complex.div_ofNat_re, Complex.re_sum]
    refine half_pos ?_
    have hre_disp : ∀ k : Fin p,
        (isingDispQ2 (((1 - ε : ℝ) : ℂ) * ζ₂)
          (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k)).re =
        (isingDispRay ζ₁ (ε : ℂ) ((β : ℂ) + z₁ k)).re := by
      intro k
      unfold isingDispQ2 isingDispRay isingDisp
      rw [hrefl_arg w ε τ k, isingGammaQ2_neg_conj]
      rw [Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, one_mul, sub_zero, sub_zero]
      congr 1; congr 1
      have h1 : (((1 - ε : ℝ) : ℂ) : ℂ) = 1 - (ε : ℂ) := by push_cast; rfl
      have hx_eq : (fun i : Fin p => β - liftTorus p (w - w_star) i) = x₁ := by
        ext i; dsimp [x₁, t₁]; ring
      rw [h1, hx_eq]
    simp_rw [hre_disp]
    -- Term I: `Re (γ(ε, β + z₁ k) - γ(0, β + z₁ k)) ≥ ε`!
    have hTermI : ∀ k : Fin p, ε ≤ (isingDispRay ζ₁ (ε : ℂ) ((β : ℂ) + z₁ k) -
        isingDispRay ζ₁ 0 ((β : ℂ) + z₁ k)).re := by
      intro k
      have hcont_k : ContinuousOn (fun s : ℝ => dEpsG ((s : ℂ), z₁ k)) (Icc 0 ε) :=
        hdEps_cont.comp (Complex.continuous_ofReal.continuousOn.prodMk continuousOn_const)
          fun s hs => ⟨by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg hs.1]; exact hs.2.trans hε_le_re,
            by rw [Metric.mem_closedBall, dist_zero_right]; exact hz₁_norm_rw k⟩
      have hftc : isingDispRay ζ₁ (ε : ℂ) ((β : ℂ) + z₁ k) - isingDispRay ζ₁ 0 ((β : ℂ) + z₁ k) =
          ∫ s : ℝ in (0 : ℝ)..ε, dEpsG ((s : ℂ), z₁ k) := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) ε,
            HasDerivAt (fun v : ℝ => isingDispRay ζ₁ (v : ℂ) ((β : ℂ) + z₁ k)) (dEpsG ((s : ℂ), z₁ k)) s := by
          intro s hs
          rw [uIcc_of_le hε.1.le] at hs
          have hs_le : ‖(s : ℂ)‖ ≤ ρ_ε := by
            rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; dsimp [r_e] at hε_le_re
            linarith only [hs.2, hε_le_re, hρε_pos]
          have hsp := hslit_poly hs_le (by have := hz₁_norm_rw k; dsimp [r_w] at this; linarith only [this, hρw_pos])
          have h1m : 1 - (s : ℂ) ≠ 0 := left_ne_zero_of_mul hsp.1
          have h1 : HasDerivAt (fun v : ℝ => (1 - (v : ℂ)) * ζ₁) (-ζ₁) s := by
            simpa using (((hasDerivAt_id s).ofReal_comp.const_sub (1 : ℂ)).mul_const ζ₁)
          have h2 : HasDerivAt (fun v : ℝ => ((1 - (v : ℂ)) * ζ₁)⁻¹) (((1 - (s : ℂ)) ^ 2)⁻¹ * ζ₁⁻¹) s :=
            (h1.inv hsp.1).congr_deriv (by field_simp [h1m, hζ₁_ne0])
          have harg := (h1.add h2).sub_const (Complex.cos ((β : ℂ) + z₁ k))
          exact ((hasDerivAt_isingGamma hsp.2).scomp s harg).congr_deriv (by
            dsimp only [dEpsG, isingDispRay, isingDisp]; simp only [smul_eq_mul]; ring)
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hcont_k.intervalIntegrable_of_Icc hε.1.le)).symm
      have hre_int : (∫ s : ℝ in (0 : ℝ)..ε, dEpsG ((s : ℂ), z₁ k)).re =
          ∫ s : ℝ in (0 : ℝ)..ε, (dEpsG ((s : ℂ), z₁ k)).re :=
        (Complex.reCLM.intervalIntegral_comp_comm (hcont_k.intervalIntegrable_of_Icc hε.1.le)).symm
      rw [hftc, hre_int]
      calc ε = ∫ _s : ℝ in (0 : ℝ)..ε, (1 : ℝ) := by simp
        _ ≤ ∫ s : ℝ in (0 : ℝ)..ε, (dEpsG ((s : ℂ), z₁ k)).re :=
          intervalIntegral.integral_mono_on hε.1.le intervalIntegrable_const
            ((Complex.continuous_re.comp_continuousOn hcont_k).intervalIntegrable_of_Icc hε.1.le)
            fun s hs => (hrde_sub (by
              rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right,
                Complex.norm_real, Real.norm_of_nonneg hs.1]
              exact max_lt (hs.2.trans_lt hε_lt_rde) (hz₁_norm_rde k))).le
    -- Term II: `∑_k Re (γ(0, β + z₁ k)) ≥ 0`!
    have hTermII : 0 ≤ ∑ k : Fin p, (isingDispRay ζ₁ 0 ((β : ℂ) + z₁ k)).re := by
      have hx₁_in : ∀ k : Fin p, x₁ k ∈ Icc (β - r₂) (β + r₂) := fun k =>
        ⟨by dsimp [x₁]; linarith only [(abs_le.mp ((ht₁_le k).trans hr_le)).1],
         by dsimp [x₁]; linarith only [(abs_le.mp ((ht₁_le k).trans hr_le)).2]⟩
      have hB_lip : ∀ k : Fin p, |torusDisplacementB p (isingAuxG q₁) x₁ k| ≤ 2 * L_g * r := fun k => by
        unfold torusDisplacementB
        have hrew : (∑ i : Fin p, isingAuxG q₁ (x₁ i)) / (p : ℝ) - isingAuxG q₁ (x₁ k) =
            (∑ i : Fin p, (isingAuxG q₁ (x₁ i) - isingAuxG q₁ (x₁ k))) / (p : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hp_r_pos.ne']
        rw [hrew, abs_div, abs_of_pos hp_r_pos, div_le_iff₀ hp_r_pos]
        calc |∑ i : Fin p, (isingAuxG q₁ (x₁ i) - isingAuxG q₁ (x₁ k))|
            ≤ ∑ i : Fin p, |isingAuxG q₁ (x₁ i) - isingAuxG q₁ (x₁ k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin p, (L_g * |x₁ i - x₁ k|) :=
            Finset.sum_le_sum fun i _ => (hg_mono_lip (x₁ i) (hx₁_in i) (x₁ k) (hx₁_in k)).2
          _ ≤ ∑ _i : Fin p, (L_g * (2 * r)) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by
              have : x₁ i - x₁ k = t₁ i - t₁ k := by dsimp [x₁]; ring
              rw [this]; calc |t₁ i - t₁ k| ≤ |t₁ i| + |t₁ k| := abs_sub _ _
                _ ≤ r + r := add_le_add (ht₁_le i) (ht₁_le k)
                _ = 2 * r := by ring) hLg_pos.le
          _ = 2 * L_g * r * (p : ℝ) := by simp; ring
      have hy₁_lip : ∀ k : Fin p, |y₁ k| ≤ 2 * L_g * τ * r := fun k => by
        dsimp only [y₁]; rw [abs_mul, abs_of_nonneg hτ.1]
        linarith only [mul_le_mul_of_nonneg_left (hB_lip k) hτ.1]
      have hy₁_le1 : ∀ k : Fin p, |y₁ k| ≤ 1 := fun k => by
        have hτ4 : τ ≤ 1 / 4 := hτ.2.trans hδ_quarter
        linarith only [hy₁_2τ k, hτ4]
      have hcov_lb : v₀ * g₀ * r ^ 2 ≤ -(∑ k : Fin p, V_fn (x₁ k) * torusDisplacementB p (isingAuxG q₁) x₁ k) := by
        rw [chebyshev_velocity_covariance_identity hp_pos]
        have hpair_lb : ∀ i k : Fin p,
            v₀ * g₀ * (t₁ i - t₁ k) ^ 2 ≤ (V_fn (x₁ i) - V_fn (x₁ k)) * (isingAuxG q₁ (x₁ i) - isingAuxG q₁ (x₁ k)) := by
          intro i k
          have htx : x₁ i - x₁ k = t₁ i - t₁ k := by dsimp [x₁]; ring
          rcases le_total (x₁ k) (x₁ i) with hle | hle
          · have hm := (hg_mono_lip (x₁ i) (hx₁_in i) (x₁ k) (hx₁_in k)).1 hle
            rw [← htx]
            calc v₀ * g₀ * (x₁ i - x₁ k) ^ 2 = (v₀ * (x₁ i - x₁ k)) * (g₀ * (x₁ i - x₁ k)) := by ring
              _ ≤ (V_fn (x₁ i) - V_fn (x₁ k)) * (isingAuxG q₁ (x₁ i) - isingAuxG q₁ (x₁ k)) :=
                mul_le_mul hm.2 hm.1 (mul_nonneg hg₀_pos.le (sub_nonneg.mpr hle))
                  (le_trans (mul_nonneg hv₀_pos.le (sub_nonneg.mpr hle)) hm.2)
          · have hm := (hg_mono_lip (x₁ k) (hx₁_in k) (x₁ i) (hx₁_in i)).1 hle
            have hrew : (V_fn (x₁ i) - V_fn (x₁ k)) * (isingAuxG q₁ (x₁ i) - isingAuxG q₁ (x₁ k)) =
                (V_fn (x₁ k) - V_fn (x₁ i)) * (isingAuxG q₁ (x₁ k) - isingAuxG q₁ (x₁ i)) := by ring
            have hsq : (t₁ i - t₁ k) ^ 2 = (x₁ k - x₁ i) ^ 2 := by rw [← htx]; ring
            rw [hrew, hsq]
            calc v₀ * g₀ * (x₁ k - x₁ i) ^ 2 = (v₀ * (x₁ k - x₁ i)) * (g₀ * (x₁ k - x₁ i)) := by ring
              _ ≤ (V_fn (x₁ k) - V_fn (x₁ i)) * (isingAuxG q₁ (x₁ k) - isingAuxG q₁ (x₁ i)) :=
                mul_le_mul hm.2 hm.1 (mul_nonneg hg₀_pos.le (sub_nonneg.mpr hle))
                  (le_trans (mul_nonneg hv₀_pos.le (sub_nonneg.mpr hle)) hm.2)
        have hlagrange : ∑ i : Fin p, ∑ k : Fin p, (t₁ i - t₁ k) ^ 2 = 2 * (p : ℝ) * r ^ 2 := by
          have h1 : ∀ i k : Fin p, (t₁ i - t₁ k) ^ 2 = (t₁ i) ^ 2 + (t₁ k) ^ 2 - 2 * t₁ i * t₁ k := fun _ _ => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_t₁, mul_zero,
            Finset.sum_const_zero, sub_zero, hsum_t₁2]
          ring
        have hsum_ge : 2 * (p : ℝ) * (v₀ * g₀ * r ^ 2) ≤
            ∑ i : Fin p, ∑ k : Fin p, (V_fn (x₁ i) - V_fn (x₁ k)) * (isingAuxG q₁ (x₁ i) - isingAuxG q₁ (x₁ k)) := by
          calc 2 * (p : ℝ) * (v₀ * g₀ * r ^ 2) = v₀ * g₀ * (2 * (p : ℝ) * r ^ 2) := by ring
            _ = v₀ * g₀ * ∑ i : Fin p, ∑ k : Fin p, (t₁ i - t₁ k) ^ 2 := by rw [hlagrange]
            _ = ∑ i : Fin p, ∑ k : Fin p, v₀ * g₀ * (t₁ i - t₁ k) ^ 2 := by simp_rw [Finset.mul_sum]
            _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpair_lb i k
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
        linarith only [hsum_ge]
      have hζ₁_sum : ζ₁ + ζ₁⁻¹ = (C₁0 : ℂ) := by
        rw [hζ₁_eq, ← Complex.exp_neg, show -((β : ℂ) * Complex.I) = ((-β : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        dsimp [C₁0]; push_cast; ring
      have hpt_err : ∀ k : Fin p,
          -(V_fn (x₁ k) * y₁ k) - (4 * L_g ^ 2) * (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc) * (τ ^ 2 * r ^ 2) ≤
            (isingDispRay ζ₁ 0 ((β : ℂ) + z₁ k)).re := by
        intro k
        have harg : (1 - (0 : ℂ)) * ζ₁ + ((1 - (0 : ℂ)) * ζ₁)⁻¹ - Complex.cos ((β : ℂ) + z₁ k) =
            ((C₁0 - Real.cos (x₁ k) * Real.cosh (y₁ k) : ℝ) : ℂ) +
              ((Real.sin (x₁ k) * Real.sinh (y₁ k) : ℝ) : ℂ) * Complex.I := by
          simp only [sub_zero, one_mul, hζ₁_sum]
          have hcos_p := cos_ofReal_add_I_mul_parts (x₁ k) (y₁ k)
          have hz_eq : (β : ℂ) + z₁ k = (x₁ k : ℂ) + Complex.I * (y₁ k : ℂ) := by
            dsimp only [x₁, z₁]; push_cast; ring
          rw [hz_eq]
          apply Complex.ext
          · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.mul_re, Complex.I_re, Complex.I_im, hcos_p.1]; ring
          · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.mul_im, Complex.I_re, Complex.I_im, hcos_p.2]; ring
        unfold isingDispRay isingDisp
        rw [harg]
        set Xk : ℝ := C₁0 - Real.cos (x₁ k) * Real.cosh (y₁ k)
        set Xk0 : ℝ := C₁0 - Real.cos (x₁ k)
        set Yk : ℝ := Real.sin (x₁ k) * Real.sinh (y₁ k)
        have hshc := real_sinh_cosh_unit_bounds (hy₁_le1 k)
        have hXk_diff : |Xk - Xk0| ≤ 2 * y₁ k ^ 2 := by
          have hrew : Xk - Xk0 = -Real.cos (x₁ k) * (Real.cosh (y₁ k) - 1) := by dsimp [Xk, Xk0]; ring
          rw [hrew, abs_mul, abs_neg, abs_of_nonneg hshc.2.1]
          linarith only [mul_le_mul (Real.abs_cos_le_one (x₁ k)) hshc.2.2.1 hshc.2.1 zero_le_one]
        have hy_sq_m : 2 * y₁ k ^ 2 ≤ margin_loc := by
          have hτ_m : τ ≤ Real.sqrt (margin_loc / 8) := hτ.2.trans hδ_margin
          have hτ2 : τ ^ 2 ≤ margin_loc / 8 := by
            calc τ ^ 2 ≤ Real.sqrt (margin_loc / 8) ^ 2 := pow_le_pow_left₀ hτ.1 hτ_m 2
              _ = margin_loc / 8 := Real.sq_sqrt (by positivity)
          have hy2 : y₁ k ^ 2 ≤ 4 * τ ^ 2 := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hy₁_2τ k) 2
            rw [sq_abs] at h1; linarith only [h1]
          linarith only [hτ2, hy2]
        have hlo := hmargin_lo (x₁ k) (hx₁_in k)
        have hhi := hmargin_hi (x₁ k) (hx₁_in k)
        have hXk0_in : Xk0 ∈ Icc a_loc b_loc :=
          ⟨by dsimp [Xk0]; linarith only [hlo, hmargin_pos], by dsimp [Xk0]; linarith only [hhi, hmargin_pos]⟩
        have hXk_in : Xk ∈ Icc a_loc b_loc :=
          ⟨by dsimp [Xk0] at *; linarith only [(abs_le.mp hXk_diff).1, hy_sq_m, hlo],
           by dsimp [Xk0] at *; linarith only [(abs_le.mp hXk_diff).2, hy_sq_m, hhi]⟩
        have hYk_abs : |Yk| ≤ 2 * |y₁ k| := by
          dsimp [Yk]; rw [abs_mul]
          linarith only [mul_le_mul (Real.abs_sin_le_one (x₁ k)) hshc.1 (abs_nonneg _) zero_le_one]
        have hYk_le1 : |Yk| ≤ 1 := by
          have hτ4 : τ ≤ 1 / 4 := hτ.2.trans hδ_quarter
          linarith only [hYk_abs, hy₁_2τ k, hτ4]
        have hvt := (hvt_loc Xk hXk_in Yk hYk_le1).2.2
        have hA : |Yk / Real.sqrt (1 - Xk ^ 2) - Yk / Real.sqrt (1 - Xk0 ^ 2)| ≤ 2 * L_inv_loc * y₁ k ^ 2 := by
          have hrew : Yk / Real.sqrt (1 - Xk ^ 2) - Yk / Real.sqrt (1 - Xk0 ^ 2) =
              Yk * (1 / Real.sqrt (1 - Xk ^ 2) - 1 / Real.sqrt (1 - Xk0 ^ 2)) := by ring
          rw [hrew, abs_mul]
          calc |Yk| * |1 / Real.sqrt (1 - Xk ^ 2) - 1 / Real.sqrt (1 - Xk0 ^ 2)|
              ≤ 1 * (L_inv_loc * |Xk - Xk0|) :=
                mul_le_mul hYk_le1 (hLinv_loc Xk hXk_in Xk0 hXk0_in) (abs_nonneg _) zero_le_one
            _ ≤ L_inv_loc * (2 * y₁ k ^ 2) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hXk_diff hLinv_pos.le
            _ = 2 * L_inv_loc * y₁ k ^ 2 := by ring
        have hB : |Yk / Real.sqrt (1 - Xk0 ^ 2) - V_fn (x₁ k) * y₁ k| ≤ (2 / m_sqrt_loc) * y₁ k ^ 2 := by
          have hrew : Yk / Real.sqrt (1 - Xk0 ^ 2) - V_fn (x₁ k) * y₁ k =
              (Real.sin (x₁ k) / Real.sqrt (1 - Xk0 ^ 2)) * (Real.sinh (y₁ k) - y₁ k) := by
            dsimp [Yk, V_fn, Xk0]; ring
          have hsq_lb : m_sqrt_loc ≤ Real.sqrt (1 - Xk0 ^ 2) := hm_lb Xk0 hXk0_in
          have hsin_div : |Real.sin (x₁ k) / Real.sqrt (1 - Xk0 ^ 2)| ≤ 1 / m_sqrt_loc := by
            rw [abs_div, abs_of_pos (lt_of_lt_of_le hm_sqrt_pos hsq_lb)]
            exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hm_sqrt_pos hsq_lb
          rw [hrew, abs_mul]
          calc |Real.sin (x₁ k) / Real.sqrt (1 - Xk0 ^ 2)| * |Real.sinh (y₁ k) - y₁ k|
              ≤ (1 / m_sqrt_loc) * (2 * y₁ k ^ 2) :=
                mul_le_mul hsin_div hshc.2.2.2 (abs_nonneg _) (by positivity)
            _ = (2 / m_sqrt_loc) * y₁ k ^ 2 := by ring
        have hM2_Y : M2_loc * Yk ^ 2 ≤ 4 * M2_loc * y₁ k ^ 2 := by
          have hsqY : Yk ^ 2 ≤ 4 * y₁ k ^ 2 := by
            calc Yk ^ 2 = |Yk| ^ 2 := (sq_abs _).symm
              _ ≤ (2 * |y₁ k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hYk_abs 2
              _ = 4 * y₁ k ^ 2 := by rw [mul_pow, sq_abs]; ring
          nlinarith only [hM2_loc_nn, hsqY]
        have hy_sq_lip : y₁ k ^ 2 ≤ 4 * L_g ^ 2 * (τ ^ 2 * r ^ 2) := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hy₁_lip k) 2; rw [sq_abs] at h1; linarith only [h1]
        have htot_y : (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc) * y₁ k ^ 2 ≤
            (4 * L_g ^ 2) * (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc) * (τ ^ 2 * r ^ 2) := by
          calc (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc) * y₁ k ^ 2
              ≤ (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc) * (4 * L_g ^ 2 * (τ ^ 2 * r ^ 2)) :=
                mul_le_mul_of_nonneg_left hy_sq_lip (by positivity)
            _ = (4 * L_g ^ 2) * (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc) * (τ ^ 2 * r ^ 2) := by ring
        linarith only [(abs_le.mp hvt).1, (abs_le.mp hA).2, (abs_le.mp hB).2, hM2_Y, htot_y]
      have hsum_err := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt_err k
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum_err
      have hlin_sum : -(∑ k : Fin p, V_fn (x₁ k) * y₁ k) =
          τ * (-(∑ k : Fin p, V_fn (x₁ k) * torusDisplacementB p (isingAuxG q₁) x₁ k)) := by
        dsimp only [y₁]; simp_rw [← mul_assoc, mul_comm (V_fn _) τ, mul_assoc, ← Finset.mul_sum]; ring
      have hCerr_nn : 0 ≤ C_err := by dsimp [C_err]; positivity
      have hδ_small : C_err * τ ≤ v₀ * g₀ / 2 := by
        have h1 : τ ≤ v₀ * g₀ / (2 * (C_err + 1)) := hτ.2.trans hδ_cov
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C_err + 1))).mp h1
        nlinarith only [hτ.1, h2]
      have hcov_τ : τ * (v₀ * g₀ * r ^ 2) ≤ -(∑ k : Fin p, V_fn (x₁ k) * y₁ k) := by
        rw [hlin_sum]; exact mul_le_mul_of_nonneg_left hcov_lb hτ.1
      have hcerr_eq' : (p : ℝ) * (4 * L_g ^ 2 * (4 * M2_loc + 2 * L_inv_loc + 2 / m_sqrt_loc) * (τ ^ 2 * r ^ 2)) =
          (C_err * τ) * (τ * r ^ 2) := by dsimp [C_err]; ring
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
  · -- (3) Annulus separation at `s = ζ₂` (`ε = 0`, `r₁ ≤ r ≤ r₂`, `τ ∈ Icc 0 δ_max`)!
    intro w hw hdist hr_ge τ hτ
    have hr_le : ‖liftToZeroSum p hp1 (w - w_star)‖ ≤ r₂ := (hnear_ρ₂ w hw hdist).1
    let t₁ : Fin p → ℝ := fun k => -liftTorus p (w - w_star) k
    let x₁ : Fin p → ℝ := fun k => β + t₁ k
    let r : ℝ := ‖liftToZeroSum p hp1 (w - w_star)‖
    have hr_pos : 0 < r := lt_of_lt_of_le hr₁_pos hr_ge
    have ht₁_le : ∀ k : Fin p, |t₁ k| ≤ r := fun k => by
      dsimp [t₁]; rw [abs_neg]
      calc |liftTorus p (w - w_star) k| = ‖(liftToZeroSum p hp1 (w - w_star)).1.ofLp k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(liftToZeroSum p hp1 (w - w_star)).1‖ := PiLp.norm_apply_le _ k
        _ = r := rfl
    have hsum_t₁ : ∑ k : Fin p, (t₁ k : ℂ) = 0 := by
      have h0 : ∑ k : Fin p, t₁ k = 0 := by
        dsimp [t₁]; rw [Finset.sum_neg_distrib, sum_liftTorus_eq_zero hp1 (w - w_star), neg_zero]
      exact_mod_cast h0
    have hsum_t₁2 : ∑ k : Fin p, (t₁ k : ℂ) ^ 2 = (r : ℂ) ^ 2 := by
      have h2 : ∑ k : Fin p, (t₁ k) ^ 2 = r ^ 2 := by
        dsimp only [r]; change _ = ‖(liftToZeroSum p hp1 (w - w_star)).1‖ ^ 2
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [t₁]; rw [neg_sq, Real.norm_eq_abs, sq_abs]; rfl
      exact_mod_cast h2
    have hB_le2 : ∀ k : Fin p, |torusDisplacementB p (isingAuxG q₁) x₁ k| ≤ 2 := fun k => by
      unfold torusDisplacementB
      have hm : |(∑ i : Fin p, isingAuxG q₁ (x₁ i)) / (p : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hp_r_pos, div_le_one hp_r_pos]
        calc |∑ i : Fin p, isingAuxG q₁ (x₁ i)|
            ≤ ∑ i : Fin p, |isingAuxG q₁ (x₁ i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ => isingAuxG_abs_le_one hq _
          _ = (p : ℝ) := by simp
      calc |(∑ i : Fin p, isingAuxG q₁ (x₁ i)) / (p : ℝ) - isingAuxG q₁ (x₁ k)|
          ≤ _ + _ := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hm (isingAuxG_abs_le_one hq _)
        _ = 2 := by norm_num
    let y₁ : Fin p → ℝ := fun k => τ * torusDisplacementB p (isingAuxG q₁) x₁ k
    let z₁ : Fin p → ℂ := fun k => (t₁ k : ℂ) + Complex.I * (y₁ k : ℂ)
    have hy₁_2τ : ∀ k : Fin p, |y₁ k| ≤ 2 * τ := fun k => by
      dsimp only [y₁]; rw [abs_mul, abs_of_nonneg hτ.1]
      linarith only [mul_le_mul_of_nonneg_left (hB_le2 k) hτ.1]
    have hτ_le_rw8 : τ ≤ r_w / 8 := hτ.2.trans hδ_rw8
    have hz₁_norm_rw : ∀ k : Fin p, ∀ s ∈ Icc (0 : ℝ) 1, ‖(t₁ k : ℂ) + Complex.I * ((s * y₁ k : ℝ) : ℂ)‖ ≤ r_w := by
      intro k s hs
      calc ‖(t₁ k : ℂ) + Complex.I * ((s * y₁ k : ℝ) : ℂ)‖
          ≤ ‖(t₁ k : ℂ)‖ + ‖Complex.I * ((s * y₁ k : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |t₁ k| + |s * y₁ k| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ r₂ + 2 * τ := add_le_add ((ht₁_le k).trans hr_le) (by
            rw [abs_mul, abs_of_nonneg hs.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hy₁_2τ k))
        _ ≤ r_w := by linarith only [hr₂_le_rw2, hτ_le_rw8, hτ.1]
    have hrefl0 : ∀ k : Fin p,
        ζ₂ + ζ₂⁻¹ - Complex.cos (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k) =
          -starRingEnd ℂ (ζ₁ + ζ₁⁻¹ - Complex.cos ((β : ℂ) + z₁ k)) := by
      intro k
      have h10 : (((1 - (0 : ℝ) : ℝ) : ℂ) * ζ₂) = ζ₂ := by norm_num
      have h11 : (((1 - (0 : ℝ) : ℝ) : ℂ) * ζ₁) = ζ₁ := by norm_num
      have h := hrefl_arg w 0 τ k
      dsimp only at h
      rw [h10, h11] at h
      exact h
    have hslit_k : ∀ k : Fin p,
        ζ₂ + ζ₂⁻¹ - Complex.cos (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k) ∈ isingSlitDomainQ2 := by
      intro k
      rw [hrefl0 k]
      refine (neg_conj_mem_isingSlitDomainQ2_iff _).mpr ?_
      have h := (hslit_poly (by rw [norm_zero]; exact hρε_pos.le)
        (by have := hz₁_norm_rw k 1 ⟨zero_le_one, le_rfl⟩; dsimp [r_w] at this; linarith only [this, hρw_pos])).2
      simpa only [sub_zero, one_mul, z₁] using h
    refine ⟨hslit_k, ?_⟩
    set D₁ : ℂ := Complex.I * (c : ℂ) / (u : ℂ)
    let L_hom_β : ℂ := (∑ k : Fin p, isingDispRay ζ₁ 0 ((β : ℂ) + z₁ k)) + Complex.I * (p : ℂ) * (β : ℂ)
    let L_0_β : ℂ := (∑ k : Fin p, isingDispRay ζ₁ 0 ((β : ℂ) + (t₁ k : ℂ))) + Complex.I * (p : ℂ) * (β : ℂ)
    -- Bound `‖L_0_β - D₁ * r^2‖ ≤ C_R * r^3` by taking `e → 0+` in `h1d_β`!
    have hR0_bd : ‖L_0_β - D₁ * (r : ℂ) ^ 2‖ ≤ C_R * r ^ 3 := by
      have hcont_k : ∀ k : Fin p, ContinuousAt (fun e : ℝ => isingDispRay ζ₁ (e : ℂ) ((β : ℂ) + (t₁ k : ℂ))) 0 := by
        intro k
        have htk : ‖(t₁ k : ℂ)‖ ≤ ρ_w := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have := (ht₁_le k).trans (hr_le.trans hr₂_le_rw2); dsimp [r_w] at this
          linarith only [this, hρw_pos]
        have h1 : ContinuousAt (fun e : ℝ => (1 - (e : ℂ)) * ζ₁) 0 := by fun_prop
        have harg_c : ContinuousAt (fun e : ℝ => (1 - (e : ℂ)) * ζ₁ + ((1 - (e : ℂ)) * ζ₁)⁻¹ -
            Complex.cos ((β : ℂ) + (t₁ k : ℂ))) 0 :=
          (h1.add (h1.inv₀ (by simpa using hζ₁_ne0))).sub continuousAt_const
        have h0_slit : (1 - ((0 : ℝ) : ℂ)) * ζ₁ + ((1 - ((0 : ℝ) : ℂ)) * ζ₁)⁻¹ -
            Complex.cos ((β : ℂ) + (t₁ k : ℂ)) ∈ isingSlitDomain := by
          simpa only [Complex.ofReal_zero] using (hslit_poly (by rw [norm_zero]; exact hρε_pos.le) htk).2
        exact ContinuousAt.comp (g := isingGamma)
          (f := fun e : ℝ => (1 - (e : ℂ)) * ζ₁ + ((1 - (e : ℂ)) * ζ₁)⁻¹ - Complex.cos ((β : ℂ) + (t₁ k : ℂ)))
          (differentiableOn_isingGamma.continuousOn.continuousAt (isingSlitDomain_isOpen.mem_nhds h0_slit)) harg_c
      have hlim_L : Tendsto (fun e : ℝ =>
          ‖(∑ k : Fin p, isingDispRay ζ₁ (e : ℂ) ((β : ℂ) + (t₁ k : ℂ)) + Complex.I * (p : ℂ) * (β : ℂ)) -
            (2 * (p : ℂ) * (e : ℂ) + D₁ * (r : ℂ) ^ 2)‖)
          (𝓝[>] (0 : ℝ)) (𝓝 ‖L_0_β - D₁ * (r : ℂ) ^ 2‖) := by
        have hc : ContinuousAt (fun e : ℝ =>
            ‖(∑ k : Fin p, isingDispRay ζ₁ (e : ℂ) ((β : ℂ) + (t₁ k : ℂ)) + Complex.I * (p : ℂ) * (β : ℂ)) -
              (2 * (p : ℂ) * (e : ℂ) + D₁ * (r : ℂ) ^ 2)‖) 0 :=
          continuous_norm.continuousAt.comp
            (((tendsto_finsetSum Finset.univ fun k _ => hcont_k k).add continuousAt_const).sub
              ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).add continuousAt_const))
        have h0 : ‖(∑ k : Fin p, isingDispRay ζ₁ ((0 : ℝ) : ℂ) ((β : ℂ) + (t₁ k : ℂ)) + Complex.I * (p : ℂ) * (β : ℂ)) -
            (2 * (p : ℂ) * ((0 : ℝ) : ℂ) + D₁ * (r : ℂ) ^ 2)‖ = ‖L_0_β - D₁ * (r : ℂ) ^ 2‖ := by
          dsimp [L_0_β]; simp
        rw [← h0]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_R : Tendsto (fun e : ℝ => C_R * (e ^ 2 + e * r + r ^ 3)) (𝓝[>] (0 : ℝ)) (𝓝 (C_R * r ^ 3)) := by
        have hc : Continuous (fun e : ℝ => C_R * (e ^ 2 + e * r + r ^ 3)) := by fun_prop
        have h0 : C_R * ((0 : ℝ) ^ 2 + 0 * r + r ^ 3) = C_R * r ^ 3 := by ring
        rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto hlim_L hlim_R ?_
      filter_upwards [Ioo_mem_nhdsGT hre_pos] with e he
      have hrew : (∑ k : Fin p, isingDispRay ζ₁ (e : ℂ) ((β : ℂ) + (t₁ k : ℂ)) + Complex.I * (p : ℂ) * (β : ℂ)) -
          (2 * (p : ℂ) * (e : ℂ) + D₁ * (r : ℂ) ^ 2) =
          ∑ k : Fin p, (isingDispRay ζ₁ (e : ℂ) ((β : ℂ) + (t₁ k : ℂ)) -
            (-Complex.I * (β : ℂ) + 2 * (e : ℂ) + Complex.I * (t₁ k : ℂ) + D₁ * (t₁ k : ℂ) ^ 2)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
          hsum_t₁, hsum_t₁2, mul_zero]; ring
      rw [hrew]
      calc ‖∑ k : Fin p, _‖
          ≤ ∑ k : Fin p, ‖isingDispRay ζ₁ (e : ℂ) ((β : ℂ) + (t₁ k : ℂ)) -
              (-Complex.I * (β : ℂ) + 2 * (e : ℂ) + Complex.I * (t₁ k : ℂ) + D₁ * (t₁ k : ℂ) ^ 2)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k : Fin p, (M_rem * (e ^ 2 + e * r + r ^ 3)) := Finset.sum_le_sum fun k _ => by
            have h1 := h1d_β e he (t₁ k) ((ht₁_le k).trans (hr_le.trans (by linarith only [hr₂_le_rw2, hrw_pos])))
            refine h1.trans (mul_le_mul_of_nonneg_left ?_ hMrem_nn)
            have h2' : e * |t₁ k| ≤ e * r := mul_le_mul_of_nonneg_left (ht₁_le k) he.1.le
            have h3' : |t₁ k| ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (ht₁_le k) 3
            linarith only [h2', h3']
        _ = C_R * (e ^ 2 + e * r + r ^ 3) := by simp [C_R]; ring
    have hdiff_hom : ‖L_hom_β - L_0_β‖ ≤ 2 * (p : ℝ) * M_w * τ := by
      have hrew : L_hom_β - L_0_β = ∑ k : Fin p,
          (isingDispRay ζ₁ 0 ((β : ℂ) + z₁ k) - isingDispRay ζ₁ 0 ((β : ℂ) + (t₁ k : ℂ))) := by
        dsimp only [L_hom_β, L_0_β]; rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      rw [hrew]
      calc ‖∑ k : Fin p, _‖
          ≤ ∑ k : Fin p, ‖isingDispRay ζ₁ 0 ((β : ℂ) + z₁ k) - isingDispRay ζ₁ 0 ((β : ℂ) + (t₁ k : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k : Fin p, (M_w * (2 * τ)) := Finset.sum_le_sum fun k _ => ?_
        _ = 2 * (p : ℝ) * M_w * τ := by simp; ring
      have hftc : isingDispRay ζ₁ 0 ((β : ℂ) + z₁ k) - isingDispRay ζ₁ 0 ((β : ℂ) + (t₁ k : ℂ)) =
          ∫ s : ℝ in (0 : ℝ)..1, dWG ((t₁ k : ℂ) + Complex.I * ((s * y₁ k : ℝ) : ℂ)) * (Complex.I * (y₁ k : ℂ)) := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun v : ℝ => isingDispRay ζ₁ 0 ((β : ℂ) + ((t₁ k : ℂ) + Complex.I * ((v * y₁ k : ℝ) : ℂ))))
              (dWG ((t₁ k : ℂ) + Complex.I * ((s * y₁ k : ℝ) : ℂ)) * (Complex.I * (y₁ k : ℂ))) s := by
          intro s hs
          rw [uIcc_of_le zero_le_one] at hs
          have hsp := (hslit_poly (by rw [norm_zero]; exact hρε_pos.le)
            (by have := hz₁_norm_rw k s hs; dsimp [r_w] at this; linarith only [this, hρw_pos])).2
          have hlin : HasDerivAt (fun v : ℝ => (β : ℂ) + ((t₁ k : ℂ) + Complex.I * ((v * y₁ k : ℝ) : ℂ)))
              (Complex.I * (y₁ k : ℂ)) s := by
            have h1 : HasDerivAt (fun v : ℝ => ((v * y₁ k : ℝ) : ℂ)) (y₁ k : ℂ) s := by
              simpa using ((hasDerivAt_id s).mul_const (y₁ k)).ofReal_comp
            simpa using ((h1.const_mul Complex.I).const_add (t₁ k : ℂ)).const_add (β : ℂ)
          have hcos_d : HasDerivAt (fun v : ℝ => (1 - (0 : ℂ)) * ζ₁ + ((1 - (0 : ℂ)) * ζ₁)⁻¹ -
              Complex.cos ((β : ℂ) + ((t₁ k : ℂ) + Complex.I * ((v * y₁ k : ℝ) : ℂ))))
              (Complex.sin ((β : ℂ) + ((t₁ k : ℂ) + Complex.I * ((s * y₁ k : ℝ) : ℂ))) *
                (Complex.I * (y₁ k : ℂ))) s :=
            (((Complex.hasDerivAt_cos _).scomp s hlin).const_sub
              ((1 - (0 : ℂ)) * ζ₁ + ((1 - (0 : ℂ)) * ζ₁)⁻¹)).congr_deriv (by simp [smul_eq_mul]; ring)
          exact ((hasDerivAt_isingGamma hsp).scomp s hcos_d).congr_deriv (by
            dsimp only [dWG, isingDispRay, isingDisp]
            simp only [smul_eq_mul, div_eq_mul_inv, one_mul]; exact mul_right_comm _ _ _)
        have hint : IntervalIntegrable (fun s : ℝ =>
            dWG ((t₁ k : ℂ) + Complex.I * ((s * y₁ k : ℝ) : ℂ)) * (Complex.I * (y₁ k : ℂ))) volume 0 1 :=
          ContinuousOn.intervalIntegrable_of_Icc zero_le_one
            ((hdW_cont.comp (by fun_prop) fun s hs => by
              rw [Metric.mem_closedBall, dist_zero_right]; exact hz₁_norm_rw k s hs).mul continuousOn_const)
        simpa [z₁] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
      rw [hftc]
      have hbd : ∀ s ∈ uIoc (0 : ℝ) 1,
          ‖dWG ((t₁ k : ℂ) + Complex.I * ((s * y₁ k : ℝ) : ℂ)) * (Complex.I * (y₁ k : ℂ))‖ ≤ M_w * (2 * τ) := by
        intro s hs
        rw [uIoc_of_le zero_le_one] at hs
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hMw_bd _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz₁_norm_rw k s ⟨hs.1.le, hs.2⟩))
          (hy₁_2τ k) (abs_nonneg _) hMw_nn
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hIm_D : (D₁ * (r : ℂ) ^ 2).im = (c / u) * r ^ 2 := by
      have hD_eq : D₁ = Complex.I * ((c / u : ℝ) : ℂ) := by dsimp [D₁]; push_cast; ring
      rw [hD_eq]; simp [Complex.mul_im, sq]
    have hIm_diff1 : |L_0_β.im - (c / u) * r ^ 2| ≤ (c / (4 * u)) * r ^ 2 := by
      have h1 : |L_0_β.im - (D₁ * (r : ℂ) ^ 2).im| ≤ ‖L_0_β - D₁ * (r : ℂ) ^ 2‖ := by
        rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
      rw [hIm_D] at h1
      refine h1.trans (hR0_bd.trans ?_)
      have h2 : C_R * r ≤ c / (4 * u) :=
        (mul_le_mul_of_nonneg_left hr_le hCR_nn).trans hr₂_CR
      calc C_R * r ^ 3 = (C_R * r) * r ^ 2 := by ring
        _ ≤ (c / (4 * u)) * r ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg r)
    have hIm_diff2 : |L_hom_β.im - L_0_β.im| ≤ (c / (4 * u)) * r ^ 2 := by
      have h1 : |L_hom_β.im - L_0_β.im| ≤ ‖L_hom_β - L_0_β‖ := by
        rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
      refine h1.trans (hdiff_hom.trans ?_)
      have hτ_bd : τ ≤ c * r₁ ^ 2 / (8 * (p : ℝ) * u * (M_w + 1)) := hτ.2.trans hδ_ann
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (p : ℝ) * u * (M_w + 1))).mp hτ_bd
      have h3 : 2 * (p : ℝ) * M_w * τ ≤ (c / (4 * u)) * r₁ ^ 2 := by
        have hpu : 0 ≤ 8 * (p : ℝ) * u * τ :=
          mul_nonneg (mul_nonneg (by positivity) hu_pos.le) hτ.1
        have h3' : 8 * (p : ℝ) * u * M_w * τ ≤ c * r₁ ^ 2 := by linarith only [h2, hpu]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * u)]
        linarith only [h3']
      have hr1_sq : r₁ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₁_pos.le hr_ge 2
      exact h3.trans (mul_le_mul_of_nonneg_left hr1_sq (by positivity))
    have hcu4 : (c / u) * r ^ 2 = 4 * ((c / (4 * u)) * r ^ 2) := by field_simp [hu_pos.ne']
    have hcu4_pos : 0 < (c / (4 * u)) * r ^ 2 := by positivity
    have hLhom_im_pos : 0 < L_hom_β.im := by
      linarith only [(abs_le.mp hIm_diff1).1, (abs_le.mp hIm_diff2).1, hcu4, hcu4_pos]
    have hLhom_im_lt : L_hom_β.im < 2 * Real.pi := by
      have hcu_le : (c / u) * r ^ 2 ≤ Real.pi / 4 := by
        have hr2_sq : r ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le 2
        have h1 : (c / u) * r₂ ^ 2 ≤ Real.pi / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hu_pos (by norm_num : (0 : ℝ) < 4)]
          linarith only [hr₂_pi]
        exact (mul_le_mul_of_nonneg_left hr2_sq (by positivity)).trans h1
      linarith only [(abs_le.mp hIm_diff1).2, (abs_le.mp hIm_diff2).2, hcu4, hcu_le, Real.pi_pos]
    -- Translate `0 < L_hom_β.im < 2π` to `sinh ((∑_k isingDispQ2 ζ₂ Z_k) / 2) ≠ 0`!
    have hdisp_conj : ∀ k : Fin p,
        isingDispQ2 ζ₂ (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k) =
          starRingEnd ℂ (isingDispRay ζ₁ 0 ((β : ℂ) + z₁ k)) - Complex.I * (Real.pi : ℂ) := by
      intro k
      unfold isingDispQ2 isingDispRay isingDisp
      rw [hrefl0 k, isingGammaQ2_neg_conj]; simp
    have hsum_Q2 : ∑ k : Fin p, isingDispQ2 ζ₂ (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k) =
        starRingEnd ℂ L_hom_β - (j : ℂ) * (2 * Real.pi * Complex.I) := by
      simp_rw [hdisp_conj]
      dsimp only [L_hom_β]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, map_add, map_sum, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
      have hpa : (p : ℂ) * (α : ℂ) = 2 * Real.pi * (j : ℂ) := by
        dsimp only [α]; push_cast; field_simp [Nat.cast_ne_zero.mpr hp_pos.ne']
      dsimp only [β]; push_cast; linear_combination -(Complex.I * hpa)
    intro hsh0
    rw [Complex.sinh, div_eq_zero_iff] at hsh0
    have hexp := sub_eq_zero.mp (hsh0.resolve_right two_ne_zero)
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    have hS_eq : ∑ k : Fin p, isingDispQ2 ζ₂ (liftTorusC p (isingTorusHomotopyQ2 p q₁ 1 τ w) k) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hm
    have hL_eq_c : starRingEnd ℂ L_hom_β = ((m + j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; linear_combination hS_eq - hsum_Q2
    have him := congrArg Complex.im hL_eq_c
    simp only [Complex.conj_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    have him' : L_hom_β.im = ((-(m + j) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast at him ⊢; linarith only [him]
    have hk_pos : (0 : ℝ) < ((-(m + j) : ℤ) : ℝ) := by nlinarith only [him', hLhom_im_pos, Real.pi_pos]
    have hk_lt1 : ((-(m + j) : ℤ) : ℝ) < 1 := by nlinarith only [him', hLhom_im_lt, Real.pi_pos]
    have h1 : (0 : ℤ) < -(m + j) := by exact_mod_cast hk_pos
    have h2 : -(m + j) < 1 := by exact_mod_cast hk_lt1
    omega

/-- **Unconditional Q2 Prime-Sector Homotopy Split (`prime_sector_homotopy_split_Q2_unconditional`):** -/
public theorem prime_sector_homotopy_split_Q2_unconditional
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi)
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
              isingConstrainedIntegrandQ2 p (((1 - ε : ℝ) : ℂ) * ζ)
                (fun a => ((w_star + v) a : ℂ))) +
            X_out (((1 - ε : ℝ) : ℂ) * ζ)) := by
  intro hp1 α ζ w_star
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_pos : 0 < p := hp.pos
  set C₁0 : ℝ := -2 * Real.cos α
  set q₁ : ℝ := -2 * Real.cos α - 1
  have hcos_neg : Real.cos α < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα.1 (hα.2.trans (by linarith [Real.pi_pos]))
  have hcos_gt_neg1 : -1 < Real.cos α := by
    have h1 := Real.strictAntiOn_cos ⟨by linarith [hα.1, Real.pi_pos], hα.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hα.2
    simpa [Real.cos_pi] using h1
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  have hC10_pos : 0 < C₁0 := by dsimp [C₁0]; linarith
  have hC10_lt2 : C₁0 < 2 := by dsimp [C₁0]; linarith
  have hq : |q₁| < 1 := abs_lt.mpr ⟨by dsimp [q₁]; linarith, by dsimp [q₁]; linarith⟩
  have hζ_eq : ζ = Complex.exp ((α : ℂ) * Complex.I) := by dsimp [ζ]; congr 1; ring
  have hζ_norm : ‖ζ‖ = 1 := by rw [hζ_eq]; exact Complex.norm_exp_ofReal_mul_I α
  have hζ_ne0 : ζ ≠ 0 := by rw [hζ_eq]; exact Complex.exp_ne_zero _
  have hζ_im : 0 < ζ.im := by rw [hζ_eq, Complex.exp_ofReal_mul_I_im]; exact hsin_pos
  have hζ_sum : ζ + ζ⁻¹ = ((-C₁0 : ℝ) : ℂ) := by
    rw [hζ_eq, ← Complex.exp_neg, show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    dsimp [C₁0]; push_cast; ring
  have hζ_slit4 : 1 - ζ ^ 4 ∈ Complex.slitPlane := one_sub_pow4_mem_slitPlane_of_Ioo_Q2 hα
  -- Step 1: Auxiliary mean bound `c_*` at `n = p`!
  obtain ⟨c_star, hc_star_pos, hc_star_le1, hgbar_bd⟩ :=
    isingAuxG_mean_strict_bound_Q2 (n := p) hp hp_odd j hj hα
  -- Step 2: Region 4b (saddle ball radii `r₁, r₂, ρ₁, ρ₂, δ_4b, ε_4b`)!
  obtain ⟨r₁, r₂, ρ₁, ρ₂, δ_4b, ε_4b, hr₁_pos, hr₁_eq, hρ₁_eq, hρ₂_eq, hr₁_le_req, hδ4b_pos, hε4b_pos,
      _, hball_in, h4b_ray, h4b_ann⟩ :=
    prime_region4b_Q2_saddle_ball hp hp5 j hj hα hr_req
  have hr₂_pos : 0 < r₂ := by linarith [hr₁_pos, hr₁_eq]
  have hρ₁_lt_ρ₂ : ρ₁ < ρ₂ := by rw [hρ₁_eq, hρ₂_eq]; nlinarith [hr₂_pos]
  have hρ₂_pos : 0 < ρ₂ := by rw [hρ₂_eq]; positivity
  -- Step 3: Region 4a (non-saddle equal-angle tube `O_eq_ns, r_eq`)!
  obtain ⟨O_eq_ns, r_eq, hO_ns_open, hr_eq_pos, hE_ns_sub, hO_ns_good⟩ :=
    prime_region4a_Q2_nonsaddle_tube hp hp_odd j hj hα hc_star_pos hρ₂_pos hgbar_bd
  -- Step 4: Regions 1–3 via ONE call to `regions123_outside_Q2`!
  let O_sad_pos : Set (Fin (p - 1) → ℝ) := {w | saddleDistSq p α w < ρ₂}
  let O_sad_neg : Set (Fin (p - 1) → ℝ) := {w | saddleDistSq p (-α) w < ρ₂}
  let O_all : Set (Fin (p - 1) → ℝ) := O_eq_ns ∪ (O_sad_pos ∪ O_sad_neg)
  have hO_all_open : IsOpen O_all :=
    hO_ns_open.union ((isOpen_lt (saddleDistSq_contDiff p α).continuous continuous_const).union
      (isOpen_lt (saddleDistSq_contDiff p (-α)).continuous continuous_const))
  have hE_all_sub : ∀ w ∈ angleCube (p - 1),
      (∀ k : Fin p, q₁ ≤ Real.cos (liftTorusQ2 p w k)) →
      (∀ i k : Fin p, Real.cos (liftTorusQ2 p w i) = Real.cos (liftTorusQ2 p w k) ∧
        Real.sin (liftTorusQ2 p w i) = Real.sin (liftTorusQ2 p w k)) → w ∈ O_all := by
    intro w hw h1 h2
    by_cases hpos : saddleDistSq p α w < ρ₂
    · exact Or.inr (Or.inl hpos)
    · by_cases hneg : saddleDistSq p (-α) w < ρ₂
      · exact Or.inr (Or.inr hneg)
      · exact Or.inl (hE_ns_sub w hw h1 h2 (not_lt.mp hpos) (not_lt.mp hneg))
  obtain ⟨δ, r_C, r_E, hδ_pos, hδ_lt_max, hrC_pos, hrE_pos, hreg123⟩ :=
    regions123_outside_Q2 (n := p) hp1 hC10_pos hC10_lt2 rfl hq hc_star_pos hc_star_le1
      (lt_min hδ4b_pos hr_eq_pos) hgbar_bd hO_all_open hE_all_sub
  have hδ_le_4b : δ ≤ δ_4b := hδ_lt_max.le.trans (min_le_left _ _)
  have hδ_lt_req : δ < r_eq := hδ_lt_max.trans_le (min_le_right _ _)
  -- Step 5: Saddle sets `S_+`, `S_-` and compact outer domain `K_out_bar`!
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
  -- Step 6: Slit- and pole-free check on `K_out_bar` at `s = ζ, t = 1`!
  let Φ : ℝ → (Fin (p - 1) → ℝ) → (Fin (p - 1) → ℂ) :=
    fun t => primeTorusHomotopyQ2 p q₁ α ρ₁ ρ₂ t δ
  have hΦ_neg_slit_pole : ∀ (s : ℂ) (t : ℝ) (w : Fin (p - 1) → ℝ),
      ((∀ k : Fin p, s + s⁻¹ - Complex.cos (liftTorusC p (Φ t (-w)) k) ∈ isingSlitDomainQ2) ∧
        Complex.sinh ((∑ k : Fin p, isingDispQ2 s (liftTorusC p (Φ t (-w)) k)) / 2) ≠ 0) ↔
      ((∀ k : Fin p, s + s⁻¹ - Complex.cos (liftTorusC p (Φ t w) k) ∈ isingSlitDomainQ2) ∧
        Complex.sinh ((∑ k : Fin p, isingDispQ2 s (liftTorusC p (Φ t w) k)) / 2) ≠ 0) := by
    intro s t w
    have hcos : ∀ k : Fin p, Complex.cos (liftTorusC p (Φ t (-w)) k) = Complex.cos (liftTorusC p (Φ t w) k) := by
      intro k; dsimp only [Φ]; rw [primeTorusHomotopyQ2_neg, liftTorusC_neg, Complex.cos_neg]
    simp_rw [isingDispQ2, hcos]
  have hneg_cube : ∀ w ∈ angleCube (p - 1), -w ∈ angleCube (p - 1) := fun w hw a _ => by
    simp only [Pi.neg_apply]
    exact ⟨by linarith only [(hw a trivial).2], by linarith only [(hw a trivial).1]⟩
  have hKout_good_at_ζ : ∀ w ∈ K_out_bar,
      (∀ k : Fin p, ζ + ζ⁻¹ - Complex.cos (liftTorusC p (Φ 1 w) k) ∈ isingSlitDomainQ2) ∧
      Complex.sinh ((∑ k : Fin p, isingDispQ2 ζ (liftTorusC p (Φ 1 w) k)) / 2) ≠ 0 := by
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
      simpa only [Φ, primeTorusHomotopyQ2_eq_unscaled] using h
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
        simpa only [Φ, primeTorusHomotopyQ2_eq_unscaled] using h
      · push Not at hpos hneg
        by_cases hns : w ∈ O_eq_ns
        · have hχ := saddleCutoff_mem_Icc p α ρ₁ ρ₂ w
          have h := hO_ns_good ζ (Metric.mem_ball_self hr_eq_pos) (1 * δ * saddleCutoff p α ρ₁ ρ₂ w)
            (by nlinarith [hδ_pos, hχ.1]) (by nlinarith [hδ_pos, hδ_lt_req, hχ.2]) w hns
          simpa only [Φ, primeTorusHomotopyQ2_eq_unscaled] using h
        · have hχ1 : saddleCutoff p α ρ₁ ρ₂ w = 1 := by
            unfold saddleCutoff
            rw [smoothCutoff1D_eq_one hρ₁_lt_ρ₂ hpos.le, smoothCutoff1D_eq_one hρ₁_lt_ρ₂ hneg.le, mul_one]
          have hw_not_all : w ∉ O_all := by
            rintro (h1 | h2 | h3)
            · exact hns h1
            · exact not_lt.mpr hpos.le h2
            · exact not_lt.mpr hneg.le h3
          have h := hreg123 ζ 1 ⟨zero_le_one, le_rfl⟩
            (by rw [hζ_sum, Complex.ofReal_re, neg_neg, sub_self, abs_zero]; exact hrC_pos.le)
            (by rw [hζ_sum, Complex.ofReal_im, neg_zero])
            (by rw [hζ_sum, Complex.ofReal_im, neg_zero]; exact hrE_pos.le)
            (by rw [hζ_sum, Complex.ofReal_im, neg_zero, zero_add, one_mul]; exact hδ_pos)
            w hw_cube hw_not_all
          simpa only [Φ, primeTorusHomotopyQ2_eq_of_cutoff_one _ _ _ _ _ _ _ hχ1] using h
  -- Step 6b: Tube lemma on compact `K_out_bar` at `s = ζ` → open ball `Metric.ball ζ r_out`!
  have hliftC_cont : ∀ k : Fin p, Continuous (fun z : Fin (p - 1) → ℂ => liftTorusC p z k) := by
    intro k; unfold liftTorusC; split_ifs with h
    · exact continuous_apply (⟨k.val, h⟩ : Fin (p - 1))
    · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
  have hΦ1_cont : Continuous (Φ 1) :=
    ((primeTorusHomotopyQ2_contDiff hp1 hq α ρ₁ ρ₂ δ).comp (contDiff_const.prodMk contDiff_id)).continuous
  let W_out : Set (ℂ × (Fin (p - 1) → ℝ)) :=
    {pr | pr.1 ≠ 0 ∧ 1 - pr.1 ^ 4 ∈ Complex.slitPlane ∧
      (∀ k : Fin p, pr.1 + pr.1⁻¹ - Complex.cos (liftTorusC p (Φ 1 pr.2) k) ∈ isingSlitDomainQ2) ∧
      Complex.sinh ((∑ k : Fin p, isingDispQ2 pr.1 (liftTorusC p (Φ 1 pr.2) k)) / 2) ≠ 0}
  have hWout_open : IsOpen W_out := by
    let S0 : Set (ℂ × (Fin (p - 1) → ℝ)) := {pr | pr.1 ≠ 0} ∩ {pr | 1 - pr.1 ^ 4 ∈ Complex.slitPlane}
    have hS0 : IsOpen S0 := (isOpen_ne.preimage continuous_fst).inter
      (Complex.isOpen_slitPlane.preimage (continuous_const.sub (continuous_fst.pow 4)))
    have hσ_c : ContinuousOn (fun pr : ℂ × (Fin (p - 1) → ℝ) => pr.1 + pr.1⁻¹) S0 :=
      continuous_fst.continuousOn.add (continuous_fst.continuousOn.inv₀ fun _ h => h.1)
    let S1 : Set (ℂ × (Fin (p - 1) → ℝ)) := S0 ∩ {pr | ∀ k : Fin p,
      pr.1 + pr.1⁻¹ - Complex.cos (liftTorusC p (Φ 1 pr.2) k) ∈ isingSlitDomainQ2}
    have hS1 : IsOpen S1 := by
      have heq : S1 = ⋂ k : Fin p, (S0 ∩ (fun pr : ℂ × (Fin (p - 1) → ℝ) =>
          pr.1 + pr.1⁻¹ - Complex.cos (liftTorusC p (Φ 1 pr.2) k)) ⁻¹' isingSlitDomainQ2) := by
        ext pr; simp [S1]
        constructor
        · rintro ⟨h0, hk⟩ k; exact ⟨h0, hk k⟩
        · intro h; exact ⟨(h ⟨0, hp_pos⟩).1, fun k => (h k).2⟩
      rw [heq]
      exact isOpen_iInter_of_finite fun k =>
        (hσ_c.sub (Complex.continuous_cos.comp ((hliftC_cont k).comp (hΦ1_cont.comp continuous_snd))).continuousOn).isOpen_inter_preimage
          hS0 isingSlitDomainQ2_isOpen
    have hsh_c : ContinuousOn (fun pr : ℂ × (Fin (p - 1) → ℝ) =>
        Complex.sinh ((∑ k : Fin p, isingDispQ2 pr.1 (liftTorusC p (Φ 1 pr.2) k)) / 2)) S1 :=
      Complex.continuous_sinh.comp_continuousOn
        ((continuousOn_finsetSum _ fun k _ =>
          differentiableOn_isingGammaQ2.continuousOn.comp
            ((hσ_c.mono fun _ (h : _ ∈ S1) => h.1).sub
              (Complex.continuous_cos.comp ((hliftC_cont k).comp (hΦ1_cont.comp continuous_snd))).continuousOn)
            fun pr (h : pr ∈ S1) => h.2 k).div_const (2 : ℂ))
    have hWeq : W_out = S1 ∩ (fun pr : ℂ × (Fin (p - 1) → ℝ) =>
        Complex.sinh ((∑ k : Fin p, isingDispQ2 pr.1 (liftTorusC p (Φ 1 pr.2) k)) / 2)) ⁻¹' {z | z ≠ 0} := by
      ext pr; simp [W_out, S1, S0, and_assoc]
    rw [hWeq]
    exact hsh_c.isOpen_inter_preimage hS1 isOpen_ne
  obtain ⟨U_out, hUout_open, hζ_Uout, O_out, _, hK_Oout, hUO_out_sub⟩ :=
    compact_tube_open hWout_open hKout_comp fun w hw =>
      ⟨hζ_ne0, hζ_slit4, (hKout_good_at_ζ w hw).1, (hKout_good_at_ζ w hw).2⟩
  obtain ⟨r_out, hr_out_pos, hr_out_sub⟩ := Metric.isOpen_iff.mp hUout_open ζ hζ_Uout
  -- Step 7: Define `X_out` on `Metric.ball ζ r_out` and prove holomorphicity!
  let X_out : ℂ → ℂ := fun s =>
    ∫ w in K_out_bar, isingConstrainedIntegrandQ2 p s (Φ 1 w) * Matrix.det (torusJac (Φ 1) w)
  have hdet_J1_cont : Continuous (fun w : Fin (p - 1) → ℝ => Matrix.det (torusJac (Φ 1) w)) := by
    have hJ_c : ∀ a b : Fin (p - 1), Continuous (fun w : Fin (p - 1) → ℝ => torusJac (Φ 1) w a b) := fun a b => by
      have hφa : ContDiff ℝ 2 (fun w => Φ 1 w a) :=
        (contDiff_apply ℝ (fun _ : Fin (p - 1) => ℂ) a).comp
          ((primeTorusHomotopyQ2_contDiff hp1 hq α ρ₁ ρ₂ δ).comp (contDiff_const.prodMk contDiff_id))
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
    · have hdisp_c : ∀ k : Fin p, ContinuousOn (fun pr : (Fin (p - 1) → ℝ) × ℂ =>
          isingDispQ2 pr.2 (liftTorusC p (Φ 1 pr.1) k)) (K_out_bar ×ˢ Metric.ball ζ r_out) := fun k =>
        differentiableOn_isingGammaQ2.continuousOn.comp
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
          Complex.cosh ((∑ k : Fin p, isingDispQ2 pr.2 (liftTorusC p (Φ 1 pr.1) k)) / 2) /
          Complex.sinh ((∑ k : Fin p, isingDispQ2 pr.2 (liftTorusC p (Φ 1 pr.1) k)) / 2))
          (K_out_bar ×ˢ Metric.ball ζ r_out) :=
        (Complex.continuous_cosh.comp_continuousOn ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const 2)).div
          (Complex.continuous_sinh.comp_continuousOn ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const 2))
          fun pr hpr => (hW_mem pr.2 hpr.2 pr.1 hpr.1).2.2.2
      have h1b_c : ContinuousOn (fun pr : (Fin (p - 1) → ℝ) × ℂ =>
          ∏ k : Fin p, (Complex.sinh (isingDispQ2 pr.2 (liftTorusC p (Φ 1 pr.1) k)))⁻¹)
          (K_out_bar ×ˢ Metric.ball ζ r_out) :=
        continuousOn_finsetProd _ fun k _ =>
          (Complex.continuous_sinh.comp_continuousOn (hdisp_c k)).inv₀ fun pr hpr =>
            sinh_isingGammaQ2_ne_zero ((hW_mem pr.2 hpr.2 pr.1 hpr.1).2.2.1 k)
      have hpair_c : ContinuousOn (fun pr : (Fin (p - 1) → ℝ) × ℂ =>
          ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
            isingPairKernel (liftTorusC p (Φ 1 pr.1) q'.1) (liftTorusC p (Φ 1 pr.1) q'.2)
              (isingDispQ2 pr.2 (liftTorusC p (Φ 1 pr.1) q'.1))
              (isingDispQ2 pr.2 (liftTorusC p (Φ 1 pr.1) q'.2)) ^ 2)
          (K_out_bar ×ˢ Metric.ball ζ r_out) :=
        continuousOn_finsetProd _ fun q' _ => ContinuousOn.pow (by
          unfold isingPairKernel
          refine ContinuousOn.div ?_ ?_ fun pr hpr =>
            ising_pair_sinh_ne_zero_on_slitDomainQ2
              ((hW_mem pr.2 hpr.2 pr.1 hpr.1).2.2.1 q'.1) ((hW_mem pr.2 hpr.2 pr.1 hpr.1).2.2.1 q'.2)
          · exact (Complex.continuous_sin.comp
              ((((hliftC_cont q'.1).comp (hΦ1_cont.comp continuous_fst)).sub
                ((hliftC_cont q'.2).comp (hΦ1_cont.comp continuous_fst))).div_const 2)).continuousOn
          · exact Complex.continuous_sinh.comp_continuousOn (((hdisp_c q'.1).add (hdisp_c q'.2)).div_const 2)) 2
      exact ((((hpref_c.mul continuousOn_const).mul hcoth_c).mul h1b_c).mul hpair_c).mul
        (hdet_J1_cont.comp continuous_fst).continuousOn
    · intro w hw
      have hdisp_d : ∀ k : Fin p, DifferentiableOn ℂ (fun s =>
          isingDispQ2 s (liftTorusC p (Φ 1 w) k)) (Metric.ball ζ r_out) := fun k =>
        differentiableOn_isingGammaQ2.comp
          ((differentiableOn_id.add (differentiableOn_id.inv fun s hs => (hW_mem s hs w hw).1)).sub
            (differentiableOn_const _))
          fun s hs => (hW_mem s hs w hw).2.2.1 k
      have hpref_d : DifferentiableOn ℂ (fun s => isingPrefactorAt s / (p.factorial : ℂ)) (Metric.ball ζ r_out) := by
        unfold isingPrefactorAt
        exact ((((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 4)).cpow_const
          fun s hs => (hW_mem s hs w hw).2.1).div differentiableOn_id
          fun s hs => (hW_mem s hs w hw).1).div_const _
      have hsum_d : DifferentiableOn ℂ (fun s =>
          (∑ k : Fin p, isingDispQ2 s (liftTorusC p (Φ 1 w) k)) / 2) (Metric.ball ζ r_out) :=
        (DifferentiableOn.fun_sum fun k _ => hdisp_d k).div_const 2
      have hcoth_d : DifferentiableOn ℂ (fun s =>
          Complex.cosh ((∑ k : Fin p, isingDispQ2 s (liftTorusC p (Φ 1 w) k)) / 2) /
          Complex.sinh ((∑ k : Fin p, isingDispQ2 s (liftTorusC p (Φ 1 w) k)) / 2)) (Metric.ball ζ r_out) :=
        hsum_d.ccosh.div hsum_d.csinh fun s hs => (hW_mem s hs w hw).2.2.2
      have h1b_d : DifferentiableOn ℂ (fun s =>
          ∏ k : Fin p, (Complex.sinh (isingDispQ2 s (liftTorusC p (Φ 1 w) k)))⁻¹) (Metric.ball ζ r_out) :=
        differentiableOn_finsetProd' Finset.univ fun k _ =>
          (hdisp_d k).csinh.inv fun s hs => sinh_isingGammaQ2_ne_zero ((hW_mem s hs w hw).2.2.1 k)
      have hpair_d : DifferentiableOn ℂ (fun s =>
          ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
            isingPairKernel (liftTorusC p (Φ 1 w) q'.1) (liftTorusC p (Φ 1 w) q'.2)
              (isingDispQ2 s (liftTorusC p (Φ 1 w) q'.1))
              (isingDispQ2 s (liftTorusC p (Φ 1 w) q'.2)) ^ 2) (Metric.ball ζ r_out) :=
        differentiableOn_finsetProd' _ fun q' _ => (by
          unfold isingPairKernel
          exact (differentiableOn_const _).div (((hdisp_d q'.1).add (hdisp_d q'.2)).div_const 2).csinh
            fun s hs => ising_pair_sinh_ne_zero_on_slitDomainQ2
              ((hW_mem s hs w hw).2.2.1 q'.1) ((hW_mem s hs w hw).2.2.1 q'.2) : DifferentiableOn ℂ _ _).pow 2
      exact ((((hpref_d.mul (differentiableOn_const _)).mul hcoth_d).mul h1b_d).mul hpair_d).mul
        (differentiableOn_const _)
  -- Step 8: Choose `ε₀ > 0` small enough for the homotopy on `[0, 1] × angleCube (p - 1)`!
  let U_ray : Set ℂ := {s | 0 < s.im} ∩ ({s | s ≠ 0} ∩
      (fun s : ℂ => |-(s + s⁻¹).re - C₁0|) ⁻¹' Iio r_C ∩
      (fun s : ℂ => |(s + s⁻¹).im|) ⁻¹' Iio r_E)
  have hUray_open : IsOpen U_ray := by
    have h0 : IsOpen {s : ℂ | s ≠ 0} := isOpen_ne
    have hσ : ContinuousOn (fun s : ℂ => s + s⁻¹) {s : ℂ | s ≠ 0} :=
      continuousOn_id.add (continuousOn_id.inv₀ fun _ h => h)
    have h1 : IsOpen ({s : ℂ | s ≠ 0} ∩ (fun s : ℂ => |-(s + s⁻¹).re - C₁0|) ⁻¹' Iio r_C) :=
      (continuous_abs.comp_continuousOn
        (((Complex.continuous_re.comp_continuousOn hσ).neg).sub continuousOn_const)).isOpen_inter_preimage h0 isOpen_Iio
    have h2 : IsOpen ({s : ℂ | s ≠ 0} ∩ (fun s : ℂ => |(s + s⁻¹).im|) ⁻¹' Iio r_E) :=
      (continuous_abs.comp_continuousOn
        (Complex.continuous_im.comp_continuousOn hσ)).isOpen_inter_preimage h0 isOpen_Iio
    have heq : U_ray = {s | 0 < s.im} ∩ (({s | s ≠ 0} ∩ (fun s : ℂ => |-(s + s⁻¹).re - C₁0|) ⁻¹' Iio r_C) ∩
        ({s | s ≠ 0} ∩ (fun s : ℂ => |(s + s⁻¹).im|) ⁻¹' Iio r_E)) := by ext s; simp [U_ray]; tauto
    rw [heq]; exact (isOpen_lt continuous_const Complex.continuous_im).inter (h1.inter h2)
  have hζ_Uray : ζ ∈ U_ray := ⟨hζ_im, ⟨⟨hζ_ne0, by
      show |-(ζ + ζ⁻¹).re - C₁0| < r_C
      rw [hζ_sum, Complex.ofReal_re, neg_neg, sub_self, abs_zero]; exact hrC_pos⟩,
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
  -- Step 9: Apply `torus_homotopy_integral_eq_of_piola` at `s = (1 - ε) * ζ` and split `angleCube (p - 1)`!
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
  have hs_im_neg : (s + s⁻¹).im < 0 := im_add_inv_neg_of_norm_lt_one_im_pos hs_ray.1 hs_norm
  have hs_E_pos : 0 < -(s + s⁻¹).im := neg_pos.mpr hs_im_neg
  have hhom_good : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ angleCube (p - 1),
      (∀ k : Fin p, s + s⁻¹ - Complex.cos (liftTorusC p (Φ t w) k) ∈ isingSlitDomainQ2) ∧
      Complex.sinh ((∑ k : Fin p, isingDispQ2 s (liftTorusC p (Φ t w) k)) / 2) ≠ 0 := by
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
      simpa only [Φ, primeTorusHomotopyQ2_eq_unscaled, s] using h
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
        simpa only [Φ, primeTorusHomotopyQ2_eq_unscaled, s] using h
      · push Not at hpos hneg
        by_cases hns : w ∈ O_eq_ns
        · have hχ := saddleCutoff_mem_Icc p α ρ₁ ρ₂ w
          have h1 : t * δ * saddleCutoff p α ρ₁ ρ₂ w ≤ δ := by
            have htd : t * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le ht.2
            nlinarith [hχ.2, mul_nonneg ht.1 hδ_pos.le]
          have h := hO_ns_good s hs_req (t * δ * saddleCutoff p α ρ₁ ρ₂ w)
            (mul_nonneg (mul_nonneg ht.1 hδ_pos.le) hχ.1) (h1.trans_lt hδ_lt_req) w hns
          simpa only [Φ, primeTorusHomotopyQ2_eq_unscaled] using h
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
          simpa only [Φ, primeTorusHomotopyQ2_eq_of_cutoff_one _ _ _ _ _ _ _ hχ1] using h
  let U_s : Set (Fin (p - 1) → ℂ) :=
    {z | (∀ k : Fin p, s + s⁻¹ - Complex.cos (liftTorusC p z k) ∈ isingSlitDomainQ2) ∧
      Complex.sinh ((∑ k : Fin p, isingDispQ2 s (liftTorusC p z k)) / 2) ≠ 0}
  have hUs_open : IsOpen U_s := by
    let S1 : Set (Fin (p - 1) → ℂ) :=
      {z | ∀ k : Fin p, s + s⁻¹ - Complex.cos (liftTorusC p z k) ∈ isingSlitDomainQ2}
    have h1 : IsOpen S1 := by
      have heq : S1 = ⋂ k : Fin p, {z | s + s⁻¹ - Complex.cos (liftTorusC p z k) ∈ isingSlitDomainQ2} := by
        ext z; simp [S1]
      rw [heq]
      exact isOpen_iInter_of_finite fun k =>
        isingSlitDomainQ2_isOpen.preimage (continuous_const.sub (Complex.continuous_cos.comp (hliftC_cont k)))
    have h2_c : ContinuousOn (fun z : Fin (p - 1) → ℂ =>
        Complex.sinh ((∑ k : Fin p, isingDispQ2 s (liftTorusC p z k)) / 2)) S1 :=
      Complex.continuous_sinh.comp_continuousOn
        ((continuousOn_finsetSum _ fun k _ =>
          differentiableOn_isingGammaQ2.continuousOn.comp
            (continuous_const.sub (Complex.continuous_cos.comp (hliftC_cont k))).continuousOn
            fun z (hz : z ∈ S1) => hz k).div_const 2)
    exact h2_c.isOpen_inter_preimage h1 isOpen_ne
  have hF_c1 : ContDiffOn ℂ 1 (isingConstrainedIntegrandQ2 p s) U_s := by
    have hlift_c1 : ∀ k : Fin p, ContDiff ℂ 1 (fun z : Fin (p - 1) → ℂ => liftTorusC p z k) := by
      intro k; unfold liftTorusC; split_ifs with h
      · exact contDiff_apply ℂ (fun _ : Fin (p - 1) => ℂ) (⟨k.val, h⟩ : Fin (p - 1))
      · exact (ContDiff.sum fun a _ => contDiff_apply ℂ (fun _ : Fin (p - 1) => ℂ) a).neg
    have hgam_c1 : ContDiffOn ℂ 1 isingGammaQ2 isingSlitDomainQ2 :=
      ((differentiableOn_isingGammaQ2.analyticOnNhd isingSlitDomainQ2_isOpen).contDiffOn
        isingSlitDomainQ2_isOpen.uniqueDiffOn).of_le le_top
    have hdisp_c1 : ∀ k : Fin p, ContDiffOn ℂ 1 (fun z => isingDispQ2 s (liftTorusC p z k)) U_s := fun k =>
      hgam_c1.comp ((contDiff_const.sub ((Complex.contDiff_cos.of_le le_top).comp (hlift_c1 k))).contDiffOn)
        fun z hz => hz.1 k
    have hsum_c1 : ContDiffOn ℂ 1 (fun z => (∑ k : Fin p, isingDispQ2 s (liftTorusC p z k)) / 2) U_s :=
      (ContDiffOn.sum fun k _ => hdisp_c1 k).div contDiffOn_const fun _ _ => two_ne_zero
    have hcoth_c1 : ContDiffOn ℂ 1 (fun z =>
        Complex.cosh ((∑ k : Fin p, isingDispQ2 s (liftTorusC p z k)) / 2) /
        Complex.sinh ((∑ k : Fin p, isingDispQ2 s (liftTorusC p z k)) / 2)) U_s :=
      ((Complex.contDiff_cosh.of_le le_top).comp_contDiffOn hsum_c1).div
        ((Complex.contDiff_sinh.of_le le_top).comp_contDiffOn hsum_c1) fun z hz => hz.2
    have h1b_c1 : ContDiffOn ℂ 1 (fun z =>
        ∏ k : Fin p, (Complex.sinh (isingDispQ2 s (liftTorusC p z k)))⁻¹) U_s :=
      contDiffOn_finsetProd Finset.univ fun k _ =>
        ((Complex.contDiff_sinh.of_le le_top).comp_contDiffOn (hdisp_c1 k)).inv
          fun z hz => sinh_isingGammaQ2_ne_zero (hz.1 k)
    have hpair_c1 : ContDiffOn ℂ 1 (fun z =>
        ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
          isingPairKernel (liftTorusC p z q'.1) (liftTorusC p z q'.2)
            (isingDispQ2 s (liftTorusC p z q'.1)) (isingDispQ2 s (liftTorusC p z q'.2)) ^ 2) U_s :=
      contDiffOn_finsetProd _ fun q' _ => (by
        unfold isingPairKernel
        exact ((Complex.contDiff_sin.of_le le_top).comp_contDiffOn
          ((((hlift_c1 q'.1).sub (hlift_c1 q'.2)).contDiffOn).div contDiffOn_const fun _ _ => two_ne_zero)).div
          ((Complex.contDiff_sinh.of_le le_top).comp_contDiffOn
            (((hdisp_c1 q'.1).add (hdisp_c1 q'.2)).div contDiffOn_const fun _ _ => two_ne_zero))
          fun z hz => ising_pair_sinh_ne_zero_on_slitDomainQ2 (hz.1 q'.1) (hz.1 q'.2) : ContDiffOn ℂ 1 _ U_s).pow 2
    exact (((contDiffOn_const.mul hcoth_c1).mul h1b_c1).mul hpair_c1)
  have hpiola := torus_homotopy_integral_eq_of_piola hUs_open hF_c1
    (fun z i => isingConstrainedIntegrandQ2_periodic p s z i)
    (primeTorusHomotopyQ2_contDiff hp1 hq α ρ₁ ρ₂ δ)
    (fun t w i => primeTorusHomotopyQ2_shift hp1 q₁ α ρ₁ ρ₂ t δ w i)
    (fun t ht w hw => hhom_good t ht w hw)
  have hX_eq_def : isingConstrainedSectorIntegral p s =
      ∫ w in angleCube (p - 1), isingConstrainedIntegrandQ2 p s (Φ 1 w) * Matrix.det (torusJac (Φ 1) w) := by
    unfold isingConstrainedSectorIntegral
    calc ∫ w in angleCube (p - 1), isingConstrainedIntegrand p s (fun a => (w a : ℂ))
        = ∫ w in angleCube (p - 1), isingConstrainedIntegrandQ2 p s (fun a => (w a : ℂ)) :=
          setIntegral_congr_fun (measurableSet_angleCube _) fun w _ =>
            (isingConstrainedIntegrandQ2_eq_of_im_neg p hs_im_neg w).symm
      _ = ∫ w in angleCube (p - 1), isingConstrainedIntegrandQ2 p s (Φ 0 w) * Matrix.det (torusJac (Φ 0) w) :=
          setIntegral_congr_fun (measurableSet_angleCube _) fun w _ => by
            have h0 : Φ 0 = fun v a => (v a : ℂ) := funext fun v => primeTorusHomotopyQ2_zero p q₁ α ρ₁ ρ₂ δ v
            rw [h0, det_torusJac_of_eq_ofReal_nhd EventuallyEq.rfl, mul_one]
      _ = ∫ w in angleCube (p - 1), isingConstrainedIntegrandQ2 p s (Φ 1 w) * Matrix.det (torusJac (Φ 1) w) := hpiola
  rw [hX_eq_def]
  let G_def : (Fin (p - 1) → ℝ) → ℂ := fun w =>
    isingConstrainedIntegrandQ2 p s (Φ 1 w) * Matrix.det (torusJac (Φ 1) w)
  have hG_int : IntegrableOn G_def (angleCube (p - 1)) volume :=
    ((hF_c1.continuousOn.comp hΦ1_cont.continuousOn fun w hw => hhom_good 1 ⟨zero_le_one, le_rfl⟩ w hw).mul
      hdet_J1_cont.continuousOn).integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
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
  have hG_eq_id_pos : ∀ w ∈ S_pos, G_def w = isingConstrainedIntegrandQ2 p s (fun a => (w a : ℂ)) := by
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
      ext a; simp [Φ, primeTorusHomotopyQ2, hχ0]
    dsimp only [G_def]
    rw [hev.self_of_nhds, det_torusJac_of_eq_ofReal_nhd hev, mul_one]
  have hG_eq_id_neg : ∀ w ∈ S_neg, G_def w = isingConstrainedIntegrandQ2 p s (fun a => (w a : ℂ)) := by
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
      ext a; simp [Φ, primeTorusHomotopyQ2, hχ0]
    dsimp only [G_def]
    rw [hev.self_of_nhds, det_torusJac_of_eq_ofReal_nhd hev, mul_one]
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
      have hin : w ∈ S_pos ∪ S_neg := by by_contra hno; exact hnot_c ⟨hcub, hno⟩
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
      have _ : Nontrivial (zeroSumSubspace p) := Module.finrank_pos_iff.mp (by rw [hdim]; omega)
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
    exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hdiff_zero⟩
  have hSneg_eq : (∫ w in S_neg, isingConstrainedIntegrandQ2 p s (fun a => (w a : ℂ))) =
      ∫ w in S_pos, isingConstrainedIntegrandQ2 p s (fun a => (w a : ℂ)) := by
    have hmp : MeasurePreserving (Neg.neg : (Fin (p - 1) → ℝ) → (Fin (p - 1) → ℝ)) volume volume :=
      Measure.measurePreserving_neg volume
    have hemb : MeasurableEmbedding (Neg.neg : (Fin (p - 1) → ℝ) → (Fin (p - 1) → ℝ)) :=
      (Homeomorph.neg (Fin (p - 1) → ℝ)).measurableEmbedding
    rw [← hmp.setIntegral_preimage_emb hemb (fun w : Fin (p - 1) → ℝ =>
        isingConstrainedIntegrandQ2 p s (fun a => (w a : ℂ))) S_pos]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hcast : (fun a : Fin (p - 1) => (((-w) a : ℝ) : ℂ)) = -(fun a : Fin (p - 1) => (w a : ℂ)) := by
      ext a; simp
    dsimp only; rw [hcast, isingConstrainedIntegrandQ2_neg]
  have hSpos_trans : (∫ w in S_pos, isingConstrainedIntegrandQ2 p s (fun a => (w a : ℂ))) =
      ∫ v in L ⁻¹' Metric.closedBall (0 : zeroSumSubspace p) r₁,
        isingConstrainedIntegrandQ2 p s (fun a => ((w_star + v) a : ℂ)) := by
    have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure (Fin (p - 1) → ℝ)) w_star
    have hemb : MeasurableEmbedding (fun v : Fin (p - 1) → ℝ => w_star + v) :=
      (Homeomorph.addLeft w_star).measurableEmbedding
    have hpre : (fun v : Fin (p - 1) → ℝ => w_star + v) ⁻¹' S_pos =
        L ⁻¹' Metric.closedBall (0 : zeroSumSubspace p) r₁ := by ext v; simp [S_pos]
    rw [← hmp.setIntegral_preimage_emb hemb (fun w => isingConstrainedIntegrandQ2 p s (fun a => (w a : ℂ))) S_pos, hpre]
  rw [hsplit1, hsplit2,
    setIntegral_congr_fun hSpos_closed.measurableSet hG_eq_id_pos,
    setIntegral_congr_fun hSneg_closed.measurableSet hG_eq_id_neg,
    hSneg_eq, MeasureTheory.setIntegral_congr_set hKout_ae, hSpos_trans]
  dsimp only [X_out, G_def]; ring

/-- **Exact Pointwise Polar Decomposition of the Q2 Constrained `p`-Particle Integrand:**
Splits `2 * (√p)⁻¹ * r^(p-2) * isingConstrainedIntegrandQ2 p ((1 - ε) ζ) (w_* + v)` at
`v = L⁻¹(r • ω)` into the exact `1 / isingMorseDenomQ2` pole term + the manifestly regular
`cothReg` term! -/
lemma isingConstrainedIntegrandQ2_polar_decomp {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (j : ℤ) {ε r : ℝ} (ω : ZeroSumSphere p)
    (hL_ne : isingMorseDenomQ2 p j ε r ω ≠ 0)
    (hsh_ne : Complex.sinh (isingMorseDenomQ2 p j ε r ω / 2) ≠ 0) :
    let hp1 : 1 ≤ p := by omega
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let w_star : Fin (p - 1) → ℝ := fun _ => α
    let v : Fin (p - 1) → ℝ := (liftToZeroSum p hp1).symm (r • ω.1)
    let h : ℕ := (p ^ 2 - 3) / 2
    (2 : ℂ) * ((Real.sqrt p : ℂ)⁻¹ * ((r : ℂ) ^ (p - 2) *
        isingConstrainedIntegrandQ2 p (((1 - ε : ℝ) : ℂ) * ζ) (fun a => ((w_star + v) a : ℂ)))) =
      (isingSaddleLocalAmpQ2 p j (ε : ℂ) (r : ℂ) ω * (vandermondeSq p (fun k => ω.1.1 k) : ℂ) *
        (r : ℂ) ^ (2 * h + 1)) / isingMorseDenomQ2 p j ε r ω +
      (cothReg (isingMorseDenomQ2 p j ε r ω) / 2) * isingSaddleLocalAmpQ2 p j (ε : ℂ) (r : ℂ) ω *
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
      isingDispQ2 (((1 - ε : ℝ) : ℂ) * ζ) (liftTorusC p (fun a => ((w_star + v) a : ℂ)) k) =
        isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ)) := by
    intro k
    unfold isingDispQ2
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
    rw [hcos]; congr 2; push_cast; rfl
  have hcoth_eq :
      let L_sum := ∑ k : Fin p, isingDispQ2 (((1 - ε : ℝ) : ℂ) * ζ)
        (liftTorusC p (fun a => ((w_star + v) a : ℂ)) k)
      Complex.cosh (L_sum / 2) / Complex.sinh (L_sum / 2) =
        2 / isingMorseDenomQ2 p j ε r ω + cothReg (isingMorseDenomQ2 p j ε r ω) := by
    dsimp only
    simp_rw [hΓ_eq]
    have hL_shift : (∑ k : Fin p, isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ))) / 2 =
        isingMorseDenomQ2 p j ε r ω / 2 + ((-j : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      have hLdef : isingMorseDenomQ2 p j ε r ω =
          (∑ k : Fin p, isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ))) +
            Complex.I * (p : ℂ) * (α : ℂ) := rfl
      rw [hLdef]
      have hpa : (p : ℂ) * (α : ℂ) = 2 * Real.pi * (j : ℂ) := by
        dsimp only [α]; push_cast; field_simp [Nat.cast_ne_zero.mpr hp_pos.ne']
      push_cast; linear_combination -(Complex.I * hpa / 2)
    rw [hL_shift, cosh_div_sinh_add_int_mul_pi_mul_I, coth_eq_two_div_add_cothReg hL_ne hsh_ne]
  have hpair_prod :
      (∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
        isingPairKernel
          (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.1)
          (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.2)
          (isingDispQ2 (((1 - ε : ℝ) : ℂ) * ζ) (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.1))
          (isingDispQ2 (((1 - ε : ℝ) : ℂ) * ζ) (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.2)) ^ 2) =
      (r : ℂ) ^ (p * (p - 1)) * (vandermondeSq p (fun k => ω.1.1 k) : ℂ) *
      (∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
        (complexSinc ((r : ℂ) * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
          (2 * Complex.sinh ((isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.1 : ℂ)) +
            isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.2 : ℂ))) / 2))) ^ 2) := by
    have hfactor : ∀ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
        isingPairKernel
          (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.1)
          (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.2)
          (isingDispQ2 (((1 - ε : ℝ) : ℂ) * ζ) (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.1))
          (isingDispQ2 (((1 - ε : ℝ) : ℂ) * ζ) (liftTorusC p (fun a => ((w_star + v) a : ℂ)) q'.2)) ^ 2 =
        ((r : ℂ) ^ 2 * (((ω.1.1 q'.2 : ℂ) - (ω.1.1 q'.1 : ℂ)) ^ 2)) *
        (complexSinc ((r : ℂ) * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
          (2 * Complex.sinh ((isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.1 : ℂ)) +
            isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.2 : ℂ))) / 2))) ^ 2 := by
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
  unfold isingConstrainedIntegrandQ2 isingSaddleLocalAmpQ2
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
          (2 / isingMorseDenomQ2 p j ε r ω + cothReg (isingMorseDenomQ2 p j ε r ω)) *
          (∏ k : Fin p, (Complex.sinh (isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ))))⁻¹) *
          ((r : ℂ) ^ (p * (p - 1)) * (vandermondeSq p (fun k => ω.1.1 k) : ℂ) *
            ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
              (complexSinc ((r : ℂ) * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
                (2 * Complex.sinh ((isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.1 : ℂ)) +
                  isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.2 : ℂ))) / 2))) ^ 2))))
      = ((r : ℂ) ^ (p - 2) * (r : ℂ) ^ (p * (p - 1))) *
        ((2 : ℂ) * (Real.sqrt p : ℂ)⁻¹ *
          (isingPrefactorAt ((1 - (ε : ℂ)) * ζ) / (p.factorial : ℂ)) *
          ((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) *
          (∏ k : Fin p, (Complex.sinh (isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ))))⁻¹) *
          (∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
            (complexSinc ((r : ℂ) * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
              (2 * Complex.sinh ((isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.1 : ℂ)) +
                isingDispQ2 ((1 - (ε : ℂ)) * ζ) ((α : ℂ) + (r : ℂ) * (ω.1.1 q'.2 : ℂ))) / 2))) ^ 2) *
          (vandermondeSq p (fun k => ω.1.1 k) : ℂ) *
          (2 / isingMorseDenomQ2 p j ε r ω + cothReg (isingMorseDenomQ2 p j ε r ω))) := by ring
    _ = _ := by rw [hr_comb]; ring

/-- **Polydisk Holomorphicity & Regularity of `isingSaddleLocalAmpQ2` and `isingMorseDenomCQ2`:**
Constructs explicit radii `ρ_e, ρ_r > 0` via the reflection `β = π - α ∈ (0, π / 2)` such that
on `Metric.ball 0 ρ_e ×ˢ Metric.ball 0 ρ_r ×ˢ Set.univ`:
- `(1 - ε) * ζ ≠ 0`, `1 - ((1 - ε) * ζ)^4 ∈ Complex.slitPlane`, all dispersion coordinates lie in
  `isingSlitDomainQ2`, AND `‖isingMorseDenomCQ2 p j ε r ω‖ < 2 * π`;
- Both `isingSaddleLocalAmpQ2` and `isingMorseDenomCQ2` are jointly continuous and holomorphic in
  EACH complex variable `ε ∈ Metric.ball 0 ρ_e` and `r ∈ Metric.ball 0 ρ_r`! -/
private lemma isingSaddleQ2_polydisk_holomorphic {p : ℕ} (hp : Nat.Prime p) (_hp5 : 5 ≤ p) (j : ℤ)
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    ∃ ρ_e ρ_r : ℝ, 0 < ρ_e ∧ 0 < ρ_r ∧
      (∀ ε ∈ Metric.ball (0 : ℂ) ρ_e, ∀ r ∈ Metric.ball (0 : ℂ) ρ_r, ∀ ω : ZeroSumSphere p,
        (1 - ε) * ζ ≠ 0 ∧ 1 - ((1 - ε) * ζ) ^ 4 ∈ Complex.slitPlane ∧
        (∀ k : Fin p, ((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ -
          Complex.cos ((α : ℂ) + r * (ω.1.1 k : ℂ)) ∈ isingSlitDomainQ2) ∧
        ‖isingMorseDenomCQ2 p j ε r ω‖ < 2 * Real.pi) ∧
      ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p => isingSaddleLocalAmpQ2 p j t.1 t.2.1 t.2.2)
        (Metric.ball (0 : ℂ) ρ_e ×ˢ (Metric.ball (0 : ℂ) ρ_r ×ˢ Set.univ)) ∧
      ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p => isingMorseDenomCQ2 p j t.1 t.2.1 t.2.2)
        (Metric.ball (0 : ℂ) ρ_e ×ˢ (Metric.ball (0 : ℂ) ρ_r ×ˢ Set.univ)) ∧
      (∀ r ∈ Metric.ball (0 : ℂ) ρ_r, ∀ ω : ZeroSumSphere p,
        DifferentiableOn ℂ (fun e => isingSaddleLocalAmpQ2 p j e r ω) (Metric.ball (0 : ℂ) ρ_e) ∧
        DifferentiableOn ℂ (fun e => isingMorseDenomCQ2 p j e r ω) (Metric.ball (0 : ℂ) ρ_e)) ∧
      (∀ e ∈ Metric.ball (0 : ℂ) ρ_e, ∀ ω : ZeroSumSphere p,
        DifferentiableOn ℂ (fun r => isingSaddleLocalAmpQ2 p j e r ω) (Metric.ball (0 : ℂ) ρ_r) ∧
        DifferentiableOn ℂ (fun r => isingMorseDenomCQ2 p j e r ω) (Metric.ball (0 : ℂ) ρ_r)) := by
  intro α ζ
  set β : ℝ := Real.pi - α
  have hβ : β ∈ Ioo 0 (Real.pi / 2) := ⟨by dsimp [β]; linarith [hα.2], by dsimp [β]; linarith [hα.1]⟩
  have hc_lt1 : Real.cos β < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hβ.1.le, by linarith only [hβ.2, Real.pi_pos]⟩ hβ.1
    simpa [Real.cos_zero] using h
  -- Step 1: Slit polydisk radii `ρ_ε0, ρ_w0` via `isingPolydisk_mem_slitDomain hβ` + reflection!
  obtain ⟨ρ_ε0, hρε0_pos, hρε0_half, hρε0_c⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ρ ≤ (1 - Real.cos β) / 16 :=
    ⟨min (1 / 2) ((1 - Real.cos β) / 16), lt_min (by norm_num) (by linarith only [hc_lt1]),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ρ_w0, hρw0_pos, hρw0_one, hρw0_c⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ (1 - Real.cos β) / 16 :=
    ⟨min 1 ((1 - Real.cos β) / 16), lt_min one_pos (by linarith only [hc_lt1]),
      min_le_left _ _, min_le_right _ _⟩
  have hpolydisk : 3 * ρ_ε0 + Real.exp ρ_w0 * ρ_w0 < (1 - Real.cos β) / 2 := by
    have he1 : Real.exp ρ_w0 < 3 :=
      (Real.exp_le_exp.mpr hρw0_one).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))
    nlinarith only [hρε0_pos, hρw0_pos, hρε0_c, hρw0_c, he1, hc_lt1]
  have hslit0 : ∀ {ε z : ℂ}, ‖ε‖ ≤ ρ_ε0 → ‖z‖ ≤ ρ_w0 →
      (1 - ε) * ζ ≠ 0 ∧
      (((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z)) ∈ isingSlitDomainQ2 := by
    intro ε z hε hz
    have hε_c : ‖starRingEnd ℂ ε‖ ≤ ρ_ε0 := by simpa [Complex.norm_conj] using hε
    have hz_c : ‖-starRingEnd ℂ z‖ ≤ ρ_w0 := by simpa [norm_neg, Complex.norm_conj] using hz
    have h1 := isingPolydisk_mem_slitDomain hβ hρε0_pos.le hρε0_half hρw0_pos.le hpolydisk hε_c hz_c
    have hid := isingDispQ2_ray_conj_identity α ε z
    refine ⟨?_, ?_⟩
    · dsimp only [ζ]
      rw [hid.2.1]
      intro h0
      exact h1.1 ((starRingEnd ℂ).injective (by simpa using neg_eq_zero.mp h0))
    · dsimp only [ζ]
      rw [hid.2.2.1]
      refine (neg_conj_mem_isingSlitDomainQ2_iff _).mpr ?_
      rw [show (β : ℂ) - starRingEnd ℂ z = (β : ℂ) + -starRingEnd ℂ z from sub_eq_add_neg _ _]
      exact h1.2.2
  have hslit4_open : IsOpen {e : ℂ | 1 - ((1 - e) * ζ) ^ 4 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  have h0_slit4 : (0 : ℂ) ∈ {e : ℂ | 1 - ((1 - e) * ζ) ^ 4 ∈ Complex.slitPlane} := by
    simpa only [Set.mem_ofPred_eq, sub_zero, one_mul, ζ, α] using one_sub_pow4_mem_slitPlane_of_Ioo_Q2 hα
  obtain ⟨r_s4, hrs4_pos, hrs4_sub⟩ := Metric.isOpen_iff.mp hslit4_open 0 h0_slit4
  -- Step 2: Continuity of `isingMorseDenomCQ2` at `(0, 0, ω)` on compact `ZeroSumSphere p` → `‖L_C‖ < 2π`!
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
        isingDispQ2 ((1 - t.1.1) * ζ) ((α : ℂ) + t.1.2 * (t.2.1.1 k : ℂ)))
        ((Metric.ball (0 : ℂ) ρ_ε0 ×ˢ Metric.ball (0 : ℂ) ρ_w0) ×ˢ Set.univ) := by
    intro k
    unfold isingDispQ2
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
    exact ContinuousOn.comp (g := isingGammaQ2)
      (f := fun t : (ℂ × ℂ) × ZeroSumSphere p =>
        (1 - t.1.1) * ζ + ((1 - t.1.1) * ζ)⁻¹ - Complex.cos ((α : ℂ) + t.1.2 * (t.2.1.1 k : ℂ)))
      differentiableOn_isingGammaQ2.continuousOn harg fun t ht => by
      have hz_le : ‖t.1.2 * (t.2.1.1 k : ℂ)‖ ≤ ρ_w0 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hω_le1 t.2 k)).trans
          (mem_ball_zero_iff.mp ht.1.2).le
      exact (hslit0 (mem_ball_zero_iff.mp ht.1.1).le hz_le).2
  have hL_cont0 : ContinuousOn (fun t : (ℂ × ℂ) × ZeroSumSphere p =>
      isingMorseDenomCQ2 p j t.1.1 t.1.2 t.2)
      ((Metric.ball (0 : ℂ) ρ_ε0 ×ˢ Metric.ball (0 : ℂ) ρ_w0) ×ˢ Set.univ) :=
    (continuousOn_finsetSum _ fun k _ => hdisp_cont0 k).add continuousOn_const
  let W_lt : Set ((ℂ × ℂ) × ZeroSumSphere p) :=
    ((Metric.ball (0 : ℂ) ρ_ε0 ×ˢ Metric.ball (0 : ℂ) ρ_w0) ×ˢ Set.univ) ∩
    (fun t : (ℂ × ℂ) × ZeroSumSphere p => ‖isingMorseDenomCQ2 p j t.1.1 t.1.2 t.2‖) ⁻¹' Iio (2 * Real.pi)
  have hWlt_open : IsOpen W_lt :=
    (continuous_norm.comp_continuousOn hL_cont0).isOpen_inter_preimage
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).prod isOpen_univ) isOpen_Iio
  have hval0 : isingDispQ2 ζ (α : ℂ) = -Complex.I * (α : ℂ) := by
    have hconj := (isingDispQ2_ray_conj_identity α 0 0).2.2.2
    simp only [sub_zero, one_mul, add_zero, map_zero] at hconj
    rw [hconj, (isingDisp_saddle_six_derivatives hβ).1]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    dsimp only [β]; push_cast; ring
  have hL_at0 : ∀ ω : ZeroSumSphere p, isingMorseDenomCQ2 p j 0 0 ω = 0 := fun ω => by
    unfold isingMorseDenomCQ2
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    change (∑ _k : Fin p, isingDispQ2 ζ (α : ℂ)) + Complex.I * (p : ℂ) * (α : ℂ) = 0
    rw [hval0]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcomp_S : IsCompact (Set.univ : Set (ZeroSumSphere p)) := isCompact_zeroSumSphere_local p
  obtain ⟨U_lt, hUlt_open, h00_Ult, O_lt, _, huniv_Olt, hUO_lt⟩ :=
    compact_tube_open (p₀ := ((0 : ℂ), (0 : ℂ))) hWlt_open hcomp_S fun ω _ =>
      ⟨⟨⟨Metric.mem_ball_self hρε0_pos, Metric.mem_ball_self hρw0_pos⟩, trivial⟩,
        by
          show ‖isingMorseDenomCQ2 p j 0 0 ω‖ < 2 * Real.pi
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
        Complex.cos ((α : ℂ) + r * (ω.1.1 k : ℂ)) ∈ isingSlitDomainQ2) ∧
      ‖isingMorseDenomCQ2 p j ε r ω‖ < 2 * Real.pi := by
    intro ε hε r hr ω
    have hε_lt : ‖ε‖ < ρ_e := mem_ball_zero_iff.mp hε
    have hr_lt : ‖r‖ < ρ_r := mem_ball_zero_iff.mp hr
    have hsl : ∀ k : Fin p, (1 - ε) * ζ ≠ 0 ∧
        ((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + r * (ω.1.1 k : ℂ)) ∈ isingSlitDomainQ2 :=
      fun k => hslit0 (hε_lt.le.trans hρe_ε0)
        (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hω_le1 ω k)).trans (hr_lt.le.trans hρr_w0))
    have hlt_in : ((ε, r), ω) ∈ W_lt := hUO_lt ⟨hrlt_sub (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (hε_lt.trans_le hρe_lt) (hr_lt.trans_le hρr_lt)), huniv_Olt trivial⟩
    exact ⟨(hsl ⟨0, hp.pos⟩).1, hrs4_sub (Metric.ball_subset_ball hρe_s4 hε),
      fun k => (hsl k).2, hlt_in.2⟩
  -- Step 4: Joint continuity & separate holomorphicity of `isingSaddleLocalAmpQ2` and `isingMorseDenomCQ2`!
  let B_dom : Set (ℂ × ℂ × ZeroSumSphere p) :=
    Metric.ball (0 : ℂ) ρ_e ×ˢ (Metric.ball (0 : ℂ) ρ_r ×ˢ Set.univ)
  have hdisp_B : ∀ k : Fin p, ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p =>
      isingDispQ2 ((1 - t.1) * ζ) ((α : ℂ) + t.2.1 * (t.2.2.1.1 k : ℂ))) B_dom := fun k =>
    ContinuousOn.comp
      (g := fun t : (ℂ × ℂ) × ZeroSumSphere p =>
        isingDispQ2 ((1 - t.1.1) * ζ) ((α : ℂ) + t.1.2 * (t.2.1.1 k : ℂ)))
      (f := fun t : ℂ × ℂ × ZeroSumSphere p => ((t.1, t.2.1), t.2.2))
      (hdisp_cont0 k)
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun t ht => ⟨⟨Metric.ball_subset_ball hρe_ε0 ht.1, Metric.ball_subset_ball hρr_w0 ht.2.1⟩, trivial⟩
  have hL_B : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p => isingMorseDenomCQ2 p j t.1 t.2.1 t.2.2) B_dom :=
    (continuousOn_finsetSum _ fun k _ => hdisp_B k).add continuousOn_const
  have hA_B : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p => isingSaddleLocalAmpQ2 p j t.1 t.2.1 t.2.2) B_dom := by
    unfold isingSaddleLocalAmpQ2
    have hpref : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p =>
        isingPrefactorAt ((1 - t.1) * ζ) / (p.factorial : ℂ)) B_dom := by
      unfold isingPrefactorAt
      have hs : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p => (1 - t.1) * ζ) B_dom := by fun_prop
      exact (((continuousOn_const.sub (hs.pow 4)).cpow_const
        fun t (ht : t ∈ B_dom) => (hmem_all t.1 ht.1 t.2.1 ht.2.1 t.2.2).2.1).div hs
        fun t (ht : t ∈ B_dom) => (hmem_all t.1 ht.1 t.2.1 ht.2.1 t.2.2).1).div_const _
    have h1b : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p =>
        ∏ k : Fin p, (Complex.sinh (isingDispQ2 ((1 - t.1) * ζ) ((α : ℂ) + t.2.1 * (t.2.2.1.1 k : ℂ))))⁻¹) B_dom :=
      continuousOn_finsetProd _ fun k _ =>
        (Complex.continuous_sinh.comp_continuousOn (hdisp_B k)).inv₀ fun t (ht : t ∈ B_dom) =>
          sinh_isingGammaQ2_ne_zero ((hmem_all t.1 ht.1 t.2.1 ht.2.1 t.2.2).2.2.1 k)
    have hpair : ContinuousOn (fun t : ℂ × ℂ × ZeroSumSphere p =>
        ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
          (complexSinc (t.2.1 * ((t.2.2.1.1 q'.1 : ℂ) - (t.2.2.1.1 q'.2 : ℂ)) / 2) /
            (2 * Complex.sinh ((isingDispQ2 ((1 - t.1) * ζ) ((α : ℂ) + t.2.1 * (t.2.2.1.1 q'.1 : ℂ)) +
              isingDispQ2 ((1 - t.1) * ζ) ((α : ℂ) + t.2.1 * (t.2.2.1.1 q'.2 : ℂ))) / 2))) ^ 2) B_dom :=
      continuousOn_finsetProd _ fun q' _ => ContinuousOn.pow (ContinuousOn.div
        (complexSinc_differentiable.continuous.comp_continuousOn
          ((((continuous_fst.comp continuous_snd).mul (((hω_cont q'.1).comp (continuous_snd.comp continuous_snd)).sub
            ((hω_cont q'.2).comp (continuous_snd.comp continuous_snd)))).div_const 2).continuousOn))
        (continuousOn_const.mul (Complex.continuous_sinh.comp_continuousOn
          (((hdisp_B q'.1).add (hdisp_B q'.2)).div_const 2)))
        fun t (ht : t ∈ B_dom) => mul_ne_zero two_ne_zero
          (ising_pair_sinh_ne_zero_on_slitDomainQ2
            ((hmem_all t.1 ht.1 t.2.1 ht.2.1 t.2.2).2.2.1 q'.1)
            ((hmem_all t.1 ht.1 t.2.1 ht.2.1 t.2.2).2.2.1 q'.2))) 2
    exact (((((continuousOn_const.mul continuousOn_const).mul hpref).mul continuousOn_const).mul h1b).mul hpair)
  refine ⟨ρ_e, ρ_r, hρe_pos, hρr_pos, hmem_all, hA_B, hL_B, ?_, ?_⟩
  · -- Holomorphic in `ε ∈ Metric.ball 0 ρ_e` for fixed `(r, ω)`!
    intro r hr ω
    have hdisp_e : ∀ k : Fin p,
        DifferentiableOn ℂ (fun e => isingDispQ2 ((1 - e) * ζ) ((α : ℂ) + r * (ω.1.1 k : ℂ)))
          (Metric.ball 0 ρ_e) := fun k => by
      unfold isingDispQ2
      exact DifferentiableOn.comp (g := isingGammaQ2)
        (f := fun e => (1 - e) * ζ + ((1 - e) * ζ)⁻¹ - Complex.cos ((α : ℂ) + r * (ω.1.1 k : ℂ)))
        differentiableOn_isingGammaQ2
        ((((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).mul (differentiableOn_const ζ)).add
          ((((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).mul (differentiableOn_const ζ)).inv
            fun e he => (hmem_all e he r hr ω).1) |>.sub (differentiableOn_const _))
        fun e he => (hmem_all e he r hr ω).2.2.1 k
    have hL_e : DifferentiableOn ℂ (fun e => isingMorseDenomCQ2 p j e r ω) (Metric.ball 0 ρ_e) :=
      (DifferentiableOn.fun_sum fun k _ => hdisp_e k).add (differentiableOn_const _)
    have hA_e : DifferentiableOn ℂ (fun e => isingSaddleLocalAmpQ2 p j e r ω) (Metric.ball 0 ρ_e) := by
      unfold isingSaddleLocalAmpQ2
      have hs : DifferentiableOn ℂ (fun e => (1 - e) * ζ) (Metric.ball 0 ρ_e) :=
        ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).mul (differentiableOn_const ζ)
      have hpref : DifferentiableOn ℂ (fun e => isingPrefactorAt ((1 - e) * ζ) / (p.factorial : ℂ))
          (Metric.ball 0 ρ_e) := by
        unfold isingPrefactorAt
        exact ((((differentiableOn_const (1 : ℂ)).sub (hs.pow 4)).cpow_const
          fun e he => (hmem_all e he r hr ω).2.1).div hs
          fun e he => (hmem_all e he r hr ω).1).div_const _
      have h1b : DifferentiableOn ℂ (fun e =>
          ∏ k : Fin p, (Complex.sinh (isingDispQ2 ((1 - e) * ζ) ((α : ℂ) + r * (ω.1.1 k : ℂ))))⁻¹)
          (Metric.ball 0 ρ_e) :=
        differentiableOn_finsetProd' Finset.univ fun k _ =>
          (hdisp_e k).csinh.inv fun e he => sinh_isingGammaQ2_ne_zero ((hmem_all e he r hr ω).2.2.1 k)
      have hpair : DifferentiableOn ℂ (fun e =>
          ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
            (complexSinc (r * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
              (2 * Complex.sinh ((isingDispQ2 ((1 - e) * ζ) ((α : ℂ) + r * (ω.1.1 q'.1 : ℂ)) +
                isingDispQ2 ((1 - e) * ζ) ((α : ℂ) + r * (ω.1.1 q'.2 : ℂ))) / 2))) ^ 2)
          (Metric.ball 0 ρ_e) :=
        differentiableOn_finsetProd' _ fun q' _ =>
          ((differentiableOn_const _).div
            ((differentiableOn_const (2 : ℂ)).mul (((hdisp_e q'.1).add (hdisp_e q'.2)).div_const 2).csinh)
            fun e he => mul_ne_zero two_ne_zero
              (ising_pair_sinh_ne_zero_on_slitDomainQ2
                ((hmem_all e he r hr ω).2.2.1 q'.1) ((hmem_all e he r hr ω).2.2.1 q'.2))).pow 2
      exact (((((differentiableOn_const _).mul (differentiableOn_const _)).mul hpref).mul
        (differentiableOn_const _)).mul h1b).mul hpair
    exact ⟨hA_e, hL_e⟩
  · -- Holomorphic in `r ∈ Metric.ball 0 ρ_r` for fixed `(e, ω)`!
    intro e he ω
    have hdisp_r : ∀ k : Fin p,
        DifferentiableOn ℂ (fun r => isingDispQ2 ((1 - e) * ζ) ((α : ℂ) + r * (ω.1.1 k : ℂ)))
          (Metric.ball 0 ρ_r) := fun k => by
      unfold isingDispQ2
      exact DifferentiableOn.comp (g := isingGammaQ2)
        (f := fun r => (1 - e) * ζ + ((1 - e) * ζ)⁻¹ - Complex.cos ((α : ℂ) + r * (ω.1.1 k : ℂ)))
        differentiableOn_isingGammaQ2
        ((differentiableOn_const _).sub
          (((differentiableOn_const (α : ℂ)).add (differentiableOn_id.mul (differentiableOn_const _))).ccos))
        fun r hr => (hmem_all e he r hr ω).2.2.1 k
    have hL_r : DifferentiableOn ℂ (fun r => isingMorseDenomCQ2 p j e r ω) (Metric.ball 0 ρ_r) :=
      (DifferentiableOn.fun_sum fun k _ => hdisp_r k).add (differentiableOn_const _)
    have hA_r : DifferentiableOn ℂ (fun r => isingSaddleLocalAmpQ2 p j e r ω) (Metric.ball 0 ρ_r) := by
      unfold isingSaddleLocalAmpQ2
      have h1b : DifferentiableOn ℂ (fun r =>
          ∏ k : Fin p, (Complex.sinh (isingDispQ2 ((1 - e) * ζ) ((α : ℂ) + r * (ω.1.1 k : ℂ))))⁻¹)
          (Metric.ball 0 ρ_r) :=
        differentiableOn_finsetProd' Finset.univ fun k _ =>
          (hdisp_r k).csinh.inv fun r hr => sinh_isingGammaQ2_ne_zero ((hmem_all e he r hr ω).2.2.1 k)
      have hpair : DifferentiableOn ℂ (fun r =>
          ∏ q' ∈ Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2),
            (complexSinc (r * ((ω.1.1 q'.1 : ℂ) - (ω.1.1 q'.2 : ℂ)) / 2) /
              (2 * Complex.sinh ((isingDispQ2 ((1 - e) * ζ) ((α : ℂ) + r * (ω.1.1 q'.1 : ℂ)) +
                isingDispQ2 ((1 - e) * ζ) ((α : ℂ) + r * (ω.1.1 q'.2 : ℂ))) / 2))) ^ 2)
          (Metric.ball 0 ρ_r) :=
        differentiableOn_finsetProd' _ fun q' _ =>
          ((complexSinc_differentiable.comp_differentiableOn
              ((differentiableOn_id.mul (differentiableOn_const _)).div_const 2)).div
            ((differentiableOn_const (2 : ℂ)).mul (((hdisp_r q'.1).add (hdisp_r q'.2)).div_const 2).csinh)
            fun r hr => mul_ne_zero two_ne_zero
              (ising_pair_sinh_ne_zero_on_slitDomainQ2
                ((hmem_all e he r hr ω).2.2.1 q'.1) ((hmem_all e he r hr ω).2.2.1 q'.2))).pow 2
      exact (((((differentiableOn_const _).mul (differentiableOn_const _)).mul (differentiableOn_const _)).mul
        (differentiableOn_const _)).mul h1b).mul hpair
    exact ⟨hA_r, hL_r⟩

/-- First-order Lipschitz bound on the leading numerator `F_lead(ε, r, ω)` on `(0, ε_lim] × [0, r_lim] × S_0^{p-2}`. -/
private lemma isingSaddle_lead_lipschitz_local {p : ℕ} (hp : Nat.Prime p)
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
  set r_mid : ℝ := (r_lim + ρ_r) / 2
  have hrmid_gt : r_lim < r_mid := by dsimp [r_mid]; linarith only [hr_lim_lt]
  have hrmid_lt : r_mid < ρ_r := by dsimp [r_mid]; linarith only [hr_lim_lt]
  set ε_mid : ℝ := (ε_lim + ρ_e) / 2
  have hεmid_gt : ε_lim < ε_mid := by dsimp [ε_mid]; linarith only [hε_lim_lt]
  have hεmid_lt : ε_mid < ρ_e := by dsimp [ε_mid]; linarith only [hε_lim_lt]
  have hdL_e := continuousOn_deriv_of_joint_holomorphic Metric.isOpen_ball
    ((isCompact_closedBall (0 : ℂ) r_mid).prod (isCompact_zeroSumSphere_local p))
    (F := fun t : ℂ × (ℂ × ZeroSumSphere p) => L t.1 t.2.1 t.2.2)
    (hL_cont.mono (Set.prod_mono Subset.rfl (Set.prod_mono (Metric.closedBall_subset_ball hrmid_lt) Subset.rfl)))
    (fun pr hpr => (hAL_e pr.1 (Metric.closedBall_subset_ball hrmid_lt hpr.1) pr.2).2)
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
  have hF_cont_e : ContinuousOn (fun t : ℂ × (ℂ × ZeroSumSphere p) => F_lead t.1 t.2.1 t.2.2)
      (Metric.ball (0 : ℂ) ρ_e ×ˢ (Metric.closedBall (0 : ℂ) r_mid ×ˢ Set.univ)) :=
    ((hA_cont.mono (Set.prod_mono Subset.rfl (Set.prod_mono (Metric.closedBall_subset_ball hrmid_lt) Subset.rfl))).mul
      (hdL_e.1.pow (h + 1))).div_const _
  have hF_hol_e : ∀ pr ∈ Metric.closedBall (0 : ℂ) r_mid ×ˢ (Set.univ : Set (ZeroSumSphere p)),
      DifferentiableOn ℂ (fun e => F_lead e pr.1 pr.2) (Metric.ball (0 : ℂ) ρ_e) := fun pr hpr =>
    (((hAL_e pr.1 (Metric.closedBall_subset_ball hrmid_lt hpr.1) pr.2).1).mul
      ((hdL_e.2 pr hpr).pow (h + 1))).div_const _
  have hdFe := continuousOn_deriv_of_joint_holomorphic Metric.isOpen_ball
    ((isCompact_closedBall (0 : ℂ) r_mid).prod (isCompact_zeroSumSphere_local p)) hF_cont_e hF_hol_e
  obtain ⟨M_e_raw, hMe_raw⟩ :=
    ((isCompact_closedBall (0 : ℂ) ε_lim).prod ((isCompact_closedBall (0 : ℂ) r_lim).prod (isCompact_zeroSumSphere_local p))).exists_bound_of_continuousOn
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
  have hdFr := continuousOn_deriv_of_joint_holomorphic Metric.isOpen_ball (isCompact_zeroSumSphere_local p) hF0_cont_r hF0_hol_r
  obtain ⟨M_r_raw, hMr_raw⟩ :=
    ((isCompact_closedBall (0 : ℂ) r_lim).prod (isCompact_zeroSumSphere_local p)).exists_bound_of_continuousOn
      (hdFr.1.mono (Set.prod_mono (Metric.closedBall_subset_ball hrmid_gt) Subset.rfl))
  set M_r : ℝ := max M_r_raw 0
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

/-- **UNCONDITIONAL Q2 BRIDGE 2 MORSE-CHART BUNDLE (`bridge2_Q2_prime_sector_morse_bundle_unconditional`):**
For EVERY odd prime `p ≥ 5` and EVERY second-quadrant primitive root `ζ = exp(2π i j / p)` (`p ∤ j`,
`α = 2π j / p ∈ (π / 2, π)`), unconditionally constructs ALL data required by
`IsingEndToEnd.nonlinear_morse_saddle_blowup` for the ACTUAL physical `p`-particle sector integral
`isingConstrainedSectorIntegral p`! -/
public theorem bridge2_Q2_prime_sector_morse_bundle_unconditional
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let h : ℕ := (p ^ 2 - 3) / 2
    let r_sing : ℕ := (p ^ 2 - 1) / 2
    ∃ (ε₀ r₁ : ℝ) (N_rem G_low : ℝ → ℝ → ZeroSumSphere p → ℂ) (G_out : ℝ → ℂ)
      (C_R C_N C_low M_out : ℝ),
      0 < ε₀ ∧ 0 < r₁ ∧ 0 ≤ C_R ∧ 0 ≤ C_N ∧ 0 ≤ C_low ∧ 0 ≤ M_out ∧
      Integrable (isingMorseAngularPrefactor p j) (zeroSumSphereMeasure p) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        isingMorseDenomQ2 p j ε r ω = 2 * (p : ℂ) * (ε : ℂ) +
          (Complex.I * (Real.cos α : ℂ) / (Real.sin α : ℂ)) * (r : ℂ) ^ 2 +
          isingMorseRemQ2 p j ε r ω) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        ‖isingMorseRemQ2 p j ε r ω‖ ≤ C_R * (ε ^ 2 + ε * r + r ^ 3)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        ‖N_rem ε r ω‖ ≤ C_N * (ε + r) * r ^ (2 * h + 1)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        ‖G_low ε r ω‖ ≤ C_low * ∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ‖G_out ε‖ ≤ M_out) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        isingMorseDenomQ2 p j ε r ω ≠ 0) ∧
      (∀ r_s ∈ Ioo (0 : ℝ) r₁, ∃ c_away > 0,
        ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc r_s r₁, ∀ ω : ZeroSumSphere p,
          c_away ≤ ‖isingMorseDenomQ2 p j ε r ω‖) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀,
        Integrable (Function.uncurry fun (ω : ZeroSumSphere p) (r : ℝ) =>
          isingSaddleRadialPrefactor p *
            ((isingMorseAngularPrefactor p j ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) /
              isingMorseDenomQ2 p j ε r ω ^ (h + 2)) + G_low ε r ω)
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
                isingMorseDenomQ2 p j ε r ω ^ (h + 2)) +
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
  have hc_neg : Real.cos α < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα.1 (hα.2.trans (by linarith only [Real.pi_pos]))
  have hu_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hα.1, Real.pi_pos]) hα.2
  set d_im : ℝ := Real.cos α / Real.sin α
  have hdim_neg : d_im < 0 := div_neg_of_neg_of_pos hc_neg hu_pos
  set c_L : ℝ := min (2 * (p : ℝ)) |d_im| / 2
  have hcL_pos : 0 < c_L := half_pos (lt_min (by positivity) (abs_pos.mpr hdim_neg.ne))
  -- Step 1: Pull `isingMorse_Q2_denom_and_angular_data` & `isingSaddleQ2_polydisk_holomorphic`!
  obtain ⟨ε₀_m, r₁_m, C_R, hε₀m_pos, hr₁m_pos, hCR_nn, hc0_int, hL_m_decomp, hR_m_bd,
      hL_m_ne, hL_m_away, hL0_m_int⟩ := isingMorse_Q2_denom_and_angular_data hp hp5 j hj hα
  obtain ⟨ρ_e, ρ_r, hρe_pos, hρr_pos, hpoly_all, hA_cont, hL_cont, hAL_e, hAL_r⟩ :=
    isingSaddleQ2_polydisk_holomorphic hp hp5 j hα
  have hA_comp : ∀ {X : Type} [TopologicalSpace X] {s : Set X}
      (f₁ : X → ℂ) (f₂ : X → ℂ) (f₃ : X → ZeroSumSphere p),
      ContinuousOn f₁ s → ContinuousOn f₂ s → ContinuousOn f₃ s →
      (∀ x ∈ s, f₁ x ∈ Metric.ball (0 : ℂ) ρ_e ∧ f₂ x ∈ Metric.ball (0 : ℂ) ρ_r) →
      ContinuousOn (fun x => isingSaddleLocalAmpQ2 p j (f₁ x) (f₂ x) (f₃ x)) s :=
    fun f₁ f₂ f₃ h1 h2 h3 hm =>
      ContinuousOn.comp
        (g := fun t : ℂ × ℂ × ZeroSumSphere p => isingSaddleLocalAmpQ2 p j t.1 t.2.1 t.2.2)
        (f := fun x => (f₁ x, f₂ x, f₃ x))
        hA_cont (h1.prodMk (h2.prodMk h3)) fun x hx => ⟨(hm x hx).1, (hm x hx).2, trivial⟩
  have hL_comp : ∀ {X : Type} [TopologicalSpace X] {s : Set X}
      (f₁ : X → ℂ) (f₂ : X → ℂ) (f₃ : X → ZeroSumSphere p),
      ContinuousOn f₁ s → ContinuousOn f₂ s → ContinuousOn f₃ s →
      (∀ x ∈ s, f₁ x ∈ Metric.ball (0 : ℂ) ρ_e ∧ f₂ x ∈ Metric.ball (0 : ℂ) ρ_r) →
      ContinuousOn (fun x => isingMorseDenomCQ2 p j (f₁ x) (f₂ x) (f₃ x)) s :=
    fun f₁ f₂ f₃ h1 h2 h3 hm =>
      ContinuousOn.comp
        (g := fun t : ℂ × ℂ × ZeroSumSphere p => isingMorseDenomCQ2 p j t.1 t.2.1 t.2.2)
        (f := fun x => (f₁ x, f₂ x, f₃ x))
        hL_cont (h1.prodMk (h2.prodMk h3)) fun x hx => ⟨(hm x hx).1, (hm x hx).2, trivial⟩
  -- Step 2: Request saddle ball radius `r_req` from `prime_sector_homotopy_split_Q2_unconditional`!
  obtain ⟨r_req, hr_req_pos, hr_req_m, hr_req_ρr, hr_req_cL⟩ :
      ∃ r_req : ℝ, 0 < r_req ∧ r_req ≤ r₁_m ∧ r_req ≤ ρ_r / 2 ∧ r_req ≤ c_L / (8 * (C_R + 1)) :=
    ⟨min (min r₁_m (ρ_r / 2)) (c_L / (8 * (C_R + 1))),
      lt_min (lt_min hr₁m_pos (half_pos hρr_pos)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨r₁, r_out, ε_hom, X_out, hr₁_pos, hr₁_le_req, hrout_pos, hεhom_pos, hXout_diff,
      _hray_out, hsplit_hom⟩ := prime_sector_homotopy_split_Q2_unconditional hp hp5 j hj hα hr_req_pos
  have hr₁_le_m : r₁ ≤ r₁_m := hr₁_le_req.trans hr_req_m
  have hr₁_lt_ρr : r₁ < ρ_r := (hr₁_le_req.trans hr_req_ρr).trans_lt (half_lt_self hρr_pos)
  have hr₁_le_cL : r₁ ≤ c_L / (8 * (C_R + 1)) := hr₁_le_req.trans hr_req_cL
  -- Step 3: Choose `ε₀ > 0` strictly smaller than `ε₀_m, ρ_e / 2, ε_hom, r_out / 2, c_L / (8 * (C_R + 1))`!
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
  -- Step 4: Uniform lower bound `(c_L / 2) * (ε + r^2) ≤ ‖isingMorseDenomQ2 p j ε r ω‖` on `(0, ε₀) × [0, r₁] × S`!
  have hL_lb : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
      (c_L / 2) * (ε + r ^ 2) ≤ ‖isingMorseDenomQ2 p j ε r ω‖ := by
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
      have h2 : |d_im| * r ^ 2 ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
        have h2' : |d_im * r ^ 2| = |d_im| * r ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        rw [← h2', ← him]
        exact Complex.abs_im_le_norm _
      have hm1 : min (2 * (p : ℝ)) |d_im| ≤ 2 * (p : ℝ) := min_le_left _ _
      have hm2 : min (2 * (p : ℝ)) |d_im| ≤ |d_im| := min_le_right _ _
      dsimp only [c_L]; nlinarith only [h1, h2, hm1, hm2, hε.1, sq_nonneg r]
    have hCR_ε : C_R * ε ≤ c_L / 8 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C_R + 1))).mp (hε.2.le.trans hε₀_cL)
      nlinarith only [hε.1, h1]
    have hCR_r : C_R * r ≤ c_L / 8 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C_R + 1))).mp (hr.2.trans hr₁_le_cL)
      nlinarith only [hr.1, h1]
    have hR_small : ‖isingMorseRemQ2 p j ε r ω‖ ≤ (c_L / 2) * (ε + r ^ 2) := by
      refine (hR_m_bd ε hεm r hrm ω).trans ?_
      have h_e2 : C_R * ε ^ 2 ≤ (c_L / 8) * ε := by nlinarith only [hε.1, hCR_ε]
      have h_er : C_R * (ε * r) ≤ (c_L / 8) * ε := by nlinarith only [hε.1, hCR_r]
      have h_r3 : C_R * r ^ 3 ≤ (c_L / 8) * r ^ 2 := by nlinarith only [sq_nonneg r, hCR_r]
      nlinarith only [h_e2, h_er, h_r3, hε.1, sq_nonneg r, hcL_pos]
    have htri := norm_sub_le (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 + isingMorseRemQ2 p j ε r ω)
      (isingMorseRemQ2 p j ε r ω)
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
  obtain ⟨M_V_raw, hMV_raw⟩ := (isCompact_zeroSumSphere_local p).exists_bound_of_continuousOn hvand_cont.continuousOn
  set M_V : ℝ := max M_V_raw 0
  have hMV_nn : 0 ≤ M_V := le_max_right _ _
  have hMV_bd : ∀ ω : ZeroSumSphere p, ‖(vandermondeSq p (fun k => ω.1.1 k) : ℂ)‖ ≤ M_V := fun ω =>
    (hMV_raw ω trivial).trans (le_max_left _ _)
  -- Step 6: Define `N_rem`, `G_low`, `I_reg`, `G_out` and prove their uniform bounds!
  let F_lead : ℂ → ℂ → ZeroSumSphere p → ℂ := fun e r ω =>
    isingSaddleLocalAmpQ2 p j e r ω *
      (deriv (fun u => isingMorseDenomCQ2 p j u r ω) e) ^ (h + 1) / (2 * (p : ℂ)) ^ (h + 1)
  let N_rem : ℝ → ℝ → ZeroSumSphere p → ℂ := fun ε r ω =>
    (F_lead (ε : ℂ) (r : ℂ) ω - isingSaddleLocalAmpQ2 p j 0 0 ω) *
      (vandermondeSq p (fun k => ω.1.1 k) : ℂ) * (r : ℂ) ^ (2 * h + 1)
  let G_low : ℝ → ℝ → ZeroSumSphere p → ℂ := fun ε r ω =>
    (vandermondeSq p (fun k => ω.1.1 k) : ℂ) * (r : ℂ) ^ (2 * h + 1) *
      ∑ k ∈ Finset.range (h + 1),
        quotientRemNum (fun u => isingSaddleLocalAmpQ2 p j u (r : ℂ) ω)
          (fun u => isingMorseDenomCQ2 p j u (r : ℂ) ω) (h + 1) k (ε : ℂ) /
          isingMorseDenomQ2 p j ε r ω ^ (k + 1)
  -- (6a) Bound on `N_rem` from `isingSaddle_lead_lipschitz_local`!
  obtain ⟨C_F, hCF_nn, hCF_bd⟩ := isingSaddle_lead_lipschitz_local hp
    (isingSaddleLocalAmpQ2 p j) (isingMorseDenomCQ2 p j) (deriv_isingMorseDenomCQ2_at_zero j hα)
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
    calc ‖F_lead (ε : ℂ) (r : ℂ) ω - isingSaddleLocalAmpQ2 p j 0 0 ω‖ *
          ‖(vandermondeSq p (fun k => ω.1.1 k) : ℂ)‖ * r ^ (2 * h + 1)
        ≤ (C_F * (ε + r)) * M_V * r ^ (2 * h + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCF_nn (add_nonneg hε.1.le hr.1)))
            (pow_nonneg hr.1 _)
      _ = C_N * (ε + r) * r ^ (2 * h + 1) := by dsimp [C_N]; ring
  -- (6b) Bound on `G_low` from `quotientRemNum_joint_cont_and_hol` on compact `K_pol := Icc 0 r₁ ×ˢ univ`!
  let K_pol : Set (ℝ × ZeroSumSphere p) := Icc (0 : ℝ) r₁ ×ˢ Set.univ
  have hKpol_comp : IsCompact K_pol := isCompact_Icc.prod (isCompact_zeroSumSphere_local p)
  have hKpol_ball : ∀ pr ∈ K_pol, (pr.1 : ℂ) ∈ Metric.ball (0 : ℂ) ρ_r := fun pr hpr => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hpr.1.1]
    exact hpr.1.2.trans_lt hr₁_lt_ρr
  have hA_Kpol : ContinuousOn (fun t : ℂ × (ℝ × ZeroSumSphere p) => isingSaddleLocalAmpQ2 p j t.1 (t.2.1 : ℂ) t.2.2)
      (Metric.ball (0 : ℂ) ρ_e ×ˢ K_pol) :=
    hA_comp
      (fun t : ℂ × (ℝ × ZeroSumSphere p) => t.1)
      (fun t : ℂ × (ℝ × ZeroSumSphere p) => (t.2.1 : ℂ))
      (fun t : ℂ × (ℝ × ZeroSumSphere p) => t.2.2)
      continuousOn_fst (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).continuousOn
      (continuous_snd.comp continuous_snd).continuousOn
      fun (t : ℂ × (ℝ × ZeroSumSphere p)) (ht : t ∈ Metric.ball (0 : ℂ) ρ_e ×ˢ K_pol) =>
        ⟨ht.1, hKpol_ball t.2 ht.2⟩
  have hL_Kpol : ContinuousOn (fun t : ℂ × (ℝ × ZeroSumSphere p) => isingMorseDenomCQ2 p j t.1 (t.2.1 : ℂ) t.2.2)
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
    (A := fun t : ℂ × (ℝ × ZeroSumSphere p) => isingSaddleLocalAmpQ2 p j t.1 (t.2.1 : ℂ) t.2.2)
    (L := fun t : ℂ × (ℝ × ZeroSumSphere p) => isingMorseDenomCQ2 p j t.1 (t.2.1 : ℂ) t.2.2)
    hA_Kpol
    (fun pr hpr => (hAL_e (pr.1 : ℂ) (hKpol_ball pr hpr) pr.2).1)
    hL_Kpol
    (fun pr hpr => (hAL_e (pr.1 : ℂ) (hKpol_ball pr hpr) pr.2).2)
  have hB_ex : ∀ k ∈ Finset.range (h + 1), ∃ B ≥ 0,
      ∀ e ∈ Metric.closedBall (0 : ℂ) ε₀, ∀ pr ∈ K_pol,
        ‖quotientRemNum (fun u => isingSaddleLocalAmpQ2 p j u (pr.1 : ℂ) pr.2)
          (fun u => isingMorseDenomCQ2 p j u (pr.1 : ℂ) pr.2) (h + 1) k e‖ ≤ B := by
    intro k _
    obtain ⟨B_raw, hB_raw⟩ := ((isCompact_closedBall (0 : ℂ) ε₀).prod hKpol_comp).exists_bound_of_continuousOn
      ((hQ_props (h + 1) k).1.mono (Set.prod_mono (Metric.closedBall_subset_ball hε₀_lt_ρe) Subset.rfl))
    exact ⟨max B_raw 0, le_max_right _ _, fun e he pr hpr => (hB_raw (e, pr) ⟨he, hpr⟩).trans (le_max_left _ _)⟩
  choose B_fn hB_nn hB_bd using hB_ex
  set B_max : ℝ := ∑ k ∈ Finset.range (h + 1), if hk : k ∈ Finset.range (h + 1) then B_fn k hk else 0
  have hBmax_nn : 0 ≤ B_max := Finset.sum_nonneg fun k hk => by
    simp only [hk, ↓reduceDIte]; exact hB_nn k hk
  have hBmax_ge : ∀ k ∈ Finset.range (h + 1), ∀ e ∈ Metric.closedBall (0 : ℂ) ε₀, ∀ pr ∈ K_pol,
      ‖quotientRemNum (fun u => isingSaddleLocalAmpQ2 p j u (pr.1 : ℂ) pr.2)
        (fun u => isingMorseDenomCQ2 p j u (pr.1 : ℂ) pr.2) (h + 1) k e‖ ≤ B_max := by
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
        quotientRemNum (fun u => isingSaddleLocalAmpQ2 p j u (r : ℂ) ω)
          (fun u => isingMorseDenomCQ2 p j u (r : ℂ) ω) (h + 1) k (ε : ℂ) /
          isingMorseDenomQ2 p j ε r ω ^ (k + 1)‖ ≤
        B_max * K_inv * ∑ k ∈ Finset.range (h + 1), 1 / (ε + r ^ 2) ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [norm_div, norm_pow]
      have hnum := hBmax_ge k hk (ε : ℂ) hε_cl (r, ω) ⟨hr, trivial⟩
      have hden_pos : 0 < (c_L / 2) * (ε + r ^ 2) := mul_pos (half_pos hcL_pos) (add_pos_of_pos_of_nonneg hε.1 (sq_nonneg r))
      have hden_lb : ((c_L / 2) * (ε + r ^ 2)) ^ (k + 1) ≤ ‖isingMorseDenomQ2 p j ε r ω‖ ^ (k + 1) :=
        pow_le_pow_left₀ hden_pos.le (hL_lb ε hε r hr ω) (k + 1)
      have hpow_le : (2 / c_L) ^ (k + 1) ≤ K_inv := by
        have hk_le : k + 1 ≤ h + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        calc (2 / c_L) ^ (k + 1) ≤ (max 1 (2 / c_L)) ^ (k + 1) :=
              pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
          _ ≤ (max 1 (2 / c_L)) ^ (h + 1) := pow_le_pow_right₀ (le_max_left _ _) hk_le
      calc ‖quotientRemNum (fun u => isingSaddleLocalAmpQ2 p j u (r : ℂ) ω)
              (fun u => isingMorseDenomCQ2 p j u (r : ℂ) ω) (h + 1) k (ε : ℂ)‖ /
            ‖isingMorseDenomQ2 p j ε r ω‖ ^ (k + 1)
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
    (cothReg (isingMorseDenomCQ2 p j e (pr.2 : ℂ) pr.1) / 2) *
      isingSaddleLocalAmpQ2 p j e (pr.2 : ℂ) pr.1 *
      (vandermondeSq p (fun k => pr.1.1.1 k) : ℂ) * (pr.2 : ℂ) ^ (2 * h + 1)
  let I_reg : ℂ → ℂ := fun e => ∫ pr in (Set.univ ×ˢ Icc (0 : ℝ) r₁), F_reg e pr ∂μ_pol
  have hIreg_diff : DifferentiableOn ℂ I_reg (Metric.ball (0 : ℂ) ρ_e) := by
    have hK_pr : IsCompact ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) :=
      (isCompact_zeroSumSphere_local p).prod isCompact_Icc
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
          isingMorseDenomCQ2 p j t.2 (t.1.2 : ℂ) t.1.1)
          (((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) ×ˢ Metric.ball (0 : ℂ) ρ_e) :=
        hL_comp (fun t : (ZeroSumSphere p × ℝ) × ℂ => t.2) (fun t => (t.1.2 : ℂ)) (fun t => t.1.1)
          continuousOn_snd (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).continuousOn
          (continuous_fst.comp continuous_fst).continuousOn
          fun t ht => ⟨ht.2, hKpol_ball (t.1.2, t.1.1) ⟨ht.1.2, trivial⟩⟩
      have hA_pr : ContinuousOn (fun t : (ZeroSumSphere p × ℝ) × ℂ =>
          isingSaddleLocalAmpQ2 p j t.2 (t.1.2 : ℂ) t.1.1)
          (((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) ×ˢ Metric.ball (0 : ℂ) ρ_e) :=
        hA_comp (fun t : (ZeroSumSphere p × ℝ) × ℂ => t.2) (fun t => (t.1.2 : ℂ)) (fun t => t.1.1)
          continuousOn_snd (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).continuousOn
          (continuous_fst.comp continuous_fst).continuousOn
          fun t ht => ⟨ht.2, hKpol_ball (t.1.2, t.1.1) ⟨ht.1.2, trivial⟩⟩
      have hcoth_pr : ContinuousOn (fun t : (ZeroSumSphere p × ℝ) × ℂ =>
          cothReg (isingMorseDenomCQ2 p j t.2 (t.1.2 : ℂ) t.1.1) / 2)
          (((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) ×ˢ Metric.ball (0 : ℂ) ρ_e) :=
        (ContinuousOn.comp (g := cothReg)
          (f := fun t : (ZeroSumSphere p × ℝ) × ℂ => isingMorseDenomCQ2 p j t.2 (t.1.2 : ℂ) t.1.1)
          cothReg_differentiableOn.continuousOn hL_pr fun t ht => by
          rw [mem_ball_zero_iff]
          exact (hpoly_all t.2 ht.2 (t.1.2 : ℂ) (hKpol_ball (t.1.2, t.1.1) ⟨ht.1.2, trivial⟩) t.1.1).2.2.2).div_const 2
      exact ((hcoth_pr.mul hA_pr).mul
        ((hvand_cont.comp (continuous_fst.comp continuous_fst)).continuousOn)).mul
        ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).continuousOn.pow _)
    · intro pr hpr
      have hr_ball := hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩
      have hcoth_d : DifferentiableOn ℂ (fun e => cothReg (isingMorseDenomCQ2 p j e (pr.2 : ℂ) pr.1) / 2)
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
    ((differentiableOn_iteratedDeriv_of_isOpen_local Metric.isOpen_ball hIreg_diff r_sing).continuousOn.mono
      (Metric.closedBall_subset_ball hε₀_lt_ρe)).add
    ((differentiableOn_iteratedDeriv_of_isOpen_local Metric.isOpen_ball hXout_ray_diff r_sing).continuousOn.mono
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
            isingMorseDenomQ2 p j ε r ω ^ (h + 2)) + G_low ε r ω)
        ((zeroSumSphereMeasure p).prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) r₁))) := by
    intro ε hε
    have hεm : ε ∈ Ioo (0 : ℝ) ε₀_m := ⟨hε.1, hε.2.trans_le hε₀_m⟩
    have hε_ρe : (ε : ℂ) ∈ Metric.ball (0 : ℂ) ρ_e := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
      exact hε.2.trans hε₀_lt_ρe
    have hL_c : ContinuousOn (fun pr : ZeroSumSphere p × ℝ => isingMorseDenomQ2 p j ε pr.2 pr.1)
        (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
      hL_comp (fun _ : ZeroSumSphere p × ℝ => (ε : ℂ)) (fun pr => (pr.2 : ℂ)) (fun pr => pr.1)
        continuousOn_const (Complex.continuous_ofReal.comp continuous_snd).continuousOn continuousOn_fst
        fun pr hpr => ⟨hε_ρe, hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩⟩
    have hA_c : ContinuousOn (fun pr : ZeroSumSphere p × ℝ => isingSaddleLocalAmpQ2 p j (ε : ℂ) (pr.2 : ℂ) pr.1)
        (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
      hA_comp (fun _ : ZeroSumSphere p × ℝ => (ε : ℂ)) (fun pr => (pr.2 : ℂ)) (fun pr => pr.1)
        continuousOn_const (Complex.continuous_ofReal.comp continuous_snd).continuousOn continuousOn_fst
        fun pr hpr => ⟨hε_ρe, hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩⟩
    have hL_ne_pr : ∀ pr ∈ (Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁,
        isingMorseDenomQ2 p j ε pr.2 pr.1 ≠ 0 := fun pr hpr =>
      hL_m_ne ε hεm pr.2 ⟨hpr.2.1, hpr.2.2.trans hr₁_le_m⟩ pr.1
    have hdL_c : ContinuousOn (fun pr : ZeroSumSphere p × ℝ =>
        deriv (fun u => isingMorseDenomCQ2 p j u (pr.2 : ℂ) pr.1) (ε : ℂ))
        (Set.univ ×ˢ Icc (0 : ℝ) r₁) := by
      have hd := continuousOn_deriv_of_joint_holomorphic Metric.isOpen_ball hKpol_comp
        (F := fun t : ℂ × (ℝ × ZeroSumSphere p) => isingMorseDenomCQ2 p j t.1 (t.2.1 : ℂ) t.2.2)
        (hL_comp (fun t : ℂ × (ℝ × ZeroSumSphere p) => t.1) (fun t => (t.2.1 : ℂ)) (fun t => t.2.2)
          continuousOn_fst (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).continuousOn
          (continuous_snd.comp continuous_snd).continuousOn fun t ht => ⟨ht.1, hKpol_ball t.2 ht.2⟩)
        (fun pr hpr => (hAL_e (pr.1 : ℂ) (hKpol_ball pr hpr) pr.2).2)
      exact ContinuousOn.comp
        (g := fun t : ℂ × (ℝ × ZeroSumSphere p) => deriv (fun u => isingMorseDenomCQ2 p j u (t.2.1 : ℂ) t.2.2) t.1)
        (f := fun pr : ZeroSumSphere p × ℝ => ((ε : ℂ), (pr.2, pr.1)))
        hd.1 (continuousOn_const.prodMk (continuousOn_snd.prodMk continuousOn_fst))
        fun pr hpr => ⟨hε_ρe, hpr.2, trivial⟩
    have hc0_c : Continuous (isingMorseAngularPrefactor p j) := by
      unfold isingMorseAngularPrefactor; exact continuous_const.mul hvand_cont
    have hA0_c : Continuous (fun ω : ZeroSumSphere p => isingSaddleLocalAmpQ2 p j 0 0 ω) :=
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
            isingMorseDenomQ2 p j ε r ω ^ (h + 2)) + G_low ε r ω)
        (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
      (continuousOn_const.mul
        ((((hc0_c.comp continuous_fst).continuousOn.mul
          ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.pow _)).add hN_c).div
          (hL_c.pow (h + 2)) fun pr hpr => pow_ne_zero _ (hL_ne_pr pr hpr))).add hGlow_c
    have hcompact : IsCompact ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) :=
      (isCompact_zeroSumSphere_local p).prod isCompact_Icc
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
              isingMorseDenomQ2 p j ε r ω ^ (h + 2)) +
          G_low ε r ω) ∂zeroSumSphereMeasure p) + G_out ε := by
    intro ε hε
    let F_pole : ℂ × (ZeroSumSphere p × ℝ) → ℂ := fun t =>
      (isingSaddleLocalAmpQ2 p j t.1 (t.2.2 : ℂ) t.2.1 *
        (vandermondeSq p (fun k => t.2.1.1.1 k) : ℂ) * (t.2.2 : ℂ) ^ (2 * h + 1)) /
        isingMorseDenomCQ2 p j t.1 (t.2.2 : ℂ) t.2.1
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
      let f_t : zeroSumSubspace p → ℂ := fun u =>
        isingConstrainedIntegrandQ2 p (((1 - t : ℝ) : ℂ) * ζ)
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
              ∈ isingSlitDomainQ2 := by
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
            Complex.sinh ((∑ k : Fin p, isingDispQ2 (((1 - t : ℝ) : ℂ) * ζ)
              (liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ)) k)) / 2) ≠ 0 := by
          intro u hu
          have hu_le : ‖u‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
          have hex : ∃ ω_u : ZeroSumSphere p,
              (∑ k : Fin p, isingDispQ2 (((1 - t : ℝ) : ℂ) * ζ)
                (liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ)) k)) =
              isingMorseDenomQ2 p j t ‖u‖ ω_u - (j : ℂ) * (2 * Real.pi * Complex.I) := by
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
                isingDispQ2 (((1 - t : ℝ) : ℂ) * ζ)
                  (liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ)) k) =
                isingDispQ2 ((1 - (t : ℂ)) * ζ) ((α : ℂ) + (‖u‖ : ℂ) * (ω_u.1.1 k : ℂ)) := fun k => by
              unfold isingDispQ2
              rw [hlift_v u k, hω_u k]
              have hcos : Complex.cos (if k.val < p - 1 then (α : ℂ) + (u.1.ofLp k : ℂ)
                  else (α : ℂ) + (u.1.ofLp k : ℂ) - (2 * Real.pi * (j : ℝ) : ℂ)) =
                  Complex.cos ((α : ℂ) + (u.1.ofLp k : ℂ)) := by
                split_ifs
                · rfl
                · rw [show (α : ℂ) + (u.1.ofLp k : ℂ) - (2 * Real.pi * (j : ℝ) : ℂ) =
                      ((α : ℂ) + (u.1.ofLp k : ℂ)) + ((-j : ℤ) : ℂ) * (2 * Real.pi : ℂ) by push_cast; ring,
                    Complex.cos_add_int_mul_two_pi]
              rw [hcos]; congr 2; push_cast; rfl
            simp_rw [hdisp_u]
            have hLdef : isingMorseDenomQ2 p j t ‖u‖ ω_u =
                (∑ k : Fin p, isingDispQ2 ((1 - (t : ℂ)) * ζ) ((α : ℂ) + (‖u‖ : ℂ) * (ω_u.1.1 k : ℂ))) +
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
          have hshL : Complex.sinh (isingMorseDenomQ2 p j t ‖u‖ ω_u / 2) ≠ 0 := by
            rw [← half_mul_cothRegDen]
            exact mul_ne_zero (div_ne_zero hL_ne two_ne_zero) (cothRegDen_ne_zero_of_norm_lt hL_lt)
          rw [show (isingMorseDenomQ2 p j t ‖u‖ ω_u - (j : ℂ) * (2 * Real.pi * Complex.I)) / 2 =
              isingMorseDenomQ2 p j t ‖u‖ ω_u / 2 + ((-j : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring]
          exact sinh_add_int_mul_pi_mul_I_ne_zero hshL (-j)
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
            isingDispQ2 (((1 - t : ℝ) : ℂ) * ζ)
              (liftTorusC p (fun a => (((fun _ : Fin (p - 1) => α) + (liftToZeroSum p hp1).symm u) a : ℂ)) k))
            (Metric.closedBall 0 r₁) := fun k => by
          unfold isingDispQ2
          exact differentiableOn_isingGammaQ2.continuousOn.comp
            (continuousOn_const.sub (Complex.continuous_cos.comp (hlift_c k)).continuousOn)
            fun u hu => harg_slit u hu k
        unfold f_t isingConstrainedIntegrandQ2
        refine (((continuousOn_const.mul ((Complex.continuous_cosh.comp_continuousOn
          ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const 2)).div
          (Complex.continuous_sinh.comp_continuousOn
            ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const 2))
          fun u hu => hsh_ne_u u hu)).mul
          (continuousOn_finsetProd _ fun k _ => (Complex.continuous_sinh.comp_continuousOn (hdisp_c k)).inv₀
            fun u hu => sinh_isingGammaQ2_ne_zero (harg_slit u hu k))).mul
          (continuousOn_finsetProd _ fun q' _ => ContinuousOn.pow (by
            unfold isingPairKernel
            exact (Complex.continuous_sin.comp (((hlift_c q'.1).sub (hlift_c q'.2)).div_const 2)).continuousOn.div
              (Complex.continuous_sinh.comp_continuousOn (((hdisp_c q'.1).add (hdisp_c q'.2)).div_const 2))
              fun u hu => ising_pair_sinh_ne_zero_on_slitDomainQ2 (harg_slit u hu q'.1) (harg_slit u hu q'.2)) 2))
      have hpol := integral_liftToZeroSum_ball_eq_polar hp3 hr₁_pos hf_t_cont
      have heq_f : (∫ v in (liftToZeroSum p hp1) ⁻¹' Metric.closedBall (0 : zeroSumSubspace p) r₁,
            isingConstrainedIntegrandQ2 p (((1 - t : ℝ) : ℂ) * ζ)
              (fun a => (((fun _ : Fin (p - 1) => α) + v) a : ℂ))) =
          ∫ v in (liftToZeroSum p hp1) ⁻¹' Metric.closedBall (0 : zeroSumSubspace p) r₁,
            f_t (liftToZeroSum p hp1 v) :=
        setIntegral_congr_fun
          (Metric.isClosed_closedBall.measurableSet.preimage (liftToZeroSum p hp1).toContinuousLinearEquiv.continuous.measurable)
          fun v _ => by dsimp only [f_t]; rw [LinearEquiv.symm_apply_apply]
      rw [heq_f, hpol, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      have hpt_pol : ∀ ω : ZeroSumSphere p, ∀ r ∈ Icc (0 : ℝ) r₁,
          (2 : ℂ) * ((Real.sqrt p : ℂ)⁻¹ * ((r : ℂ) ^ (p - 2) * f_t (r • ω.1))) =
            F_pole ((t : ℂ), (ω, r)) + F_reg (t : ℂ) (ω, r) := by
        intro ω r hr
        have hL_ne := hL_m_ne t htm r ⟨hr.1, hr.2.trans hr₁_le_m⟩ ω
        have hL_lt := (hpoly_all (t : ℂ) ht_ρe (r : ℂ) (hKpol_ball (r, ω) ⟨hr, trivial⟩) ω).2.2.2
        have hsh_ne : Complex.sinh (isingMorseDenomQ2 p j t r ω / 2) ≠ 0 := by
          rw [← half_mul_cothRegDen]
          exact mul_ne_zero (div_ne_zero hL_ne two_ne_zero) (cothRegDen_ne_zero_of_norm_lt hL_lt)
        exact isingConstrainedIntegrandQ2_polar_decomp hp hp5 j ω hL_ne hsh_ne
      have hA_tc : ContinuousOn (fun pr : ZeroSumSphere p × ℝ => isingSaddleLocalAmpQ2 p j (t : ℂ) (pr.2 : ℂ) pr.1)
          (Set.univ ×ˢ Icc (0 : ℝ) r₁) :=
        hA_comp (fun _ : ZeroSumSphere p × ℝ => (t : ℂ)) (fun pr => (pr.2 : ℂ)) (fun pr => pr.1)
          continuousOn_const (Complex.continuous_ofReal.comp continuous_snd).continuousOn continuousOn_fst
          fun pr hpr => ⟨ht_ρe, hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩⟩
      have hL_tc : ContinuousOn (fun pr : ZeroSumSphere p × ℝ => isingMorseDenomCQ2 p j (t : ℂ) (pr.2 : ℂ) pr.1)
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
            (f := fun pr : ZeroSumSphere p × ℝ => isingMorseDenomCQ2 p j (t : ℂ) (pr.2 : ℂ) pr.1)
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
        (isCompact_zeroSumSphere_local p).prod isCompact_Icc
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
    have hε_ρe : (ε : ℂ) ∈ Metric.ball (0 : ℂ) ρ_e := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hε.1.le]; exact hε.2.trans hε₀_lt_ρe
    let W_nz_open : Set (ℂ × (ZeroSumSphere p × ℝ)) :=
      (Metric.ball (0 : ℂ) ρ_e ×ˢ (Set.univ ×ˢ Metric.ball (0 : ℝ) ρ_r)) ∩
      (fun t : ℂ × (ZeroSumSphere p × ℝ) => isingMorseDenomCQ2 p j t.1 (t.2.2 : ℂ) t.2.1) ⁻¹' {z | z ≠ 0}
    have hL_open_c : ContinuousOn (fun t : ℂ × (ZeroSumSphere p × ℝ) =>
        isingMorseDenomCQ2 p j t.1 (t.2.2 : ℂ) t.2.1)
        (Metric.ball (0 : ℂ) ρ_e ×ˢ (Set.univ ×ˢ Metric.ball (0 : ℝ) ρ_r)) :=
      hL_comp (fun t : ℂ × (ZeroSumSphere p × ℝ) => t.1) (fun t => (t.2.2 : ℂ)) (fun t => t.2.1)
        continuousOn_fst (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).continuousOn
        (continuous_fst.comp continuous_snd).continuousOn
        fun t ht => ⟨ht.1, by rw [mem_ball_zero_iff, Complex.norm_real]; exact mem_ball_zero_iff.mp ht.2.2⟩
    have hWnz_isOpen : IsOpen W_nz_open :=
      hL_open_c.isOpen_inter_preimage
        (Metric.isOpen_ball.prod (isOpen_univ.prod Metric.isOpen_ball)) isOpen_ne
    have hcomp_pr : IsCompact ((Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁) :=
      (isCompact_zeroSumSphere_local p).prod isCompact_Icc
    obtain ⟨U_ε, hUε_open, hε_Uε, O_ε, _, hK_Oε, hUO_ε⟩ :=
      compact_tube_open (p₀ := (ε : ℂ)) hWnz_isOpen hcomp_pr fun pr hpr =>
        ⟨⟨hε_ρe, trivial, by rw [mem_ball_zero_iff, Real.norm_of_nonneg hpr.2.1]; exact hpr.2.2.trans_lt hr₁_lt_ρr⟩,
          hL_m_ne ε ⟨hε.1, hε.2.trans_le hε₀_m⟩ pr.2 ⟨hpr.2.1, hpr.2.2.trans hr₁_le_m⟩ pr.1⟩
    have hUε_sub : ∀ z ∈ U_ε, ∀ pr ∈ (Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁,
        z ∈ Metric.ball (0 : ℂ) ρ_e ∧ isingMorseDenomCQ2 p j z (pr.2 : ℂ) pr.1 ≠ 0 := by
      intro z hz pr hpr
      have hmem : (z, pr) ∈ W_nz_open := hUO_ε ⟨hz, hK_Oε hpr⟩
      exact ⟨hmem.1.1, hmem.2⟩
    have hFpole_cont_Uε : ContinuousOn F_pole (U_ε ×ˢ (Set.univ ×ˢ Icc (0 : ℝ) r₁)) := by
      have hA_U : ContinuousOn (fun t : ℂ × (ZeroSumSphere p × ℝ) =>
          isingSaddleLocalAmpQ2 p j t.1 (t.2.2 : ℂ) t.2.1) (U_ε ×ˢ (Set.univ ×ˢ Icc (0 : ℝ) r₁)) :=
        hA_comp (fun t : ℂ × (ZeroSumSphere p × ℝ) => t.1) (fun t => (t.2.2 : ℂ)) (fun t => t.2.1)
          continuousOn_fst (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).continuousOn
          (continuous_fst.comp continuous_snd).continuousOn
          fun t ht => ⟨(hUε_sub t.1 ht.1 t.2 ht.2).1, hKpol_ball (t.2.2, t.2.1) ⟨ht.2.2, trivial⟩⟩
      have hL_U : ContinuousOn (fun t : ℂ × (ZeroSumSphere p × ℝ) =>
          isingMorseDenomCQ2 p j t.1 (t.2.2 : ℂ) t.2.1) (U_ε ×ˢ (Set.univ ×ˢ Icc (0 : ℝ) r₁)) :=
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
            iteratedDeriv r_sing f (ε : ℂ) + iteratedDeriv r_sing g (ε : ℂ) := fun f g hf hg =>
        iteratedDeriv_add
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
    rw [iteratedDeriv_real_integral_of_compact_holomorphic hcomp_pr
      (MeasurableSet.univ.prod measurableSet_Icc) hfin_pr hUε_open hFpole_cont_Uε hFpole_hol_Uε
      r_sing ε hε_Uε]
    have hpt_deriv : ∀ pr ∈ (Set.univ : Set (ZeroSumSphere p)) ×ˢ Icc (0 : ℝ) r₁,
        iteratedDeriv r_sing (fun z => F_pole (z, pr)) (ε : ℂ) =
          isingSaddleRadialPrefactor p *
            ((isingMorseAngularPrefactor p j pr.1 * (pr.2 : ℂ) ^ (2 * h + 1) + N_rem ε pr.2 pr.1) /
              isingMorseDenomQ2 p j ε pr.2 pr.1 ^ (h + 2)) + G_low ε pr.2 pr.1 := by
      intro pr hpr
      have hsub : U_ε ⊆ Metric.ball (0 : ℂ) ρ_e := fun z hz => (hUε_sub z hz pr hpr).1
      have hr_b := hKpol_ball (pr.2, pr.1) ⟨hpr.2, trivial⟩
      have hA_pr_d : DifferentiableOn ℂ (fun z => isingSaddleLocalAmpQ2 p j z (pr.2 : ℂ) pr.1) U_ε :=
        (hAL_e (pr.2 : ℂ) hr_b pr.1).1.mono hsub
      have hL_pr_d : DifferentiableOn ℂ (fun z => isingMorseDenomCQ2 p j z (pr.2 : ℂ) pr.1) U_ε :=
        (hAL_e (pr.2 : ℂ) hr_b pr.1).2.mono hsub
      have hfactor_c : (fun z => F_pole (z, pr)) =
          fun z => ((vandermondeSq p (fun k => pr.1.1.1 k) : ℂ) * (pr.2 : ℂ) ^ (2 * h + 1)) *
            (isingSaddleLocalAmpQ2 p j z (pr.2 : ℂ) pr.1 / isingMorseDenomCQ2 p j z (pr.2 : ℂ) pr.1) := by
        ext z; dsimp only [F_pole]; ring
      rw [hfactor_c, iteratedDeriv_const_mul_field, hr_sing_eq,
        iteratedDeriv_div_decomp hUε_open hA_pr_d hL_pr_d (fun z hz => (hUε_sub z hz pr hpr).2)
          (h + 1) (ε : ℂ) hε_Uε]
      have hL_real : isingMorseDenomCQ2 p j (ε : ℂ) (pr.2 : ℂ) pr.1 = isingMorseDenomQ2 p j ε pr.2 pr.1 := rfl
      rw [hL_real, mul_add]
      congr 1
      have hp_ne : (2 * (p : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hp.pos.ne')
      have hpref_eq : isingSaddleRadialPrefactor p =
          (-1 : ℂ) ^ (h + 1) * (2 * (p : ℂ)) ^ (h + 1) * ((h + 1).factorial : ℂ) := by
        unfold isingSaddleRadialPrefactor; dsimp only [h]
        rw [show (-2 * (p : ℂ)) = (-1 : ℂ) * (2 * (p : ℂ)) by ring, mul_pow]
      have hc0_eq := isingSaddleLocalAmpQ2_at_zero hp hp5 j hα pr.1
      dsimp only [N_rem, F_lead]
      rw [hpref_eq, ← hc0_eq, show h + 1 + 1 = h + 2 by omega]
      field_simp [pow_ne_zero (h + 1) hp_ne]
      ring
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
            isingMorseDenomQ2 p j ε pr.2 pr.1 ^ (h + 2)) + G_low ε pr.2 pr.1) μ_pol := by
      dsimp only [μ_pol]; rw [hIcc_eq_Ioc]; exact hslice_int ε hε
    rw [MeasureTheory.integral_prod _ hint_pol]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le hr₁_pos.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
  -- Step 9: Assemble the complete Q2 Morse bundle!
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

/-- Inward radial ray membership in Q2 collars `isingCollarOpenQ2 C_min C_max E₀` and
boundary membership in `isingCollarBarQ2 C_min C_max E₀` for every
`θ ∈ Ioo (π - arccos(C_min / 2)) (π - arccos(C_max / 2))`. -/
lemma secondQuadrant_ray_mem_collarOpenQ2 {C_min C_max E₀ θ : ℝ}
    (hC0 : 0 < C_min) (hC_le : C_min ≤ C_max) (hC2 : C_max < 2) (hE₀ : 0 < E₀)
    (hθ : θ ∈ Ioo (Real.pi - Real.arccos (C_min / 2)) (Real.pi - Real.arccos (C_max / 2))) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ isingCollarBarQ2 C_min C_max E₀ ∧
    ∃ ε_ray > 0, ∀ ε ∈ Ioo (0 : ℝ) ε_ray,
      (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈ isingCollarOpenQ2 C_min C_max E₀ := by
  set β : ℝ := Real.pi - θ
  have hβ : β ∈ Ioo (Real.arccos (C_max / 2)) (Real.arccos (C_min / 2)) :=
    ⟨by dsimp [β]; linarith only [hθ.2], by dsimp [β]; linarith only [hθ.1]⟩
  obtain ⟨hbar, ε_ray, hε_pos, hray⟩ := firstQuadrant_ray_mem_collarOpen hC0 hC_le hC2 hE₀ hβ
  have hζ_conj : -starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (β : ℂ)) := by
    have h1 : Complex.exp (Complex.I * (θ : ℂ)) = -starRingEnd ℂ (Complex.exp (Complex.I * (β : ℂ))) :=
      (isingDispQ2_ray_conj_identity θ 0 0).1
    rw [h1]; simp [map_neg]
  refine ⟨mem_isingCollarBarQ2_iff.mpr (by rwa [hζ_conj]), ε_ray, hε_pos, fun ε hε => ?_⟩
  refine mem_isingCollarOpenQ2_iff.mpr ?_
  have hray_conj : -starRingEnd ℂ (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      ((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ)) := by
    rw [map_mul, Complex.conj_ofReal, mul_comm, ← neg_mul, mul_comm]
    congr 1
  rw [hray_conj]
  exact hray ε hε

/-- **UNCONDITIONAL Q2 BRIDGE 2 — EXACT PRIME-SECTOR SADDLE BLOWUP IN QUADRANT 2
(`bridge2_Q2_prime_sector_blowup_unconditional`):**
For EVERY odd prime `p ≥ 5` and EVERY second-quadrant primitive root `ζ = exp(2π i j / p)` (`p ∤ j`,
`α = 2π j / p ∈ (π / 2, π)`), the ACTUAL physical constrained `p`-particle Ising susceptibility
sector integral `isingConstrainedSectorIntegral p` blows up along the inward radial ray
`s = (1 - ε) ζ` with exact order `r_sing = (p^2 - 1) / 2` and strictly nonzero asymptotic limit
`L_p = (h! * isingSaddleAmplitude p j) / (-ζ)^r_sing` — with ZERO remaining analytic hypotheses! -/
public theorem bridge2_Q2_prime_sector_blowup_unconditional
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi) :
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
  have hc_neg : Real.cos α < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα.1 (hα.2.trans (by linarith only [Real.pi_pos]))
  have hc_gt_neg1 : -1 < Real.cos α := by
    have h1 := Real.strictAntiOn_cos ⟨by linarith only [hα.1, Real.pi_pos], hα.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hα.2
    simpa [Real.cos_pi] using h1
  set C_min : ℝ := -Real.cos α
  set C_max : ℝ := 1 - Real.cos α
  have hC0 : 0 < C_min := by dsimp [C_min]; linarith only [hc_neg]
  have hC_lt : C_min < C_max := by dsimp [C_min, C_max]; linarith
  have hC2 : C_max < 2 := by dsimp [C_max]; linarith only [hc_gt_neg1]
  have hα_collar : α ∈ Ioo (Real.pi - Real.arccos (C_min / 2)) (Real.pi - Real.arccos (C_max / 2)) := by
    have hβ_in : Real.pi - α ∈ Icc 0 Real.pi :=
      ⟨by linarith only [hα.2], by linarith only [hα.1, Real.pi_pos]⟩
    have harccos_eq : Real.arccos C_min = Real.pi - α := by
      have hc : Real.cos (Real.pi - α) = C_min := by dsimp [C_min]; exact Real.cos_pi_sub α
      rw [← hc, Real.arccos_cos hβ_in.1 hβ_in.2]
    have hlt1 : Real.pi - α < Real.arccos (C_min / 2) := by
      rw [← harccos_eq]
      exact Real.arccos_lt_arccos (by linarith only [hC0]) (by linarith only [hC0])
        (by dsimp [C_min]; linarith only [hc_gt_neg1])
    have hlt2 : Real.arccos (C_max / 2) < Real.pi - α := by
      rw [← harccos_eq]
      exact Real.arccos_lt_arccos (by linarith only [hC0])
        (by dsimp [C_min, C_max]; linarith only [hc_gt_neg1])
        (by linarith only [hC2])
    exact ⟨by linarith only [hlt1], by linarith only [hlt2]⟩
  obtain ⟨_, ε_ray, hεray_pos, hray_U_r⟩ :=
    secondQuadrant_ray_mem_collarOpenQ2 hC0 hC_lt.le hC2 one_pos hα_collar
  have hζ_eq_real : Complex.exp (Complex.I * (α : ℂ)) = ζ := by
    dsimp only [α, ζ]; push_cast; ring_nf
  obtain ⟨ε₀, r₁, N_rem, G_low, G_out, C_R, C_N, C_low, M_out,
      hε₀_pos, hr₁_pos, hCR_nn, hCN_nn, hClow_nn, hMout_nn, hc0_int,
      hL_decomp, hR_bd, hN_bd, hGlow_bd, hGout_bd, hL_ne, hL_away,
      hslice_int, hL0_int, hMehta, hXp_rep⟩ :=
    bridge2_Q2_prime_sector_morse_bundle_unconditional hp hp5 j hj hα
  set ε₁ : ℝ := min ε₀ ε_ray
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos hεray_pos
  have hε₁_le0 : ε₁ ≤ ε₀ := min_le_left _ _
  have hε₁_leray : ε₁ ≤ ε_ray := min_le_right _ _
  have hXp_diff : DifferentiableOn ℂ (isingConstrainedSectorIntegral p) (isingCollarOpenQ2 C_min C_max 1) :=
    isingConstrainedSectorIntegral_differentiableOn_collarQ2 (by omega) hC0
  have hblow := IsingEndToEnd.nonlinear_morse_saddle_blowup hp hp5 j hj
    (isingCollarOpenQ2_isOpen C_min C_max 1) hXp_diff hε₁_pos hr₁_pos
    (fun ε hε => hray_U_r ε ⟨hε.1, hε.2.trans_le hε₁_leray⟩)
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
  simpa only [hζ_eq_real] using hblow

end SecondQuadrantBridge2

/-! ## Section 6: Unified Full Unit-Circle Natural Boundary (`|s| = 1`), Universal `F_DA`
    Differential Transcendence & Physical `χ_+(β)` Capstone Theorems -/

section UnifiedFullCircleAndFDACapstone

/-- **Second-Quadrant Collar-Arc Prime-Root Blowup & Natural Boundary Theorem
(`ising_Q2_collar_arc_natural_boundary`):**
Combines Unconditional Q2 Bridge 1 (`prop21_physical_Q2_derive_eq4_and_eq5`), Unconditional Q2
Bridge 2 (`bridge2_Q2_prime_sector_blowup_unconditional`), and Unconditional Q2 Bridge 3
(`bridge3_Q2_lower_sectors_holomorphic_unconditional`) on `isingCollarOpenQ2 C_min C_max E₀`
to prove exact order-`(p^2 - 1) / 2` radial blowup of `X` at every primitive prime root on
`Ioo (π - arccos(C_min / 2)) (π - arccos(C_max / 2))` AND natural boundary across the entire Q2 subarc! -/
public theorem ising_Q2_collar_arc_natural_boundary
    {X : ℂ → ℂ} {C_min C_max : ℝ}
    (hC0 : 0 < C_min) (hClt : C_min < C_max) (hC2 : C_max < 2)
    (hX_phys_Q2 : ∀ (m : ℕ), Odd m → ∀ E₀ > 0, ∀ s ∈ isingCollarOpenQ2 C_min C_max E₀,
      X s = (∑ n ∈ (Finset.Ico 1 m).filter Odd, isingConstrainedSectorIntegral n s) +
        ∑' n : {n : ℕ // m ≤ n ∧ Odd n},
          isingPrefactorAt s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q s) :
    let θ₁ : ℝ := Real.pi - Real.arccos (C_min / 2)
    let θ₂ : ℝ := Real.pi - Real.arccos (C_max / 2)
    (∀ (p : ℕ), Nat.Prime p → 5 ≤ p → ∀ (j : ℤ), ¬ ((p : ℤ) ∣ j) →
      2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo θ₁ θ₂ →
      let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
      let L_p : ℂ := ((((p ^ 2 - 3) / 2).factorial : ℂ) * isingSaddleAmplitude p j) /
        (-ζ) ^ ((p ^ 2 - 1) / 2)
      0 < ‖L_p‖ ∧
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 L_p)) ∧
    (∀ θ ∈ Ioo θ₁ θ₂, ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ Complex.exp (Complex.I * (θ : ℂ)) ∈ V ∧
        DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z) := by
  intro θ₁ θ₂
  have hC_le : C_min ≤ C_max := hClt.le
  have hθ1_gt_pi2 : Real.pi / 2 < θ₁ := by
    have h1 : Real.arccos (C_min / 2) < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith)
    dsimp only [θ₁]; linarith
  have hθ2_lt_pi : θ₂ < Real.pi := by
    have h1 : 0 < Real.arccos (C_max / 2) := Real.arccos_pos.mpr (by linarith)
    dsimp only [θ₂]; linarith
  have hθ1_nn : 0 ≤ θ₁ := by linarith [Real.pi_pos, hθ1_gt_pi2]
  have hθ2_le_2pi : θ₂ ≤ 2 * Real.pi := by linarith [Real.pi_pos, hθ2_lt_pi]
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
    have hα_p : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi :=
      ⟨hθ1_gt_pi2.trans hφ_arc.1, hφ_arc.2.trans hθ2_lt_pi⟩
    obtain ⟨E₀, hE₀_pos, F_ext, B₁, hB₁, c_γ, hcγ, C_many, hCmany, C_few, hCfew,
        hF_eq_phys, hF_diff, hF_cont, hF_eq4, hF_eq5⟩ :=
      prop21_physical_Q2_derive_eq4_and_eq5 hC0 hC_le hC2 ((p ^ 2 - 1) / 2)
    obtain ⟨hb_open, M_b, hMb, hb_cont, hb_bd⟩ :=
      isingPrefactorAt_collarQ2_Ck_bounds hC0 hC_le hC2 hE₀_pos ((p ^ 2 - 1) / 2)
    obtain ⟨_, hL_diff, _, _, _, _, _, _, hT_low_all⟩ :=
      bridge3_Q2_lower_sectors_holomorphic_unconditional hp j hj hα_p hC0 (C_max := C_max) (E₀ := E₀)
    obtain ⟨T_low, hL_eq_T, hL_cont⟩ := hT_low_all ((p ^ 2 - 1) / 2)
    have hXp_blow := bridge2_Q2_prime_sector_blowup_unconditional hp hp5 j hj hα_p
    have hXp_diff : DifferentiableOn ℂ (isingConstrainedSectorIntegral p) (isingCollarOpenQ2 C_min C_max E₀) :=
      isingConstrainedSectorIntegral_differentiableOn_collarQ2 (by omega) hC0
    have hζ_eq_real : Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)) = ζ := by
      dsimp only [ζ]; push_cast; ring_nf
    obtain ⟨hζ_bar_r, ε_ray, hε_ray, hray_U_r⟩ :=
      secondQuadrant_ray_mem_collarOpenQ2 hC0 hC_le hC2 hE₀_pos hφ_arc
    have hζ_bar : ζ ∈ isingCollarBarQ2 C_min C_max E₀ := by rwa [← hζ_eq_real]
    have hray_U : ∀ ε ∈ Ioo (0 : ℝ) ε_ray, (((1 - ε : ℝ) : ℂ) * ζ) ∈ isingCollarOpenQ2 C_min C_max E₀ :=
      fun ε hε => by rw [← hζ_eq_real]; exact hray_U_r ε hε
    let F_odd : ℕ → (ℤ × ℤ) → ℂ → ℂ := fun n q s => if Odd n then F_ext n q s else 0
    have hiter0 : ∀ (r : ℕ) (z : ℂ), iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) z = 0 := fun r z => by
      induction r generalizing z with
      | zero => simp
      | succ r ih =>
        rw [iteratedDeriv_succ, show iteratedDeriv r (fun _ : ℂ => (0 : ℂ)) = 0 by ext u; exact ih u]
        simp
    have hcap := ising_prop21_prime_saddle_non_cancellation_capstone hp hp5 j hj
      (isingCollarOpenQ2_isOpen C_min C_max E₀) (isingCollarOpenQ2_subset_bar C_min C_max E₀)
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
    have hX_eq_cap : ∀ s ∈ isingCollarOpenQ2 C_min C_max E₀, X s = X_cap s := by
      intro s hs
      rw [hX_phys_Q2 (p + 2) (hp_odd.add_even even_two) E₀ hE₀_pos s hs, hS_split,
        Finset.sum_insert hp_not_mem]
      dsimp only [X_cap]
      rw [add_comm (isingConstrainedSectorIntegral p s)]
      congr 1
      refine tsum_congr fun n => ?_
      congr 1
      refine tsum_congr fun q => ?_
      simp only [F_odd, n.2.2, ↓reduceIte]
      exact (hF_eq_phys n.1 n.2.2 q s hs).symm
    refine ⟨hcap.1, hcap.2.1.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε_ray] with ε hε
    have hev : X =ᶠ[𝓝 (((1 - ε : ℝ) : ℂ) * ζ)] X_cap := by
      filter_upwards [(isingCollarOpenQ2_isOpen C_min C_max E₀).mem_nhds (hray_U ε hε)] with z hz
      exact hX_eq_cap z hz
    rw [hev.iteratedDeriv_eq _]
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
  exact ⟨hII, natural_boundary_of_dense_prime_blowups hdense_blow⟩

/-- **UNIFIED END-TO-END FULL UNIT-CIRCLE NATURAL BOUNDARY & UNIVERSAL `F_DA` / `χ_+(β)`
DIFFERENTIAL TRANSCENDENCE CAPSTONE (`ising_full_circle_natural_boundary_and_fda_dtrans_unconditional`):**

Upgrades `IsingEndToEnd.FullUnconditional.ising_susceptibility_natural_boundary_and_dtrans_unconditional`
from a single open first-quadrant collar arc + `ℂ[s]` to the COMPLETE mathematical & physical statement
(100% unconditionally, zero `sorry`, zero custom axioms):

- **(I) Complete Unit-Circle Natural Boundary (`|s| = 1`, All 4 Open Quadrants + `±1, ±i`):**
  Every point `ζ ∈ ℂ` on the ENTIRE unit circle `‖ζ‖ = 1` is a singular point across which `X` admits
  NO holomorphic continuation `(V, G)` from `Metric.ball 0 1` (combining Q1 via `IsingFullUnconditional`,
  Q2 via `ising_Q2_collar_arc_natural_boundary`, Q3 & Q4 via Schwarz real-symmetry reflection
  `real_symmetry_of_real_on_Ioo` + `no_continuation_two_pi_sub_of_real_symmetry`, and all four axial
  points `±1, ±i` via `IsingEndToEnd.unit_circle_natural_boundary_of_four_quadrants`);
- **(II) Exact Order-`(p^2 - 1) / 2` Prime-Sector Radial Blowup Across Both Q1 `(0, π / 2)` & Q2 `(π / 2, π)`
  + Cyclotomic Odd-Sector Non-Collision + Global Disk Schwarz Real-Symmetry:**
  For EVERY odd prime `p ≥ 5` and EVERY primitive `p`-th root `ζ = exp(2π i j / p)` (`p ∤ j`) in EITHER
  open upper-half-plane quadrant `2π j / p ∈ Ioo 0 (π / 2) ∪ Ioo (π / 2) π`, `(ε : ℂ) * X^{(r_p)}((1 - ε) ζ)`
  converges to the strictly nonzero constant `L_p = (((p^2 - 3)/2)! * isingSaddleAmplitude p j) / (-ζ)^{r_p}`;
- **(III) Universal Nonlinear Differential Transcendence Over `ℂ[s]`, `ℂ(s)`, AND ALL Meromorphic
  D-Algebraic Germs/Functions `F_DA(D) = dAlgField D`:**
  No nonzero differential polynomial `P ∈ MvPolynomial (Option ℕ) ℂ` vanishes identically on `Metric.ball 0 1`,
  AND for EVERY nonempty open preconnected domain `D : OpenConnDomain` with `D.carrier ⊆ Metric.ball 0 1`
  (including `Metric.ball 0 1` itself AND any arbitrarily thin neighborhood of `(0, 1)`), `X|_D` is
  differentially transcendental over both `ratFuncField D` (`ℂ(s)`) and the entire differentially-algebraically
  closed field `dAlgField D` (`F_DA(D)`) inside `MeroField D`;
- **(IV) Physical High-Temperature Inverse-Temperature Susceptibility `χ_+(β) = β * X(sinh(2 J β))`
  Differential Transcendence Over `ℂ[β]`, `ℂ(β)`, and ALL `F_DA(0, β_c)`:**
  For EVERY ferromagnetic coupling `J > 0` (`β_c = log(1 + √2) / (2 J)`), `χ_+(β)` is real-analytic on
  `(0, β_c)`, satisfies NO nonzero polynomial ADE over `ℂ[β]` on `(0, β_c)`, and is differentially
  transcendental over both `intervalRatFunc (0, β_c)` (`ℂ(β)`) and `intervalDAlgField (0, β_c)` (`F_DA(0, β_c)`). -/
public theorem ising_full_circle_natural_boundary_and_fda_dtrans_unconditional
    {X : ℂ → ℂ}
    (hX_disk : DifferentiableOn ℂ X (Metric.ball (0 : ℂ) 1))
    (hX_real : ∀ s ∈ Ioo (0 : ℝ) 1, (X (s : ℂ)).im = 0)
    (hX_phys_Q1 : ∀ {C_min C_max : ℝ}, 0 < C_min → C_min < C_max → C_max < 2 →
      ∀ (m : ℕ), Odd m → ∀ E₀ > 0, ∀ s ∈ isingCollarOpen C_min C_max E₀,
        X s = (∑ n ∈ (Finset.Ico 1 m).filter Odd, isingConstrainedSectorIntegral n s) +
          ∑' n : {n : ℕ // m ≤ n ∧ Odd n},
            isingPrefactorAt s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q s)
    (hX_phys_Q2 : ∀ {C_min C_max : ℝ}, 0 < C_min → C_min < C_max → C_max < 2 →
      ∀ (m : ℕ), Odd m → ∀ E₀ > 0, ∀ s ∈ isingCollarOpenQ2 C_min C_max E₀,
        X s = (∑ n ∈ (Finset.Ico 1 m).filter Odd, isingConstrainedSectorIntegral n s) +
          ∑' n : {n : ℕ // m ≤ n ∧ Odd n},
            isingPrefactorAt s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q s) :
    -- (I) Complete Unit-Circle Natural Boundary (`|s| = 1`, all 4 quadrants + `±1, ±i`):
    (∀ ζ : ℂ, ‖ζ‖ = 1 → ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ ζ ∈ V ∧ DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z) ∧
    -- (II.a) Schwarz Real-Symmetry on the entire open unit disk:
    (∀ s ∈ Metric.ball (0 : ℂ) 1, X (starRingEnd ℂ s) = starRingEnd ℂ (X s)) ∧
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
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 L_p)) ∧
    -- (III.a) Concrete differential transcendence of `X` over `ℂ[s]` on `Metric.ball 0 1`:
    (∀ P : MvPolynomial (Option ℕ) ℂ, P ≠ 0 →
      ¬ ∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s P = 0) ∧
    -- (III.b) Universal differential transcendence of `X` over `ℂ(s)` AND ALL D-algebraic germs `F_DA(D)`
    --         on EVERY nonempty open preconnected `D ⊆ Metric.ball 0 1`:
    (∀ (D : OpenConnDomain) (hD_sub : D.carrier ⊆ Metric.ball (0 : ℂ) 1),
      (letI := meroFieldDifferential D;
        IsDTransOver (ratFuncField D) (toMeroField D X (hX_disk.mono hD_sub))) ∧
      (letI := meroFieldDifferential D;
        IsDTransOver (dAlgField D) (toMeroField D X (hX_disk.mono hD_sub)))) ∧
    -- (IV) Physical inverse-temperature susceptibility `χ_+(β) = β * X(sinh(2 J β))` differential
    --      transcendence over `ℂ(β)`, `F_DA(0, β_c)`, and `ℂ[β]` for ALL `J > 0`:
    (∀ {J : ℝ} (hJ : 0 < J),
      let Iβ : OpenInterval := isingHighTempInterval hJ
      let χ_plus : ℝ → ℂ := fun β => (β : ℂ) * X ((Real.sinh (2 * J * β) : ℝ) : ℂ)
      ∃ (hχ_an : AnalyticOnNhd ℝ χ_plus (Ioo Iβ.lo Iβ.hi)),
        (letI := intervalMeroDifferential Iβ;
          IsDTransOver (intervalRatFunc Iβ) (toIntervalMero Iβ χ_plus hχ_an)) ∧
        (letI := intervalMeroDifferential Iβ;
          IsDTransOver (intervalDAlgField Iβ) (toIntervalMero Iβ χ_plus hχ_an)) ∧
        ¬ SatisfiesAnalyticADEOn (Ioo Iβ.lo Iβ.hi) χ_plus) := by
  -- Schwarz real-symmetry on `Metric.ball 0 1`:
  have hX_sym := real_symmetry_of_real_on_Ioo hX_disk hX_real
  -- Collar choice helper on Q1 `(0, π / 2)`:
  have hQ1_collar : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      ∃ C_min C_max : ℝ, 0 < C_min ∧ C_min < C_max ∧ C_max < 2 ∧
        θ ∈ Ioo (Real.arccos (C_max / 2)) (Real.arccos (C_min / 2)) := by
    intro θ hθ
    have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hc_lt1 : Real.cos θ < 1 := by
      have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
      simpa [Real.cos_zero] using h1
    refine ⟨Real.cos θ, 1 + Real.cos θ, hc_pos, by linarith, by linarith, ?_⟩
    have harccos_eq : Real.arccos (Real.cos θ) = θ :=
      Real.arccos_cos hθ.1.le (by linarith [hθ.2, Real.pi_pos])
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [← harccos_eq]
      exact Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
    · conv_lhs => rw [← harccos_eq]
      exact Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  -- Collar choice helper on Q2 `(π / 2, π)`:
  have hQ2_collar : ∀ θ ∈ Ioo (Real.pi / 2) Real.pi,
      ∃ C_min C_max : ℝ, 0 < C_min ∧ C_min < C_max ∧ C_max < 2 ∧
        θ ∈ Ioo (Real.pi - Real.arccos (C_min / 2)) (Real.pi - Real.arccos (C_max / 2)) := by
    intro θ hθ
    have hc_neg : Real.cos θ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
    have hc_gt_neg1 : -1 < Real.cos θ := by
      have h1 := Real.strictAntiOn_cos ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
      simpa [Real.cos_pi] using h1
    refine ⟨-Real.cos θ, 1 - Real.cos θ, by linarith, by linarith, by linarith, ?_⟩
    have harccos_eq : Real.arccos (-Real.cos θ) = Real.pi - θ := by
      have hc : Real.cos (Real.pi - θ) = -Real.cos θ := Real.cos_pi_sub θ
      rw [← hc, Real.arccos_cos (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_pos])]
    have hlt1 : Real.pi - θ < Real.arccos (-Real.cos θ / 2) := by
      rw [← harccos_eq]
      exact Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
    have hlt2 : Real.arccos ((1 - Real.cos θ) / 2) < Real.pi - θ := by
      rw [← harccos_eq]
      exact Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  -- Open Quadrant 1 natural boundary:
  have hQ1 : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ Complex.exp (Complex.I * (θ : ℂ)) ∈ V ∧
        DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z := by
    intro θ hθ
    obtain ⟨C_min, C_max, hC0, hClt, hC2, hθ_arc⟩ := hQ1_collar θ hθ
    exact (ising_susceptibility_natural_boundary_and_dtrans_unconditional hC0 hClt hC2 hX_disk
      (hX_phys_Q1 hC0 hClt hC2)).2.2.1 θ hθ_arc
  -- Open Quadrant 2 natural boundary:
  have hQ2 : ∀ θ ∈ Ioo (Real.pi / 2) Real.pi, ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ Complex.exp (Complex.I * (θ : ℂ)) ∈ V ∧
        DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z := by
    intro θ hθ
    obtain ⟨C_min, C_max, hC0, hClt, hC2, hθ_arc⟩ := hQ2_collar θ hθ
    exact (ising_Q2_collar_arc_natural_boundary hC0 hClt hC2 (hX_phys_Q2 hC0 hClt hC2)).2 θ hθ_arc
  -- Open Quadrant 3 natural boundary (from Q2 via Schwarz reflection `θ = 2π - φ`, `φ ∈ (π/2, π)`):
  have hQ3 : ∀ θ ∈ Ioo Real.pi (3 * Real.pi / 2), ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ Complex.exp (Complex.I * (θ : ℂ)) ∈ V ∧
        DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z := by
    intro θ hθ
    have hφ : 2 * Real.pi - θ ∈ Ioo (Real.pi / 2) Real.pi :=
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hno := no_continuation_two_pi_sub_of_real_symmetry hX_sym (hQ2 (2 * Real.pi - θ) hφ)
    simpa [sub_sub_cancel] using hno
  -- Open Quadrant 4 natural boundary (from Q1 via Schwarz reflection `θ = 2π - φ`, `φ ∈ (0, π/2)`):
  have hQ4 : ∀ θ ∈ Ioo (3 * Real.pi / 2) (2 * Real.pi), ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ Complex.exp (Complex.I * (θ : ℂ)) ∈ V ∧
        DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z := by
    intro θ hθ
    have hφ : 2 * Real.pi - θ ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hno := no_continuation_two_pi_sub_of_real_symmetry hX_sym (hQ1 (2 * Real.pi - θ) hφ)
    simpa [sub_sub_cancel] using hno
  -- Full unit circle `‖ζ‖ = 1` natural boundary (bridging `±1, ±i` via `unit_circle_natural_boundary_of_four_quadrants`!):
  have hFullCircle := IsingEndToEnd.unit_circle_natural_boundary_of_four_quadrants hQ1 hQ2 hQ3 hQ4
  -- Fixed Q1 collar `(1/2, 3/2)` for concrete no-ADE over `ℂ[s]` and cyclotomic non-collision:
  have hFixedQ1 := ising_susceptibility_natural_boundary_and_dtrans_unconditional
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
    hX_disk (hX_phys_Q1 (by norm_num) (by norm_num) (by norm_num))
  -- Exact order-`(p^2 - 1)/2` prime-sector blowup across BOTH Q1 AND Q2:
  have hBlowup_Q12 : ∀ (p : ℕ), Nat.Prime p → 5 ≤ p → ∀ (j : ℤ), ¬ ((p : ℤ) ∣ j) →
      (2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (0 : ℝ) (Real.pi / 2) ∨
        2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi) →
      let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
      let L_p : ℂ := ((((p ^ 2 - 3) / 2).factorial : ℂ) * isingSaddleAmplitude p j) /
        (-ζ) ^ ((p ^ 2 - 1) / 2)
      0 < ‖L_p‖ ∧
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 L_p) := by
    intro p hp hp5 j hj hα_or
    rcases hα_or with hα1 | hα2
    · obtain ⟨C_min, C_max, hC0, hClt, hC2, hα_arc⟩ := hQ1_collar _ hα1
      exact (ising_susceptibility_natural_boundary_and_dtrans_unconditional hC0 hClt hC2 hX_disk
        (hX_phys_Q1 hC0 hClt hC2)).2.1 p hp hp5 j hj hα_arc
    · obtain ⟨C_min, C_max, hC0, hClt, hC2, hα_arc⟩ := hQ2_collar _ hα2
      exact (ising_Q2_collar_arc_natural_boundary hC0 hClt hC2
        (hX_phys_Q2 hC0 hClt hC2)).1 p hp hp5 j hj hα_arc
  refine ⟨hFullCircle, hX_sym, hFixedQ1.1, hBlowup_Q12, hFixedQ1.2.2.2,
    fun D hD_sub => ⟨dTrans_over_ratFuncField_of_no_disk_ADE hX_disk hFixedQ1.2.2.2 D hD_sub,
      dTrans_over_dAlgField_of_no_disk_ADE hX_disk hFixedQ1.2.2.2 D hD_sub⟩,
    fun hJ => chiPlus_dTrans_over_dAlgField_and_no_ADE hX_disk hFixedQ1.2.2.2 hJ⟩

/-- **Single-Expansion Upper-Half-Disk Corollary
(`ising_full_circle_natural_boundary_and_fda_dtrans_of_upper_disk_expansion`):**
Convenience form taking a SINGLE unified physical odd-sector susceptibility expansion on the
upper-half open unit disk `{s : ℂ | ‖s‖ < 1 ∧ 0 < s.im ∧ s.re ≠ 0}` (which contains all Q1 and Q2
collars), immediately yielding all conclusions of
`ising_full_circle_natural_boundary_and_fda_dtrans_unconditional`! -/
public theorem ising_full_circle_natural_boundary_and_fda_dtrans_of_upper_disk_expansion
    {X : ℂ → ℂ}
    (hX_disk : DifferentiableOn ℂ X (Metric.ball (0 : ℂ) 1))
    (hX_real : ∀ s ∈ Ioo (0 : ℝ) 1, (X (s : ℂ)).im = 0)
    (hX_phys_upper : ∀ (m : ℕ), Odd m → ∀ s : ℂ, ‖s‖ < 1 → 0 < s.im → s.re ≠ 0 →
      X s = (∑ n ∈ (Finset.Ico 1 m).filter Odd, isingConstrainedSectorIntegral n s) +
        ∑' n : {n : ℕ // m ≤ n ∧ Odd n},
          isingPrefactorAt s * ∑' q : ℤ × ℤ, isingLatticeSiteIntegral n.1 q s) :
    (∀ ζ : ℂ, ‖ζ‖ = 1 → ¬ ∃ (V : Set ℂ) (G : ℂ → ℂ),
      IsOpen V ∧ ζ ∈ V ∧ DifferentiableOn ℂ G V ∧ ∀ z ∈ V ∩ Metric.ball (0 : ℂ) 1, X z = G z) ∧
    (∀ s ∈ Metric.ball (0 : ℂ) 1, X (starRingEnd ℂ s) = starRingEnd ℂ (X s)) ∧
    (∀ p : ℕ, Nat.Prime p → ∀ n, Odd n → n < p → ∀ j k m : ℤ, ¬ ((p : ℤ) ∣ j) →
      Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) + Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) ≠
        2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ))) ∧
    (∀ (p : ℕ), Nat.Prime p → 5 ≤ p → ∀ (j : ℤ), ¬ ((p : ℤ) ∣ j) →
      (2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (0 : ℝ) (Real.pi / 2) ∨
        2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo (Real.pi / 2) Real.pi) →
      let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
      let L_p : ℂ := ((((p ^ 2 - 3) / 2).factorial : ℂ) * isingSaddleAmplitude p j) /
        (-ζ) ^ ((p ^ 2 - 1) / 2)
      0 < ‖L_p‖ ∧
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv ((p ^ 2 - 1) / 2) X (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ)) (𝓝 L_p)) ∧
    (∀ P : MvPolynomial (Option ℕ) ℂ, P ≠ 0 →
      ¬ ∀ s ∈ Metric.ball (0 : ℂ) 1, evalJet X s P = 0) ∧
    (∀ (D : OpenConnDomain) (hD_sub : D.carrier ⊆ Metric.ball (0 : ℂ) 1),
      (letI := meroFieldDifferential D;
        IsDTransOver (ratFuncField D) (toMeroField D X (hX_disk.mono hD_sub))) ∧
      (letI := meroFieldDifferential D;
        IsDTransOver (dAlgField D) (toMeroField D X (hX_disk.mono hD_sub)))) ∧
    (∀ {J : ℝ} (hJ : 0 < J),
      let Iβ : OpenInterval := isingHighTempInterval hJ
      let χ_plus : ℝ → ℂ := fun β => (β : ℂ) * X ((Real.sinh (2 * J * β) : ℝ) : ℂ)
      ∃ (hχ_an : AnalyticOnNhd ℝ χ_plus (Ioo Iβ.lo Iβ.hi)),
        (letI := intervalMeroDifferential Iβ;
          IsDTransOver (intervalRatFunc Iβ) (toIntervalMero Iβ χ_plus hχ_an)) ∧
        (letI := intervalMeroDifferential Iβ;
          IsDTransOver (intervalDAlgField Iβ) (toIntervalMero Iβ χ_plus hχ_an)) ∧
        ¬ SatisfiesAnalyticADEOn (Ioo Iβ.lo Iβ.hi) χ_plus) := by
  refine ising_full_circle_natural_boundary_and_fda_dtrans_unconditional hX_disk hX_real ?_ ?_
  · intro _ _ _ _ _ m hm _ _ s hs
    exact hX_phys_upper m hm s hs.2.2.1 hs.2.1 hs.1.ne'
  · intro _ _ _ _ _ m hm _ _ s hs
    have hs1 := mem_isingCollarOpenQ2_iff.mp hs
    have hnorm : ‖s‖ < 1 := by simpa [norm_neg, Complex.norm_conj] using hs1.2.2.1
    have him : 0 < s.im := by simpa using hs1.2.1
    have hre_neg : s.re < 0 := by
      have : 0 < (-starRingEnd ℂ s).re := hs1.1
      simpa using this
    exact hX_phys_upper m hm s hnorm him hre_neg.ne

/-- **Concrete Zero-Hypothesis Quadrant-2 Bridge 2 Witness (`p = 5, j = 2` at `ζ_5^2 = exp(4π i / 5)`):**
Directly instantiates `bridge2_Q2_prime_sector_blowup_unconditional` for the physical 5-particle
Ising susceptibility sector integral in the open second quadrant (`4π / 5 ∈ (π / 2, π)`, `r_sing = 12`),
proving its exact non-zero order-12 radial blowup with ZERO hypotheses! -/
public theorem witness_Q2_bridge2_p5_unconditional :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ((2 : ℤ) : ℂ) / ((5 : ℕ) : ℂ)))
    let L_5 : ℂ := (((11 : ℕ).factorial : ℂ) * isingSaddleAmplitude 5 2) / (-ζ) ^ 12
    0 < ‖L_5‖ ∧
    Tendsto (fun ε : ℝ =>
      (ε : ℂ) * iteratedDeriv 12 (isingConstrainedSectorIntegral 5) (((1 - ε : ℝ) : ℂ) * ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 L_5) := by
  have hα5 : 2 * Real.pi * ((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∈ Ioo (Real.pi / 2) Real.pi := by
    push_cast; constructor <;> linarith [Real.pi_pos]
  simpa only [show (5 ^ 2 - 3) / 2 = 11 by decide, show (5 ^ 2 - 1) / 2 = 12 by decide] using
    bridge2_Q2_prime_sector_blowup_unconditional (p := 5) (by decide) (by omega) (j := 2) (by decide) hα5

end UnifiedFullCircleAndFDACapstone

end IsingEndToEnd.FullCircleAndFDA


