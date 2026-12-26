module

public import PakPrimes.AutonomousTransfer
public import Mathlib.RingTheory.Derivation.DifferentialRing
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Compositional Stokes Spectral Algebra & Differential-Field Closure

This module establishes a compositional differential-algebraic and Stokes-spectral framework
(zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):

1. **Part 1 — Universal Differential-Field Closure Engine (`IsDAlgOver`, `IsDTransOver`, `dAlgSubfield`):**
   For any characteristic-zero differential field extension `K → L`, the differential transcendence
   degree satisfies `trdeg K (diffFieldGen K f) = minOrder f < ℵ₀` iff `f` is differentially
   algebraic over `K`. Consequently, the D-algebraic elements form a differentially closed,
   algebraically closed, and **differentially-algebraically closed** subfield `dAlgSubfield K L`,
   yielding universal compositional closure laws (`dTrans_add_dAlg`, `dTrans_mul_dAlg`,
   `dTrans_div_dAlg`, `dTrans_inv_iff`, `dTrans_deriv_iff`, `dTrans_logDeriv_iff`,
   `dTrans_nonconst_rat_image`, `modular_ring_absorption`).

2. **Part 2 — Formal Power Series (`PowerSeries ℂ`, `LaurentSeries ℂ`) & Real-Analytic EOS Transfer:**
   - Instantiates Part 1 on `LaurentSeries ℂ` with both `θ = q d/dq` and `d/dq`, proves their
     equivalence over `ℂ(q)`, bridges directly to `PakPrimes.PrimeNome.seriesCoordinates`, and
     proves `voa_modular_prefactor_transfer`.
   - Constructs the char-0 differential field `RayMero U = FractionRing (RayAnalytic U)` of
     meromorphic quotients of real-analytic functions on `(U, ∞)` (constant field `= ℂ`), and
     proves exact thermodynamic Legendre-transform Equation-of-State & sound-speed transfer
     theorems (`dTrans_eos_of_pressure_dTrans_temp`, `dTrans_eos_of_pressure_dTrans_beta`,
     `analytic_eos_dTrans_of_pressure_dTrans_temp`, `analytic_soundSpeed_dTrans_of_pressure_dTrans_temp`)
     via the rescaled derivation `δ = (ε′)⁻¹ • D`.

3. **Part 3 — Quantitative ADE-Order Lower Bound & Compositional Stokes-Spectrum Obstruction:**
   - Proves the universal linear-ODE kernel dimension bound `linearDiffOp_ker_card_le` (`m ≤ r`)
     over any differential field by order reduction (`u = h / h₀` + general Leibniz rule).
   - Introduces the **intrinsic, non-circular** commuting-derivation rank (`IsCommutingDiffDeriv`,
     modeling Écalle's pointed alien derivations `e^{-ω u} Δ_ω` directly on `(K, L, D)` without
     referencing any ADE), proving `ade_order_ge_alien_rank` (`m ≤ r`) and
     `dTrans_of_unbounded_alien_rank`.
   - Instantiates concrete real-analytic exponential Stokes / instanton modes (`IsStokesMode`,
     `stokesModes_linearIndependent`) on `(U, ∞)`, proving `ade_order_ge_stokes_rank` (`m ≤ r`)
     and `dTrans_of_unbounded_stokes_rank`, while making explicit why the invariant is the
     dimension of the first-order linearized variational kernel `ker(L_F)` rather than Borel
     lattice rank (contrasting order-2 tame Painlevé I with wild `Γ(u)` and linking to
     `PakPrimes.HigherOrderStokes`'s pole-elimination mechanism).
   - Proves Kolchin differential-transcendence absorption (`jointDIndep_over_dAlg_extension_iff`,
     `jointDIndep_add_dAlg`, `jointDIndep_mul_dAlg`), quantitative joint ADE-order bounds
     (`joint_ade_order_ge_min_alien_rank`, `joint_ade_order_ge_min_stokes_rank`), and
     compositional joint differential independence (`joint_dIndep_of_selective_alien_derivs`,
     `joint_dIndep_of_disjoint_stokes_spectra`, `joint_dIndep_of_asymptotic_separated_stokes`).
-/

set_option maxHeartbeats 1200000

public section
namespace PakPrimes.StokesSpectralAlgebra

open scoped Differential BigOperators Topology
open Function Set Subalgebra MvPolynomial Algebra Cardinal

noncomputable section

/-! ### Part 1: Differential Algebra & Transcendence-Degree Closure Engine -/

section DiffAlgebraCore

/-- The `n`-th differential jet `D^[n] f` in a differential ring `R`. -/
@[expose] def diffJet {R : Type*} [CommRing R] [Differential R] (f : R) (n : ℕ) : R :=
  (Differential.deriv (R := R))^[n] f

@[simp] lemma diffJet_zero {R : Type*} [CommRing R] [Differential R] (f : R) :
    diffJet f 0 = f := rfl

@[simp] lemma diffJet_succ {R : Type*} [CommRing R] [Differential R] (f : R) (n : ℕ) :
    diffJet f (n + 1) = (diffJet f n)′ := by
  simp [diffJet, Function.iterate_succ_apply']

lemma diffJet_succ' {R : Type*} [CommRing R] [Differential R] (f : R) (n : ℕ) :
    diffJet f (n + 1) = diffJet f′ n := by
  simp [diffJet, Function.iterate_succ_apply]

lemma diffJet_add {R : Type*} [CommRing R] [Differential R] (f : R) (m n : ℕ) :
    diffJet f (m + n) = diffJet (diffJet f n) m := by
  simp [diffJet, Function.iterate_add_apply]

lemma diffJet_algebraMap {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L] (c : K) (n : ℕ) :
    diffJet (algebraMap K L c) n = algebraMap K L (diffJet c n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, DifferentialAlgebra.deriv_algebraMap]

/-- `f ∈ L` is **differentially algebraic** (`D`-algebraic) over `K` if there exist `r : ℕ` and
a nonzero polynomial `P ∈ K[X_0, ..., X_r]` vanishing on `(f, f′, ..., f^{(r)})`. -/
@[expose] def IsDAlgOver (K : Type*) {L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    [Differential L] (f : L) : Prop :=
  ∃ (r : ℕ) (P : MvPolynomial (Fin (r + 1)) K),
    P ≠ 0 ∧ MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet f i.val) P = 0

/-- `f ∈ L` is **differentially transcendental** (`D`-transcendental) over `K` if it satisfies no
nonzero algebraic differential equation over `K`. -/
@[expose] def IsDTransOver (K : Type*) {L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    [Differential L] (f : L) : Prop :=
  ¬ IsDAlgOver K f

private lemma algHom_comp_aeval {σ K A B : Type*} [CommSemiring K] [CommSemiring A] [CommSemiring B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (x : σ → A) (P : MvPolynomial σ K) :
    φ (MvPolynomial.aeval x P) = MvPolynomial.aeval (fun i => φ (x i)) P := by
  change (φ.comp (MvPolynomial.aeval x)) P = MvPolynomial.aeval (fun i => φ (x i)) P
  congr 1
  ext i
  simp

private lemma algHom_comp_poly_aeval {K A B : Type*} [CommSemiring K] [CommSemiring A]
    [CommSemiring B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (x : A) (p : Polynomial K) :
    φ (Polynomial.aeval x p) = Polynomial.aeval (φ x) p := by
  change (φ.comp (Polynomial.aeval x)) p = Polynomial.aeval (φ x) p
  congr 1
  ext
  simp

/-- Differential transcendence over `K` is equivalent to algebraic independence of the infinite
jet sequence `(f, f′, f′′, ...)` over `K`. -/
theorem isDTransOver_iff_algebraicIndependent {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] [Differential L] (f : L) :
    IsDTransOver K f ↔ AlgebraicIndependent K (diffJet f) := by
  classical
  constructor
  · intro htrans
    rw [algebraicIndependent_iff]
    intro Q hQ
    by_contra hQ0
    let r : ℕ := Q.vars.sup id
    have hvars : ∀ n ∈ Q.vars, n < r + 1 := fun n hn =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
    let proj : ℕ → Fin (r + 1) := fun n =>
      if h : n < r + 1 then ⟨n, h⟩ else ⟨0, Nat.zero_lt_succ r⟩
    let P : MvPolynomial (Fin (r + 1)) K := MvPolynomial.rename proj Q
    have hrename_eq : MvPolynomial.rename Fin.val P = Q := by
      rw [MvPolynomial.rename_rename]
      have h1 : ∀ n ∈ Q.vars, (Fin.val ∘ proj) n = n := by
        intro n hn
        have hlt : n < r + 1 := hvars n hn
        change (if h : n < r + 1 then (⟨n, h⟩ : Fin (r + 1)) else ⟨0, Nat.zero_lt_succ r⟩).val = n
        split_ifs
        rfl
      rw [Q.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.rename_monomial]
      congr 1
      ext a
      have hm_eq : Finsupp.mapDomain (Fin.val ∘ proj) m = m := by
        rw [← Finsupp.sum_single m, Finsupp.mapDomain_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        dsimp only
        have hn_vars : n ∈ Q.vars := (MvPolynomial.mem_vars_iff_mem_support n).mpr ⟨m, hm, hn⟩
        rw [Finsupp.mapDomain_single, h1 n hn_vars]
      rw [hm_eq]
    have hP0 : P ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hrename_eq
      exact hQ0 hrename_eq.symm
    have hPval : MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet f i.val) P = 0 := by
      have := congrArg (MvPolynomial.aeval (diffJet f)) hrename_eq
      rw [MvPolynomial.aeval_rename] at this
      exact this.trans hQ
    exact htrans ⟨r, P, hP0, hPval⟩
  · intro hind ⟨r, P, hP0, hPval⟩
    have hQ0 : MvPolynomial.rename Fin.val P ≠ 0 := by
      intro h0
      exact hP0 (MvPolynomial.rename_injective Fin.val Fin.val_injective (by simpa using h0))
    have hQval : MvPolynomial.aeval (diffJet f) (MvPolynomial.rename Fin.val P) = 0 := by
      rw [MvPolynomial.aeval_rename]
      exact hPval
    exact hQ0 (hind.eq_zero_of_aeval_eq_zero _ hQval)

/-- Quotient / reciprocal rule for derivations in a field. -/
lemma deriv_inv_eq {L : Type*} [Field L] [Differential L] (x : L) :
    (x⁻¹)′ = -(x⁻¹ ^ 2) * x′ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 : (x * x⁻¹)′ = 0 := by rw [mul_inv_cancel₀ hx]; exact Derivation.map_one_eq_zero _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : x * (x⁻¹)′ = -(x⁻¹ * x′) := eq_neg_of_add_eq_zero_left h1
    have h3 := congrArg (x⁻¹ * ·) h2
    simp only [← mul_assoc, inv_mul_cancel₀ hx, one_mul] at h3
    rw [h3]; ring

lemma deriv_div_eq {L : Type*} [Field L] [Differential L] (x y : L) :
    (x / y)′ = (y * x′ - x * y′) / y ^ 2 := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [div_eq_mul_inv, Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_inv_eq]
    field_simp [hy]
    ring

lemma deriv_mul_eq {R : Type*} [CommRing R] [Differential R] (a b : R) :
    (a * b)′ = a * b′ + b * a′ := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma deriv_pow_eq {R : Type*} [CommRing R] [Differential R] (a : R) (n : ℕ) :
    (a ^ n)′ = (n : R) * a ^ (n - 1) * a′ := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  ring

/-- General Leibniz rule for iterated derivations in a commutative ring. -/
lemma diffJet_mul {R : Type*} [CommRing R] [Differential R] (f g : R) (n : ℕ) :
    diffJet (f * g) n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * diffJet f (n - k) * diffJet g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [diffJet_succ, ih, map_sum]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        ((Nat.choose n k : R) * diffJet f (n - k) * diffJet g k)′ =
        (Nat.choose n k : R) * diffJet f (n + 1 - k) * diffJet g k +
        (Nat.choose n k : R) * diffJet f (n - k) * diffJet g (k + 1) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_natCast,
        mul_zero, add_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
      have hsub : n + 1 - k = (n - k) + 1 := Nat.sub_add_comm hkn
      rw [hsub, diffJet_succ, diffJet_succ]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have h1 : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : R) * diffJet f (n + 1 - k) * diffJet g k =
        diffJet f (n + 1) * diffJet g 0 +
        ∑ k ∈ Finset.range n,
          (Nat.choose n (k + 1) : R) * diffJet f (n - k) * diffJet g (k + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have h2 : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : R) * diffJet f (n - k) * diffJet g (k + 1) =
        (∑ k ∈ Finset.range n,
          (Nat.choose n k : R) * diffJet f (n - k) * diffJet g (k + 1)) +
        diffJet f 0 * diffJet g (n + 1) := by
      rw [Finset.sum_range_succ]
      simp
    have h3 : ∑ k ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) k : R) * diffJet f (n + 1 - k) * diffJet g k =
        diffJet f (n + 1) * diffJet g 0 +
        (∑ k ∈ Finset.range n,
          (Nat.choose (n + 1) (k + 1) : R) * diffJet f (n - k) * diffJet g (k + 1)) +
        diffJet f 0 * diffJet g (n + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp [add_comm]
    have hcomb :
        (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : R) * diffJet f (n - k) * diffJet g (k + 1)) +
        (∑ k ∈ Finset.range n, (Nat.choose n k : R) * diffJet f (n - k) * diffJet g (k + 1)) =
        ∑ k ∈ Finset.range n,
          (Nat.choose (n + 1) (k + 1) : R) * diffJet f (n - k) * diffJet g (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [h1, h2, h3, ← hcomb]
    ring

/-- An intermediate field `E` is `D`-closed (`IsDiffClosed E`) if `x ∈ E → x′ ∈ E`. -/
@[expose] def IsDiffClosed {K L : Type*} [Field K] [Field L] [Algebra K L] [Differential L]
    (E : IntermediateField K L) : Prop :=
  ∀ x ∈ E, x′ ∈ E

/-- Any `D`-closed intermediate field `E` inherits a `Differential` structure. -/
@[instance_reducible]
def diffClosedDifferential {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential L] (E : IntermediateField K L) (hE : IsDiffClosed E) : Differential E where
  deriv := {
    toFun := fun x => ⟨x.1′, hE x.1 x.2⟩
    map_add' := fun x y => Subtype.ext (Derivation.map_add _ x.1 y.1)
    map_smul' := fun n x => Subtype.ext (Derivation.map_smul _ n x.1)
    map_one_eq_zero' := Subtype.ext (Derivation.map_one_eq_zero _)
    leibniz' := fun x y => Subtype.ext (by
      change (x.1 * y.1)′ = x.1 * y.1′ + y.1 * x.1′
      rw [Derivation.leibniz]; simp [smul_eq_mul])
  }

lemma diffClosedDifferentialAlgebra {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    (E : IntermediateField K L) (hE : IsDiffClosed E) :
    letI := diffClosedDifferential E hE
    DifferentialAlgebra K E ∧ DifferentialAlgebra E L := by
  let _ := diffClosedDifferential E hE
  refine ⟨⟨fun a => Subtype.ext (DifferentialAlgebra.deriv_algebraMap a)⟩, ⟨fun _ => rfl⟩⟩

/-- Key closure lemma: if `T ⊆ E₂` and every `x ∈ T` satisfies `x′ ∈ E₂`, then every element
`y ∈ IntermediateField.adjoin K T` satisfies `y′ ∈ E₂`. -/
lemma deriv_mem_of_adjoin_subset {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L]
    {E₂ : IntermediateField K L} {T : Set L}
    (hT : T ⊆ (E₂ : Set L)) (hT' : ∀ x ∈ T, x′ ∈ E₂) :
    ∀ y ∈ IntermediateField.adjoin K T, y′ ∈ E₂ := by
  let M : IntermediateField K L := {
    carrier := {x : L | x ∈ E₂ ∧ x′ ∈ E₂}
    zero_mem' := ⟨E₂.zero_mem, by simp⟩
    one_mem' := ⟨E₂.one_mem, by simp [Derivation.map_one_eq_zero]⟩
    add_mem' := fun hx hy => ⟨E₂.add_mem hx.1 hy.1, by
      rw [Derivation.map_add]; exact E₂.add_mem hx.2 hy.2⟩
    mul_mem' := fun hx hy => ⟨E₂.mul_mem hx.1 hy.1, by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact E₂.add_mem (E₂.mul_mem hx.1 hy.2) (E₂.mul_mem hy.1 hx.2)⟩
    inv_mem' := fun {x} hx => ⟨E₂.inv_mem hx.1, by
      rw [deriv_inv_eq]
      exact E₂.mul_mem (E₂.neg_mem (pow_mem (E₂.inv_mem hx.1) 2)) hx.2⟩
    algebraMap_mem' := fun c => ⟨E₂.algebraMap_mem c, by
      rw [DifferentialAlgebra.deriv_algebraMap]; exact E₂.algebraMap_mem c′⟩
  }
  have hle : IntermediateField.adjoin K T ≤ M :=
    IntermediateField.adjoin_le_iff.mpr fun x hx => ⟨hT hx, hT' x hx⟩
  intro y hy
  exact (hle hy).2

lemma isDiffClosed_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L]
    {T : Set L} (hT' : ∀ x ∈ T, x′ ∈ IntermediateField.adjoin K T) :
    IsDiffClosed (IntermediateField.adjoin K T) :=
  deriv_mem_of_adjoin_subset (IntermediateField.subset_adjoin K T) hT'

lemma isDiffClosed_sup {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L]
    {E₁ E₂ : IntermediateField K L} (h₁ : IsDiffClosed E₁) (h₂ : IsDiffClosed E₂) :
    IsDiffClosed (E₁ ⊔ E₂) := by
  have heq : E₁ ⊔ E₂ = IntermediateField.adjoin K ((E₁ : Set L) ∪ (E₂ : Set L)) := by
    rw [IntermediateField.adjoin_union, IntermediateField.adjoin_self, IntermediateField.adjoin_self]
  rw [heq]
  apply isDiffClosed_adjoin
  rintro x (hx | hx)
  · rw [← heq]; exact (le_sup_left : E₁ ≤ E₁ ⊔ E₂) (h₁ x hx)
  · rw [← heq]; exact (le_sup_right : E₂ ≤ E₁ ⊔ E₂) (h₂ x hx)

lemma isDiffClosed_bot {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L] :
    IsDiffClosed (⊥ : IntermediateField K L) := by
  intro x hx
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
  rw [DifferentialAlgebra.deriv_algebraMap]
  exact IntermediateField.mem_bot.mpr ⟨c′, rfl⟩

/-- The differential field `K⟨f⟩ = K(f, f′, f′′, ...)` generated by `f` over `K`. -/
@[expose] def diffFieldGen (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential L] (f : L) : IntermediateField K L :=
  IntermediateField.adjoin K (Set.range (diffJet f))

lemma mem_diffFieldGen_jet {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential L] (f : L) (n : ℕ) : diffJet f n ∈ diffFieldGen K f :=
  IntermediateField.subset_adjoin K _ ⟨n, rfl⟩

lemma mem_diffFieldGen {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential L] (f : L) : f ∈ diffFieldGen K f :=
  mem_diffFieldGen_jet f 0

lemma isDiffClosed_diffFieldGen {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L] (f : L) :
    IsDiffClosed (diffFieldGen K f) := by
  apply isDiffClosed_adjoin
  rintro _ ⟨n, rfl⟩
  rw [← diffJet_succ]
  exact mem_diffFieldGen_jet f (n + 1)

lemma diffFieldGen_le_of_mem {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential L] {E : IntermediateField K L} (hE : IsDiffClosed E) {f : L} (hf : f ∈ E) :
    diffFieldGen K f ≤ E := by
  rw [diffFieldGen, IntermediateField.adjoin_le_iff]
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact hf
  | succ n ih => rw [diffJet_succ]; exact hE _ ih

/-- The differential field `K⟨S⟩` generated by a subset `S ⊆ L` over `K`. -/
@[expose] def diffFieldAdjoin (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential L] (S : Set L) : IntermediateField K L :=
  IntermediateField.adjoin K {y : L | ∃ f ∈ S, ∃ n : ℕ, y = diffJet f n}

lemma isDiffClosed_diffFieldAdjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L] (S : Set L) :
    IsDiffClosed (diffFieldAdjoin K S) := by
  apply isDiffClosed_adjoin
  rintro _ ⟨f, hf, n, rfl⟩
  rw [← diffJet_succ]
  exact IntermediateField.subset_adjoin K _ ⟨f, hf, n + 1, rfl⟩

lemma subset_diffFieldAdjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential L] (S : Set L) : S ⊆ (diffFieldAdjoin K S : Set L) :=
  fun f hf => IntermediateField.subset_adjoin K _ ⟨f, hf, 0, rfl⟩

/-- Coefficient-wise derivation on multivariate polynomials `MvPolynomial σ K`. -/
def mvMapCoeffs {σ K : Type*} [CommRing K] [Differential K] (P : MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m)′

lemma coeff_mvMapCoeffs {σ K : Type*} [CommRing K] [Differential K]
    (P : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (mvMapCoeffs P).coeff m = (P.coeff m)′ := by
  classical
  simp only [mvMapCoeffs, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
    · intro b hb; simp [ne_of_mem_of_not_mem hb hm]

lemma mvMapCoeffs_C {σ K : Type*} [CommRing K] [Differential K] (a : K) :
    mvMapCoeffs (σ := σ) (MvPolynomial.C a) = MvPolynomial.C a′ := by
  classical
  ext m
  rw [coeff_mvMapCoeffs, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

lemma mvMapCoeffs_add {σ K : Type*} [CommRing K] [Differential K] (P Q : MvPolynomial σ K) :
    mvMapCoeffs (P + Q) = mvMapCoeffs P + mvMapCoeffs Q := by
  ext m
  simp [coeff_mvMapCoeffs]

lemma mvMapCoeffs_mul_X {σ K : Type*} [CommRing K] [Differential K]
    (P : MvPolynomial σ K) (i : σ) :
    mvMapCoeffs (P * MvPolynomial.X i) = mvMapCoeffs P * MvPolynomial.X i := by
  classical
  ext m
  rw [coeff_mvMapCoeffs, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs with h
  · exact (coeff_mvMapCoeffs P _).symm
  · simp

/-- Multivariate chain rule for a derivation applied to `MvPolynomial.aeval x P`. -/
theorem deriv_aeval_mvPolynomial {σ K L : Type*} [Fintype σ] [CommRing K] [CommRing L]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    (x : σ → L) (P : MvPolynomial σ K) :
    (MvPolynomial.aeval x P)′ =
      MvPolynomial.aeval x (mvMapCoeffs P) +
      ∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i P) * (x i)′ := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [mvMapCoeffs_C, DifferentialAlgebra.deriv_algebraMap]
  | add P Q hP hQ =>
    simp only [map_add, mvMapCoeffs_add, add_mul, Finset.sum_add_distrib, hP, hQ]
    ring
  | mul_X P i hP =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hP,
      mvMapCoeffs_mul_X, map_mul, MvPolynomial.aeval_X]
    have hsum : ∑ j : σ, MvPolynomial.aeval x (MvPolynomial.pderiv j (P * MvPolynomial.X i)) * (x j)′ =
        (∑ j : σ, MvPolynomial.aeval x (MvPolynomial.pderiv j P) * (x j)′) * x i +
        MvPolynomial.aeval x P * (x i)′ := by
      have hterm : ∀ j : σ,
          MvPolynomial.aeval x (MvPolynomial.pderiv j (P * MvPolynomial.X i)) * (x j)′ =
          MvPolynomial.aeval x (MvPolynomial.pderiv j P) * (x j)′ * x i +
          (if j = i then MvPolynomial.aeval x P * (x j)′ else 0) := by
        intro j
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X]
        by_cases hji : j = i
        · subst hji; simp; ring
        · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hji), hji]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [Finset.sum_ite_eq']
      simp
    rw [hsum]
    ring

/-- Univariate chain rule when the coefficient field `E` has derivatives landing in a larger
intermediate field `E₂ ≥ E` (critical for minimal-order ADEs where `E_r` is NOT `D`-closed). -/
lemma deriv_aeval_polynomial_general {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential L] {E : IntermediateField K L} (p : Polynomial E) (a : L) :
    (Polynomial.aeval a p)′ =
      (∑ k ∈ p.support, (p.coeff k : L)′ * a ^ k) +
      Polynomial.aeval a p.derivative * a′ := by
  classical
  have h1 : Polynomial.aeval a p = ∑ k ∈ p.support, (p.coeff k : L) * a ^ k := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    rfl
  have h2 : Polynomial.aeval a p.derivative * a′ =
      ∑ k ∈ p.support, (p.coeff k : L) * ((k : L) * a ^ (k - 1) * a′) := by
    have hsum : p = ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k) := p.as_sum_support
    conv_lhs => rw [hsum]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    simp only [IntermediateField.algebraMap_apply, map_mul, map_natCast]
    ring
  rw [h1, map_sum, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul]
  ring

/-- Characteristic-0 separability lemma: if `E ≤ E₂` with `∀ c ∈ E, c′ ∈ E₂`, `a ∈ E₂`, and `a` is
algebraic over `E`, then `a′ ∈ E₂`. -/
lemma deriv_mem_of_isAlgebraic_and_coeff_deriv_mem {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential L]
    {E E₂ : IntermediateField K L} (hEE₂ : E ≤ E₂) (hderiv : ∀ c ∈ E, c′ ∈ E₂)
    {a : L} (ha : a ∈ E₂) (halg : IsAlgebraic E a) :
    a′ ∈ E₂ := by
  let p : Polynomial E := minpoly E a
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hp_int : IsIntegral E a := halg.isIntegral
  have hp_irred : Irreducible p := minpoly.irreducible hp_int
  have hp_sep : p.Separable := hp_irred.separable
  have hp_eval : Polynomial.aeval a p = 0 := minpoly.aeval E a
  have hp_deriv_ne : Polynomial.aeval a p.derivative ≠ 0 :=
    hp_sep.aeval_derivative_ne_zero hp_eval
  have hchain := deriv_aeval_polynomial_general (E := E) p a
  rw [hp_eval, map_zero] at hchain
  have ha'_eq : a′ = -(∑ k ∈ p.support, (p.coeff k : L)′ * a ^ k) / Polynomial.aeval a p.derivative := by
    apply eq_div_of_mul_eq hp_deriv_ne
    linear_combination -hchain
  rw [ha'_eq]
  refine E₂.div_mem (E₂.neg_mem ?_) ?_
  · refine E₂.sum_mem fun k _ => E₂.mul_mem (hderiv _ (p.coeff k).2) (pow_mem ha k)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    refine E₂.sum_mem fun k _ =>
      E₂.mul_mem (hEE₂ (p.derivative.coeff k).2) (pow_mem ha k)

/-- If `E` is `D`-closed and `a` is algebraic over `E` (char 0), then `a′ ∈ E(a)`. -/
lemma deriv_mem_adjoin_of_isAlgebraic {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential L]
    {E : IntermediateField K L} (hE : IsDiffClosed E) {a : L} (halg : IsAlgebraic E a) :
    a′ ∈ IntermediateField.adjoin K ((E : Set L) ∪ {a}) := by
  let E₂ : IntermediateField K L := IntermediateField.adjoin K ((E : Set L) ∪ {a})
  have hEE₂ : E ≤ E₂ := fun x hx => IntermediateField.subset_adjoin K _ (Or.inl hx)
  have haE₂ : a ∈ E₂ := IntermediateField.subset_adjoin K _ (Or.inr rfl)
  exact deriv_mem_of_isAlgebraic_and_coeff_deriv_mem hEE₂ (fun c hc => hEE₂ (hE c hc)) haE₂ halg

/-- In characteristic 0, if `E` is `D`-closed, then the relative algebraic closure of `E` in `L`
is also `D`-closed. -/
lemma isAlgebraic_deriv_of_isAlgebraic {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential L]
    {E : IntermediateField K L} (hE : IsDiffClosed E) {a : L} (halg : IsAlgebraic E a) :
    IsAlgebraic E a′ := by
  have ha' : a′ ∈ IntermediateField.adjoin K ((E : Set L) ∪ {a}) :=
    deriv_mem_adjoin_of_isAlgebraic hE halg
  have hsub : IntermediateField.adjoin K ((E : Set L) ∪ {a}) ≤
      (IntermediateField.adjoin E ({a} : Set L)).restrictScalars K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | hx)
    · exact (IntermediateField.adjoin E ({a} : Set L)).algebraMap_mem ⟨x, hx⟩
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact IntermediateField.subset_adjoin E ({a} : Set L) rfl
  have ha'2 : a′ ∈ IntermediateField.adjoin E ({a} : Set L) := hsub ha'
  have : Algebra.IsAlgebraic E (IntermediateField.adjoin E ({a} : Set L)) :=
    IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hmem := Algebra.IsAlgebraic.isAlgebraic (R := E)
    (⟨a′, ha'2⟩ : IntermediateField.adjoin E ({a} : Set L))
  exact hmem.algHom (IntermediateField.val _)

/-- For any set `S ⊆ L`, the intermediate field `E = K(S)` is algebraic over the subalgebra
generated by `S` inside `E`. -/
lemma isAlgebraic_adjoin_intermediateField {K L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Set L) :
    let E := IntermediateField.adjoin K S
    let S' : Set E := {x : E | x.1 ∈ S}
    Algebra.IsAlgebraic (Algebra.adjoin K S') E := by
  intro E S'
  let A' : Subalgebra K E := Algebra.adjoin K S'
  let M : IntermediateField K L := {
    carrier := {x : L | ∃ hx : x ∈ E, IsAlgebraic A' (⟨x, hx⟩ : E)}
    zero_mem' := ⟨E.zero_mem, isAlgebraic_zero⟩
    one_mem' := ⟨E.one_mem, isAlgebraic_one⟩
    add_mem' := fun ⟨hx, hxa⟩ ⟨hy, hya⟩ => ⟨E.add_mem hx hy, hxa.add hya⟩
    mul_mem' := fun ⟨hx, hxa⟩ ⟨hy, hya⟩ => ⟨E.mul_mem hx hy, hxa.mul hya⟩
    inv_mem' := fun {x} ⟨hx, hxa⟩ => ⟨E.inv_mem hx, IsAlgebraic.inv_iff.mpr hxa⟩
    algebraMap_mem' := fun c => ⟨E.algebraMap_mem c,
      isAlgebraic_algebraMap (⟨algebraMap K E c, A'.algebraMap_mem c⟩ : A')⟩
  }
  have hle : E ≤ M := IntermediateField.adjoin_le_iff.mpr fun s hs =>
    ⟨IntermediateField.subset_adjoin K S hs,
      isAlgebraic_algebraMap (⟨⟨s, IntermediateField.subset_adjoin K S hs⟩,
        Algebra.subset_adjoin hs⟩ : A')⟩
  exact ⟨fun ⟨x, hx⟩ => (hle hx).2⟩

/-- Upper bound `trdeg K (IntermediateField.adjoin K S) ≤ #S`. -/
lemma trdeg_intermediateField_adjoin_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Set L) :
    trdeg K (IntermediateField.adjoin K S) ≤ #S := by
  let E := IntermediateField.adjoin K S
  let S' : Set E := {x : E | x.1 ∈ S}
  have hS'_eq : #S' = #S := by
    refine Cardinal.mk_congr ⟨fun x => ⟨x.1.1, x.2⟩,
      fun y => ⟨⟨y.1, IntermediateField.subset_adjoin K S y.2⟩, y.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin K S') E :=
    isAlgebraic_adjoin_intermediateField (K := K) (L := L) S
  rw [← hS'_eq]
  exact Algebra.IsAlgebraic.trdeg_le_cardinalMk K S'

/-- Monotonicity of transcendence degree for intermediate fields `E₁ ≤ E₂`. -/
lemma trdeg_le_of_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E₁ E₂ : IntermediateField K L} (h : E₁ ≤ E₂) :
    trdeg K E₁ ≤ trdeg K E₂ := by
  let _ : Algebra E₁ E₂ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hadd := trdeg_add_eq K (↥E₁) (A := ↥E₂)
  rw [← hadd]
  exact le_self_add

/-- `trdeg K E = 0` for any algebraic extension `E / K`. -/
lemma trdeg_eq_zero_of_isAlgebraic {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] :
    trdeg K E = 0 := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K E
  have hempty : IsEmpty s := hs.isEmpty_iff_isAlgebraic.mpr inferInstance
  rw [← hs.cardinalMk_eq_trdeg]
  simp

/-- Subadditivity of transcendence degree under binary join `E₁ ⊔ E₂`. -/
lemma trdeg_sup_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E₁ E₂ : IntermediateField K L) :
    trdeg K ↥(E₁ ⊔ E₂) ≤ trdeg K E₁ + trdeg K E₂ := by
  let E := E₁ ⊔ E₂
  let _ : Algebra E₁ E := (IntermediateField.inclusion (le_sup_left : E₁ ≤ E)).toRingHom.toAlgebra
  have : IsScalarTower K E₁ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← trdeg_add_eq K (↥E₁) (A := ↥E)]
  gcongr
  obtain ⟨s₂, hs₂⟩ := exists_isTranscendenceBasis K E₂
  let ι₂ : E₂ →ₐ[K] E := IntermediateField.inclusion (le_sup_right : E₂ ≤ E)
  let S₂ : Set E := ι₂ '' s₂
  have hcard : #S₂ ≤ trdeg K E₂ := by
    rw [← hs₂.cardinalMk_eq_trdeg]
    exact Cardinal.mk_image_le
  let A : Subalgebra E₁ E := Algebra.adjoin E₁ S₂
  have hE₂_alg : ∀ y : E₂, IsAlgebraic A (ι₂ y) := by
    intro y
    have halg₂ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range ((↑) : s₂ → E₂))) E₂ :=
      hs₂.isAlgebraic
    rw [Subtype.range_val] at halg₂
    obtain ⟨p, hp0, hp⟩ := halg₂.isAlgebraic y
    have hmem : ∀ z : Algebra.adjoin K s₂, ι₂ z.1 ∈ A := fun ⟨z, hz⟩ => by
      have hle : Algebra.adjoin K s₂ ≤ (A.restrictScalars K).comap ι₂ := by
        rw [Algebra.adjoin_le_iff]
        intro u hu
        exact Algebra.subset_adjoin ⟨u, hu, rfl⟩
      exact hle hz
    let φ : Algebra.adjoin K s₂ →+* A := {
      toFun := fun z => ⟨ι₂ z.1, hmem z⟩
      map_one' := Subtype.ext (map_one ι₂)
      map_mul' := fun a b => Subtype.ext (map_mul ι₂ a.1 b.1)
      map_zero' := Subtype.ext (map_zero ι₂)
      map_add' := fun a b => Subtype.ext (map_add ι₂ a.1 b.1)
    }
    have hφ_inj : Function.Injective φ := fun a b hab => by
      apply Subtype.ext
      exact IntermediateField.inclusion_injective (le_sup_right : E₂ ≤ E) (congrArg Subtype.val hab)
    have hmap0 : p.map φ ≠ 0 := fun h0 =>
      hp0 (Polynomial.map_injective φ hφ_inj (by simpa using h0))
    refine ⟨p.map φ, hmap0, ?_⟩
    have hcomp : ∀ q : Polynomial (Algebra.adjoin K s₂),
        Polynomial.aeval (ι₂ y) (q.map φ) = ι₂ (Polynomial.aeval y q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ =>
        rw [Polynomial.map_add, Polynomial.aeval_def, Polynomial.eval₂_add,
          Polynomial.aeval_def, Polynomial.eval₂_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | monomial n c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_def, Polynomial.eval₂_monomial,
          Polynomial.aeval_def, Polynomial.eval₂_monomial]
        change (φ c : E) * (ι₂ y) ^ n = ι₂ ((c : E₂) * y ^ n)
        simp [φ]
    rw [hcomp p, hp, map_zero]
  let M : IntermediateField K L := {
    carrier := {x : L | ∃ hx : x ∈ E, IsAlgebraic A (⟨x, hx⟩ : E)}
    zero_mem' := ⟨E.zero_mem, isAlgebraic_zero⟩
    one_mem' := ⟨E.one_mem, isAlgebraic_one⟩
    add_mem' := fun ⟨hx, hxa⟩ ⟨hy, hya⟩ => ⟨E.add_mem hx hy, hxa.add hya⟩
    mul_mem' := fun ⟨hx, hxa⟩ ⟨hy, hya⟩ => ⟨E.mul_mem hx hy, hxa.mul hya⟩
    inv_mem' := fun {x} ⟨hx, hxa⟩ => ⟨E.inv_mem hx, IsAlgebraic.inv_iff.mpr hxa⟩
    algebraMap_mem' := fun c => ⟨E.algebraMap_mem c,
      isAlgebraic_algebraMap (⟨algebraMap K E c,
        A.algebraMap_mem ⟨algebraMap K L c, E₁.algebraMap_mem c⟩⟩ : A)⟩
  }
  have hE₁M : E₁ ≤ M := fun x hx =>
    ⟨(le_sup_left : E₁ ≤ E) hx,
      isAlgebraic_algebraMap (⟨⟨x, (le_sup_left : E₁ ≤ E) hx⟩,
        A.algebraMap_mem ⟨x, hx⟩⟩ : A)⟩
  have hE₂M : E₂ ≤ M := fun x hx =>
    ⟨(le_sup_right : E₂ ≤ E) hx, hE₂_alg ⟨x, hx⟩⟩
  have hEM : E ≤ M := sup_le hE₁M hE₂M
  have : Algebra.IsAlgebraic A E := ⟨fun ⟨x, hx⟩ => (hEM hx).2⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk E₁ S₂).trans hcard

lemma trdeg_sup_lt_aleph0 {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E₁ E₂ : IntermediateField K L}
    (h₁ : trdeg K E₁ < ℵ₀) (h₂ : trdeg K E₂ < ℵ₀) :
    trdeg K ↥(E₁ ⊔ E₂) < ℵ₀ :=
  (trdeg_sup_le E₁ E₂).trans_lt (Cardinal.add_lt_aleph0 h₁ h₂)

lemma trdeg_bot_eq_zero {K L : Type*} [Field K] [Field L] [Algebra K L] :
    trdeg K (⊥ : IntermediateField K L) = 0 := by
  have : Algebra.IsAlgebraic K (⊥ : IntermediateField K L) := ⟨fun ⟨x, hx⟩ => by
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact isAlgebraic_algebraMap c⟩
  exact trdeg_eq_zero_of_isAlgebraic

lemma trdeg_finset_sup_lt_aleph0 {ι K L : Type*} [Field K] [Field L] [Algebra K L]
    (s : Finset ι) (E : ι → IntermediateField K L)
    (h : ∀ i ∈ s, trdeg K (E i) < ℵ₀) :
    trdeg K ↥(s.sup E) < ℵ₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, trdeg_bot_eq_zero]
    exact Cardinal.aleph0_pos
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    exact trdeg_sup_lt_aleph0 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Any element belonging to a `D`-closed intermediate field `E` of finite transcendence degree
over `K` is `D`-algebraic over `K`. -/
theorem isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Differential L]
    {E : IntermediateField K L} (hE : IsDiffClosed E)
    (hfin : trdeg K E < ℵ₀) {f : L} (hf : f ∈ E) :
    IsDAlgOver K f := by
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp hfin
  have hjet : ∀ n : ℕ, diffJet f n ∈ E := fun n => by
    induction n with
    | zero => exact hf
    | succ n ih => rw [diffJet_succ]; exact hE _ ih
  let v : Fin (r + 1) → E := fun i => ⟨diffJet f i.val, hjet i.val⟩
  have hdep : ¬ AlgebraicIndependent K v := by
    intro hind
    have hle := hind.lift_cardinalMk_le_trdeg
    simp only [Cardinal.mk_fintype, Fintype.card_fin, hr, Cardinal.lift_natCast,
      Nat.cast_le] at hle
    exact Nat.not_succ_le_self r hle
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨P, hPv, hP0⟩ := hdep
  refine ⟨r, P, hP0, ?_⟩
  have hval := congrArg (IntermediateField.val E) hPv
  rw [map_zero, algHom_comp_aeval] at hval
  exact hval

/-- Helper: if `diffJet f 0, ..., diffJet f (r-1)` are algebraically independent over `K`, while
`diffJet f 0, ..., diffJet f r` are algebraically dependent over `K`, then `diffJet f r` is
algebraic over `K(f, ..., f^{(r-1)})`. -/
private lemma isAlgebraic_jet_last_of_dep_and_indep {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Differential L] (f : L) (r : ℕ)
    (hind : AlgebraicIndependent K (fun i : Fin r => diffJet f i.val))
    (hdep : ¬ AlgebraicIndependent K (fun i : Fin (r + 1) => diffJet f i.val)) :
    let E_r := IntermediateField.adjoin K (Set.range (fun i : Fin r => diffJet f i.val))
    IsAlgebraic E_r (diffJet f r) := by
  intro E_r
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨P, hPval, hP0⟩ := hdep
  let e : Fin (r + 1) ≃ Option (Fin r) := {
    toFun := fun i => if h : i.val < r then some ⟨i.val, h⟩ else none
    invFun := fun o => o.elim (Fin.last r) Fin.castSucc
    left_inv := fun i => by
      by_cases h : i.val < r
      · simp [h]
      · have hi : i = Fin.last r := Fin.ext (by
          have hlt := i.isLt
          have : i.val = r := by omega
          simpa using this)
        simp [hi]
    right_inv := fun o => by
      cases o with
      | none => simp [Fin.last]
      | some j => simp [j.isLt]
  }
  let Q : Polynomial (MvPolynomial (Fin r) K) :=
    MvPolynomial.optionEquivLeft K (Fin r) (MvPolynomial.rename e P)
  have hQ0 : Q ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.rename e P = 0 :=
      (MvPolynomial.optionEquivLeft K (Fin r)).injective (by simpa [Q] using h0)
    exact hP0 (MvPolynomial.rename_injective e e.injective (by simpa using h1))
  let φ : MvPolynomial (Fin r) K →ₐ[K] E_r :=
    MvPolynomial.aeval (fun j : Fin r =>
      (⟨diffJet f j.val, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ : E_r))
  have hφ_inj : Function.Injective φ := by
    have hind' : AlgebraicIndependent K (fun j : Fin r =>
        (⟨diffJet f j.val, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ : E_r)) :=
      hind.of_comp (IntermediateField.val E_r)
    exact algebraicIndependent_iff_injective_aeval.mp hind'
  let q : Polynomial E_r := Q.map φ.toRingHom
  have hq0 : q ≠ 0 := fun h0 =>
    hQ0 (Polynomial.map_injective φ.toRingHom hφ_inj (by simpa [q] using h0))
  refine ⟨q, hq0, ?_⟩
  have heval : Polynomial.aeval (diffJet f r) q =
      MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet f i.val) P := by
    let ψ : MvPolynomial (Fin r) K →+* L :=
      (IntermediateField.val E_r).toRingHom.comp φ.toRingHom
    have hq_eq : Polynomial.aeval (diffJet f r) q = Polynomial.eval₂ ψ (diffJet f r) Q := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      rfl
    rw [hq_eq]
    have hψ : ∀ R : MvPolynomial (Fin r) K,
        ψ R = MvPolynomial.aeval (fun j : Fin r => diffJet f j.val) R := by
      intro R
      change IntermediateField.val E_r (φ R) = _
      exact algHom_comp_aeval (IntermediateField.val E_r) _ R
    have hgen : ∀ R : MvPolynomial (Option (Fin r)) K,
        Polynomial.eval₂ ψ (diffJet f r) (MvPolynomial.optionEquivLeft K (Fin r) R) =
        MvPolynomial.aeval (Option.elim' (diffJet f r) (fun j : Fin r => diffJet f j.val)) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c => simp [MvPolynomial.optionEquivLeft_C, hψ]
      | add R₁ R₂ h₁ h₂ => simp [map_add, Polynomial.eval₂_add, h₁, h₂]
      | mul_X R₁ o h₁ =>
        rw [map_mul, map_mul, Polynomial.eval₂_mul, h₁]
        cases o with
        | none => simp [MvPolynomial.optionEquivLeft_X_none]
        | some j => simp [MvPolynomial.optionEquivLeft_X_some, hψ]
    rw [hgen (MvPolynomial.rename e P), MvPolynomial.aeval_rename]
    congr 1
    ext i
    simp only [e, Equiv.coe_fn_mk]
    by_cases h : i.val < r
    · simp [h]
    · have hi : i.val = r := by omega
      simp [hi]
  rw [heval, hPval]

/-- **Quantitative Differential Transcendence Degree Theorem:**
In a characteristic-zero differential field extension `K → L`, if `f` is `D`-algebraic over `K`,
and `r` is the minimal ADE order (the smallest `r` such that `f, f′, ..., f^{(r)}` are algebraically
dependent over `K`), then:
1. `diffFieldGen K f = K(f, f′, ..., f^{(r)})` is finitely generated as a field over `K`;
2. `trdeg K (diffFieldGen K f) = r`. -/
theorem trdeg_diffFieldGen_eq_minOrder {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    {f : L} (hf : IsDAlgOver K f) :
    ∃ r : ℕ,
      (∀ m < r, AlgebraicIndependent K (fun i : Fin (m + 1) => diffJet f i.val)) ∧
      (¬ AlgebraicIndependent K (fun i : Fin (r + 1) => diffJet f i.val)) ∧
      diffFieldGen K f = IntermediateField.adjoin K (Set.range (fun i : Fin (r + 1) => diffJet f i.val)) ∧
      trdeg K (diffFieldGen K f) = (r : Cardinal) := by
  classical
  have hdep_ex : ∃ n : ℕ, ¬ AlgebraicIndependent K (fun i : Fin (n + 1) => diffJet f i.val) := by
    obtain ⟨r, P, hP0, hPval⟩ := hf
    exact ⟨r, fun hind => hP0 (hind.eq_zero_of_aeval_eq_zero P hPval)⟩
  set r : ℕ := Nat.find hdep_ex
  have hdep : ¬ AlgebraicIndependent K (fun i : Fin (r + 1) => diffJet f i.val) :=
    Nat.find_spec hdep_ex
  have hmin_all : ∀ m < r, AlgebraicIndependent K (fun i : Fin (m + 1) => diffJet f i.val) := by
    intro m hm
    have h := Nat.find_min hdep_ex hm
    push Not at h
    exact h
  have hind : AlgebraicIndependent K (fun i : Fin r => diffJet f i.val) := by
    by_cases hr : r = 0
    · rw [algebraicIndependent_iff]
      intro P hP
      have hC : P = MvPolynomial.C (P.coeff 0) := by
        apply MvPolynomial.ext
        intro m
        have hm : m = 0 := by ext i; exact absurd i.isLt (by omega)
        rw [hm]
        simp
      rw [hC, MvPolynomial.aeval_C] at hP
      have h0 : P.coeff 0 = 0 := (algebraMap K L).injective (hP.trans (map_zero _).symm)
      rw [hC, h0, map_zero]
    · have hm_lt : r - 1 < r := by omega
      have hmr : r - 1 + 1 = r := by omega
      have h := hmin_all (r - 1) hm_lt
      exact (algebraicIndependent_equiv (Fin.castOrderIso hmr).toEquiv).mp (by
        convert h using 1
        ext i; rfl)
  let E_r : IntermediateField K L :=
    IntermediateField.adjoin K (Set.range (fun i : Fin r => diffJet f i.val))
  let E_r1 : IntermediateField K L :=
    IntermediateField.adjoin K (Set.range (fun i : Fin (r + 1) => diffJet f i.val))
  have hEr_le : E_r ≤ E_r1 := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨i.castSucc, rfl⟩
  have hEr_deriv : ∀ c ∈ E_r, c′ ∈ E_r1 := by
    refine deriv_mem_of_adjoin_subset ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin K _ ⟨i.castSucc, rfl⟩
    · rintro _ ⟨i, rfl⟩
      rw [← diffJet_succ]
      exact IntermediateField.subset_adjoin K _ ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, rfl⟩
  have halg : IsAlgebraic E_r (diffJet f r) :=
    isAlgebraic_jet_last_of_dep_and_indep f r hind hdep
  have hfr_mem : diffJet f r ∈ E_r1 :=
    IntermediateField.subset_adjoin K _ ⟨Fin.last r, rfl⟩
  have hfr_deriv : (diffJet f r)′ ∈ E_r1 :=
    deriv_mem_of_isAlgebraic_and_coeff_deriv_mem hEr_le hEr_deriv hfr_mem halg
  have hEr1_closed : IsDiffClosed E_r1 := by
    apply isDiffClosed_adjoin
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val < r
    · rw [← diffJet_succ]
      exact IntermediateField.subset_adjoin K _ ⟨⟨i.val + 1, Nat.succ_lt_succ hi⟩, rfl⟩
    · have hir : i.val = r := by omega
      dsimp only
      rw [hir]
      exact hfr_deriv
  have hgen_eq : diffFieldGen K f = E_r1 := by
    apply le_antisymm
    · exact diffFieldGen_le_of_mem hEr1_closed
        (IntermediateField.subset_adjoin K _ ⟨⟨0, Nat.zero_lt_succ r⟩, rfl⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact mem_diffFieldGen_jet f i.val
  refine ⟨r, hmin_all, hdep, hgen_eq, ?_⟩
  rw [hgen_eq]
  let _ : Algebra E_r E_r1 := (IntermediateField.inclusion hEr_le).toRingHom.toAlgebra
  have : IsScalarTower K E_r E_r1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hEr1_alg : Algebra.IsAlgebraic E_r E_r1 := by
    let F_alg : IntermediateField K L := {
      carrier := {x : L | ∃ hx : x ∈ E_r1, IsAlgebraic E_r (⟨x, hx⟩ : E_r1)}
      zero_mem' := ⟨E_r1.zero_mem, isAlgebraic_zero⟩
      one_mem' := ⟨E_r1.one_mem, isAlgebraic_one⟩
      add_mem' := fun ⟨hx, hxa⟩ ⟨hy, hya⟩ => ⟨E_r1.add_mem hx hy, hxa.add hya⟩
      mul_mem' := fun ⟨hx, hxa⟩ ⟨hy, hya⟩ => ⟨E_r1.mul_mem hx hy, hxa.mul hya⟩
      inv_mem' := fun {x} ⟨hx, hxa⟩ => ⟨E_r1.inv_mem hx, IsAlgebraic.inv_iff.mpr hxa⟩
      algebraMap_mem' := fun c => ⟨E_r1.algebraMap_mem c,
        isAlgebraic_algebraMap (⟨algebraMap K L c, E_r.algebraMap_mem c⟩ : E_r)⟩
    }
    have hle : E_r1 ≤ F_alg := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.val < r
      · refine ⟨IntermediateField.subset_adjoin K _ ⟨i, rfl⟩,
          isAlgebraic_algebraMap (⟨diffJet f i.val,
            IntermediateField.subset_adjoin K _ ⟨⟨i.val, hi⟩, rfl⟩⟩ : E_r)⟩
      · have hir : i.val = r := by omega
        refine ⟨IntermediateField.subset_adjoin K _ ⟨i, rfl⟩, ?_⟩
        obtain ⟨p, hp0, hp⟩ := halg
        refine ⟨p, hp0, ?_⟩
        apply Subtype.ext
        have hcoe : (Polynomial.aeval (⟨diffJet f i.val,
            IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ : E_r1) p : L) =
            Polynomial.aeval (diffJet f i.val) p := by
          let ι : E_r1 →ₐ[E_r] L := {
            toFun := Subtype.val
            map_one' := rfl
            map_mul' := fun _ _ => rfl
            map_zero' := rfl
            map_add' := fun _ _ => rfl
            commutes' := fun _ => rfl
          }
          exact algHom_comp_poly_aeval ι _ p
        rw [hcoe, hir, hp]
        rfl
    exact ⟨fun ⟨x, hx⟩ => (hle hx).2⟩
  have htrdeg_eq : trdeg K E_r1 = trdeg K E_r := by
    rw [← trdeg_add_eq K (↥E_r) (A := ↥E_r1),
      trdeg_eq_zero_of_isAlgebraic (K := ↥E_r) (E := ↥E_r1), add_zero]
  rw [htrdeg_eq]
  apply le_antisymm
  · have hrange : #(Set.range (fun i : Fin r => diffJet f i.val)) ≤ (r : Cardinal) := by
      have h := Cardinal.mk_range_le_lift (f := fun i : Fin r => diffJet f i.val)
      simpa using h
    exact (trdeg_intermediateField_adjoin_le _).trans hrange
  · have hind' : AlgebraicIndependent K (fun i : Fin r =>
        (⟨diffJet f i.val, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ : E_r)) :=
      hind.of_comp (IntermediateField.val E_r)
    have hle := hind'.lift_cardinalMk_le_trdeg
    simpa using hle

/-- **Fundamental Equivalence (`isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0`):**
In characteristic 0, `f` is `D`-algebraic over `K` iff `trdeg K K⟨f⟩ < ℵ₀`. -/
theorem isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L] (f : L) :
    IsDAlgOver K f ↔ trdeg K (diffFieldGen K f) < ℵ₀ := by
  constructor
  · intro hf
    obtain ⟨r, _, _, _, hr⟩ := trdeg_diffFieldGen_eq_minOrder hf
    rw [hr]
    exact Cardinal.natCast_lt_aleph0
  · intro hfin
    exact isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 (isDiffClosed_diffFieldGen f) hfin
      (mem_diffFieldGen f)

/-- `f` is `D`-algebraic over `K` iff `f` lies in some `D`-closed intermediate field of finite
transcendence degree over `K`. -/
theorem isDAlgOver_iff_exists_diffClosed_trdeg_lt_aleph0 {K L : Type*} [Field K] [Field L]
    [CharZero K] [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L] (f : L) :
    IsDAlgOver K f ↔ ∃ E : IntermediateField K L, IsDiffClosed E ∧ f ∈ E ∧ trdeg K E < ℵ₀ := by
  constructor
  · intro hf
    exact ⟨diffFieldGen K f, isDiffClosed_diffFieldGen f, mem_diffFieldGen f,
      (isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 f).mp hf⟩
  · rintro ⟨E, hE, hfE, hfin⟩
    exact isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 hE hfin hfE

/-! ### Universal Subfield of Tame (`D`-Algebraic) Functions & Compositional Closure Laws -/

/-- The **subfield of `D`-algebraic ("tame") elements** of `L` over `K`. -/
@[expose] def dAlgSubfield (K L : Type*) [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L] :
    IntermediateField K L where
  carrier := {f : L | IsDAlgOver K f}
  zero_mem' :=
    isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 isDiffClosed_bot
      (by rw [trdeg_bot_eq_zero]; exact Cardinal.aleph0_pos) (IntermediateField.zero_mem _)
  one_mem' :=
    isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 isDiffClosed_bot
      (by rw [trdeg_bot_eq_zero]; exact Cardinal.aleph0_pos) (IntermediateField.one_mem _)
  add_mem' := fun {f g} hf hg => by
    have hf' := (isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 f).mp hf
    have hg' := (isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 g).mp hg
    exact isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0
      (isDiffClosed_sup (isDiffClosed_diffFieldGen f) (isDiffClosed_diffFieldGen g))
      (trdeg_sup_lt_aleph0 hf' hg')
      ((diffFieldGen K f ⊔ diffFieldGen K g).add_mem
        ((le_sup_left : diffFieldGen K f ≤ _) (mem_diffFieldGen f))
        ((le_sup_right : diffFieldGen K g ≤ _) (mem_diffFieldGen g)))
  mul_mem' := fun {f g} hf hg => by
    have hf' := (isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 f).mp hf
    have hg' := (isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 g).mp hg
    exact isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0
      (isDiffClosed_sup (isDiffClosed_diffFieldGen f) (isDiffClosed_diffFieldGen g))
      (trdeg_sup_lt_aleph0 hf' hg')
      ((diffFieldGen K f ⊔ diffFieldGen K g).mul_mem
        ((le_sup_left : diffFieldGen K f ≤ _) (mem_diffFieldGen f))
        ((le_sup_right : diffFieldGen K g ≤ _) (mem_diffFieldGen g)))
  inv_mem' := fun {f} hf => by
    have hf' := (isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 f).mp hf
    exact isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 (isDiffClosed_diffFieldGen f) hf'
      ((diffFieldGen K f).inv_mem (mem_diffFieldGen f))
  algebraMap_mem' := fun c =>
    isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 isDiffClosed_bot
      (by rw [trdeg_bot_eq_zero]; exact Cardinal.aleph0_pos)
      (IntermediateField.algebraMap_mem _ c)

@[simp] lemma mem_dAlgSubfield_iff {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L] (f : L) :
    f ∈ dAlgSubfield K L ↔ IsDAlgOver K f := Iff.rfl

/-- `dAlgSubfield K L` is closed under `Differential.deriv`. -/
theorem isDiffClosed_dAlgSubfield {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L] :
    IsDiffClosed (dAlgSubfield K L) := fun f hf => by
  have hf' := (isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 f).mp hf
  exact isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 (isDiffClosed_diffFieldGen f) hf'
    (mem_diffFieldGen_jet f 1)

/-- **Differentially-Algebraic Closure Theorem (`isDAlgOver_dAlgSubfield_iff`):**
`dAlgSubfield K L` is differentially-algebraically closed inside `L`: an element `g ∈ L` is
`D`-algebraic over `dAlgSubfield K L` if and only if `g` is already `D`-algebraic over `K`. -/
theorem isDAlgOver_dAlgSubfield_iff {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L] (g : L) :
    IsDAlgOver (dAlgSubfield K L) g ↔ IsDAlgOver K g := by
  classical
  constructor
  · rintro ⟨r, P, hP0, hPval⟩
    let E : IntermediateField K L := P.support.sup fun m => diffFieldGen K (P.coeff m : L)
    have hE_closed : IsDiffClosed E := by
      have hgen : ∀ s : Finset (Fin (r + 1) →₀ ℕ),
          IsDiffClosed (s.sup fun m => diffFieldGen K (P.coeff m : L)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rw [Finset.sup_empty]; exact isDiffClosed_bot
        | insert a s _ ih =>
          rw [Finset.sup_insert]
          exact isDiffClosed_sup (isDiffClosed_diffFieldGen _) ih
      exact hgen P.support
    have hE_fin : trdeg K E < ℵ₀ := by
      apply trdeg_finset_sup_lt_aleph0
      intro m _
      exact (isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 _).mp (P.coeff m).2
    have hcoeff_mem : ∀ m, (P.coeff m : L) ∈ E := fun m => by
      by_cases hm : m ∈ P.support
      · exact (Finset.le_sup (f := fun m => diffFieldGen K (P.coeff m : L)) hm)
          (mem_diffFieldGen _)
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        exact E.zero_mem
    let P_E : MvPolynomial (Fin (r + 1)) E :=
      ∑ m ∈ P.support, MvPolynomial.monomial m (⟨(P.coeff m : L), hcoeff_mem m⟩ : E)
    have hPE_coeff : ∀ m, (P_E.coeff m : L) = (P.coeff m : L) := fun m => by
      simp only [P_E, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hm : m ∈ P.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; simp [hbm]
        · intro h; exact absurd hm h
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hm]; rfl
        · intro b hb; simp [ne_of_mem_of_not_mem hb hm]
    have hPE0 : P_E ≠ 0 := by
      intro h0
      apply hP0
      ext m
      have hcm := hPE_coeff m
      rw [h0] at hcm
      change (0 : L) = (P.coeff m : L) at hcm
      simpa using hcm.symm
    have hPEval : MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet g i.val) P_E = 0 := by
      rw [← hPval, P.as_sum, P_E.as_sum, map_sum, map_sum]
      have hsupp : P_E.support = P.support := by
        ext m
        simp only [MvPolynomial.mem_support_iff, ne_eq]
        constructor
        · intro h hm
          apply h
          apply Subtype.ext
          rw [hPE_coeff, hm]; rfl
        · intro h hm
          apply h
          apply Subtype.ext
          rw [← hPE_coeff, hm]; rfl
      rw [hsupp]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
      change (P_E.coeff m : L) * _ = (P.coeff m : L) * _
      rw [hPE_coeff]
    let _ : Differential E := diffClosedDifferential E hE_closed
    have : DifferentialAlgebra E L := (diffClosedDifferentialAlgebra E hE_closed).2
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    have hgE : IsDAlgOver E g := ⟨r, P_E, hPE0, hPEval⟩
    have htrdeg_g : trdeg E (diffFieldGen E g) < ℵ₀ :=
      (isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 g).mp hgE
    let F : IntermediateField K L := (diffFieldGen E g).restrictScalars K
    have hF_closed : IsDiffClosed F := isDiffClosed_diffFieldGen (K := E) g
    have hEF : E ≤ F := fun x hx => (diffFieldGen E g).algebraMap_mem ⟨x, hx⟩
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    have : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hF_trdeg : trdeg K F < ℵ₀ := by
      rw [← trdeg_add_eq K (↥E) (A := ↥F)]
      exact Cardinal.add_lt_aleph0 hE_fin htrdeg_g
    exact isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 hF_closed hF_trdeg (mem_diffFieldGen (K := E) g)
  · rintro ⟨r, P, hP0, hPval⟩
    let ι : K →+* dAlgSubfield K L := algebraMap K (dAlgSubfield K L)
    refine ⟨r, MvPolynomial.map ι P, ?_, ?_⟩
    · intro h0
      apply hP0
      ext m
      have := congrArg (fun Q => Q.coeff m) h0
      rw [MvPolynomial.coeff_map] at this
      exact ι.injective (by simpa using this)
    · rw [MvPolynomial.aeval_map_algebraMap]
      exact hPval

/-- `dAlgSubfield K L` is relatively algebraically closed in `L`. -/
theorem mem_dAlgSubfield_of_isAlgebraic {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    {g : L} (hg : IsAlgebraic (dAlgSubfield K L) g) :
    g ∈ dAlgSubfield K L := by
  rw [mem_dAlgSubfield_iff, ← isDAlgOver_dAlgSubfield_iff]
  obtain ⟨p, hp0, hp⟩ := hg
  let P : MvPolynomial (Fin 1) (dAlgSubfield K L) :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) p
  have hP0 : P ≠ 0 := by
    intro h0
    apply hp0
    have hcoeff : ∀ (q : Polynomial (dAlgSubfield K L)) (n : ℕ),
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) q).coeff (Finsupp.single (0 : Fin 1) n) =
        q.coeff n := by
      intro q n
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | monomial k c =>
        simp only [Polynomial.aeval_monomial, Polynomial.coeff_monomial,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.algebraMap_eq,
          MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, mul_one]
        by_cases hkn : k = n
        · subst hkn; simp
        · have hne : Finsupp.single (0 : Fin 1) k ≠ Finsupp.single (0 : Fin 1) n := by
            intro h
            exact hkn (by simpa using congrArg (fun f => f (0 : Fin 1)) h)
          simp [hkn, hne]
    ext n
    have h1 : P.coeff (Finsupp.single (0 : Fin 1) n) = p.coeff n := hcoeff p n
    rw [h0] at h1
    simpa using h1.symm
  refine ⟨0, P, hP0, ?_⟩
  have heval : MvPolynomial.aeval (fun i : Fin 1 => diffJet g i.val) P = Polynomial.aeval g p := by
    have h := algHom_comp_poly_aeval
      (MvPolynomial.aeval (fun i : Fin 1 => diffJet g i.val)) (MvPolynomial.X (0 : Fin 1)) p
    simpa [P] using h
  rw [heval, hp]

/-! ### Universal Compositional Closure Laws for `D`-Transcendental Functions -/

/-- Adding a `D`-algebraic element preserves `D`-transcendence. -/
theorem dTrans_add_dAlg {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    {f t : L} (hf : IsDTransOver K f) (ht : IsDAlgOver K t) :
    IsDTransOver K (f + t) := by
  intro hft
  have hmem : (f + t) - t ∈ dAlgSubfield K L := (dAlgSubfield K L).sub_mem hft ht
  rw [add_sub_cancel_right] at hmem
  exact hf hmem

theorem dTrans_dAlg_add {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    {f t : L} (hf : IsDTransOver K f) (ht : IsDAlgOver K t) :
    IsDTransOver K (t + f) := by
  rw [add_comm]; exact dTrans_add_dAlg hf ht

theorem dTrans_sub_dAlg {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    {f t : L} (hf : IsDTransOver K f) (ht : IsDAlgOver K t) :
    IsDTransOver K (f - t) := by
  rw [sub_eq_add_neg]
  exact dTrans_add_dAlg hf ((dAlgSubfield K L).neg_mem ht)

theorem dTrans_neg_iff {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L] (f : L) :
    IsDTransOver K (-f) ↔ IsDTransOver K f := by
  constructor
  · intro h hf; exact h ((dAlgSubfield K L).neg_mem hf)
  · intro h hnf; exact h (by simpa using (dAlgSubfield K L).neg_mem hnf)

theorem dTrans_dAlg_sub {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    {f t : L} (hf : IsDTransOver K f) (ht : IsDAlgOver K t) :
    IsDTransOver K (t - f) := by
  rw [sub_eq_add_neg]
  exact dTrans_dAlg_add ((dTrans_neg_iff f).mpr hf) ht

/-- Multiplying by a nonzero `D`-algebraic element preserves `D`-transcendence. -/
theorem dTrans_mul_dAlg {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    {f t : L} (hf : IsDTransOver K f) (ht : IsDAlgOver K t) (ht0 : t ≠ 0) :
    IsDTransOver K (f * t) := by
  intro hft
  have hmem : (f * t) * t⁻¹ ∈ dAlgSubfield K L :=
    (dAlgSubfield K L).mul_mem hft ((dAlgSubfield K L).inv_mem ht)
  rw [mul_inv_cancel_right₀ ht0] at hmem
  exact hf hmem

theorem dTrans_dAlg_mul {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    {f t : L} (hf : IsDTransOver K f) (ht : IsDAlgOver K t) (ht0 : t ≠ 0) :
    IsDTransOver K (t * f) := by
  rw [mul_comm]; exact dTrans_mul_dAlg hf ht ht0

/-- Dividing by a nonzero `D`-algebraic element preserves `D`-transcendence. -/
theorem dTrans_div_dAlg {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    {f t : L} (hf : IsDTransOver K f) (ht : IsDAlgOver K t) (ht0 : t ≠ 0) :
    IsDTransOver K (f / t) := by
  rw [div_eq_mul_inv]
  exact dTrans_mul_dAlg hf ((dAlgSubfield K L).inv_mem ht) (inv_ne_zero ht0)

/-- Taking reciprocals preserves `D`-transcendence. -/
theorem dTrans_inv_iff {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L] (f : L) :
    IsDTransOver K f⁻¹ ↔ IsDTransOver K f := by
  constructor
  · intro h hf; exact h ((dAlgSubfield K L).inv_mem hf)
  · intro h hfi; exact h (by simpa using (dAlgSubfield K L).inv_mem hfi)

/-- Differentiation and antidifferentiation preserve `D`-transcendence (`f′` is `D`-transcendental
iff `f` is `D`-transcendental). -/
theorem dTrans_deriv_iff {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L] (f : L) :
    IsDTransOver K f′ ↔ IsDTransOver K f := by
  constructor
  · intro h hf; exact h (isDiffClosed_dAlgSubfield f hf)
  · intro h hf'
    apply h
    rw [← isDAlgOver_dAlgSubfield_iff]
    let P : MvPolynomial (Fin 2) (dAlgSubfield K L) :=
      MvPolynomial.X 1 - MvPolynomial.C ⟨f′, hf'⟩
    have hP0 : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun Q => Q.coeff (Finsupp.single (1 : Fin 2) 1)) h0
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
        intro h
        have := congrArg (fun u => u (1 : Fin 2)) h
        simp at this
      simp [P, MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne] at hc
    refine ⟨1, P, hP0, ?_⟩
    simp [P]

/-- Iterated differentiation `D^[n]` preserves `D`-transcendence for every `n : ℕ`. -/
theorem dTrans_diffJet_iff {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L] (f : L) (n : ℕ) :
    IsDTransOver K (diffJet f n) ↔ IsDTransOver K f := by
  induction n with
  | zero => simp
  | succ n ih => rw [diffJet_succ, dTrans_deriv_iff, ih]

/-- **Modular Ring Absorption (`dTrans_over_dAlg_extension_iff`):**
Adjoining ANY set `S ⊆ L` of `D`-algebraic elements (e.g., `{E₂, E₄, E₆, η, θ₂, θ₃, θ₄}`) to `K`
does not change `D`-transcendence: `f` is `D`-transcendental over `K⟨S⟩` iff it is
`D`-transcendental over `K`. -/
theorem dTrans_over_dAlg_extension_iff {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    (S : Set L) (hS : ∀ s ∈ S, IsDAlgOver K s) (f : L) :
    IsDTransOver (diffFieldAdjoin K S) f ↔ IsDTransOver K f := by
  have hle : diffFieldAdjoin K S ≤ dAlgSubfield K L := by
    rw [diffFieldAdjoin, IntermediateField.adjoin_le_iff]
    rintro _ ⟨s, hs, n, rfl⟩
    induction n with
    | zero => exact hS s hs
    | succ n ih => rw [diffJet_succ]; exact isDiffClosed_dAlgSubfield _ ih
  constructor
  · intro h hf
    apply h
    obtain ⟨r, P, hP0, hPval⟩ := hf
    let ι : K →+* diffFieldAdjoin K S := algebraMap K (diffFieldAdjoin K S)
    refine ⟨r, MvPolynomial.map ι P, ?_, ?_⟩
    · intro h0
      apply hP0
      ext m
      have := congrArg (fun Q => Q.coeff m) h0
      rw [MvPolynomial.coeff_map] at this
      exact ι.injective (by simpa using this)
    · rw [MvPolynomial.aeval_map_algebraMap]; exact hPval
  · intro h hfS
    apply h
    rw [← isDAlgOver_dAlgSubfield_iff]
    obtain ⟨r, P, hP0, hPval⟩ := hfS
    let ι : diffFieldAdjoin K S →+* dAlgSubfield K L :=
      (IntermediateField.inclusion hle).toRingHom
    have hι_inj : Function.Injective ι := IntermediateField.inclusion_injective hle
    refine ⟨r, MvPolynomial.map ι P, ?_, ?_⟩
    · intro h0
      apply hP0
      ext m
      have := congrArg (fun Q => Q.coeff m) h0
      rw [MvPolynomial.coeff_map] at this
      have h0m : ι (P.coeff m) = ι 0 := by simpa using this
      simpa using congrArg Subtype.val (hι_inj h0m)
    · have hmap : MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet f i.val) (MvPolynomial.map ι P) =
          MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet f i.val) P := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        rfl
      rw [hmap, hPval]

alias modular_ring_absorption := dTrans_over_dAlg_extension_iff

/-- Any nonconstant polynomial (over `dAlgSubfield K L`) of a `D`-transcendental element is
`D`-transcendental. -/
theorem dTrans_nonconst_poly_image {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    (P : Polynomial (dAlgSubfield K L)) (hP : 0 < P.natDegree) (f : L) :
    IsDTransOver K (Polynomial.aeval f P) ↔ IsDTransOver K f := by
  constructor
  · intro h hf
    apply h
    change Polynomial.aeval f P ∈ dAlgSubfield K L
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    exact (dAlgSubfield K L).sum_mem fun k _ =>
      (dAlgSubfield K L).mul_mem (P.coeff k).2 (pow_mem hf k)
  · intro h hPf
    apply h
    change f ∈ dAlgSubfield K L
    apply mem_dAlgSubfield_of_isAlgebraic
    let c : dAlgSubfield K L := ⟨Polynomial.aeval f P, hPf⟩
    let Q : Polynomial (dAlgSubfield K L) := P - Polynomial.C c
    have hQ0 : Q ≠ 0 := by
      intro h0
      have hPe : P = Polynomial.C c := sub_eq_zero.mp h0
      have hdeg := congrArg Polynomial.natDegree hPe
      rw [Polynomial.natDegree_C] at hdeg
      omega
    refine ⟨Q, hQ0, ?_⟩
    simp [Q, c]

/-- Any nonconstant rational function `P(f) / Q(f)` (with coefficients in `dAlgSubfield K L` and
`Q(f) ≠ 0`, `∀ c, P ≠ C c * Q`) preserves `D`-transcendence. -/
theorem dTrans_nonconst_rat_image {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    (P Q : Polynomial (dAlgSubfield K L)) (f : L)
    (hQ : Polynomial.aeval f Q ≠ 0)
    (hnc : ∀ c : dAlgSubfield K L, P ≠ Polynomial.C c * Q) :
    IsDTransOver K (Polynomial.aeval f P / Polynomial.aeval f Q) ↔ IsDTransOver K f := by
  constructor
  · intro h hf
    apply h
    change Polynomial.aeval f P / Polynomial.aeval f Q ∈ dAlgSubfield K L
    refine (dAlgSubfield K L).div_mem ?_ ?_
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      exact (dAlgSubfield K L).sum_mem fun k _ =>
        (dAlgSubfield K L).mul_mem (P.coeff k).2 (pow_mem hf k)
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      exact (dAlgSubfield K L).sum_mem fun k _ =>
        (dAlgSubfield K L).mul_mem (Q.coeff k).2 (pow_mem hf k)
  · intro h hg
    apply h
    change f ∈ dAlgSubfield K L
    apply mem_dAlgSubfield_of_isAlgebraic
    let g : dAlgSubfield K L := ⟨Polynomial.aeval f P / Polynomial.aeval f Q, hg⟩
    let R : Polynomial (dAlgSubfield K L) := P - Polynomial.C g * Q
    have hR0 : R ≠ 0 := sub_ne_zero.mpr (hnc g)
    refine ⟨R, hR0, ?_⟩
    simp only [R, map_sub, map_mul, Polynomial.aeval_C, IntermediateField.algebraMap_apply, g]
    rw [div_mul_cancel₀ _ hQ, sub_self]

/-- Positive powers preserve `D`-transcendence. -/
theorem dTrans_pow_iff {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    {n : ℕ} (hn : 0 < n) (f : L) :
    IsDTransOver K (f ^ n) ↔ IsDTransOver K f := by
  have h := dTrans_nonconst_poly_image (K := K) (L := L)
    (Polynomial.X ^ n) (by simp [hn]) f
  simpa using h

/-- **Logarithmic Derivative Invariance (`dTrans_logDeriv_iff`):**
For any nonzero `f ∈ L`, `f′ / f` is `D`-transcendental over `K` iff `f` is `D`-transcendental
over `K` (unifying partition functions `Z(q)` and free-energy derivatives `θ log Z(q)`). -/
theorem dTrans_logDeriv_iff {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [Differential K] [Differential L] [DifferentialAlgebra K L]
    {f : L} (hf0 : f ≠ 0) :
    IsDTransOver K (f′ / f) ↔ IsDTransOver K f := by
  constructor
  · intro h hf
    exact h ((dAlgSubfield K L).div_mem (isDiffClosed_dAlgSubfield f hf) hf)
  · intro h hg
    apply h
    rw [← isDAlgOver_dAlgSubfield_iff]
    let g : dAlgSubfield K L := ⟨f′ / f, hg⟩
    let P : MvPolynomial (Fin 2) (dAlgSubfield K L) :=
      MvPolynomial.X 1 - MvPolynomial.C g * MvPolynomial.X 0
    have hP0 : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun Q => Q.coeff (Finsupp.single (1 : Fin 2) 1)) h0
      have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
        intro h
        have := congrArg (fun u => u (1 : Fin 2)) h
        simp at this
      simp [P, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, hne] at hc
    refine ⟨1, P, hP0, ?_⟩
    simp only [P, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      IntermediateField.algebraMap_apply, Fin.val_one, diffJet_succ, diffJet_zero,
      Fin.val_zero, g]
    rw [div_mul_cancel₀ _ hf0, sub_self]

/-! ### Canonical Lift of a Derivation to Any Fraction Field (`IsFractionRing R K`) -/

section FractionFieldDeriv

variable {R K : Type*} [CommRing R] [IsDomain R] [Differential R]
  [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] in
private lemma fracDeriv_well_defined {r₁ s₁ r₂ s₂ : R} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (heq : algebraMap R K r₁ / algebraMap R K s₁ = algebraMap R K r₂ / algebraMap R K s₂) :
    (algebraMap R K s₁ * algebraMap R K r₁′ - algebraMap R K r₁ * algebraMap R K s₁′) /
      (algebraMap R K s₁) ^ 2 =
    (algebraMap R K s₂ * algebraMap R K r₂′ - algebraMap R K r₂ * algebraMap R K s₂′) /
      (algebraMap R K s₂) ^ 2 := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hks₁ : algebraMap R K s₁ ≠ 0 := fun h => hs₁ (hinj (by simpa using h))
  have hks₂ : algebraMap R K s₂ ≠ 0 := fun h => hs₂ (hinj (by simpa using h))
  have hcrossK : algebraMap R K (s₂ * r₁) = algebraMap R K (s₁ * r₂) := by
    rw [map_mul, map_mul]
    rw [div_eq_div_iff hks₁ hks₂] at heq
    linear_combination heq
  have hrel : s₂ * r₁ = s₁ * r₂ := hinj hcrossK
  have hd := congrArg (Differential.deriv (R := R)) hrel
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul] at hd
  have hnumR :
      s₂ ^ 2 * (s₁ * r₁′ - r₁ * s₁′) = s₁ ^ 2 * (s₂ * r₂′ - r₂ * s₂′) := by
    linear_combination s₁ * s₂ * hd - (s₁ * s₂′ + s₂ * s₁′) * hrel
  have hnumK := congrArg (algebraMap R K) hnumR
  simp only [map_mul, map_sub, map_pow] at hnumK
  rw [div_eq_div_iff (pow_ne_zero 2 hks₁) (pow_ne_zero 2 hks₂)]
  linear_combination hnumK

/-- The canonical derivation function on any fraction field `K` of a differential domain `R`. -/
def fracFieldDerivFun (R : Type*) {K : Type*} [CommRing R] [IsDomain R] [Differential R]
    [Field K] [Algebra R K] [IsFractionRing R K] (x : K) : K :=
  let h := IsFractionRing.div_surjective (A := R) x
  let r := Classical.choose h
  let s := Classical.choose (Classical.choose_spec h)
  (algebraMap R K s * algebraMap R K r′ - algebraMap R K r * algebraMap R K s′) /
    (algebraMap R K s) ^ 2

lemma fracFieldDerivFun_div (r s : R) (hs : s ≠ 0) :
    fracFieldDerivFun R (algebraMap R K r / algebraMap R K s) =
      (algebraMap R K s * algebraMap R K r′ - algebraMap R K r * algebraMap R K s′) /
        (algebraMap R K s) ^ 2 := by
  unfold fracFieldDerivFun
  set h := IsFractionRing.div_surjective (A := R) (algebraMap R K r / algebraMap R K s)
  set r₀ := Classical.choose h
  set s₀ := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  have hs₀ : s₀ ≠ 0 := nonZeroDivisors.ne_zero hspec.1
  exact fracDeriv_well_defined hs₀ hs hspec.2

lemma fracFieldDerivFun_algebraMap (r : R) :
    fracFieldDerivFun R (algebraMap R K r) = algebraMap R K r′ := by
  have h := fracFieldDerivFun_div (K := K) r 1 one_ne_zero
  simp [Derivation.map_one_eq_zero] at h
  exact h

private def fracFieldDerivAddHom (R K : Type*) [CommRing R] [IsDomain R] [Differential R]
    [Field K] [Algebra R K] [IsFractionRing R K] : K →+ K where
  toFun := fracFieldDerivFun R
  map_zero' := by
    have h := fracFieldDerivFun_algebraMap (R := R) (K := K) 0
    simpa using h
  map_add' := fun x y => by
    obtain ⟨r₁, s₁, hs₁m, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    obtain ⟨r₂, s₂, hs₂m, rfl⟩ := IsFractionRing.div_surjective (A := R) y
    have hs₁ : s₁ ≠ 0 := nonZeroDivisors.ne_zero hs₁m
    have hs₂ : s₂ ≠ 0 := nonZeroDivisors.ne_zero hs₂m
    have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    have hks₁ : algebraMap R K s₁ ≠ 0 := fun h => hs₁ (hinj (by simpa using h))
    have hks₂ : algebraMap R K s₂ ≠ 0 := fun h => hs₂ (hinj (by simpa using h))
    have hsum : algebraMap R K r₁ / algebraMap R K s₁ + algebraMap R K r₂ / algebraMap R K s₂ =
        algebraMap R K (r₁ * s₂ + r₂ * s₁) / algebraMap R K (s₁ * s₂) := by
      simp only [map_add, map_mul]
      field_simp [hks₁, hks₂]
    rw [hsum, fracFieldDerivFun_div _ _ (mul_ne_zero hs₁ hs₂),
      fracFieldDerivFun_div _ _ hs₁, fracFieldDerivFun_div _ _ hs₂]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    field_simp [hks₁, hks₂]
    ring

/-- Canonical `Differential` structure on any fraction field `K` of a differential domain `R`. -/
@[instance_reducible]
def fracFieldDifferential (R K : Type*) [CommRing R] [IsDomain R] [Differential R]
    [Field K] [Algebra R K] [IsFractionRing R K] : Differential K where
  deriv := Derivation.mk' (fracFieldDerivAddHom R K).toIntLinearMap fun x y => by
    change fracFieldDerivFun R (x * y) = x • fracFieldDerivFun R y + y • fracFieldDerivFun R x
    obtain ⟨r₁, s₁, hs₁m, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    obtain ⟨r₂, s₂, hs₂m, rfl⟩ := IsFractionRing.div_surjective (A := R) y
    have hs₁ : s₁ ≠ 0 := nonZeroDivisors.ne_zero hs₁m
    have hs₂ : s₂ ≠ 0 := nonZeroDivisors.ne_zero hs₂m
    have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    have hks₁ : algebraMap R K s₁ ≠ 0 := fun h => hs₁ (hinj (by simpa using h))
    have hks₂ : algebraMap R K s₂ ≠ 0 := fun h => hs₂ (hinj (by simpa using h))
    have hprod : (algebraMap R K r₁ / algebraMap R K s₁) *
        (algebraMap R K r₂ / algebraMap R K s₂) =
        algebraMap R K (r₁ * r₂) / algebraMap R K (s₁ * s₂) := by
      simp only [map_mul]
      field_simp [hks₁, hks₂]
    rw [hprod, fracFieldDerivFun_div _ _ (mul_ne_zero hs₁ hs₂),
      fracFieldDerivFun_div _ _ hs₁, fracFieldDerivFun_div _ _ hs₂]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    field_simp [hks₁, hks₂]
    ring

lemma fracFieldDifferentialAlgebra (R K : Type*) [CommRing R] [IsDomain R] [Differential R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    letI := fracFieldDifferential R K
    DifferentialAlgebra R K := by
  let _ := fracFieldDifferential R K
  exact ⟨fun a => fracFieldDerivFun_algebraMap (R := R) (K := K) a⟩

end FractionFieldDeriv

end DiffAlgebraCore

/-! ### Part 2A: Formal Power Series `PowerSeries ℂ` & `LaurentSeries ℂ` (`q d/dq` and `d/dq`) -/

section PowerAndLaurentSeries

/-- Formal variable `q = X` inside `LaurentSeries ℂ`. -/
@[expose] def laurentQ : LaurentSeries ℂ := HahnSeries.single (1 : ℤ) (1 : ℂ)

lemma laurentQ_ne_zero : laurentQ ≠ 0 := by
  intro h
  have hc := congrArg (fun f : LaurentSeries ℂ => f.coeff 1) h
  simp [laurentQ] at hc

lemma laurentQ_inv_eq : laurentQ⁻¹ = HahnSeries.single (-1 : ℤ) (1 : ℂ) := by
  apply inv_eq_of_mul_eq_one_right
  simp [laurentQ, HahnSeries.single_mul_single]

/-- The Euler/log-derivative `θ = q d/dq` on `LaurentSeries ℂ`: `(θ f).coeff n = n * f.coeff n`. -/
@[expose] def thetaLaurentFun (f : LaurentSeries ℂ) : LaurentSeries ℂ where
  coeff n := (n : ℂ) * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support, ne_eq] at hn ⊢
    exact right_ne_zero_of_mul hn

@[simp] lemma coeff_thetaLaurentFun (f : LaurentSeries ℂ) (n : ℤ) :
    (thetaLaurentFun f).coeff n = (n : ℂ) * f.coeff n := rfl

lemma support_thetaLaurentFun_subset (f : LaurentSeries ℂ) :
    (thetaLaurentFun f).support ⊆ f.support := fun n hn => by
  simp only [HahnSeries.mem_support, coeff_thetaLaurentFun, ne_eq] at hn ⊢
  exact right_ne_zero_of_mul hn

private lemma thetaLaurentFun_leibniz (f g : LaurentSeries ℂ) :
    thetaLaurentFun (f * g) = f * thetaLaurentFun g + g * thetaLaurentFun f := by
  ext n
  rw [HahnSeries.coeff_add, coeff_thetaLaurentFun, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' g.isPWO_support (support_thetaLaurentFun_subset g),
    mul_comm g (thetaLaurentFun f),
    HahnSeries.coeff_mul_left' f.isPWO_support (support_thetaLaurentFun_subset f)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hsum : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
  have hcast : (n : ℂ) = (ij.1 : ℂ) + (ij.2 : ℂ) := by rw [← hsum, Int.cast_add]
  simp only [coeff_thetaLaurentFun, hcast]
  ring

/-- Helper to construct a `Differential R` from an additive Leibniz map, avoiding `Algebra ℤ R`
typeclass diamonds on concrete rings like `LaurentSeries ℂ`. -/
@[instance_reducible]
def mkDifferential {R : Type*} [CommRing R] (f : R →+ R)
    (hleib : ∀ a b, f (a * b) = a * f b + b * f a) : Differential R where
  deriv := Derivation.mk' f.toIntLinearMap fun a b => by
    simpa [smul_eq_mul] using hleib a b

private lemma mkDifferential_apply {R : Type*} [CommRing R] (f : R →+ R)
    (hleib : ∀ a b, f (a * b) = a * f b + b * f a) (x : R) :
    (mkDifferential f hleib).deriv x = f x := rfl

private def thetaLaurentAddHom : LaurentSeries ℂ →+ LaurentSeries ℂ where
  toFun := thetaLaurentFun
  map_zero' := by ext n; simp
  map_add' := fun f g => by ext n; simp [mul_add]

private def derivLaurentAddHom : LaurentSeries ℂ →+ LaurentSeries ℂ where
  toFun := fun f => laurentQ⁻¹ * thetaLaurentFun f
  map_zero' := by
    have h0 : thetaLaurentFun (0 : LaurentSeries ℂ) = 0 := thetaLaurentAddHom.map_zero
    rw [h0, mul_zero]
  map_add' := fun f g => by
    have hadd : thetaLaurentFun (f + g) = thetaLaurentFun f + thetaLaurentFun g :=
      thetaLaurentAddHom.map_add f g
    rw [hadd, mul_add]

/-- `Differential` structure on `LaurentSeries ℂ` for `θ = q d/dq`. -/
@[instance_reducible]
def laurentThetaDifferential : Differential (LaurentSeries ℂ) :=
  mkDifferential thetaLaurentAddHom thetaLaurentFun_leibniz

/-- `Differential` structure on `LaurentSeries ℂ` for `d/dq = q⁻¹ * θ`. -/
@[instance_reducible]
def laurentDerivDifferential : Differential (LaurentSeries ℂ) :=
  mkDifferential derivLaurentAddHom fun f g => by
    change laurentQ⁻¹ * thetaLaurentFun (f * g) =
      f * (laurentQ⁻¹ * thetaLaurentFun g) + g * (laurentQ⁻¹ * thetaLaurentFun f)
    rw [thetaLaurentFun_leibniz f g]
    ring

lemma laurentTheta_apply (f : LaurentSeries ℂ) :
    laurentThetaDifferential.deriv f = thetaLaurentFun f :=
  mkDifferential_apply thetaLaurentAddHom thetaLaurentFun_leibniz f

lemma laurentDeriv_apply (f : LaurentSeries ℂ) :
    laurentDerivDifferential.deriv f = laurentQ⁻¹ * thetaLaurentFun f :=
  mkDifferential_apply derivLaurentAddHom _ f

lemma laurentDeriv_eq_invQ_mul_theta (f : LaurentSeries ℂ) :
    laurentDerivDifferential.deriv f = laurentQ⁻¹ * laurentThetaDifferential.deriv f := by
  rw [laurentDeriv_apply, laurentTheta_apply]

lemma laurentTheta_eq_Q_mul_deriv (f : LaurentSeries ℂ) :
    laurentThetaDifferential.deriv f = laurentQ * laurentDerivDifferential.deriv f := by
  rw [laurentDeriv_eq_invQ_mul_theta, ← mul_assoc, mul_inv_cancel₀ laurentQ_ne_zero, one_mul]

@[simp] lemma coeff_laurentDeriv (f : LaurentSeries ℂ) (n : ℤ) :
    (laurentDerivDifferential.deriv f).coeff n = ((n + 1 : ℤ) : ℂ) * f.coeff (n + 1) := by
  rw [laurentDeriv_apply, laurentQ_inv_eq, HahnSeries.coeff_single_mul]
  simp

lemma laurent_algebraMap_eq_C (c : ℂ) :
    algebraMap ℂ (LaurentSeries ℂ) c = HahnSeries.C c := by
  ext n
  have h : algebraMap ℂ (LaurentSeries ℂ) c =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) := rfl
  rw [h, HahnSeries.C_apply]
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      change (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c)).coeff (0 : ℕ) = _
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C]
      simp
    | succ k =>
      have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C,
        HahnSeries.coeff_single_of_ne hne]
      simp
  | negSucc k =>
    have hne : Int.negSucc k ≠ 0 := by omega
    rw [HahnSeries.coeff_single_of_ne hne, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    simp only [Nat.castOrderEmbedding_apply] at hm
    omega

lemma laurentTheta_C (c : ℂ) :
    laurentThetaDifferential.deriv (HahnSeries.C c) = 0 := by
  ext n
  rw [laurentTheta_apply, coeff_thetaLaurentFun, HahnSeries.C_apply, HahnSeries.coeff_single,
    HahnSeries.coeff_zero]
  split_ifs with hn
  · subst hn; simp
  · simp

lemma laurentTheta_algebraMap (c : ℂ) :
    laurentThetaDifferential.deriv (algebraMap ℂ (LaurentSeries ℂ) c) = 0 := by
  rw [laurent_algebraMap_eq_C, laurentTheta_C]

lemma laurentTheta_laurentQ :
    laurentThetaDifferential.deriv laurentQ = laurentQ := by
  ext n
  rw [laurentTheta_apply, coeff_thetaLaurentFun]
  by_cases hn : n = 1
  · subst hn; simp [laurentQ]
  · simp [laurentQ, HahnSeries.coeff_single_of_ne hn]

lemma laurentDeriv_C (c : ℂ) :
    laurentDerivDifferential.deriv (HahnSeries.C c) = 0 := by
  rw [laurentDeriv_eq_invQ_mul_theta, laurentTheta_C, mul_zero]

lemma laurentDeriv_algebraMap (c : ℂ) :
    laurentDerivDifferential.deriv (algebraMap ℂ (LaurentSeries ℂ) c) = 0 := by
  rw [laurent_algebraMap_eq_C, laurentDeriv_C]

lemma laurentDeriv_laurentQ :
    laurentDerivDifferential.deriv laurentQ = 1 := by
  rw [laurentDeriv_eq_invQ_mul_theta, laurentTheta_laurentQ, inv_mul_cancel₀ laurentQ_ne_zero]

/-- The rational function subfield `ℂ(q)` embedded inside `LaurentSeries ℂ`. -/
@[expose] def laurentRatFunc : IntermediateField ℂ (LaurentSeries ℂ) :=
  IntermediateField.adjoin ℂ ({laurentQ} : Set (LaurentSeries ℂ))

lemma mem_laurentRatFunc_Q : laurentQ ∈ laurentRatFunc :=
  IntermediateField.subset_adjoin ℂ _ rfl

/-- Trivial (zero) differential on the constant field `ℂ`. -/
@[instance_reducible]
def complexConstDifferential : Differential ℂ := ⟨0⟩

lemma complex_laurentTheta_diffAlg :
    letI := complexConstDifferential
    letI := laurentThetaDifferential
    DifferentialAlgebra ℂ (LaurentSeries ℂ) :=
  let _ := complexConstDifferential
  let _ := laurentThetaDifferential
  ⟨fun c => by
    change laurentThetaDifferential.deriv (algebraMap ℂ (LaurentSeries ℂ) c) =
      algebraMap ℂ (LaurentSeries ℂ) 0
    rw [laurentTheta_algebraMap, map_zero]⟩

lemma complex_laurentDeriv_diffAlg :
    letI := complexConstDifferential
    letI := laurentDerivDifferential
    DifferentialAlgebra ℂ (LaurentSeries ℂ) :=
  let _ := complexConstDifferential
  let _ := laurentDerivDifferential
  ⟨fun c => by
    change laurentDerivDifferential.deriv (algebraMap ℂ (LaurentSeries ℂ) c) =
      algebraMap ℂ (LaurentSeries ℂ) 0
    rw [laurentDeriv_algebraMap, map_zero]⟩

lemma laurentRatFunc_isDiffClosed_theta :
    letI := laurentThetaDifferential
    IsDiffClosed laurentRatFunc := by
  let _ := complexConstDifferential
  let _ := laurentThetaDifferential
  have : DifferentialAlgebra ℂ (LaurentSeries ℂ) := complex_laurentTheta_diffAlg
  apply isDiffClosed_adjoin
  rintro x hx
  rw [Set.mem_singleton_iff] at hx
  rw [hx]
  change laurentThetaDifferential.deriv laurentQ ∈ laurentRatFunc
  rw [laurentTheta_laurentQ]
  exact mem_laurentRatFunc_Q

lemma laurentRatFunc_isDiffClosed_deriv :
    letI := laurentDerivDifferential
    IsDiffClosed laurentRatFunc := by
  let _ := complexConstDifferential
  let _ := laurentDerivDifferential
  have : DifferentialAlgebra ℂ (LaurentSeries ℂ) := complex_laurentDeriv_diffAlg
  apply isDiffClosed_adjoin
  rintro x hx
  rw [Set.mem_singleton_iff] at hx
  rw [hx]
  change laurentDerivDifferential.deriv laurentQ ∈ laurentRatFunc
  rw [laurentDeriv_laurentQ]
  exact laurentRatFunc.one_mem

/-- **Equivalence of `θ = q d/dq` and `d/dq` Differential Algebraicity over `ℂ(q)`:**
A Laurent series `f ∈ ℂ((q))` is `D`-algebraic over `ℂ(q)` with respect to the Euler operator
`θ = q d/dq` if and only if it is `D`-algebraic over `ℂ(q)` with respect to `d/dq`. -/
theorem laurent_isDAlgOver_theta_iff_deriv (f : LaurentSeries ℂ) :
    (letI := laurentThetaDifferential; IsDAlgOver laurentRatFunc f) ↔
    (letI := laurentDerivDifferential; IsDAlgOver laurentRatFunc f) := by
  have hQ_mem : ∀ (E : IntermediateField laurentRatFunc (LaurentSeries ℂ)), laurentQ ∈ E :=
    fun E => E.algebraMap_mem ⟨laurentQ, mem_laurentRatFunc_Q⟩
  have hQinv_mem : ∀ (E : IntermediateField laurentRatFunc (LaurentSeries ℂ)), laurentQ⁻¹ ∈ E :=
    fun E => E.inv_mem (hQ_mem E)
  have hclosed_iff : ∀ (E : IntermediateField laurentRatFunc (LaurentSeries ℂ)),
      (letI := laurentThetaDifferential; IsDiffClosed E) ↔
      (letI := laurentDerivDifferential; IsDiffClosed E) := by
    intro E
    constructor
    · intro hE x hx
      change laurentDerivDifferential.deriv x ∈ E
      rw [laurentDeriv_eq_invQ_mul_theta]
      exact E.mul_mem (hQinv_mem E) (hE x hx)
    · intro hE x hx
      change laurentThetaDifferential.deriv x ∈ E
      rw [laurentTheta_eq_Q_mul_deriv]
      exact E.mul_mem (hQ_mem E) (hE x hx)
  let _ := complexConstDifferential
  constructor
  · intro hf
    let _ := laurentThetaDifferential
    have : DifferentialAlgebra ℂ (LaurentSeries ℂ) := complex_laurentTheta_diffAlg
    let _ : Differential laurentRatFunc :=
      diffClosedDifferential laurentRatFunc laurentRatFunc_isDiffClosed_theta
    have : DifferentialAlgebra laurentRatFunc (LaurentSeries ℂ) :=
      (diffClosedDifferentialAlgebra laurentRatFunc laurentRatFunc_isDiffClosed_theta).2
    obtain ⟨E, hE, hfE, hfin⟩ :=
      (isDAlgOver_iff_exists_diffClosed_trdeg_lt_aleph0 (K := laurentRatFunc) f).mp hf
    let _ := laurentDerivDifferential
    exact isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 ((hclosed_iff E).mp hE) hfin hfE
  · intro hf
    let _ := laurentDerivDifferential
    have : DifferentialAlgebra ℂ (LaurentSeries ℂ) := complex_laurentDeriv_diffAlg
    let _ : Differential laurentRatFunc :=
      diffClosedDifferential laurentRatFunc laurentRatFunc_isDiffClosed_deriv
    have : DifferentialAlgebra laurentRatFunc (LaurentSeries ℂ) :=
      (diffClosedDifferentialAlgebra laurentRatFunc laurentRatFunc_isDiffClosed_deriv).2
    obtain ⟨E, hE, hfE, hfin⟩ :=
      (isDAlgOver_iff_exists_diffClosed_trdeg_lt_aleph0 (K := laurentRatFunc) f).mp hf
    let _ := laurentThetaDifferential
    exact isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 ((hclosed_iff E).mpr hE) hfin hfE

/-- Compatibility of `laurentDerivDifferential` with `PowerSeries.derivative`. -/
lemma ofPowerSeries_derivative (F : PowerSeries ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative F) =
      laurentDerivDifferential.deriv (HahnSeries.ofPowerSeries ℤ ℂ F) := by
  ext n
  rw [coeff_laurentDeriv]
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_derivative]
    have h1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [h1, HahnSeries.ofPowerSeries_apply_coeff]
    push_cast
    ring
  | negSucc k =>
    cases k with
    | zero =>
      have hneg : Int.negSucc 0 = (-1 : ℤ) := rfl
      rw [hneg]
      simp only [neg_add_cancel, Int.cast_zero, zero_mul, HahnSeries.ofPowerSeries_apply]
      rw [HahnSeries.embDomain_of_notMem_range]
      rintro ⟨m, hm⟩
      simp only [Nat.castOrderEmbedding_apply] at hm
      omega
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [h1]
      simp only [HahnSeries.ofPowerSeries_apply]
      rw [HahnSeries.embDomain_of_notMem_range, HahnSeries.embDomain_of_notMem_range, mul_zero]
      · rintro ⟨a, ha⟩; simp only [Nat.castOrderEmbedding_apply] at ha; omega
      · rintro ⟨a, ha⟩; simp only [Nat.castOrderEmbedding_apply] at ha; omega

lemma ofPowerSeries_seriesJet (F : PowerSeries ℂ) (j : ℕ) :
    letI := laurentDerivDifferential
    HahnSeries.ofPowerSeries ℤ ℂ (PakPrimes.PrimeNome.seriesJet F j) =
      diffJet (HahnSeries.ofPowerSeries ℤ ℂ F) j := by
  let _ := laurentDerivDifferential
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [PakPrimes.PrimeNome.seriesJet, Function.iterate_succ_apply', diffJet_succ, ← ih]
    exact ofPowerSeries_derivative (PakPrimes.PrimeNome.seriesJet F j)

/-- Compatibility of `laurentThetaDifferential` with `q * d/dq` on `PowerSeries ℂ`. -/
lemma ofPowerSeries_theta (F : PowerSeries ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X * PowerSeries.derivative F) =
      laurentThetaDifferential.deriv (HahnSeries.ofPowerSeries ℤ ℂ F) := by
  rw [map_mul, HahnSeries.ofPowerSeries_X, ofPowerSeries_derivative]
  exact (laurentTheta_eq_Q_mul_deriv (HahnSeries.ofPowerSeries ℤ ℂ F)).symm

/-- `laurentQ` is transcendental over `ℂ`. -/
lemma laurentQ_transcendental :
    Function.Injective (Polynomial.aeval laurentQ : Polynomial ℂ →ₐ[ℂ] LaurentSeries ℂ) := by
  have hpow : ∀ k : ℕ, laurentQ ^ k = HahnSeries.single (k : ℤ) (1 : ℂ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, laurentQ, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]
  have hterm : ∀ (p : Polynomial ℂ) (n : ℕ),
      (Polynomial.aeval laurentQ p).coeff (n : ℤ) = p.coeff n := by
    intro p n
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, laurent_algebraMap_eq_C,
        hpow k, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single]
      by_cases hkn : k = n
      · subst hkn; simp
      · have hne : (n : ℤ) ≠ (k : ℤ) := by omega
        simp [hkn, hne]
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext n
  have hc := congrArg (fun f : LaurentSeries ℂ => f.coeff (n : ℤ)) hp
  rw [HahnSeries.coeff_zero, hterm] at hc
  exact hc

/-- Every element of `laurentRatFunc = ℂ(q)` is a ratio `a(q) / b(q)` with `a, b ∈ ℂ[X]`, `b ≠ 0`. -/
lemma exists_poly_ratio_of_mem_laurentRatFunc {z : LaurentSeries ℂ} (hz : z ∈ laurentRatFunc) :
    ∃ a b : Polynomial ℂ, b ≠ 0 ∧ z = Polynomial.aeval laurentQ a / Polynomial.aeval laurentQ b := by
  let M : IntermediateField ℂ (LaurentSeries ℂ) := {
    carrier := {x | ∃ a b : Polynomial ℂ, b ≠ 0 ∧
      x = Polynomial.aeval laurentQ a / Polynomial.aeval laurentQ b}
    zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
    one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
      have hb₁0 : Polynomial.aeval laurentQ b₁ ≠ 0 :=
        fun h => hb₁ (laurentQ_transcendental (by simpa using h))
      have hb₂0 : Polynomial.aeval laurentQ b₂ ≠ 0 :=
        fun h => hb₂ (laurentQ_transcendental (by simpa using h))
      refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
      simp only [map_add, map_mul]
      field_simp [hb₁0, hb₂0]
    mul_mem' := by
      rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
      refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
      simp only [map_mul]
      ring
    inv_mem' := by
      rintro _ ⟨a, b, hb, rfl⟩
      by_cases ha : a = 0
      · subst ha; refine ⟨0, 1, one_ne_zero, by simp⟩
      · refine ⟨b, a, ha, by simp [inv_div]⟩
    algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩
  }
  have hle : laurentRatFunc ≤ M := by
    rw [laurentRatFunc, IntermediateField.adjoin_le_iff]
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  exact hle hz

/-- **Bridge Theorem to `PakPrimes.PrimeNome.seriesCoordinates`:**
A formal power series `F : PowerSeries ℂ` has algebraically independent differential coordinates
`seriesCoordinates F = (q, F, F′, F′′, ...)` over `ℂ` if and only if its embedding into
`LaurentSeries ℂ` is `D`-transcendental over `ℂ(q)` (equivalently for `d/dq` or `θ = q d/dq`). -/
theorem powerSeries_isDTrans_iff_seriesCoordinates (F : PowerSeries ℂ) :
    (letI := laurentDerivDifferential; IsDTransOver laurentRatFunc (HahnSeries.ofPowerSeries ℤ ℂ F)) ↔
    AlgebraicIndependent ℂ (PakPrimes.PrimeNome.seriesCoordinates F) := by
  classical
  let _ := laurentDerivDifferential
  let ι : PowerSeries ℂ →ₐ[ℂ] LaurentSeries ℂ := {
    toRingHom := HahnSeries.ofPowerSeries ℤ ℂ
    commutes' := fun _ => rfl
  }
  have hι_inj : Function.Injective ι := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
  have hcoord : ∀ n : ℕ, ι (PakPrimes.PrimeNome.seriesCoordinates F n) =
      match n with
      | 0 => laurentQ
      | j + 1 => diffJet (HahnSeries.ofPowerSeries ℤ ℂ F) j := by
    intro n
    cases n with
    | zero =>
      change HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X = laurentQ
      exact HahnSeries.ofPowerSeries_X
    | succ j =>
      exact ofPowerSeries_seriesJet F j
  constructor
  · intro htrans
    rw [algebraicIndependent_iff]
    intro Q hQ
    by_contra hQ0
    let r : ℕ := Q.vars.sup id
    let proj : ℕ → Option (Fin (r + 1)) := fun n =>
      match n with
      | 0 => none
      | j + 1 => if h : j < r + 1 then some ⟨j, h⟩ else some ⟨0, Nat.zero_lt_succ r⟩
    let emb : Option (Fin (r + 1)) → ℕ := fun o => o.elim 0 (fun j => j.val + 1)
    let Popt : MvPolynomial (Option (Fin (r + 1))) ℂ := MvPolynomial.rename proj Q
    have hren : MvPolynomial.rename emb Popt = Q := by
      rw [MvPolynomial.rename_rename]
      have h1 : ∀ n ∈ Q.vars, (emb ∘ proj) n = n := by
        intro n hn
        have hle : n ≤ r := Finset.le_sup (f := id) hn
        cases n with
        | zero => rfl
        | succ j =>
          have hj : j < r + 1 := by omega
          change emb (if h : j < r + 1 then some ⟨j, h⟩ else some ⟨0, Nat.zero_lt_succ r⟩) = j + 1
          split_ifs
          rfl
      rw [Q.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.rename_monomial]
      congr 1
      ext a
      have hm_eq : Finsupp.mapDomain (emb ∘ proj) m = m := by
        rw [← Finsupp.sum_single m, Finsupp.mapDomain_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        dsimp only
        rw [Finsupp.mapDomain_single, h1 n ((MvPolynomial.mem_vars_iff_mem_support n).mpr ⟨m, hm, hn⟩)]
      rw [hm_eq]
    have hPopt0 : Popt ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hren
      exact hQ0 hren.symm
    let Ppoly : MvPolynomial (Fin (r + 1)) (Polynomial ℂ) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
        (fun o => o.elim (MvPolynomial.C Polynomial.X) MvPolynomial.X) Popt
    have hPpoly_coeff : ∀ (R : MvPolynomial (Option (Fin (r + 1))) ℂ)
        (m : Fin (r + 1) →₀ ℕ) (k : ℕ),
        ((MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
          (fun o => o.elim (MvPolynomial.C Polynomial.X) MvPolynomial.X) R).coeff m).coeff k =
        R.coeff (Finsupp.single none k + m.mapDomain some) := by
      intro R m k
      induction R using MvPolynomial.induction_on' with
      | add R₁ R₂ h₁ h₂ =>
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
      | monomial d c =>
        simp only [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
        have hprod : (d.prod fun o e =>
            (o.elim (MvPolynomial.C Polynomial.X) MvPolynomial.X :
              MvPolynomial (Fin (r + 1)) (Polynomial ℂ)) ^ e) =
            MvPolynomial.monomial (d.comapDomain some (Option.some_injective _).injOn)
              (Polynomial.X ^ d none) := by
          induction d using Finsupp.induction with
          | zero => simp [MvPolynomial.monomial_zero']
          | single_add o e d₀ ho he ih =>
            rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finsupp.prod_single_index (by simp), ih]
            cases o with
            | none =>
              have hcomap : (Finsupp.single none e + d₀).comapDomain some
                  (Option.some_injective _).injOn =
                  d₀.comapDomain some (Option.some_injective _).injOn := by
                ext j; simp
              rw [hcomap, Finsupp.add_apply, Finsupp.single_eq_same, pow_add,
                Option.elim_none, ← map_pow, MvPolynomial.C_mul_monomial]
            | some j =>
              have hcomap : (Finsupp.single (some j) e + d₀).comapDomain some
                  (Option.some_injective _).injOn =
                  Finsupp.single j e + d₀.comapDomain some (Option.some_injective _).injOn := by
                ext j'; simp [Finsupp.single_apply]
              have hnone : (Finsupp.single (some j) e + d₀) none = d₀ none := by
                simp
              rw [hcomap, hnone, Option.elim_some, MvPolynomial.X_pow_eq_monomial,
                MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hprod, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        by_cases hm : d.comapDomain some (Option.some_injective _).injOn = m
        · subst hm
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow]
          by_cases hk : k = d none
          · subst hk
            have hd_eq : Finsupp.single none (d none) +
                (d.comapDomain some (Option.some_injective _).injOn).mapDomain some = d := by
              ext o
              cases o with
              | none => simp [Finsupp.mapDomain_of_notMem_range]
              | some j =>
                simp [Finsupp.mapDomain_apply_of_injective (Option.some_injective _)]
            rw [hd_eq]
            simp
          · have hne : d ≠ Finsupp.single none k +
                (d.comapDomain some (Option.some_injective _).injOn).mapDomain some := by
              intro heq
              have := congrArg (fun f => f none) heq
              simp [Finsupp.mapDomain_of_notMem_range] at this
              exact hk this.symm
            simp [hk, hne]
        · have hne : d ≠ Finsupp.single none k + m.mapDomain some := by
            intro heq
            apply hm
            ext j
            have := congrArg (fun f => f (some j)) heq
            simpa [Finsupp.mapDomain_apply_of_injective (Option.some_injective _)] using this
          simp [hm, hne]
    -- Map `Polynomial ℂ` into `laurentRatFunc` via `aeval laurentQ`.
    let toRat : Polynomial ℂ →+* laurentRatFunc := {
      toFun := fun p => ⟨Polynomial.aeval laurentQ p, by
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => rw [map_add]; exact laurentRatFunc.add_mem h₁ h₂
        | monomial k c =>
          rw [Polynomial.aeval_monomial]
          exact laurentRatFunc.mul_mem (laurentRatFunc.algebraMap_mem c) (pow_mem mem_laurentRatFunc_Q k)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun p₁ p₂ => Subtype.ext (map_mul _ p₁ p₂)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun p₁ p₂ => Subtype.ext (map_add _ p₁ p₂)
    }
    have htoRat_inj : Function.Injective toRat := fun p₁ p₂ h =>
      laurentQ_transcendental (congrArg Subtype.val h)
    let P : MvPolynomial (Fin (r + 1)) laurentRatFunc := MvPolynomial.map toRat Ppoly
    have hP0 : P ≠ 0 := by
      intro h0
      apply hPopt0
      ext d
      have hm : P.coeff (d.comapDomain some (Option.some_injective _).injOn) = 0 := by
        rw [h0]; rfl
      rw [MvPolynomial.coeff_map] at hm
      have hp0 : Ppoly.coeff (d.comapDomain some (Option.some_injective _).injOn) = 0 :=
        htoRat_inj (by simpa using hm)
      have hc0 := congrArg (fun p => p.coeff (d none)) hp0
      rw [Polynomial.coeff_zero, hPpoly_coeff] at hc0
      have hd_eq : Finsupp.single none (d none) +
          (d.comapDomain some (Option.some_injective _).injOn).mapDomain some = d := by
        ext o
        cases o with
        | none => simp [Finsupp.mapDomain_of_notMem_range]
        | some j => simp [Finsupp.mapDomain_apply_of_injective (Option.some_injective _)]
      rw [hd_eq] at hc0
      simpa using hc0
    have hPval : MvPolynomial.aeval (fun i : Fin (r + 1) =>
        diffJet (HahnSeries.ofPowerSeries ℤ ℂ F) i.val) P = 0 := by
      have hQ_laurent : MvPolynomial.aeval (fun n => ι (PakPrimes.PrimeNome.seriesCoordinates F n)) Q = 0 := by
        have := congrArg ι hQ
        rw [map_zero, algHom_comp_aeval] at this
        exact this
      have hPopt_val : MvPolynomial.aeval (Option.elim' laurentQ
          (fun j : Fin (r + 1) => diffJet (HahnSeries.ofPowerSeries ℤ ℂ F) j.val)) Popt = 0 := by
        have hQ2 : MvPolynomial.aeval (fun n => ι (PakPrimes.PrimeNome.seriesCoordinates F n))
            (MvPolynomial.rename emb Popt) = 0 := by
          rw [hren]; exact hQ_laurent
        rw [MvPolynomial.aeval_rename] at hQ2
        convert hQ2 using 2
        ext o
        cases o with
        | none => simp [emb, hcoord 0]
        | some j => simp [emb, hcoord (j.val + 1)]
      have hbridge : ∀ R : MvPolynomial (Option (Fin (r + 1))) ℂ,
          MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet (HahnSeries.ofPowerSeries ℤ ℂ F) i.val)
            (MvPolynomial.map toRat
              (MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
                (fun o => o.elim (MvPolynomial.C Polynomial.X) MvPolynomial.X) R)) =
          MvPolynomial.aeval (Option.elim' laurentQ
            (fun j : Fin (r + 1) => diffJet (HahnSeries.ofPowerSeries ℤ ℂ F) j.val)) R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C c => simp [toRat]
        | add R₁ R₂ h₁ h₂ =>
          rw [map_add, map_add, map_add, map_add, h₁, h₂]
        | mul_X R₁ o h₁ =>
          rw [map_mul, map_mul, map_mul, map_mul, h₁]
          cases o with
          | none => simp [toRat]
          | some j => simp
      rw [hbridge Popt, hPopt_val]
    exact htrans ⟨r, P, hP0, hPval⟩
  · intro hind ⟨r, P, hP0, hPval⟩
    -- Clear denominators of the finitely many coefficients `P.coeff m ∈ laurentRatFunc`.
    have hex : ∀ m : Fin (r + 1) →₀ ℕ,
        ∃ a b : Polynomial ℂ, b ≠ 0 ∧
          (P.coeff m : LaurentSeries ℂ) = Polynomial.aeval laurentQ a / Polynomial.aeval laurentQ b :=
      fun m => exists_poly_ratio_of_mem_laurentRatFunc (P.coeff m).2
    choose a b hb hab using hex
    let D : Polynomial ℂ := ∏ m ∈ P.support, b m
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hb m
    have hD_eval0 : Polynomial.aeval laurentQ D ≠ 0 :=
      fun h => hD0 (laurentQ_transcendental (by simpa using h))
    -- Construct the cleared polynomial `Q ∈ MvPolynomial ℕ ℂ` vanishing on `seriesCoordinates F`.
    let Q : MvPolynomial ℕ ℂ :=
      ∑ m ∈ P.support,
        (Polynomial.aeval (MvPolynomial.X (0 : ℕ)) (a m * ∏ k ∈ P.support.erase m, b k)) *
        MvPolynomial.monomial (m.mapDomain (·.val + 1)) (1 : ℂ)
    have hQ_eval : MvPolynomial.aeval (fun n => ι (PakPrimes.PrimeNome.seriesCoordinates F n)) Q = 0 := by
      have hterm : ∀ m ∈ P.support,
          MvPolynomial.aeval (fun n => ι (PakPrimes.PrimeNome.seriesCoordinates F n))
            ((Polynomial.aeval (MvPolynomial.X (0 : ℕ)) (a m * ∏ k ∈ P.support.erase m, b k)) *
              MvPolynomial.monomial (m.mapDomain (·.val + 1)) (1 : ℂ)) =
          Polynomial.aeval laurentQ D *
            ((P.coeff m : LaurentSeries ℂ) *
              m.prod fun i e => diffJet (HahnSeries.ofPowerSeries ℤ ℂ F) i.val ^ e) := by
        intro m hm
        rw [map_mul, algHom_comp_poly_aeval, MvPolynomial.aeval_X, hcoord 0,
          MvPolynomial.aeval_monomial, map_one, one_mul]
        have hprod : ((m.mapDomain (·.val + 1)).prod fun n e =>
            ι (PakPrimes.PrimeNome.seriesCoordinates F n) ^ e) =
            m.prod fun i e => diffJet (HahnSeries.ofPowerSeries ℤ ℂ F) i.val ^ e := by
          rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          refine Finsupp.prod_congr fun i _ => ?_
          rw [hcoord (i.val + 1)]
        rw [hprod]
        have hD_split : D = b m * ∏ k ∈ P.support.erase m, b k :=
          (Finset.mul_prod_erase P.support b hm).symm
        have hbm0 : Polynomial.aeval laurentQ (b m) ≠ 0 :=
          fun h => hb m (laurentQ_transcendental (by simpa using h))
        rw [hD_split, hab m, map_mul, map_mul]
        field_simp [hbm0]
      rw [map_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum_eq : ∑ m ∈ P.support,
          (P.coeff m : LaurentSeries ℂ) *
            (m.prod fun i e => diffJet (HahnSeries.ofPowerSeries ℤ ℂ F) i.val ^ e) =
          MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet (HahnSeries.ofPowerSeries ℤ ℂ F) i.val) P := by
        conv_rhs => rw [P.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [MvPolynomial.aeval_monomial]
        rfl
      rw [hsum_eq, hPval, mul_zero]
    have hQ0 : Q ≠ 0 := by
      have hex_m : ∃ m ∈ P.support, True := by
        by_contra h
        push Not at h
        apply hP0
        apply MvPolynomial.ext
        intro m
        have hns : m ∉ P.support := fun hm => h m hm
        exact MvPolynomial.notMem_support_iff.mp hns
      obtain ⟨m₀, hm₀, _⟩ := hex_m
      have ham₀ : a m₀ ≠ 0 := by
        intro h0
        have hc := hab m₀
        rw [h0, map_zero, zero_div] at hc
        exact (MvPolynomial.mem_support_iff.mp hm₀) (Subtype.ext hc)
      let c₀ : Polynomial ℂ := a m₀ * ∏ k ∈ P.support.erase m₀, b k
      have hc₀ : c₀ ≠ 0 :=
        mul_ne_zero ham₀ (Finset.prod_ne_zero_iff.mpr fun k hk => hb k)
      have hex_deg : ∃ d : ℕ, c₀.coeff d ≠ 0 := by
        by_contra h
        push Not at h
        apply hc₀
        ext d
        simpa using h d
      obtain ⟨d₀, hd₀⟩ := hex_deg
      intro hQ_zero
      let mon : ℕ →₀ ℕ := Finsupp.single 0 d₀ + m₀.mapDomain (·.val + 1)
      have hcoeff_mon : Q.coeff mon = c₀.coeff d₀ := by
        simp only [Q, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single m₀]
        · have hterm_coeff : ∀ (p : Polynomial ℂ) (m : Fin (r + 1) →₀ ℕ) (d : ℕ),
              ((Polynomial.aeval (MvPolynomial.X (R := ℂ) (0 : ℕ)) p) *
                MvPolynomial.monomial (m.mapDomain (fun j : Fin (r + 1) => j.val + 1)) (1 : ℂ)).coeff
                (Finsupp.single 0 d + m.mapDomain (fun j : Fin (r + 1) => j.val + 1)) = p.coeff d := by
            intro p m d
            induction p using Polynomial.induction_on' with
            | add p₁ p₂ h₁ h₂ =>
              rw [map_add (Polynomial.aeval (MvPolynomial.X (R := ℂ) (0 : ℕ))), add_mul,
                AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, h₁, h₂]
            | monomial k c =>
              rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, MvPolynomial.algebraMap_eq,
                MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
                MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
              by_cases hkd : k = d
              · subst hkd; simp
              · have hne : Finsupp.single (0 : ℕ) k ≠ Finsupp.single (0 : ℕ) d := by
                  intro h
                  have h0 := congrArg (fun f => f 0) h
                  simp at h0
                  exact hkd h0
                simp [hkd, hne]
          exact hterm_coeff c₀ m₀ d₀
        · intro m hm hmm₀
          have hzero : ∀ (p : Polynomial ℂ),
              ((Polynomial.aeval (MvPolynomial.X (R := ℂ) (0 : ℕ)) p) *
                MvPolynomial.monomial (m.mapDomain (fun j : Fin (r + 1) => j.val + 1)) (1 : ℂ)).coeff
                  mon = 0 := by
            intro p
            induction p using Polynomial.induction_on' with
            | add p₁ p₂ h₁ h₂ =>
              rw [map_add (Polynomial.aeval (MvPolynomial.X (R := ℂ) (0 : ℕ))), add_mul,
                AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero]
            | monomial k c =>
              rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
                MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
                MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
              have hne : Finsupp.single 0 k + m.mapDomain (fun j : Fin (r + 1) => j.val + 1) ≠ mon := by
                intro h
                apply hmm₀
                ext i
                have hi := congrArg (fun f => f (i.val + 1)) h
                have h0ne : (0 : ℕ) ≠ i.val + 1 := by omega
                have hinj : Function.Injective (fun j : Fin (r + 1) => j.val + 1) :=
                  fun j₁ j₂ h => Fin.ext (Nat.succ.inj h)
                simpa [mon, Finsupp.single_apply, h0ne,
                  Finsupp.mapDomain_apply_of_injective hinj] using hi
              simp [hne]
          exact hzero _
        · intro h; exact absurd hm₀ h
      rw [hQ_zero] at hcoeff_mon
      exact hd₀ (by simpa using hcoeff_mon.symm)
    have hQ_ps : MvPolynomial.aeval (PakPrimes.PrimeNome.seriesCoordinates F) Q = 0 := by
      apply hι_inj
      rw [map_zero, algHom_comp_aeval]
      exact hQ_eval
    exact hQ0 (hind.eq_zero_of_aeval_eq_zero Q hQ_ps)

/-- **VOA / Modular Prefactor Transfer Theorem (`voa_modular_prefactor_transfer`):**
If `χ = M * A` in `LaurentSeries ℂ`, where `M ≠ 0` is `D`-algebraic over `ℂ(q)` (e.g., any
modular form, quasi-modular form, or Dedekind eta-quotient prefactor) and `A` is
`D`-transcendental over `ℂ(q)` (e.g., an Appell–Lerch sum, mock theta function, or false theta
series), then for ANY family `S` of `D`-algebraic Laurent series (e.g., `{E₂, E₄, E₆, η, θ₂, θ₃, θ₄}`),
`χ` is `D`-transcendental over the entire modular differential field `ℂ(q)⟨S⟩` (with respect to
`θ = q d/dq`, and equivalently `d/dq`). -/
theorem voa_modular_prefactor_transfer
    {M A : LaurentSeries ℂ} (hM0 : M ≠ 0)
    (S : Set (LaurentSeries ℂ))
    (hM_alg : letI := laurentThetaDifferential; IsDAlgOver laurentRatFunc M)
    (hA_trans : letI := laurentThetaDifferential; IsDTransOver laurentRatFunc A)
    (hS_alg : ∀ s ∈ S, letI := laurentThetaDifferential; IsDAlgOver laurentRatFunc s) :
    letI := laurentThetaDifferential
    IsDTransOver (diffFieldAdjoin laurentRatFunc S) (M * A) := by
  let _ := complexConstDifferential
  let _ := laurentThetaDifferential
  have : DifferentialAlgebra ℂ (LaurentSeries ℂ) := complex_laurentTheta_diffAlg
  let _ : Differential laurentRatFunc :=
    diffClosedDifferential laurentRatFunc laurentRatFunc_isDiffClosed_theta
  have : DifferentialAlgebra laurentRatFunc (LaurentSeries ℂ) :=
    (diffClosedDifferentialAlgebra laurentRatFunc laurentRatFunc_isDiffClosed_theta).2
  have : CharZero laurentRatFunc :=
    charZero_of_injective_algebraMap (algebraMap ℂ laurentRatFunc).injective
  rw [dTrans_over_dAlg_extension_iff S hS_alg (M * A)]
  exact dTrans_dAlg_mul hA_trans hM_alg hM0

/-- Concrete closure laws on `PowerSeries ℂ` phrased directly on
`PakPrimes.PrimeNome.seriesCoordinates`. -/
theorem powerSeries_dTrans_add_dAlg {F T : PowerSeries ℂ}
    (hF : AlgebraicIndependent ℂ (PakPrimes.PrimeNome.seriesCoordinates F))
    (hT : ¬ AlgebraicIndependent ℂ (PakPrimes.PrimeNome.seriesCoordinates T)) :
    AlgebraicIndependent ℂ (PakPrimes.PrimeNome.seriesCoordinates (F + T)) := by
  let _ := complexConstDifferential
  let _ := laurentDerivDifferential
  have : DifferentialAlgebra ℂ (LaurentSeries ℂ) := complex_laurentDeriv_diffAlg
  let _ : Differential laurentRatFunc :=
    diffClosedDifferential laurentRatFunc laurentRatFunc_isDiffClosed_deriv
  have : DifferentialAlgebra laurentRatFunc (LaurentSeries ℂ) :=
    (diffClosedDifferentialAlgebra laurentRatFunc laurentRatFunc_isDiffClosed_deriv).2
  have : CharZero laurentRatFunc :=
    charZero_of_injective_algebraMap (algebraMap ℂ laurentRatFunc).injective
  rw [← powerSeries_isDTrans_iff_seriesCoordinates] at hF hT ⊢
  rw [map_add]
  have hTalg : IsDAlgOver laurentRatFunc (HahnSeries.ofPowerSeries ℤ ℂ T) := by
    by_contra h; exact hT h
  exact dTrans_add_dAlg hF hTalg

theorem powerSeries_dTrans_mul_dAlg {F T : PowerSeries ℂ} (hT0 : T ≠ 0)
    (hF : AlgebraicIndependent ℂ (PakPrimes.PrimeNome.seriesCoordinates F))
    (hT : ¬ AlgebraicIndependent ℂ (PakPrimes.PrimeNome.seriesCoordinates T)) :
    AlgebraicIndependent ℂ (PakPrimes.PrimeNome.seriesCoordinates (F * T)) := by
  let _ := complexConstDifferential
  let _ := laurentDerivDifferential
  have : DifferentialAlgebra ℂ (LaurentSeries ℂ) := complex_laurentDeriv_diffAlg
  let _ : Differential laurentRatFunc :=
    diffClosedDifferential laurentRatFunc laurentRatFunc_isDiffClosed_deriv
  have : DifferentialAlgebra laurentRatFunc (LaurentSeries ℂ) :=
    (diffClosedDifferentialAlgebra laurentRatFunc laurentRatFunc_isDiffClosed_deriv).2
  have : CharZero laurentRatFunc :=
    charZero_of_injective_algebraMap (algebraMap ℂ laurentRatFunc).injective
  rw [← powerSeries_isDTrans_iff_seriesCoordinates] at hF hT ⊢
  rw [map_mul]
  have hTalg : IsDAlgOver laurentRatFunc (HahnSeries.ofPowerSeries ℤ ℂ T) := by
    by_contra h; exact hT h
  have hTne : HahnSeries.ofPowerSeries ℤ ℂ T ≠ 0 :=
    fun h => hT0 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ) (by simpa using h))
  exact dTrans_mul_dAlg hF hTalg hTne

theorem powerSeries_dTrans_deriv_iff (F : PowerSeries ℂ) :
    AlgebraicIndependent ℂ (PakPrimes.PrimeNome.seriesCoordinates (PowerSeries.derivative F)) ↔
    AlgebraicIndependent ℂ (PakPrimes.PrimeNome.seriesCoordinates F) := by
  let _ := complexConstDifferential
  let _ := laurentDerivDifferential
  have : DifferentialAlgebra ℂ (LaurentSeries ℂ) := complex_laurentDeriv_diffAlg
  let _ : Differential laurentRatFunc :=
    diffClosedDifferential laurentRatFunc laurentRatFunc_isDiffClosed_deriv
  have : DifferentialAlgebra laurentRatFunc (LaurentSeries ℂ) :=
    (diffClosedDifferentialAlgebra laurentRatFunc laurentRatFunc_isDiffClosed_deriv).2
  have : CharZero laurentRatFunc :=
    charZero_of_injective_algebraMap (algebraMap ℂ laurentRatFunc).injective
  rw [← powerSeries_isDTrans_iff_seriesCoordinates, ← powerSeries_isDTrans_iff_seriesCoordinates,
    ofPowerSeries_derivative]
  exact dTrans_deriv_iff (K := laurentRatFunc) (HahnSeries.ofPowerSeries ℤ ℂ F)

theorem powerSeries_dTrans_theta_iff (F : PowerSeries ℂ) :
    AlgebraicIndependent ℂ
      (PakPrimes.PrimeNome.seriesCoordinates (PowerSeries.X * PowerSeries.derivative F)) ↔
    AlgebraicIndependent ℂ (PakPrimes.PrimeNome.seriesCoordinates F) := by
  let _ := complexConstDifferential
  let _ := laurentThetaDifferential
  have : DifferentialAlgebra ℂ (LaurentSeries ℂ) := complex_laurentTheta_diffAlg
  let _ : Differential laurentRatFunc :=
    diffClosedDifferential laurentRatFunc laurentRatFunc_isDiffClosed_theta
  have : DifferentialAlgebra laurentRatFunc (LaurentSeries ℂ) :=
    (diffClosedDifferentialAlgebra laurentRatFunc laurentRatFunc_isDiffClosed_theta).2
  have : CharZero laurentRatFunc :=
    charZero_of_injective_algebraMap (algebraMap ℂ laurentRatFunc).injective
  rw [← powerSeries_isDTrans_iff_seriesCoordinates, ← powerSeries_isDTrans_iff_seriesCoordinates]
  simp only [IsDTransOver, ← laurent_isDAlgOver_theta_iff_deriv]
  rw [ofPowerSeries_theta]
  exact dTrans_deriv_iff (K := laurentRatFunc) (HahnSeries.ofPowerSeries ℤ ℂ F)

theorem powerSeries_dTrans_logDeriv_iff {P G : PowerSeries ℂ} (hP0 : P ≠ 0)
    (hode : PowerSeries.X * PowerSeries.derivative P = G * P) :
    AlgebraicIndependent ℂ (PakPrimes.PrimeNome.seriesCoordinates G) ↔
    AlgebraicIndependent ℂ (PakPrimes.PrimeNome.seriesCoordinates P) := by
  let _ := complexConstDifferential
  let _ := laurentThetaDifferential
  have : DifferentialAlgebra ℂ (LaurentSeries ℂ) := complex_laurentTheta_diffAlg
  let _ : Differential laurentRatFunc :=
    diffClosedDifferential laurentRatFunc laurentRatFunc_isDiffClosed_theta
  have : DifferentialAlgebra laurentRatFunc (LaurentSeries ℂ) :=
    (diffClosedDifferentialAlgebra laurentRatFunc laurentRatFunc_isDiffClosed_theta).2
  have : CharZero laurentRatFunc :=
    charZero_of_injective_algebraMap (algebraMap ℂ laurentRatFunc).injective
  rw [← powerSeries_isDTrans_iff_seriesCoordinates, ← powerSeries_isDTrans_iff_seriesCoordinates]
  simp only [IsDTransOver, ← laurent_isDAlgOver_theta_iff_deriv]
  have hPne : HahnSeries.ofPowerSeries ℤ ℂ P ≠ 0 :=
    fun h => hP0 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ) (by simpa using h))
  have hG_eq : HahnSeries.ofPowerSeries ℤ ℂ G =
      (HahnSeries.ofPowerSeries ℤ ℂ P)′ / HahnSeries.ofPowerSeries ℤ ℂ P := by
    have h1 := congrArg (HahnSeries.ofPowerSeries ℤ ℂ) hode
    rw [ofPowerSeries_theta, map_mul] at h1
    exact (eq_div_of_mul_eq hPne h1.symm)
  rw [hG_eq]
  exact dTrans_logDeriv_iff (K := laurentRatFunc) hPne

end PowerAndLaurentSeries

/-! ### Part 2B: Real-Analytic Functions on `(U, ∞)` & Exact Thermodynamic Legendre / EOS Transfer -/

section LegendreEOSTransfer

/-- Rescaled differential `a • D` on a differential field `(L, D)`. Used to realize the change of
independent variable `d/dε = (ε′)⁻¹ d/dx` purely inside the differential field `L`. -/
@[instance_reducible]
def rescaledDifferential {L : Type*} [Field L] [Differential L] (a : L) : Differential L :=
  mkDifferential
    ({ toFun := fun y => a * y′
       map_zero' := by simp
       map_add' := fun y z => by rw [Derivation.map_add, mul_add] } : L →+ L)
    fun y z => by
      change a * (y * z)′ = y * (a * z′) + z * (a * y′)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring

lemma rescaledDifferential_apply {L : Type*} [Field L] [Differential L] (a y : L) :
    (rescaledDifferential a).deriv y = a * y′ :=
  mkDifferential_apply _ _ y

private lemma rescaled_diffAlg_complex {L : Type*} [Field L] [Algebra ℂ L] [Differential L]
    (hconst : ∀ c : ℂ, (algebraMap ℂ L c)′ = 0) (a : L) :
    @DifferentialAlgebra ℂ L _ _ _ complexConstDifferential (rescaledDifferential a) :=
  @DifferentialAlgebra.mk ℂ L _ _ _ complexConstDifferential (rescaledDifferential a) fun c => by
    rw [rescaledDifferential_apply, hconst c, mul_zero]
    change (0 : L) = algebraMap ℂ L (complexConstDifferential.deriv c)
    change (0 : L) = algebraMap ℂ L 0
    rw [map_zero]

private lemma rescaled_isDiffClosed_adjoin_self {L : Type*} [Field L] [Algebra ℂ L] [Differential L]
    (hconst : ∀ c : ℂ, (algebraMap ℂ L c)′ = 0) {e : L} (he : e′ ≠ 0) :
    @IsDiffClosed ℂ L _ _ _ (rescaledDifferential (e′)⁻¹)
      (IntermediateField.adjoin ℂ ({e} : Set L)) := by
  refine @isDiffClosed_adjoin ℂ L _ _ _ complexConstDifferential (rescaledDifferential (e′)⁻¹)
    (rescaled_diffAlg_complex hconst (e′)⁻¹) ({e} : Set L) ?_
  rintro y hy
  rw [Set.mem_singleton_iff] at hy
  rw [hy]
  show (rescaledDifferential (e′)⁻¹).deriv e ∈ IntermediateField.adjoin ℂ ({e} : Set L)
  rw [rescaledDifferential_apply, inv_mul_cancel₀ he]
  exact (IntermediateField.adjoin ℂ ({e} : Set L)).one_mem

/-- **Master Rescaled-Variable Transfer Theorem:**
In a char-0 differential field `(L, D)` containing a constant field `ℂ` (`D c = 0`) and a coordinate
`x` (`x′ = 1`), let `e ∈ L` satisfy `e′ ≠ 0` and let `δ := (e′)⁻¹ • D`. Let `K_x = ℂ(x)` and
`K_e = ℂ(e)`. If `P` is `δ`-algebraic over `K_e`, and `e′` lies in `K_e⟨P⟩_δ ⊔ K_x`, then `P` is
`D`-algebraic over `K_x`. -/
theorem isDAlgOver_of_rescaled_isDAlgOver {L : Type*} [Field L] [Algebra ℂ L] [Differential L]
    (hconst : ∀ c : ℂ, (algebraMap ℂ L c)′ = 0)
    {x P e : L} (hx : x′ = 1) (he : e′ ≠ 0)
    (hP_delta : @IsDAlgOver (IntermediateField.adjoin ℂ ({e} : Set L)) L _ _ _
      (rescaledDifferential (e′)⁻¹) P)
    (he'_mem : e′ ∈ (@diffFieldGen (IntermediateField.adjoin ℂ ({e} : Set L)) L _ _ _
        (rescaledDifferential (e′)⁻¹) P).restrictScalars ℂ ⊔
        IntermediateField.adjoin ℂ ({x} : Set L)) :
    IsDAlgOver (IntermediateField.adjoin ℂ ({x} : Set L)) P := by
  let K_x : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({x} : Set L)
  let K_e : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({e} : Set L)
  have hdiff_C : @DifferentialAlgebra ℂ L _ _ _ complexConstDifferential _ :=
    @DifferentialAlgebra.mk ℂ L _ _ _ complexConstDifferential _ fun c => by
      rw [hconst c]; change (0 : L) = algebraMap ℂ L 0; rw [map_zero]
  have hKx_closed : IsDiffClosed K_x := by
    refine @isDiffClosed_adjoin ℂ L _ _ _ complexConstDifferential _ hdiff_C ({x} : Set L) ?_
    rintro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy, hx]
    exact K_x.one_mem
  have hKe_trdeg : trdeg ℂ K_e ≤ 1 := by
    have h := trdeg_intermediateField_adjoin_le (K := ℂ) ({e} : Set L)
    simpa using h
  have hKx_trdeg : trdeg ℂ K_x ≤ 1 := by
    have h := trdeg_intermediateField_adjoin_le (K := ℂ) ({x} : Set L)
    simpa using h
  have hdiff_C_delta : @DifferentialAlgebra ℂ L _ _ _ complexConstDifferential
      (rescaledDifferential (e′)⁻¹) :=
    rescaled_diffAlg_complex hconst (e′)⁻¹
  have hKe_closed_delta : @IsDiffClosed ℂ L _ _ _ (rescaledDifferential (e′)⁻¹) K_e :=
    rescaled_isDiffClosed_adjoin_self hconst he
  have hDA_Ke : @DifferentialAlgebra K_e L _ _ _
      (@diffClosedDifferential ℂ L _ _ _ (rescaledDifferential (e′)⁻¹) K_e hKe_closed_delta)
      (rescaledDifferential (e′)⁻¹) :=
    (@diffClosedDifferentialAlgebra ℂ L _ _ _ complexConstDifferential (rescaledDifferential (e′)⁻¹)
      hdiff_C_delta K_e hKe_closed_delta).2
  have hCZ_Ke : CharZero K_e := charZero_of_injective_algebraMap (algebraMap ℂ K_e).injective
  let M_Ke : IntermediateField K_e L :=
    @diffFieldGen K_e L _ _ _ (rescaledDifferential (e′)⁻¹) P
  let M_C : IntermediateField ℂ L := M_Ke.restrictScalars ℂ
  have hM_trdeg : trdeg ℂ M_C < ℵ₀ := by
    have htr_rel : trdeg K_e M_Ke < ℵ₀ :=
      (@isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 K_e L _ _ hCZ_Ke _
        (@diffClosedDifferential ℂ L _ _ _ (rescaledDifferential (e′)⁻¹) K_e hKe_closed_delta)
        (rescaledDifferential (e′)⁻¹) hDA_Ke P).mp hP_delta
    have hKe_le : K_e ≤ M_C := fun y hy => M_Ke.algebraMap_mem ⟨y, hy⟩
    let _ : Algebra K_e M_C := (IntermediateField.inclusion hKe_le).toRingHom.toAlgebra
    have : IsScalarTower ℂ K_e M_C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [← trdeg_add_eq ℂ (↥K_e) (A := ↥M_C)]
    exact Cardinal.add_lt_aleph0 (hKe_trdeg.trans_lt (by simp)) htr_rel
  let E_C : IntermediateField ℂ L := M_C ⊔ K_x
  have hE_trdeg_C : trdeg ℂ E_C < ℵ₀ :=
    trdeg_sup_lt_aleph0 hM_trdeg (hKx_trdeg.trans_lt (by simp))
  have hM_closed_delta : @IsDiffClosed K_e L _ _ _ (rescaledDifferential (e′)⁻¹) M_Ke :=
    @isDiffClosed_diffFieldGen K_e L _ _ _
      (@diffClosedDifferential ℂ L _ _ _ (rescaledDifferential (e′)⁻¹) K_e hKe_closed_delta)
      (rescaledDifferential (e′)⁻¹) hDA_Ke P
  have hE_closed_C : IsDiffClosed E_C := by
    have heq : E_C = IntermediateField.adjoin ℂ ((M_C : Set L) ∪ (K_x : Set L)) := by
      rw [IntermediateField.adjoin_union, IntermediateField.adjoin_self, IntermediateField.adjoin_self]
    rw [heq]
    refine @isDiffClosed_adjoin ℂ L _ _ _ complexConstDifferential _ hdiff_C _ ?_
    rintro y (hy | hy)
    · rw [← heq]
      have hdy : (rescaledDifferential (e′)⁻¹).deriv y ∈ M_C := hM_closed_delta y hy
      have hy'_eq : y′ = e′ * (rescaledDifferential (e′)⁻¹).deriv y := by
        rw [rescaledDifferential_apply, ← mul_assoc, mul_inv_cancel₀ he, one_mul]
      rw [hy'_eq]
      exact E_C.mul_mem he'_mem ((le_sup_left : M_C ≤ E_C) hdy)
    · rw [← heq]
      exact (le_sup_right : K_x ≤ E_C) (hKx_closed y hy)
  let E_Kx : IntermediateField K_x L := {
    carrier := (E_C : Set L)
    zero_mem' := E_C.zero_mem
    one_mem' := E_C.one_mem
    add_mem' := fun hx hy => E_C.add_mem hx hy
    mul_mem' := fun hx hy => E_C.mul_mem hx hy
    inv_mem' := fun _ hx => E_C.inv_mem hx
    algebraMap_mem' := fun ⟨z, hz⟩ => (le_sup_right : K_x ≤ E_C) hz
  }
  have hE_Kx_trdeg : trdeg K_x E_Kx < ℵ₀ := by
    let _ : Algebra K_x E_C :=
      (IntermediateField.inclusion (le_sup_right : K_x ≤ E_C)).toRingHom.toAlgebra
    have : IsScalarTower ℂ K_x E_C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hadd := trdeg_add_eq ℂ (↥K_x) (A := ↥E_C)
    have hle : trdeg K_x E_C ≤ trdeg ℂ E_C := by
      rw [← hadd]
      exact le_add_self
    exact hle.trans_lt hE_trdeg_C
  have hP_mem : P ∈ E_Kx :=
    (le_sup_left : M_C ≤ E_C) (@mem_diffFieldGen K_e L _ _ _ (rescaledDifferential (e′)⁻¹) P)
  exact isDAlgOver_of_mem_diffClosed_trdeg_lt_aleph0 (K := K_x) hE_closed_C hE_Kx_trdeg hP_mem

/-- **Exact Thermodynamic Legendre-Transform EOS Transfer (Temperature Variable `ε = T P' - P`):**
If pressure `P` is `D`-transcendental over `ℂ(T)` and energy density `ε = T P' - P` has nonzero
heat capacity `ε' ≠ 0`, then `P` is `δ`-transcendental over `ℂ(ε)` (for `δ = (ε')⁻¹ d/dT = d/dε`). -/
theorem dTrans_eos_of_pressure_dTrans_temp {L : Type*} [Field L] [Algebra ℂ L] [Differential L]
    (hconst : ∀ c : ℂ, (algebraMap ℂ L c)′ = 0)
    {x P e : L} (hx : x′ = 1) (he_eq : e = x * P′ - P) (he' : e′ ≠ 0)
    (hP_trans : IsDTransOver (IntermediateField.adjoin ℂ ({x} : Set L)) P) :
    @IsDTransOver (IntermediateField.adjoin ℂ ({e} : Set L)) L _ _ _
      (rescaledDifferential (e′)⁻¹) P := by
  intro hP_delta
  apply hP_trans
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, map_zero] at hx; exact zero_ne_one hx
  have hP'0 : P′ ≠ 0 := by
    intro h0
    apply hP_trans
    refine ⟨1, MvPolynomial.X 1, ?_, ?_⟩
    · intro h
      have hc := congrArg (fun Q => Q.coeff (Finsupp.single (1 : Fin 2) 1)) h
      simp [MvPolynomial.coeff_X] at hc
    · simp [h0]
  let g₁ : L := (e′)⁻¹ * P′
  have hg₁_ne : g₁ ≠ 0 := mul_ne_zero (inv_ne_zero he') hP'0
  have he'_formula : e′ = (e + P) / (x * g₁) := by
    apply eq_div_of_mul_eq (mul_ne_zero hx0 hg₁_ne)
    have hcancel : e′ * (x * g₁) = x * P′ := by
      simp only [g₁]
      rw [← mul_assoc, mul_comm e′ x, mul_assoc, mul_inv_cancel_left₀ he']
    rw [hcancel, he_eq]
    ring
  let K_e : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({e} : Set L)
  let M_C := (@diffFieldGen K_e L _ _ _ (rescaledDifferential (e′)⁻¹) P).restrictScalars ℂ
  let K_x := IntermediateField.adjoin ℂ ({x} : Set L)
  let E_C := M_C ⊔ K_x
  have he'_mem : e′ ∈ E_C := by
    have heM : e ∈ M_C :=
      (@diffFieldGen K_e L _ _ _ (rescaledDifferential (e′)⁻¹) P).algebraMap_mem
        ⟨e, IntermediateField.subset_adjoin ℂ _ rfl⟩
    have hPM : P ∈ M_C := @mem_diffFieldGen K_e L _ _ _ (rescaledDifferential (e′)⁻¹) P
    have hg₁M : g₁ ∈ M_C := by
      have h1 : @diffJet L _ (rescaledDifferential (e′)⁻¹) P 1 ∈ M_C :=
        @mem_diffFieldGen_jet K_e L _ _ _ (rescaledDifferential (e′)⁻¹) P 1
      have h2 : @diffJet L _ (rescaledDifferential (e′)⁻¹) P 1 = g₁ :=
        (@diffJet_succ L _ (rescaledDifferential (e′)⁻¹) P 0).trans (rescaledDifferential_apply (e′)⁻¹ P)
      rwa [h2] at h1
    have hxK : x ∈ K_x := IntermediateField.subset_adjoin ℂ _ rfl
    rw [he'_formula]
    exact E_C.div_mem
      (E_C.add_mem ((le_sup_left : M_C ≤ E_C) heM) ((le_sup_left : M_C ≤ E_C) hPM))
      (E_C.mul_mem ((le_sup_right : K_x ≤ E_C) hxK) ((le_sup_left : M_C ≤ E_C) hg₁M))
  exact isDAlgOver_of_rescaled_isDAlgOver hconst hx he' hP_delta he'_mem

/-- **Exact Sound-Speed Squared Transfer (`c_s² = dP/dε`, Temperature Variable):** -/
theorem dTrans_soundSpeed_of_pressure_dTrans_temp {L : Type*} [Field L] [Algebra ℂ L]
    [Differential L]
    (hconst : ∀ c : ℂ, (algebraMap ℂ L c)′ = 0)
    {x P e : L} (hx : x′ = 1) (he_eq : e = x * P′ - P) (he' : e′ ≠ 0)
    (hP_trans : IsDTransOver (IntermediateField.adjoin ℂ ({x} : Set L)) P) :
    @IsDTransOver (IntermediateField.adjoin ℂ ({e} : Set L)) L _ _ _
      (rescaledDifferential (e′)⁻¹) ((e′)⁻¹ * P′) := by
  have hP_eos := dTrans_eos_of_pressure_dTrans_temp hconst hx he_eq he' hP_trans
  let K_e : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({e} : Set L)
  have hdiff_C : @DifferentialAlgebra ℂ L _ _ _ complexConstDifferential
      (rescaledDifferential (e′)⁻¹) :=
    rescaled_diffAlg_complex hconst (e′)⁻¹
  have hKe_closed : @IsDiffClosed ℂ L _ _ _ (rescaledDifferential (e′)⁻¹) K_e :=
    rescaled_isDiffClosed_adjoin_self hconst he'
  have hDA_Ke : @DifferentialAlgebra K_e L _ _ _
      (@diffClosedDifferential ℂ L _ _ _ (rescaledDifferential (e′)⁻¹) K_e hKe_closed)
      (rescaledDifferential (e′)⁻¹) :=
    (@diffClosedDifferentialAlgebra ℂ L _ _ _ complexConstDifferential
      (rescaledDifferential (e′)⁻¹) hdiff_C K_e hKe_closed).2
  have hCZ_Ke : CharZero K_e := charZero_of_injective_algebraMap (algebraMap ℂ K_e).injective
  have h := (@dTrans_deriv_iff K_e L _ _ hCZ_Ke _
    (@diffClosedDifferential ℂ L _ _ _ (rescaledDifferential (e′)⁻¹) K_e hKe_closed)
    (rescaledDifferential (e′)⁻¹) hDA_Ke P).mpr hP_eos
  rwa [rescaledDifferential_apply] at h

/-- **Exact Thermodynamic Legendre-Transform EOS Transfer (Inverse-Temperature Variable `ε = -P'`):** -/
theorem dTrans_eos_of_pressure_dTrans_beta {L : Type*} [Field L] [Algebra ℂ L] [Differential L]
    (hconst : ∀ c : ℂ, (algebraMap ℂ L c)′ = 0)
    {x P e : L} (hx : x′ = 1) (he_eq : e = -P′) (he' : e′ ≠ 0)
    (hP_trans : IsDTransOver (IntermediateField.adjoin ℂ ({x} : Set L)) P) :
    @IsDTransOver (IntermediateField.adjoin ℂ ({e} : Set L)) L _ _ _
      (rescaledDifferential (e′)⁻¹) P := by
  intro hP_delta
  apply hP_trans
  have he0 : e ≠ 0 := by
    intro h0; rw [h0, map_zero] at he'; exact he' rfl
  let g₁ : L := (e′)⁻¹ * P′
  have hg₁_eq : g₁ = -((e′)⁻¹ * e) := by
    simp only [g₁, he_eq]; ring
  have hg₁_ne : g₁ ≠ 0 := by
    rw [hg₁_eq]; exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero he') he0)
  have he'_formula : e′ = -e / g₁ := by
    apply eq_div_of_mul_eq hg₁_ne
    rw [hg₁_eq, mul_neg, ← mul_assoc, mul_inv_cancel₀ he', one_mul]
  let K_e : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({e} : Set L)
  let M_C := (@diffFieldGen K_e L _ _ _ (rescaledDifferential (e′)⁻¹) P).restrictScalars ℂ
  let K_x := IntermediateField.adjoin ℂ ({x} : Set L)
  let E_C := M_C ⊔ K_x
  have he'_mem : e′ ∈ E_C := by
    have heM : e ∈ M_C :=
      (@diffFieldGen K_e L _ _ _ (rescaledDifferential (e′)⁻¹) P).algebraMap_mem
        ⟨e, IntermediateField.subset_adjoin ℂ _ rfl⟩
    have hg₁M : g₁ ∈ M_C := by
      have h1 : @diffJet L _ (rescaledDifferential (e′)⁻¹) P 1 ∈ M_C :=
        @mem_diffFieldGen_jet K_e L _ _ _ (rescaledDifferential (e′)⁻¹) P 1
      have h2 : @diffJet L _ (rescaledDifferential (e′)⁻¹) P 1 = g₁ :=
        (@diffJet_succ L _ (rescaledDifferential (e′)⁻¹) P 0).trans (rescaledDifferential_apply (e′)⁻¹ P)
      rwa [h2] at h1
    rw [he'_formula]
    exact (le_sup_left : M_C ≤ E_C) (M_C.div_mem (M_C.neg_mem heM) hg₁M)
  exact isDAlgOver_of_rescaled_isDAlgOver hconst hx he' hP_delta he'_mem

/-- **Exact Sound-Speed Squared Transfer (`c_s² = dP/dε`, Inverse-Temperature Variable):** -/
theorem dTrans_soundSpeed_of_pressure_dTrans_beta {L : Type*} [Field L] [Algebra ℂ L]
    [Differential L]
    (hconst : ∀ c : ℂ, (algebraMap ℂ L c)′ = 0)
    {x P e : L} (hx : x′ = 1) (he_eq : e = -P′) (he' : e′ ≠ 0)
    (hP_trans : IsDTransOver (IntermediateField.adjoin ℂ ({x} : Set L)) P) :
    @IsDTransOver (IntermediateField.adjoin ℂ ({e} : Set L)) L _ _ _
      (rescaledDifferential (e′)⁻¹) ((e′)⁻¹ * P′) := by
  have hP_eos := dTrans_eos_of_pressure_dTrans_beta hconst hx he_eq he' hP_trans
  let K_e : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({e} : Set L)
  have hdiff_C : @DifferentialAlgebra ℂ L _ _ _ complexConstDifferential
      (rescaledDifferential (e′)⁻¹) :=
    rescaled_diffAlg_complex hconst (e′)⁻¹
  have hKe_closed : @IsDiffClosed ℂ L _ _ _ (rescaledDifferential (e′)⁻¹) K_e :=
    rescaled_isDiffClosed_adjoin_self hconst he'
  have hDA_Ke : @DifferentialAlgebra K_e L _ _ _
      (@diffClosedDifferential ℂ L _ _ _ (rescaledDifferential (e′)⁻¹) K_e hKe_closed)
      (rescaledDifferential (e′)⁻¹) :=
    (@diffClosedDifferentialAlgebra ℂ L _ _ _ complexConstDifferential
      (rescaledDifferential (e′)⁻¹) hdiff_C K_e hKe_closed).2
  have hCZ_Ke : CharZero K_e := charZero_of_injective_algebraMap (algebraMap ℂ K_e).injective
  have h := (@dTrans_deriv_iff K_e L _ _ hCZ_Ke _
    (@diffClosedDifferential ℂ L _ _ _ (rescaledDifferential (e′)⁻¹) K_e hKe_closed)
    (rescaledDifferential (e′)⁻¹) hDA_Ke P).mpr hP_eos
  rwa [rescaledDifferential_apply] at h

/-! ### Concrete Differential Field of Real-Analytic / Meromorphic Functions on `(U, ∞)` -/

/-- The `ℂ`-subalgebra of functions `Set.Ioi U → ℂ` that extend to real-analytic functions on the
open ray `(U, ∞)`. -/
@[expose] def rayAnalyticSubalgebra (U : ℝ) : Subalgebra ℂ (Set.Ioi U → ℂ) where
  carrier := {g | ∃ f : ℝ → ℂ, AnalyticOnNhd ℝ f (Set.Ioi U) ∧ ∀ x : Set.Ioi U, f x.1 = g x}
  zero_mem' := ⟨fun _ => 0, analyticOnNhd_const, fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1, analyticOnNhd_const, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨fa, hfa, ha⟩ ⟨fb, hfb, hb⟩
    exact ⟨fun t => fa t + fb t, hfa.add hfb, fun x => by simp [ha x, hb x]⟩
  mul_mem' := by
    rintro _ _ ⟨fa, hfa, ha⟩ ⟨fb, hfb, hb⟩
    exact ⟨fun t => fa t * fb t, hfa.mul hfb, fun x => by simp [ha x, hb x]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, analyticOnNhd_const, fun _ => rfl⟩

/-- Ring of complex-valued real-analytic functions on the open ray `(U, ∞)`. -/
abbrev RayAnalytic (U : ℝ) := rayAnalyticSubalgebra U

namespace RayAnalytic

variable {U : ℝ}

/-- Construct an element of `RayAnalytic U` from a function analytic on `(U, ∞)`. -/
@[expose] def ofAnalytic (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioi U)) : RayAnalytic U :=
  ⟨fun x => f x.1, f, hf, fun _ => rfl⟩

@[simp] lemma ofAnalytic_apply (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioi U)) (x : Set.Ioi U) :
    (ofAnalytic f hf).1 x = f x.1 := rfl

lemma ext_val {a b : RayAnalytic U} (h : ∀ x : Set.Ioi U, a.1 x = b.1 x) : a = b :=
  Subtype.ext (funext h)

instance : Nontrivial (RayAnalytic U) :=
  ⟨⟨0, 1, fun h => by
    have hgt : U < U + 1 := by linarith
    have hv := congrArg (fun a : RayAnalytic U => a.1 ⟨U + 1, hgt⟩) h
    simp at hv⟩⟩

/-- By the real-analytic identity theorem on the connected ray `(U, ∞)`, `RayAnalytic U` is an
integral domain. -/
instance : NoZeroDivisors (RayAnalytic U) :=
  ⟨fun {a b} hab => by
    obtain ⟨fa, hfa, hfa_val⟩ := a.2
    obtain ⟨fb, hfb, hfb_val⟩ := b.2
    have hmul : ∀ x ∈ Set.Ioi U, fa x * fb x = 0 := by
      intro x hx
      rw [hfa_val ⟨x, hx⟩, hfb_val ⟨x, hx⟩]
      exact congrArg (fun u : RayAnalytic U => u.1 ⟨x, hx⟩) hab
    rcases hfa.eq_zero_or_eq_zero_of_mul_eq_zero hfb hmul isPreconnected_Ioi with ha0 | hb0
    · left; exact ext_val fun ⟨x, hx⟩ => by rw [← hfa_val ⟨x, hx⟩, ha0 x hx]; rfl
    · right; exact ext_val fun ⟨x, hx⟩ => by rw [← hfb_val ⟨x, hx⟩, hb0 x hx]; rfl⟩

instance : IsDomain (RayAnalytic U) := NoZeroDivisors.to_isDomain _

instance : CharZero (RayAnalytic U) :=
  charZero_of_injective_algebraMap (R := ℂ) fun c₁ c₂ h => by
    have hgt : U < U + 1 := by linarith
    have hv := congrArg (fun a : RayAnalytic U => a.1 ⟨U + 1, hgt⟩) h
    simpa using hv

/-- Derivation `d/du` on `RayAnalytic U`. -/
def rayDerivFun (a : RayAnalytic U) : RayAnalytic U :=
  ofAnalytic (deriv (Classical.choose a.2)) ((Classical.choose_spec a.2).1.deriv)

lemma rayDerivFun_ofAnalytic (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioi U)) :
    rayDerivFun (ofAnalytic f hf) = ofAnalytic (deriv f) hf.deriv := by
  apply ext_val
  rintro ⟨x, hx⟩
  simp only [rayDerivFun, ofAnalytic_apply]
  let g := Classical.choose (ofAnalytic f hf).2
  have hg_val := (Classical.choose_spec (ofAnalytic f hf).2).2
  have heq : g =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact hg_val ⟨y, hy⟩
  exact heq.deriv_eq

private def rayDerivAddHom : RayAnalytic U →+ RayAnalytic U where
  toFun := rayDerivFun
  map_zero' := by
    have h0 : (0 : RayAnalytic U) = ofAnalytic (fun _ => 0) analyticOnNhd_const := rfl
    rw [h0, rayDerivFun_ofAnalytic]
    exact ext_val fun ⟨x, _⟩ => by simp
  map_add' := fun a b => by
    obtain ⟨fa, hfa, hfa_val⟩ := a.2
    obtain ⟨fb, hfb, hfb_val⟩ := b.2
    have ha : a = ofAnalytic fa hfa := ext_val fun x => (hfa_val x).symm
    have hb : b = ofAnalytic fb hfb := ext_val fun x => (hfb_val x).symm
    have hab : a + b = ofAnalytic (fun t => fa t + fb t) (hfa.add hfb) :=
      ext_val fun x => by change a.1 x + b.1 x = fa x.1 + fb x.1; rw [hfa_val x, hfb_val x]
    rw [hab, ha, hb, rayDerivFun_ofAnalytic, rayDerivFun_ofAnalytic, rayDerivFun_ofAnalytic]
    refine ext_val fun ⟨x, hx⟩ => ?_
    change deriv (fun t => fa t + fb t) x = deriv fa x + deriv fb x
    exact deriv_add (hfa x hx).differentiableAt (hfb x hx).differentiableAt

/-- Canonical `Differential` structure `d/du` on `RayAnalytic U`. -/
@[instance_reducible]
def instDifferential : Differential (RayAnalytic U) :=
  mkDifferential rayDerivAddHom fun a b => by
    change rayDerivFun (a * b) = a * rayDerivFun b + b * rayDerivFun a
    obtain ⟨fa, hfa, hfa_val⟩ := a.2
    obtain ⟨fb, hfb, hfb_val⟩ := b.2
    have ha : a = ofAnalytic fa hfa := ext_val fun x => (hfa_val x).symm
    have hb : b = ofAnalytic fb hfb := ext_val fun x => (hfb_val x).symm
    have hab : a * b = ofAnalytic (fun t => fa t * fb t) (hfa.mul hfb) :=
      ext_val fun x => by change a.1 x * b.1 x = fa x.1 * fb x.1; rw [hfa_val x, hfb_val x]
    rw [hab, ha, hb, rayDerivFun_ofAnalytic, rayDerivFun_ofAnalytic, rayDerivFun_ofAnalytic]
    refine ext_val fun ⟨x, hx⟩ => ?_
    change deriv (fun t => fa t * fb t) x = fa x * deriv fb x + fb x * deriv fa x
    rw [deriv_fun_mul (hfa x hx).differentiableAt (hfb x hx).differentiableAt]
    ring

lemma deriv_ofAnalytic (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioi U)) :
    letI := instDifferential (U := U)
    (ofAnalytic f hf)′ = ofAnalytic (deriv f) hf.deriv :=
  (mkDifferential_apply rayDerivAddHom _ _).trans (rayDerivFun_ofAnalytic f hf)

lemma analyticOnNhd_iteratedDeriv (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioi U)) (n : ℕ) :
    AnalyticOnNhd ℝ (iteratedDeriv n f) (Set.Ioi U) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

lemma diffJet_ofAnalytic (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioi U)) (n : ℕ) :
    letI := instDifferential (U := U)
    diffJet (ofAnalytic f hf) n =
      ofAnalytic (iteratedDeriv n f) (analyticOnNhd_iteratedDeriv f hf n) := by
  let _ := instDifferential (U := U)
  induction n with
  | zero => exact ext_val fun ⟨x, _⟩ => by simp
  | succ n ih =>
    rw [diffJet_succ, ih, deriv_ofAnalytic]
    exact ext_val fun ⟨x, _⟩ => by simp [iteratedDeriv_succ]

lemma deriv_algebraMap (c : ℂ) :
    letI := instDifferential (U := U)
    (algebraMap ℂ (RayAnalytic U) c)′ = 0 := by
  let _ := instDifferential (U := U)
  have hc : algebraMap ℂ (RayAnalytic U) c = ofAnalytic (fun _ => c) analyticOnNhd_const := rfl
  rw [hc, deriv_ofAnalytic]
  exact ext_val fun ⟨x, _⟩ => by simp

lemma analyticOnNhd_ofReal (U : ℝ) : AnalyticOnNhd ℝ (fun x : ℝ => (x : ℂ)) (Set.Ioi U) :=
  fun x _ => Complex.ofRealCLM.analyticAt x

/-- The identity coordinate `u ↦ (u : ℂ)` inside `RayAnalytic U`. -/
@[expose] def coord (U : ℝ) : RayAnalytic U :=
  ofAnalytic (fun x : ℝ => (x : ℂ)) (analyticOnNhd_ofReal U)

lemma deriv_coord (U : ℝ) :
    letI := instDifferential (U := U)
    (coord U)′ = 1 := by
  let _ := instDifferential (U := U)
  rw [coord, deriv_ofAnalytic]
  refine ext_val fun ⟨x, _⟩ => ?_
  change deriv (fun t : ℝ => (t : ℂ)) x = 1
  exact (Complex.ofRealCLM.hasDerivAt (x := x)).deriv

end RayAnalytic

/-- The char-0 differential field of meromorphic quotients of real-analytic functions on `(U, ∞)`. -/
abbrev RayMero (U : ℝ) := FractionRing (RayAnalytic U)

/-- Canonical `Differential` structure `d/du` on `RayMero U`. -/
@[instance_reducible]
def rayMeroDifferential (U : ℝ) : Differential (RayMero U) :=
  letI := RayAnalytic.instDifferential (U := U)
  fracFieldDifferential (RayAnalytic U) (RayMero U)

lemma rayMero_deriv_algebraMap_complex (U : ℝ) (c : ℂ) :
    letI := rayMeroDifferential U
    (algebraMap ℂ (RayMero U) c)′ = 0 := by
  let _ := RayAnalytic.instDifferential (U := U)
  let _ := rayMeroDifferential U
  have hDA : DifferentialAlgebra (RayAnalytic U) (RayMero U) :=
    fracFieldDifferentialAlgebra (RayAnalytic U) (RayMero U)
  rw [IsScalarTower.algebraMap_apply ℂ (RayAnalytic U) (RayMero U),
    DifferentialAlgebra.deriv_algebraMap, RayAnalytic.deriv_algebraMap, RingHom.map_zero]

/-- Coordinate `u` inside `RayMero U`. -/
@[expose] def rayMeroCoord (U : ℝ) : RayMero U :=
  algebraMap (RayAnalytic U) (RayMero U) (RayAnalytic.coord U)

lemma rayMeroCoord_deriv (U : ℝ) :
    letI := rayMeroDifferential U
    (rayMeroCoord U)′ = 1 := by
  let _ := RayAnalytic.instDifferential (U := U)
  let _ := rayMeroDifferential U
  have hDA : DifferentialAlgebra (RayAnalytic U) (RayMero U) :=
    fracFieldDifferentialAlgebra (RayAnalytic U) (RayMero U)
  rw [rayMeroCoord, DifferentialAlgebra.deriv_algebraMap, RayAnalytic.deriv_coord, RingHom.map_one]

/-- Rational function subfield `ℂ(u)` inside `RayMero U`. -/
@[expose] def rayRatFunc (U : ℝ) : IntermediateField ℂ (RayMero U) :=
  IntermediateField.adjoin ℂ ({rayMeroCoord U} : Set (RayMero U))

/-- **Constant Field Theorem (`rayMero_deriv_eq_zero_iff`):**
The constant subfield `{z : RayMero U | z′ = 0}` is exactly `ℂ`. -/
theorem rayMero_deriv_eq_zero_iff (U : ℝ) (z : RayMero U) :
    (letI := rayMeroDifferential U; z′ = 0) ↔ ∃ c : ℂ, z = algebraMap ℂ (RayMero U) c := by
  let _ := RayAnalytic.instDifferential (U := U)
  let _ := rayMeroDifferential U
  have hDA : DifferentialAlgebra (RayAnalytic U) (RayMero U) :=
    fracFieldDifferentialAlgebra (RayAnalytic U) (RayMero U)
  constructor
  · intro hz
    obtain ⟨a, b, hb_mem, rfl⟩ := IsFractionRing.div_surjective (A := RayAnalytic U) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
    have hinj : Function.Injective (algebraMap (RayAnalytic U) (RayMero U)) :=
      IsFractionRing.injective (RayAnalytic U) (RayMero U)
    have hkb0 : algebraMap (RayAnalytic U) (RayMero U) b ≠ 0 :=
      fun h => hb0 (hinj (h.trans (RingHom.map_zero _).symm))
    rw [deriv_div_eq, DifferentialAlgebra.deriv_algebraMap, DifferentialAlgebra.deriv_algebraMap,
      div_eq_zero_iff] at hz
    rcases hz with hnum | hden
    · have hnumR : b * a′ - a * b′ = 0 :=
        hinj (by rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_mul, RingHom.map_zero]; exact hnum)
      obtain ⟨fa, hfa, hfa_val⟩ := a.2
      obtain ⟨fb, hfb, hfb_val⟩ := b.2
      have hex_x0 : ∃ x₀ : Set.Ioi U, fb x₀.1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hb0
        exact RayAnalytic.ext_val fun x => by rw [← hfb_val x, h x]; rfl
      obtain ⟨⟨x₀, hx₀⟩, hfbx₀⟩ := hex_x0
      have hnhds : {x : ℝ | U < x ∧ fb x ≠ 0} ∈ 𝓝 x₀ := by
        have hcont : ContinuousAt fb x₀ := (hfb x₀ hx₀).continuousAt
        filter_upwards [isOpen_Ioi.mem_nhds hx₀, hcont.eventually_ne hfbx₀] with y hy1 hy2
        exact ⟨hy1, hy2⟩
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      let I : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ)
      have hI_sub : I ⊆ {x : ℝ | U < x ∧ fb x ≠ 0} := fun x hx =>
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
      have hderiv_zero : ∀ x ∈ I, deriv (fun t => fa t / fb t) x = 0 := by
        intro x hxI
        have ⟨hxU, hfbx⟩ := hI_sub hxI
        have hda := (hfa x hxU).differentiableAt
        have hdb := (hfb x hxU).differentiableAt
        rw [deriv_fun_div hda hdb hfbx]
        have ha_eq : a = RayAnalytic.ofAnalytic fa hfa :=
          RayAnalytic.ext_val fun y => (hfa_val y).symm
        have hb_eq : b = RayAnalytic.ofAnalytic fb hfb :=
          RayAnalytic.ext_val fun y => (hfb_val y).symm
        have hrel := congrArg (fun u : RayAnalytic U => u.1 ⟨x, hxU⟩) hnumR
        rw [ha_eq, hb_eq, RayAnalytic.deriv_ofAnalytic, RayAnalytic.deriv_ofAnalytic] at hrel
        change fb x * deriv fa x - fa x * deriv fb x = 0 at hrel
        have hnum0 : deriv fa x * fb x - fa x * deriv fb x = 0 := by linear_combination hrel
        rw [hnum0, zero_div]
      have hdiff_I : DifferentiableOn ℝ (fun t => fa t / fb t) I := fun x hxI => by
        have ⟨hxU, hfbx⟩ := hI_sub hxI
        exact ((hfa x hxU).differentiableAt.div (hfb x hxU).differentiableAt hfbx).differentiableWithinAt
      have hx₀I : x₀ ∈ I := ⟨by linarith, by linarith⟩
      let c : ℂ := fa x₀ / fb x₀
      have hconst_I : ∀ x ∈ I, fa x - c * fb x = 0 := by
        intro x hxI
        have hce : fa x / fb x = c :=
          isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_I hderiv_zero hxI hx₀I
        have hfbx : fb x ≠ 0 := (hI_sub hxI).2
        rw [div_eq_iff hfbx] at hce
        exact sub_eq_zero.mpr hce
      have hdiff_an : AnalyticOnNhd ℝ (fun t => fa t - c * fb t) (Set.Ioi U) :=
        hfa.sub (analyticOnNhd_const.mul hfb)
      have hev_zero : (fun t => fa t - c * fb t) =ᶠ[𝓝 x₀] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hx₀I] with x hxI
        exact hconst_I x hxI
      have hzero_all : ∀ x ∈ Set.Ioi U, fa x - c * fb x = 0 :=
        hdiff_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi hx₀ hev_zero
      have hab_eq : a = c • b := by
        refine RayAnalytic.ext_val fun ⟨x, hx⟩ => ?_
        change a.1 ⟨x, hx⟩ = c * b.1 ⟨x, hx⟩
        rw [← hfa_val ⟨x, hx⟩, ← hfb_val ⟨x, hx⟩]
        exact sub_eq_zero.mp (hzero_all x hx)
      refine ⟨c, ?_⟩
      rw [hab_eq, Algebra.smul_def, RingHom.map_mul, mul_div_cancel_right₀ _ hkb0]
      exact (IsScalarTower.algebraMap_apply ℂ (RayAnalytic U) (RayMero U) c).symm
    · exact absurd (eq_zero_of_pow_eq_zero hden) hkb0
  · rintro ⟨c, rfl⟩
    exact rayMero_deriv_algebraMap_complex U c

/-- Concrete specification: `f : ℝ → ℂ` satisfies a nonzero polynomial ADE over `ℂ[x]` on a set `S ⊆ ℝ`. -/
@[expose] def SatisfiesAnalyticADEOn (S : Set ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ (r : ℕ) (P : MvPolynomial (Fin (r + 1)) (Polynomial ℂ)),
    P ≠ 0 ∧ ∀ x ∈ S,
      MvPolynomial.eval₂ (Polynomial.aeval (x : ℂ)).toRingHom
        (fun i : Fin (r + 1) => iteratedDeriv i.val f x) P = 0

/-- Embed an analytic function `f` on `(U, ∞)` into `RayMero U`. -/
@[expose] def toRayMero (U : ℝ) (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioi U)) : RayMero U :=
  algebraMap (RayAnalytic U) (RayMero U) (RayAnalytic.ofAnalytic f hf)

/-- `rayMeroCoord U` is transcendental over `ℂ` (an analytic polynomial vanishing on `(U, ∞)` is zero). -/
lemma rayMeroCoord_transcendental (U : ℝ) :
    Function.Injective (Polynomial.aeval (rayMeroCoord U) : Polynomial ℂ →ₐ[ℂ] RayMero U) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hinj : Function.Injective (algebraMap (RayAnalytic U) (RayMero U)) :=
    IsFractionRing.injective (RayAnalytic U) (RayMero U)
  have hpR : Polynomial.aeval (RayAnalytic.coord U) p = 0 := by
    apply hinj
    rw [RingHom.map_zero]
    have hcomp := algHom_comp_poly_aeval
      (IsScalarTower.toAlgHom ℂ (RayAnalytic U) (RayMero U)) (RayAnalytic.coord U) p
    exact hcomp.trans hp
  have hval : ∀ x : ℝ, U < x → Polynomial.eval (x : ℂ) p = 0 := by
    intro x hx
    have h1 := congrArg (fun a : RayAnalytic U => a.1 ⟨x, hx⟩) hpR
    change (Polynomial.aeval (RayAnalytic.coord U) p).1 ⟨x, hx⟩ = 0 at h1
    have h2 : ∀ q : Polynomial ℂ,
        (Polynomial.aeval (RayAnalytic.coord U) q).1 ⟨x, hx⟩ = Polynomial.eval (x : ℂ) q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [map_add, Polynomial.eval_add]
        exact congrArg₂ (· + ·) hq₁ hq₂
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
        have hpow : ∀ n : ℕ, ((RayAnalytic.coord U) ^ n).1 ⟨x, hx⟩ = (x : ℂ) ^ n := fun n => by
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [pow_succ, pow_succ]
            change ((RayAnalytic.coord U) ^ n).1 ⟨x, hx⟩ * (RayAnalytic.coord U).1 ⟨x, hx⟩ = _
            rw [ihn]; rfl
        change c * ((RayAnalytic.coord U) ^ k).1 ⟨x, hx⟩ = c * (x : ℂ) ^ k
        rw [hpow k]
    rw [h2 p] at h1
    exact h1
  by_contra hp0
  let n : ℕ := p.natDegree + 1
  have hroots : ∀ k : Fin n, ((U + (k.val : ℝ) + 1 : ℝ) : ℂ) ∈ p.roots := fun k => by
    rw [Polynomial.mem_roots hp0]
    exact hval (U + k.val + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k.val])
  have hinj_pts : Function.Injective (fun k : Fin n => ((U + (k.val : ℝ) + 1 : ℝ) : ℂ)) := by
    intro k₁ k₂ h
    have hR : U + (k₁.val : ℝ) + 1 = U + (k₂.val : ℝ) + 1 := Complex.ofReal_injective h
    have hNat : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective (R := ℝ) hNat)
  have hcard : n ≤ p.roots.card := by
    have hsub : (Finset.univ.image (fun k : Fin n => ((U + (k.val : ℝ) + 1 : ℝ) : ℂ))).val ≤ p.roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
      exact hroots k
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = (Finset.univ.image (fun k : Fin n => ((U + (k.val : ℝ) + 1 : ℝ) : ℂ))).card :=
          (Finset.card_image_of_injective _ hinj_pts).symm
      _ ≤ p.roots.card := Multiset.card_le_card hsub
  have hbound : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- Bridge: a real-analytic function `f` on `(U, ∞)` satisfies a concrete polynomial ADE over
`ℂ[x]` on `(U, ∞)` if and only if `toRayMero U f hf` is `D`-algebraic over `rayRatFunc U = ℂ(u)`. -/
theorem satisfiesAnalyticADEOn_Ioi_iff_isDAlgOver (U : ℝ) (f : ℝ → ℂ)
    (hf : AnalyticOnNhd ℝ f (Set.Ioi U)) :
    SatisfiesAnalyticADEOn (Set.Ioi U) f ↔
    (letI := rayMeroDifferential U; IsDAlgOver (rayRatFunc U) (toRayMero U f hf)) := by
  classical
  let _ := RayAnalytic.instDifferential (U := U)
  let _ := rayMeroDifferential U
  have hDA : DifferentialAlgebra (RayAnalytic U) (RayMero U) :=
    fracFieldDifferentialAlgebra (RayAnalytic U) (RayMero U)
  have hjet : ∀ k : ℕ, diffJet (toRayMero U f hf) k =
      toRayMero U (iteratedDeriv k f) (RayAnalytic.analyticOnNhd_iteratedDeriv f hf k) := fun k => by
    rw [toRayMero, diffJet_algebraMap, RayAnalytic.diffJet_ofAnalytic]
    rfl
  have hval_eval : ∀ (r : ℕ) (x : ℝ) (hx : x ∈ Set.Ioi U)
      (R : MvPolynomial (Fin (r + 1)) (Polynomial ℂ)),
      (MvPolynomial.eval₂ (Polynomial.aeval (RayAnalytic.coord U)).toRingHom
        (fun i : Fin (r + 1) =>
          RayAnalytic.ofAnalytic (iteratedDeriv i.val f)
            (RayAnalytic.analyticOnNhd_iteratedDeriv f hf i.val)) R).1 ⟨x, hx⟩ =
      MvPolynomial.eval₂ (Polynomial.aeval (x : ℂ)).toRingHom
        (fun i : Fin (r + 1) => iteratedDeriv i.val f x) R := by
    intro r x hx R
    induction R using MvPolynomial.induction_on with
    | C q =>
      simp only [MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ =>
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
        have hpow : ∀ n : ℕ, ((RayAnalytic.coord U) ^ n).1 ⟨x, hx⟩ = (x : ℂ) ^ n := fun n => by
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [pow_succ, pow_succ]
            change ((RayAnalytic.coord U) ^ n).1 ⟨x, hx⟩ * (RayAnalytic.coord U).1 ⟨x, hx⟩ = _
            rw [ihn]; rfl
        change c * ((RayAnalytic.coord U) ^ k).1 ⟨x, hx⟩ = c * (x : ℂ) ^ k
        rw [hpow k]
    | add R₁ R₂ h₁ h₂ =>
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | mul_X R₁ i h₁ =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      exact congrArg₂ (· * ·) h₁ rfl
  constructor
  · rintro ⟨r, P, hP0, hPval⟩
    let toRat : Polynomial ℂ →+* rayRatFunc U := {
      toFun := fun q => ⟨Polynomial.aeval (rayMeroCoord U) q, by
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ h₁ h₂ => rw [map_add]; exact (rayRatFunc U).add_mem h₁ h₂
        | monomial k c =>
          rw [Polynomial.aeval_monomial]
          exact (rayRatFunc U).mul_mem ((rayRatFunc U).algebraMap_mem c)
            (pow_mem (IntermediateField.subset_adjoin ℂ _ rfl) k)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun q₁ q₂ => Subtype.ext (map_mul _ q₁ q₂)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun q₁ q₂ => Subtype.ext (map_add _ q₁ q₂)
    }
    have htoRat_inj : Function.Injective toRat := fun q₁ q₂ h =>
      rayMeroCoord_transcendental U (congrArg Subtype.val h)
    refine ⟨r, MvPolynomial.map toRat P, ?_, ?_⟩
    · intro h0
      apply hP0
      apply MvPolynomial.ext
      intro m
      have := congrArg (fun Q => Q.coeff m) h0
      rw [MvPolynomial.coeff_map] at this
      exact htoRat_inj (by simpa using this)
    · have heval_R :
          MvPolynomial.eval₂ (Polynomial.aeval (RayAnalytic.coord U)).toRingHom
            (fun i : Fin (r + 1) =>
              RayAnalytic.ofAnalytic (iteratedDeriv i.val f)
                (RayAnalytic.analyticOnNhd_iteratedDeriv f hf i.val)) P = 0 := by
        refine RayAnalytic.ext_val fun ⟨x, hx⟩ => ?_
        rw [hval_eval r x hx P, hPval x hx]; rfl
      have hlift : ∀ Q : MvPolynomial (Fin (r + 1)) (Polynomial ℂ),
          MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet (toRayMero U f hf) i.val)
            (MvPolynomial.map toRat Q) =
          algebraMap (RayAnalytic U) (RayMero U)
            (MvPolynomial.eval₂ (Polynomial.aeval (RayAnalytic.coord U)).toRingHom
              (fun i : Fin (r + 1) =>
                RayAnalytic.ofAnalytic (iteratedDeriv i.val f)
                  (RayAnalytic.analyticOnNhd_iteratedDeriv f hf i.val)) Q) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C q =>
          simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
          change Polynomial.aeval (rayMeroCoord U) q =
            algebraMap (RayAnalytic U) (RayMero U) (Polynomial.aeval (RayAnalytic.coord U) q)
          exact (algHom_comp_poly_aeval
            (IsScalarTower.toAlgHom ℂ (RayAnalytic U) (RayMero U)) (RayAnalytic.coord U) q).symm
        | add Q₁ Q₂ h₁ h₂ =>
          rw [RingHom.map_add, MvPolynomial.aeval_def, MvPolynomial.eval₂_add,
            ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def, MvPolynomial.eval₂_add,
            RingHom.map_add, h₁, h₂]
        | mul_X Q₁ i h₁ =>
          rw [RingHom.map_mul, MvPolynomial.map_X, MvPolynomial.aeval_def, MvPolynomial.eval₂_mul,
            MvPolynomial.eval₂_X, ← MvPolynomial.aeval_def,
            MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, RingHom.map_mul, h₁, hjet i.val]
          rfl
      rw [hlift P, heval_R, RingHom.map_zero]
  · rintro ⟨r, P, hP0, hPval⟩
    have hrat : ∀ z ∈ rayRatFunc U, ∃ a b : Polynomial ℂ, b ≠ 0 ∧
        z = Polynomial.aeval (rayMeroCoord U) a / Polynomial.aeval (rayMeroCoord U) b := by
      let M : IntermediateField ℂ (RayMero U) := {
        carrier := {x | ∃ a b : Polynomial ℂ, b ≠ 0 ∧
          x = Polynomial.aeval (rayMeroCoord U) a / Polynomial.aeval (rayMeroCoord U) b}
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          have hb₁0 : Polynomial.aeval (rayMeroCoord U) b₁ ≠ 0 :=
            fun h => hb₁ (rayMeroCoord_transcendental U (by simpa using h))
          have hb₂0 : Polynomial.aeval (rayMeroCoord U) b₂ ≠ 0 :=
            fun h => hb₂ (rayMeroCoord_transcendental U (by simpa using h))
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
      have hle : rayRatFunc U ≤ M := by
        rw [rayRatFunc, IntermediateField.adjoin_le_iff]
        rintro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
      exact fun z hz => hle hz
    choose a b hb hab using fun m : Fin (r + 1) →₀ ℕ => hrat (P.coeff m).1 (P.coeff m).2
    let D : Polynomial ℂ := ∏ m ∈ P.support, b m
    let Q : MvPolynomial (Fin (r + 1)) (Polynomial ℂ) :=
      ∑ m ∈ P.support, MvPolynomial.monomial m (a m * ∏ k ∈ P.support.erase m, b k)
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
      intro hQz
      have hc := congrArg (fun R => R.coeff m₀) hQz
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
      rw [Finset.sum_eq_single m₀ (fun m _ hne => by simp [hne]) (fun h => absurd hm₀ h)] at hc
      simp only [↓reduceIte] at hc
      have hne0 : a m₀ * ∏ k ∈ P.support.erase m₀, b k ≠ 0 :=
        mul_ne_zero ham₀ (Finset.prod_ne_zero_iff.mpr fun k _ => hb k)
      exact hne0 (by simpa using hc)
    have hQ_eval_M :
        MvPolynomial.eval₂ (Polynomial.aeval (rayMeroCoord U)).toRingHom
          (fun i : Fin (r + 1) => diffJet (toRayMero U f hf) i.val) Q = 0 := by
      simp only [Q, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      have hterm : ∀ m ∈ P.support,
          Polynomial.aeval (rayMeroCoord U) (a m * ∏ k ∈ P.support.erase m, b k) *
            (m.prod fun i e => diffJet (toRayMero U f hf) i.val ^ e) =
          Polynomial.aeval (rayMeroCoord U) D *
            ((P.coeff m : RayMero U) *
              m.prod fun i e => diffJet (toRayMero U f hf) i.val ^ e) := by
        intro m hm
        have hD_split : D = b m * ∏ k ∈ P.support.erase m, b k :=
          (Finset.mul_prod_erase P.support b hm).symm
        have hbm0 : Polynomial.aeval (rayMeroCoord U) (b m) ≠ 0 :=
          fun h => hb m (rayMeroCoord_transcendental U (by simpa using h))
        rw [hD_split, hab m, map_mul, map_mul]
        field_simp [hbm0]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum : ∑ m ∈ P.support,
          (P.coeff m : RayMero U) * (m.prod fun i e => diffJet (toRayMero U f hf) i.val ^ e) =
          MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet (toRayMero U f hf) i.val) P := by
        conv_rhs => rw [P.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [MvPolynomial.aeval_monomial]; rfl
      rw [hsum, hPval, mul_zero]
    have hQ_eval_R :
        MvPolynomial.eval₂ (Polynomial.aeval (RayAnalytic.coord U)).toRingHom
          (fun i : Fin (r + 1) =>
            RayAnalytic.ofAnalytic (iteratedDeriv i.val f)
              (RayAnalytic.analyticOnNhd_iteratedDeriv f hf i.val)) Q = 0 := by
      apply IsFractionRing.injective (RayAnalytic U) (RayMero U)
      rw [RingHom.map_zero]
      have hcomp : ∀ R : MvPolynomial (Fin (r + 1)) (Polynomial ℂ),
          algebraMap (RayAnalytic U) (RayMero U)
            (MvPolynomial.eval₂ (Polynomial.aeval (RayAnalytic.coord U)).toRingHom
              (fun i : Fin (r + 1) =>
                RayAnalytic.ofAnalytic (iteratedDeriv i.val f)
                  (RayAnalytic.analyticOnNhd_iteratedDeriv f hf i.val)) R) =
          MvPolynomial.eval₂ (Polynomial.aeval (rayMeroCoord U)).toRingHom
            (fun i : Fin (r + 1) => diffJet (toRayMero U f hf) i.val) R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C q =>
          simp only [MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          exact algHom_comp_poly_aeval
            (IsScalarTower.toAlgHom ℂ (RayAnalytic U) (RayMero U)) (RayAnalytic.coord U) q
        | add R₁ R₂ h₁ h₂ =>
          rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, RingHom.map_add, h₁, h₂]
        | mul_X R₁ i h₁ =>
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul,
            MvPolynomial.eval₂_X, RingHom.map_mul, h₁, hjet i.val]
          rfl
      rw [hcomp Q, hQ_eval_M]
    refine ⟨r, Q, hQ0, fun x hx => ?_⟩
    have hval := congrArg (fun a : RayAnalytic U => a.1 ⟨x, hx⟩) hQ_eval_R
    rw [← hval_eval r x hx Q]
    exact hval

/-- Helper: if `F : ℝ → ℂ` is real-analytic on `V ⊇ ε '' Ioi U`, `ε : ℝ → ℝ` is real-analytic on
`Ioi U` with `∃ x₀ > U, deriv ε x₀ ≠ 0`, and `F` satisfies a nonzero ADE on `V`, then `F ∘ ε` is
`δ`-algebraic over `ℂ(ε)` in `RayMero U` (for `δ = (ε′)⁻¹ d/dx`). -/
private lemma rescaled_isDAlgOver_of_analyticADEOn
    {U : ℝ} {ε : ℝ → ℝ} {V : Set ℝ} {F : ℝ → ℂ}
    (hε_an : AnalyticOnNhd ℝ (fun x => (ε x : ℂ)) (Set.Ioi U))
    (hε_real : AnalyticOnNhd ℝ ε (Set.Ioi U))
    (hε_img : ε '' Set.Ioi U ⊆ V)
    (hF_an : AnalyticOnNhd ℝ F V)
    (hε'_ne : ∃ x₀ ∈ Set.Ioi U, deriv ε x₀ ≠ 0)
    (hF_ade : SatisfiesAnalyticADEOn V F) :
    let eR : RayAnalytic U := RayAnalytic.ofAnalytic (fun x => (ε x : ℂ)) hε_an
    let e : RayMero U := algebraMap (RayAnalytic U) (RayMero U) eR
    letI := rayMeroDifferential U
    let hPF : AnalyticOnNhd ℝ (fun x => F (ε x)) (Set.Ioi U) :=
      fun x hx => (hF_an (ε x) (hε_img ⟨x, hx, rfl⟩)).comp (hε_real x hx)
    e′ ≠ 0 ∧ @IsDAlgOver (IntermediateField.adjoin ℂ ({e} : Set (RayMero U))) (RayMero U) _ _ _
      (rescaledDifferential (e′)⁻¹) (toRayMero U (fun x => F (ε x)) hPF) := by
  let _ := RayAnalytic.instDifferential (U := U)
  let _ := rayMeroDifferential U
  have hDA : DifferentialAlgebra (RayAnalytic U) (RayMero U) :=
    fracFieldDifferentialAlgebra (RayAnalytic U) (RayMero U)
  let eR : RayAnalytic U := RayAnalytic.ofAnalytic (fun x => (ε x : ℂ)) hε_an
  let e : RayMero U := algebraMap (RayAnalytic U) (RayMero U) eR
  have hderiv_ofReal : ∀ x ∈ Set.Ioi U,
      deriv (fun t => (ε t : ℂ)) x = Complex.ofReal (deriv ε x) := fun x hx =>
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (hε_real x hx).differentiableAt.hasDerivAt).deriv
  have he'0 : e′ ≠ 0 := by
    intro h0
    have heR'0 : eR′ = 0 :=
      IsFractionRing.injective (RayAnalytic U) (RayMero U) (by
        rw [RingHom.map_zero, ← DifferentialAlgebra.deriv_algebraMap]; exact h0)
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hε'_ne
    have hval := congrArg (fun a : RayAnalytic U => a.1 ⟨x₀, hx₀⟩) heR'0
    rw [RayAnalytic.deriv_ofAnalytic, RayAnalytic.ofAnalytic_apply, hderiv_ofReal x₀ hx₀] at hval
    exact hx₀_ne (Complex.ofReal_eq_zero.mp hval)
  refine ⟨he'0, ?_⟩
  have he_trans : Function.Injective (Polynomial.aeval e : Polynomial ℂ →ₐ[ℂ] RayMero U) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have halg : IsAlgebraic ℂ e := ⟨p, hp0, hp⟩
    let q := minpoly ℂ e
    have hq_sep : q.Separable := (minpoly.irreducible halg.isIntegral).separable
    have hq_eval : Polynomial.aeval e q = 0 := minpoly.aeval ℂ e
    have hq_dne : Polynomial.aeval e q.derivative ≠ 0 := hq_sep.aeval_derivative_ne_zero hq_eval
    have hchain_C : ∀ r : Polynomial ℂ,
        (Polynomial.aeval e r)′ = Polynomial.aeval e r.derivative * e′ := by
      intro r
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ h₁ h₂ => simp [map_add, add_mul, h₁, h₂]
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
          deriv_mul_eq, rayMero_deriv_algebraMap_complex, mul_zero, add_zero, deriv_pow_eq]
        simp only [map_mul, map_natCast]
        ring
    have h0 := hchain_C q
    rw [hq_eval, map_zero] at h0
    rcases mul_eq_zero.mp h0.symm with h1 | h2
    · exact hq_dne h1
    · exact he'0 h2
  have hFk_an : ∀ k : ℕ, AnalyticOnNhd ℝ (iteratedDeriv k F) V := fun k => by
    induction k with
    | zero => simpa using hF_an
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hcomp_an : ∀ k : ℕ, AnalyticOnNhd ℝ (fun x => iteratedDeriv k F (ε x)) (Set.Ioi U) :=
    fun k x hx => (hFk_an k (ε x) (hε_img ⟨x, hx, rfl⟩)).comp (hε_real x hx)
  have hdelta_jet : ∀ k : ℕ,
      @diffJet (RayMero U) _ (rescaledDifferential (e′)⁻¹)
        (toRayMero U (fun x => F (ε x)) (hcomp_an 0)) k =
      toRayMero U (fun x => iteratedDeriv k F (ε x)) (hcomp_an k) := by
    intro k
    induction k with
    | zero =>
      simp only [diffJet_zero, iteratedDeriv_zero]
    | succ k ih =>
      rw [@diffJet_succ (RayMero U) _ (rescaledDifferential (e′)⁻¹), ih, rescaledDifferential_apply]
      apply mul_left_cancel₀ he'0
      rw [← mul_assoc, mul_inv_cancel₀ he'0, one_mul]
      rw [toRayMero, toRayMero, DifferentialAlgebra.deriv_algebraMap,
        DifferentialAlgebra.deriv_algebraMap, ← RingHom.map_mul]
      congr 1
      rw [RayAnalytic.deriv_ofAnalytic, RayAnalytic.deriv_ofAnalytic]
      refine RayAnalytic.ext_val fun ⟨x, hx⟩ => ?_
      change deriv (fun t => iteratedDeriv k F (ε t)) x =
        deriv (fun t => (ε t : ℂ)) x * iteratedDeriv (k + 1) F (ε x)
      have hf' : HasDerivAt (iteratedDeriv k F) (deriv (iteratedDeriv k F) (ε x)) (ε x) :=
        (hFk_an k (ε x) (hε_img ⟨x, hx, rfl⟩)).differentiableAt.hasDerivAt
      have hε' : HasDerivAt ε (deriv ε x) x := (hε_real x hx).differentiableAt.hasDerivAt
      have hchain : deriv (fun t => iteratedDeriv k F (ε t)) x =
          Complex.ofReal (deriv ε x) * deriv (iteratedDeriv k F) (ε x) := by
        simpa only [Function.comp_def, Complex.real_smul] using (hf'.scomp x hε').deriv
      rw [hchain, hderiv_ofReal x hx, iteratedDeriv_succ]
  obtain ⟨r, P, hP0, hPval⟩ := hF_ade
  let K_e : IntermediateField ℂ (RayMero U) := IntermediateField.adjoin ℂ ({e} : Set (RayMero U))
  let toKe : Polynomial ℂ →+* K_e := {
    toFun := fun q => ⟨Polynomial.aeval e q, by
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add]; exact K_e.add_mem h₁ h₂
      | monomial k c =>
        rw [Polynomial.aeval_monomial]
        exact K_e.mul_mem (K_e.algebraMap_mem c) (pow_mem (IntermediateField.subset_adjoin ℂ _ rfl) k)⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun q₁ q₂ => Subtype.ext (map_mul _ q₁ q₂)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun q₁ q₂ => Subtype.ext (map_add _ q₁ q₂)
  }
  have htoKe_inj : Function.Injective toKe := fun q₁ q₂ h => he_trans (congrArg Subtype.val h)
  refine ⟨r, MvPolynomial.map toKe P, ?_, ?_⟩
  · intro h0
    apply hP0
    apply MvPolynomial.ext
    intro m
    have := congrArg (fun Q => Q.coeff m) h0
    rw [MvPolynomial.coeff_map] at this
    exact htoKe_inj (by simpa using this)
  · have heval_R :
        MvPolynomial.eval₂ (Polynomial.aeval eR).toRingHom
          (fun i : Fin (r + 1) =>
            RayAnalytic.ofAnalytic (fun x => iteratedDeriv i.val F (ε x)) (hcomp_an i.val)) P = 0 := by
      refine RayAnalytic.ext_val fun ⟨x, hx⟩ => ?_
      have hval_eval : ∀ Q : MvPolynomial (Fin (r + 1)) (Polynomial ℂ),
          (MvPolynomial.eval₂ (Polynomial.aeval eR).toRingHom
            (fun i : Fin (r + 1) =>
              RayAnalytic.ofAnalytic (fun t => iteratedDeriv i.val F (ε t)) (hcomp_an i.val)) Q).1
              ⟨x, hx⟩ =
          MvPolynomial.eval₂ (Polynomial.aeval (ε x : ℂ)).toRingHom
            (fun i : Fin (r + 1) => iteratedDeriv i.val F (ε x)) Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C q =>
          simp only [MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ h₁ h₂ =>
            rw [map_add, map_add]
            exact congrArg₂ (· + ·) h₁ h₂
          | monomial k c =>
            rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
            have hpow : ∀ n : ℕ, (eR ^ n).1 ⟨x, hx⟩ = (ε x : ℂ) ^ n := fun n => by
              induction n with
              | zero => rfl
              | succ n ihn =>
                rw [pow_succ, pow_succ]
                change (eR ^ n).1 ⟨x, hx⟩ * eR.1 ⟨x, hx⟩ = _
                rw [ihn]; rfl
            change c * (eR ^ k).1 ⟨x, hx⟩ = c * (ε x : ℂ) ^ k
            rw [hpow k]
        | add Q₁ Q₂ h₁ h₂ =>
          rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]
          exact congrArg₂ (· + ·) h₁ h₂
        | mul_X Q₁ i h₁ =>
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
          exact congrArg₂ (· * ·) h₁ rfl
      rw [hval_eval P, hPval (ε x) (hε_img ⟨x, hx, rfl⟩)]
      rfl
    have hlift : ∀ Q : MvPolynomial (Fin (r + 1)) (Polynomial ℂ),
        MvPolynomial.aeval (fun i : Fin (r + 1) =>
          @diffJet (RayMero U) _ (rescaledDifferential (e′)⁻¹)
            (toRayMero U (fun x => F (ε x)) (hcomp_an 0)) i.val)
          (MvPolynomial.map toKe Q) =
        algebraMap (RayAnalytic U) (RayMero U)
          (MvPolynomial.eval₂ (Polynomial.aeval eR).toRingHom
            (fun i : Fin (r + 1) =>
              RayAnalytic.ofAnalytic (fun x => iteratedDeriv i.val F (ε x)) (hcomp_an i.val)) Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C q =>
        simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
        change Polynomial.aeval e q =
          algebraMap (RayAnalytic U) (RayMero U) (Polynomial.aeval eR q)
        exact (algHom_comp_poly_aeval
          (IsScalarTower.toAlgHom ℂ (RayAnalytic U) (RayMero U)) eR q).symm
      | add Q₁ Q₂ h₁ h₂ =>
        rw [RingHom.map_add, MvPolynomial.aeval_def, MvPolynomial.eval₂_add,
          ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def, MvPolynomial.eval₂_add,
          RingHom.map_add, h₁, h₂]
      | mul_X Q₁ i h₁ =>
        rw [RingHom.map_mul, MvPolynomial.map_X, MvPolynomial.aeval_def, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_X, ← MvPolynomial.aeval_def,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, RingHom.map_mul, h₁, hdelta_jet i.val]
        rfl
    rw [hlift P, heval_R, RingHom.map_zero]

/-- **Concrete Real-Analytic Equation-of-State Transfer (`P(ε)` from `P(T)` via `ε = T P' - P`):**
For real-analytic pressure `P(T)` and energy density `ε(T) = T P'(T) - P(T)` on `(U, ∞)` with
non-identically-zero heat capacity `ε'(T₀) ≠ 0`, if `P(T)` satisfies no nonzero ADE over `ℂ[T]` on
`(U, ∞)`, then any real-analytic equation of state `F(ε)` with `F(ε(T)) = P(T)` on `(U, ∞)`
satisfies **no nonzero ADE over `ℂ[ε]`** on `V`. Works uniformly for Bose and Fermi gases! -/
theorem analytic_eos_dTrans_of_pressure_dTrans_temp
    {U : ℝ} {P : ℝ → ℂ} {ε : ℝ → ℝ} {V : Set ℝ} {F : ℝ → ℂ}
    (hP_an : AnalyticOnNhd ℝ P (Set.Ioi U))
    (hε_real : AnalyticOnNhd ℝ ε (Set.Ioi U))
    (hleg : ∀ x ∈ Set.Ioi U, (ε x : ℂ) = (x : ℂ) * deriv P x - P x)
    (hε'_ne : ∃ x₀ ∈ Set.Ioi U, deriv ε x₀ ≠ 0)
    (hε_img : ε '' Set.Ioi U ⊆ V)
    (hF_an : AnalyticOnNhd ℝ F V)
    (heos : ∀ x ∈ Set.Ioi U, F (ε x) = P x)
    (hP_dtrans : ¬ SatisfiesAnalyticADEOn (Set.Ioi U) P) :
    ¬ SatisfiesAnalyticADEOn V F := by
  intro hF_ade
  have hε_an : AnalyticOnNhd ℝ (fun x => (ε x : ℂ)) (Set.Ioi U) :=
    fun x hx => (Complex.ofRealCLM.analyticAt _).comp (hε_real x hx)
  obtain ⟨he'0, hcomp_dalg⟩ :=
    rescaled_isDAlgOver_of_analyticADEOn hε_an hε_real hε_img hF_an hε'_ne hF_ade
  let _ := RayAnalytic.instDifferential (U := U)
  let _ := rayMeroDifferential U
  have hDA : DifferentialAlgebra (RayAnalytic U) (RayMero U) :=
    fracFieldDifferentialAlgebra (RayAnalytic U) (RayMero U)
  have hPF_eq : toRayMero U (fun x => F (ε x))
      (fun x hx => (hF_an (ε x) (hε_img ⟨x, hx, rfl⟩)).comp (hε_real x hx)) =
      toRayMero U P hP_an := by
    dsimp only [toRayMero]
    congr 1
    exact RayAnalytic.ext_val fun ⟨x, hx⟩ => heos x hx
  rw [hPF_eq] at hcomp_dalg
  have he_eq : algebraMap (RayAnalytic U) (RayMero U) (RayAnalytic.ofAnalytic (fun x => (ε x : ℂ)) hε_an) =
      rayMeroCoord U * (toRayMero U P hP_an)′ - toRayMero U P hP_an := by
    dsimp only [rayMeroCoord, toRayMero]
    rw [DifferentialAlgebra.deriv_algebraMap, ← RingHom.map_mul, ← RingHom.map_sub]
    congr 1
    rw [RayAnalytic.deriv_ofAnalytic]
    exact RayAnalytic.ext_val fun ⟨x, hx⟩ => hleg x hx
  have hP_dtrans_mero : IsDTransOver (rayRatFunc U) (toRayMero U P hP_an) := fun h =>
    hP_dtrans ((satisfiesAnalyticADEOn_Ioi_iff_isDAlgOver U P hP_an).mpr h)
  exact dTrans_eos_of_pressure_dTrans_temp
    (rayMero_deriv_algebraMap_complex U) (rayMeroCoord_deriv U) he_eq he'0 hP_dtrans_mero hcomp_dalg

/-- **Concrete Real-Analytic Sound-Speed Squared Transfer (`c_s²(ε) = F'(ε)`):** -/
theorem analytic_soundSpeed_dTrans_of_pressure_dTrans_temp
    {U : ℝ} {P : ℝ → ℂ} {ε : ℝ → ℝ} {V : Set ℝ} {F : ℝ → ℂ}
    (hP_an : AnalyticOnNhd ℝ P (Set.Ioi U))
    (hε_real : AnalyticOnNhd ℝ ε (Set.Ioi U))
    (hleg : ∀ x ∈ Set.Ioi U, (ε x : ℂ) = (x : ℂ) * deriv P x - P x)
    (hε'_ne : ∃ x₀ ∈ Set.Ioi U, deriv ε x₀ ≠ 0)
    (hε_img : ε '' Set.Ioi U ⊆ V)
    (hF_an : AnalyticOnNhd ℝ F V)
    (heos : ∀ x ∈ Set.Ioi U, F (ε x) = P x)
    (hP_dtrans : ¬ SatisfiesAnalyticADEOn (Set.Ioi U) P) :
    ¬ SatisfiesAnalyticADEOn V (deriv F) := by
  intro hdF_ade
  have hε_an : AnalyticOnNhd ℝ (fun x => (ε x : ℂ)) (Set.Ioi U) :=
    fun x hx => (Complex.ofRealCLM.analyticAt _).comp (hε_real x hx)
  obtain ⟨he'0, hcomp_dalg⟩ :=
    rescaled_isDAlgOver_of_analyticADEOn hε_an hε_real hε_img hF_an.deriv hε'_ne hdF_ade
  let _ := RayAnalytic.instDifferential (U := U)
  let _ := rayMeroDifferential U
  have hDA : DifferentialAlgebra (RayAnalytic U) (RayMero U) :=
    fracFieldDifferentialAlgebra (RayAnalytic U) (RayMero U)
  let eR := RayAnalytic.ofAnalytic (fun x => (ε x : ℂ)) hε_an
  let e := algebraMap (RayAnalytic U) (RayMero U) eR
  have hcs_eq : toRayMero U (fun x => deriv F (ε x))
      (fun x hx => (hF_an.deriv (ε x) (hε_img ⟨x, hx, rfl⟩)).comp (hε_real x hx)) =
      (e′)⁻¹ * (toRayMero U P hP_an)′ := by
    apply mul_left_cancel₀ he'0
    rw [← mul_assoc, mul_inv_cancel₀ he'0, one_mul]
    dsimp only [e, eR, toRayMero]
    rw [DifferentialAlgebra.deriv_algebraMap, DifferentialAlgebra.deriv_algebraMap,
      ← RingHom.map_mul]
    congr 1
    rw [RayAnalytic.deriv_ofAnalytic, RayAnalytic.deriv_ofAnalytic]
    refine RayAnalytic.ext_val fun ⟨x, hx⟩ => ?_
    change deriv (fun t => (ε t : ℂ)) x * deriv F (ε x) = deriv P x
    have hderiv_ofReal : deriv (fun t => (ε t : ℂ)) x = Complex.ofReal (deriv ε x) :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (hε_real x hx).differentiableAt.hasDerivAt).deriv
    have hev : (fun t => F (ε t)) =ᶠ[𝓝 x] P := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact heos y hy
    have hf' := (hF_an (ε x) (hε_img ⟨x, hx, rfl⟩)).differentiableAt.hasDerivAt
    have hε' := (hε_real x hx).differentiableAt.hasDerivAt
    have hchain : deriv (fun t => F (ε t)) x = Complex.ofReal (deriv ε x) * deriv F (ε x) := by
      simpa only [Function.comp_def, Complex.real_smul] using (hf'.scomp x hε').deriv
    rw [← hev.deriv_eq, hchain, hderiv_ofReal]
  rw [hcs_eq] at hcomp_dalg
  have he_eq : e = rayMeroCoord U * (toRayMero U P hP_an)′ - toRayMero U P hP_an := by
    dsimp only [e, eR, rayMeroCoord, toRayMero]
    rw [DifferentialAlgebra.deriv_algebraMap, ← RingHom.map_mul, ← RingHom.map_sub]
    congr 1; rw [RayAnalytic.deriv_ofAnalytic]; exact RayAnalytic.ext_val fun ⟨x, hx⟩ => hleg x hx
  have hP_dtrans_mero : IsDTransOver (rayRatFunc U) (toRayMero U P hP_an) := fun h =>
    hP_dtrans ((satisfiesAnalyticADEOn_Ioi_iff_isDAlgOver U P hP_an).mpr h)
  exact dTrans_soundSpeed_of_pressure_dTrans_temp
    (rayMero_deriv_algebraMap_complex U) (rayMeroCoord_deriv U) he_eq he'0 hP_dtrans_mero hcomp_dalg

/-- **Concrete Real-Analytic Equation-of-State Transfer (Inverse-Temperature Variable `ε = -P'(β)`):** -/
theorem analytic_eos_dTrans_of_pressure_dTrans_beta
    {U : ℝ} {P : ℝ → ℂ} {ε : ℝ → ℝ} {V : Set ℝ} {F : ℝ → ℂ}
    (hP_an : AnalyticOnNhd ℝ P (Set.Ioi U))
    (hε_real : AnalyticOnNhd ℝ ε (Set.Ioi U))
    (hleg : ∀ x ∈ Set.Ioi U, (ε x : ℂ) = -deriv P x)
    (hε'_ne : ∃ x₀ ∈ Set.Ioi U, deriv ε x₀ ≠ 0)
    (hε_img : ε '' Set.Ioi U ⊆ V)
    (hF_an : AnalyticOnNhd ℝ F V)
    (heos : ∀ x ∈ Set.Ioi U, F (ε x) = P x)
    (hP_dtrans : ¬ SatisfiesAnalyticADEOn (Set.Ioi U) P) :
    ¬ SatisfiesAnalyticADEOn V F := by
  intro hF_ade
  have hε_an : AnalyticOnNhd ℝ (fun x => (ε x : ℂ)) (Set.Ioi U) :=
    fun x hx => (Complex.ofRealCLM.analyticAt _).comp (hε_real x hx)
  obtain ⟨he'0, hcomp_dalg⟩ :=
    rescaled_isDAlgOver_of_analyticADEOn hε_an hε_real hε_img hF_an hε'_ne hF_ade
  let _ := RayAnalytic.instDifferential (U := U)
  let _ := rayMeroDifferential U
  have hDA : DifferentialAlgebra (RayAnalytic U) (RayMero U) :=
    fracFieldDifferentialAlgebra (RayAnalytic U) (RayMero U)
  have hPF_eq : toRayMero U (fun x => F (ε x))
      (fun x hx => (hF_an (ε x) (hε_img ⟨x, hx, rfl⟩)).comp (hε_real x hx)) =
      toRayMero U P hP_an := by
    dsimp only [toRayMero]
    congr 1
    exact RayAnalytic.ext_val fun ⟨x, hx⟩ => heos x hx
  rw [hPF_eq] at hcomp_dalg
  have he_eq : algebraMap (RayAnalytic U) (RayMero U) (RayAnalytic.ofAnalytic (fun x => (ε x : ℂ)) hε_an) =
      -(toRayMero U P hP_an)′ := by
    dsimp only [toRayMero]
    rw [DifferentialAlgebra.deriv_algebraMap, ← RingHom.map_neg]
    congr 1; rw [RayAnalytic.deriv_ofAnalytic]; exact RayAnalytic.ext_val fun ⟨x, hx⟩ => hleg x hx
  have hP_dtrans_mero : IsDTransOver (rayRatFunc U) (toRayMero U P hP_an) := fun h =>
    hP_dtrans ((satisfiesAnalyticADEOn_Ioi_iff_isDAlgOver U P hP_an).mpr h)
  exact dTrans_eos_of_pressure_dTrans_beta
    (rayMero_deriv_algebraMap_complex U) (rayMeroCoord_deriv U) he_eq he'0 hP_dtrans_mero hcomp_dalg

end LegendreEOSTransfer

/-! ## Section 4: Quantitative ADE-Order Lower Bound & Compositional Stokes-Spectrum Obstruction

This section establishes quantitative lower bounds on the order of any algebraic differential
equation (ADE) from the spectral complexity of linear variational / alien-derivation modes, and
lifts these bounds to **joint differential independence** and **Kolchin differential-transcendence
absorption**:

1. **Universal Linear-ODE Kernel Dimension Bound (`linearDiffOp_ker_card_le`):**
   Over ANY differential field `(L, D)` with constant subfield `C = constSubfield L`, an order-`r`
   linear differential operator `L_a(h) = ∑_{j=0}^r a_j D^j h` with `a_r ≠ 0` has at most `r`
   `C`-linearly independent solutions (`m ≤ r`). Proved purely algebraically by order reduction
   (`u_i = h_i / h_0`, `g_i = u_i′`) and the general Leibniz rule `diffJet_mul`.
2. **Intrinsic (Non-Circular) Commuting-Derivation Bounds (`ade_order_ge_alien_rank`,
   `dTrans_of_unbounded_alien_rank`):**
   When `F` satisfies NO ADE, there is NO linearized variational operator `L_F`, so defining a
   wildness invariant via `dim ker L_F = ∞` would be circular. Instead, we define commuting
   differential `K`-derivations `IsCommutingDiffDeriv K δ` (`δ (x′) = (δ x)′`) **intrinsically**
   on `(K, L, D)` — formalizing Écalle's pointed alien derivations `e^{-ω u} Δ_ω` — with zero
   mention of any ADE. We then prove **as a theorem** that if `F` satisfies any nonzero ADE of
   order `r` over `K`, then the `C`-rank of `{δ_k F}` is `≤ r`.
3. **Concrete Exponential Stokes / Instanton Modes on `(U, ∞)` (`stokesModes_linearIndependent`,
   `ade_order_ge_stokes_rank`, `dTrans_of_unbounded_stokes_rank`):**
   Real-analytic exponential modes `h_k(u) ~ c_k e^{-ω_k u} u^{-α_k}` (`c_k ≠ 0`) at pairwise
   distinct actions `ω_k` are linearly independent over `constSubfield (RayMero U) = ℂ`, yielding
   concrete quantitative ADE-order lower bounds `m ≤ r` and non-circular D-transcendence criteria.
4. **Joint Differential Independence, Kolchin Absorption & Spectral Separation:**
   Proves Kolchin absorption (`jointDIndep_over_dAlg_extension_iff`), invariance under D-algebraic
   shifts and rescalings (`jointDIndep_add_dAlg`, `jointDIndep_mul_dAlg`), minimal-degree joint
   ADE non-degeneracy (`minimal_joint_ade_exists_nondeg_component`), quantitative joint order
   bounds (`joint_ade_order_ge_min_alien_rank`, `joint_ade_order_ge_min_stokes_rank`), and
   compositional joint differential independence (`joint_dIndep_of_selective_alien_derivs`,
   `joint_dIndep_of_disjoint_stokes_spectra`, `joint_dIndep_of_asymptotic_separated_stokes`). -/

section StokesSpectrumObstruction

open scoped Differential

private lemma ringHom_map_sum_aux {R S ι : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Finset ι) (g : ι → R) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact RingHom.map_zero f
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, RingHom.map_add, ih]

private lemma tendsto_finset_sum_aux {α β ι : Type*} {l : Filter α}
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (a i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons b s hb ih =>
    have h1 := hf b (Finset.mem_cons_self b s)
    have h2 := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    simpa only [Finset.sum_cons] using h1.add h2

/-- The constant subfield `C = {c ∈ L | c′ = 0}` of a differential field `(L, D)`. -/
def constSubfield (L : Type*) [Field L] [Differential L] : Subfield L where
  carrier := {c : L | c′ = 0}
  zero_mem' := Differential.deriv.map_zero
  one_mem' := Differential.deriv.map_one_eq_zero
  add_mem' := fun ha hb => by
    change (_ + _)′ = 0
    rw [Differential.deriv.map_add, ha, hb, add_zero]
  neg_mem' := fun ha => by
    change (-_)′ = 0
    rw [map_neg, ha, neg_zero]
  mul_mem' := fun ha hb => by
    change (_ * _)′ = 0
    rw [deriv_mul_eq, ha, hb, mul_zero, mul_zero, add_zero]
  inv_mem' := fun {x} hx => by
    change (x⁻¹)′ = 0
    rw [deriv_inv_eq, hx, mul_zero]

lemma mem_constSubfield_iff {L : Type*} [Field L] [Differential L] (c : L) :
    c ∈ constSubfield L ↔ c′ = 0 := Iff.rfl

lemma deriv_constSubfield_smul {L : Type*} [Field L] [Differential L]
    (c : constSubfield L) (x : L) :
    (c • x)′ = c • x′ := by
  change ((c : L) * x)′ = (c : L) * x′
  rw [deriv_mul_eq, c.2, mul_zero, add_zero]

lemma diffJet_constSubfield_smul {L : Type*} [Field L] [Differential L]
    (c : constSubfield L) (x : L) (n : ℕ) :
    diffJet (c • x) n = c • diffJet x n := by
  induction n with
  | zero => simp [diffJet]
  | succ n ih => rw [diffJet_succ, diffJet_succ, ih, deriv_constSubfield_smul]

lemma diffJet_succ_eq_diffJet_deriv {R : Type*} [CommRing R] [Differential R] (x : R) (n : ℕ) :
    diffJet x (n + 1) = diffJet (x′) n := by
  induction n with
  | zero => simp [diffJet]
  | succ n ih => rw [diffJet_succ, ih, diffJet_succ]

lemma diffJet_zero_val {R : Type*} [CommRing R] [Differential R] (n : ℕ) :
    diffJet (0 : R) n = 0 := by
  induction n with
  | zero => simp [diffJet]
  | succ n ih => rw [diffJet_succ, ih, Differential.deriv.map_zero]

/-- Linear differential operator of order `≤ r` with coefficients `a : Fin (r + 1) → R`:
`L_a(h) = ∑_{j=0}^r a_j · D^j h`. -/
@[expose] def linearDiffOp {R : Type*} [CommRing R] [Differential R] {r : ℕ}
    (a : Fin (r + 1) → R) (h : R) : R :=
  ∑ j : Fin (r + 1), a j * diffJet h j.val

lemma linearDiffOp_zero {R : Type*} [CommRing R] [Differential R] {r : ℕ}
    (a : Fin (r + 1) → R) : linearDiffOp a 0 = 0 := by
  simp [linearDiffOp, diffJet_zero_val]

lemma linearDiffOp_constSubfield_smul {L : Type*} [Field L] [Differential L] {r : ℕ}
    (a : Fin (r + 1) → L) (c : constSubfield L) (h : L) :
    linearDiffOp a (c • h) = c • linearDiffOp a h := by
  simp only [linearDiffOp, diffJet_constSubfield_smul]
  change ∑ j : Fin (r + 1), a j * ((c : L) * diffJet h j.val) =
    (c : L) * ∑ j : Fin (r + 1), a j * diffJet h j.val
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Universal Linear-ODE Kernel Dimension Bound (`m ≤ r`):**
Over ANY differential field `(L, D)` with constant subfield `C = constSubfield L`, an order-`r`
linear differential operator `L_a(h) = ∑_{j=0}^r a_j D^j h` with nonzero leading coefficient
`a_r ≠ 0` annihilates at most `r` `C`-linearly independent elements of `L`.

Proved purely algebraically by induction on `r`: dividing by a nonzero solution `h₀` and
differentiating (`u_i = h_{i+1} / h₀`, `g_i = u_i′`) preserves `C`-linear independence and
reduces `L_a(h₀ · u_i) = 0` via the general Leibniz rule `diffJet_mul` to an order-`(r - 1)`
operator with leading coefficient `a_r · h₀ ≠ 0`. -/
theorem linearDiffOp_ker_card_le
    {L : Type*} [Field L] [Differential L]
    {r m : ℕ} (a : Fin (r + 1) → L) (ha : a (Fin.last r) ≠ 0)
    (h : Fin m → L) (hind : LinearIndependent (constSubfield L) h)
    (hker : ∀ k : Fin m, linearDiffOp a (h k) = 0) :
    m ≤ r := by
  induction r generalizing m with
  | zero =>
    cases m with
    | zero => exact le_rfl
    | succ n =>
      exfalso
      have h0 : linearDiffOp a (h 0) = 0 := hker 0
      rw [linearDiffOp] at h0
      have h0' : a 0 * h 0 = 0 := by
        simpa [Fin.sum_univ_one] using h0
      have ha0 : a 0 ≠ 0 := by simpa [Fin.last] using ha
      have hh0 : h 0 = 0 := (mul_eq_zero.mp h0').resolve_left ha0
      exact hind.ne_zero 0 hh0
  | succ r ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ n =>
      have hh0 : h 0 ≠ 0 := hind.ne_zero 0
      let u : Fin n → L := fun i => h i.succ / h 0
      let g : Fin n → L := fun i => (u i)′
      have hg_ind : LinearIndependent (constSubfield L) g := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let s : L := ∑ i : Fin n, (c i : L) * u i
        have hs' : s′ = 0 := by
          dsimp only [s]
          rw [map_sum Differential.deriv]
          have hterm : ∀ i : Fin n, ((c i : L) * u i)′ = c i • g i := fun i => by
            change (c i • u i)′ = c i • (u i)′
            exact deriv_constSubfield_smul (c i) (u i)
          simp_rw [hterm]
          exact hc
        let c₀ : constSubfield L := ⟨-s, (constSubfield L).neg_mem hs'⟩
        let d : Fin (n + 1) → constSubfield L := Fin.cases c₀ c
        have hd_sum : ∑ k : Fin (n + 1), d k • h k = 0 := by
          rw [Fin.sum_univ_succ]
          have hsucc : ∀ i : Fin n, d i.succ • h i.succ = ((c i : L) * u i) * h 0 := fun i => by
            change (c i : L) * h i.succ = ((c i : L) * (h i.succ / h 0)) * h 0
            rw [mul_assoc, div_mul_cancel₀ _ hh0]
          simp_rw [hsucc, ← Finset.sum_mul]
          change (-s) * h 0 + s * h 0 = 0
          ring
        have hd_zero := (Fintype.linearIndependent_iff.mp hind) d hd_sum
        intro i
        exact hd_zero i.succ
      let b : Fin (r + 1) → L := fun p =>
        ∑ j : Fin (r + 2),
          if p.val < j.val then
            a j * ((Nat.choose j.val (p.val + 1) : ℕ) : L) * diffJet (h 0) (j.val - (p.val + 1))
          else 0
      have hb_lead : b (Fin.last r) ≠ 0 := by
        have hbeq : b (Fin.last r) = a (Fin.last (r + 1)) * h 0 := by
          dsimp only [b]
          rw [Finset.sum_eq_single (Fin.last (r + 1))]
          · simp only [Fin.val_last, Nat.lt_succ_self, ↓reduceIte, Nat.choose_self, Nat.cast_one,
              mul_one, Nat.sub_self, diffJet_zero]
          · intro j _ hjne
            have hnotlt : ¬ r < j.val := by
              have hle : j.val ≤ r + 1 := Nat.lt_succ_iff.mp j.isLt
              have hne : j.val ≠ r + 1 := fun hval => hjne (Fin.ext (by simpa using hval))
              omega
            simp only [Fin.val_last, hnotlt, ↓reduceIte]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hbeq]
        exact mul_ne_zero ha hh0
      have hred : ∀ w : L, linearDiffOp a (h 0 * w) =
          linearDiffOp a (h 0) * w + linearDiffOp b (w′) := by
        intro w
        have hstep : ∀ j : Fin (r + 2),
            a j * diffJet (h 0 * w) j.val =
            a j * diffJet (h 0) j.val * w +
            ∑ p : Fin (r + 1),
              if p.val < j.val then
                a j * ((Nat.choose j.val (p.val + 1) : ℕ) : L) *
                  diffJet (h 0) (j.val - (p.val + 1)) * diffJet (w′) p.val
              else 0 := by
          intro j
          rw [diffJet_mul, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
            Nat.sub_zero, diffJet_zero, mul_add, add_comm]
          congr 1
          · ring
          · rw [Finset.mul_sum]
            have hrange :
                ∑ k ∈ Finset.range j.val,
                  a j * ((Nat.choose j.val (k + 1) : L) *
                    diffJet (h 0) (j.val - (k + 1)) * diffJet w (k + 1)) =
                ∑ p : Fin (r + 1),
                  if p.val < j.val then
                    a j * ((Nat.choose j.val (p.val + 1) : ℕ) : L) *
                      diffJet (h 0) (j.val - (p.val + 1)) * diffJet (w′) p.val
                  else 0 := by
              rw [Fin.sum_univ_eq_sum_range
                (fun k => if k < j.val then
                  a j * ((Nat.choose j.val (k + 1) : ℕ) : L) *
                    diffJet (h 0) (j.val - (k + 1)) * diffJet (w′) k
                else 0) (r + 1)]
              have hjle : j.val ≤ r + 1 := Nat.lt_succ_iff.mp j.isLt
              rw [← Finset.sum_filter]
              have hfilt : (Finset.range (r + 1)).filter (fun k => k < j.val) =
                  Finset.range j.val := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
                omega
              rw [hfilt]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [diffJet_succ_eq_diffJet_deriv]
              ring
            exact hrange
        calc linearDiffOp a (h 0 * w)
            = ∑ j : Fin (r + 2), a j * diffJet (h 0 * w) j.val := rfl
          _ = ∑ j : Fin (r + 2),
                (a j * diffJet (h 0) j.val * w +
                ∑ p : Fin (r + 1),
                  if p.val < j.val then
                    a j * ((Nat.choose j.val (p.val + 1) : ℕ) : L) *
                      diffJet (h 0) (j.val - (p.val + 1)) * diffJet (w′) p.val
                  else 0) := Finset.sum_congr rfl fun j _ => hstep j
          _ = (∑ j : Fin (r + 2), a j * diffJet (h 0) j.val * w) +
              ∑ j : Fin (r + 2), ∑ p : Fin (r + 1),
                if p.val < j.val then
                  a j * ((Nat.choose j.val (p.val + 1) : ℕ) : L) *
                    diffJet (h 0) (j.val - (p.val + 1)) * diffJet (w′) p.val
                else 0 := Finset.sum_add_distrib
          _ = linearDiffOp a (h 0) * w +
              ∑ p : Fin (r + 1), ∑ j : Fin (r + 2),
                (if p.val < j.val then
                  a j * ((Nat.choose j.val (p.val + 1) : ℕ) : L) *
                    diffJet (h 0) (j.val - (p.val + 1))
                else 0) * diffJet (w′) p.val := by
              rw [← Finset.sum_mul, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> simp
          _ = linearDiffOp a (h 0) * w + linearDiffOp b (w′) := by
              congr 1
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [← Finset.sum_mul]
      have hg_ker : ∀ i : Fin n, linearDiffOp b (g i) = 0 := fun i => by
        have hmul : h 0 * u i = h i.succ := mul_div_cancel₀ _ hh0
        have heq := hred (u i)
        rw [hmul, hker i.succ, hker 0, zero_mul, zero_add] at heq
        exact heq.symm
      have hle : n ≤ r := ih b hb_lead g hg_ind hg_ker
      omega

/-! ### 4.2 Minimal-ADE Separant Extraction & Intrinsic Alien-Derivation Obstructions -/

private lemma pderiv_ne_zero_of_mem_vars {K : Type*} [Field K] [CharZero K] {ι : Type*}
    {P : MvPolynomial ι K} {i : ι} (hi : i ∈ P.vars) :
    MvPolynomial.pderiv i P ≠ 0 := by
  classical
  obtain ⟨m, hm_supp, hm_i⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
  let m' : ι →₀ ℕ := m - Finsupp.single i 1
  have hm_pos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm_i)
  have hadd : m' + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [m', hj]
  intro h0
  have hc := congrArg (fun Q : MvPolynomial ι K => Q.coeff m') h0
  rw [MvPolynomial.coeff_pderiv, hadd] at hc
  have hcz : (0 : MvPolynomial ι K).coeff m' = 0 := by simp
  rw [hcz] at hc
  have hcm : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm_supp
  have hcast : ((m' i : K) + 1) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact mul_ne_zero hcm hcast hc

private lemma totalDegree_pderiv_lt {K : Type*} [Field K] {ι : Type*}
    {P : MvPolynomial ι K} {i : ι} (hP : MvPolynomial.pderiv i P ≠ 0) :
    (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  classical
  have hne : (MvPolynomial.pderiv i P).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hP
    apply MvPolynomial.ext
    intro m
    have hcz : (0 : MvPolynomial ι K).coeff m = 0 := by simp
    rw [hcz]
    by_contra hc
    have hmem : m ∈ (MvPolynomial.pderiv i P).support := MvPolynomial.mem_support_iff.mpr hc
    rw [hemp] at hmem
    exact Finset.notMem_empty m hmem
  obtain ⟨m', hm'_supp, hm'_eq⟩ :=
    Finset.exists_mem_eq_sup _ hne (fun s : ι →₀ ℕ => s.sum fun _ e => e)
  have hc_ne : (MvPolynomial.pderiv i P).coeff m' ≠ 0 := MvPolynomial.mem_support_iff.mp hm'_supp
  rw [MvPolynomial.coeff_pderiv] at hc_ne
  have hP_ne : P.coeff (m' + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hc_ne
  have hm_supp : m' + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hP_ne
  have hsum : (m' + Finsupp.single i 1).sum (fun _ e => e) = m'.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have hle : (m' + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : ι →₀ ℕ => s.sum fun _ e => e) hm_supp
  change (MvPolynomial.pderiv i P).support.sup (fun s : ι →₀ ℕ => s.sum fun _ e => e) < P.totalDegree
  rw [hm'_eq]
  omega

/-- **Minimal-ADE Separant Extraction (Char 0):**
If `f` satisfies a nonzero polynomial ADE `P` of order `r` over a char-0 field `K`, then there
exist `r₀ ≤ r` and a nonzero `Q : MvPolynomial (Fin (r₀ + 1)) K` satisfied by `f` whose top
separant `∂Q/∂X_{r₀}` does NOT vanish at `diffJet f`. -/
theorem minimal_ade_separant_ne_zero
    {K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L] [Differential L]
    {r : ℕ} {f : L} {P : MvPolynomial (Fin (r + 1)) K} (hP0 : P ≠ 0)
    (hPval : MvPolynomial.aeval (fun j : Fin (r + 1) => diffJet f j.val) P = 0) :
    ∃ (r₀ : ℕ) (_ : r₀ ≤ r) (Q : MvPolynomial (Fin (r₀ + 1)) K),
      Q ≠ 0 ∧
      MvPolynomial.aeval (fun j : Fin (r₀ + 1) => diffJet f j.val) Q = 0 ∧
      MvPolynomial.aeval (fun j : Fin (r₀ + 1) => diffJet f j.val)
        (MvPolynomial.pderiv (Fin.last r₀) Q) ≠ 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ R : MvPolynomial (Fin (r + 1)) K,
      R.totalDegree = d ∧ R ≠ 0 ∧
      MvPolynomial.aeval (fun j : Fin (r + 1) => diffJet f j.val) R = 0 :=
    ⟨P.totalDegree, P, rfl, hP0, hPval⟩
  obtain ⟨Pmin, hdeg, hne, hval⟩ := Nat.find_spec hex
  have hvars_ne : Pmin.vars.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have htd : Pmin.totalDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro m hm
      have hz : m.sum (fun _ e => e) = 0 := by
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjv : j ∈ Pmin.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨m, hm, hj⟩
        rw [hemp] at hjv
        exact absurd hjv (Finset.notMem_empty j)
      omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
    have hc0 : Pmin.coeff 0 ≠ 0 := fun h0 => hne (hC.trans (by rw [h0, map_zero]))
    have hev : algebraMap K L (Pmin.coeff 0) = 0 := by
      have := hval; rw [hC, MvPolynomial.aeval_C] at this; exact this
    exact hc0 ((algebraMap K L).injective (hev.trans (map_zero _).symm))
  obtain ⟨j₀, hj₀_mem, hj₀_sup⟩ := Finset.exists_mem_eq_sup Pmin.vars hvars_ne (fun j : Fin (r + 1) => j.val)
  set r₀ : ℕ := j₀.val with hr₀_def
  have hr₀_le : r₀ ≤ r := Nat.lt_succ_iff.mp j₀.isLt
  have hvars_le : ∀ j ∈ Pmin.vars, j.val ≤ r₀ := fun j hj => by
    have := Finset.le_sup (f := fun i : Fin (r + 1) => i.val) hj
    rw [hj₀_sup] at this
    exact this
  let emb : Fin (r₀ + 1) → Fin (r + 1) := Fin.castLE (Nat.succ_le_succ hr₀_le)
  have hemb_inj : Function.Injective emb := fun a b h =>
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  let proj : Fin (r + 1) → Fin (r₀ + 1) := fun j =>
    if h : j.val < r₀ + 1 then ⟨j.val, h⟩ else ⟨0, Nat.zero_lt_succ r₀⟩
  let Q : MvPolynomial (Fin (r₀ + 1)) K := MvPolynomial.rename proj Pmin
  have hren : MvPolynomial.rename emb Q = Pmin := by
    rw [MvPolynomial.rename_rename, Pmin.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.rename_monomial]
    refine congrArg (fun d => MvPolynomial.monomial d (Pmin.coeff m)) ?_
    rw [← Finsupp.sum_single m, Finsupp.mapDomain_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only
    rw [Finsupp.mapDomain_single]
    have hjv : j ∈ Pmin.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨m, hm, hj⟩
    have hjlt : j.val < r₀ + 1 := Nat.lt_succ_of_le (hvars_le j hjv)
    have hcomp : emb (proj j) = j := by
      apply Fin.ext
      change (if h : j.val < r₀ + 1 then (⟨j.val, h⟩ : Fin (r₀ + 1)) else ⟨0, _⟩).val = j.val
      simp [hjlt]
    rw [Function.comp_apply, hcomp]
  have hQ0 : Q ≠ 0 := fun h0 => hne (by rw [← hren, h0, map_zero])
  have hcomp_emb : (fun j : Fin (r + 1) => diffJet f j.val) ∘ emb =
      (fun j : Fin (r₀ + 1) => diffJet f j.val) := funext fun _ => rfl
  have hQval : MvPolynomial.aeval (fun j : Fin (r₀ + 1) => diffJet f j.val) Q = 0 := by
    have := congrArg (MvPolynomial.aeval (fun j : Fin (r + 1) => diffJet f j.val)) hren
    rw [MvPolynomial.aeval_rename, hcomp_emb] at this
    exact this.trans hval
  have hemb_last : emb (Fin.last r₀) = j₀ := Fin.ext hr₀_def.symm
  have hpderiv_ren : MvPolynomial.rename emb (MvPolynomial.pderiv (Fin.last r₀) Q) =
      MvPolynomial.pderiv j₀ Pmin := by
    rw [← hemb_last, ← MvPolynomial.pderiv_rename hemb_inj, hren]
  have hpderiv_ne : MvPolynomial.pderiv j₀ Pmin ≠ 0 := pderiv_ne_zero_of_mem_vars hj₀_mem
  have hpderiv_td : (MvPolynomial.pderiv j₀ Pmin).totalDegree < Pmin.totalDegree :=
    totalDegree_pderiv_lt hpderiv_ne
  have hpderiv_val_ne :
      MvPolynomial.aeval (fun j : Fin (r + 1) => diffJet f j.val)
        (MvPolynomial.pderiv j₀ Pmin) ≠ 0 := by
    intro h0
    rw [hdeg] at hpderiv_td
    exact Nat.find_min hex hpderiv_td ⟨MvPolynomial.pderiv j₀ Pmin, rfl, hpderiv_ne, h0⟩
  refine ⟨r₀, hr₀_le, Q, hQ0, hQval, ?_⟩
  intro h0
  apply hpderiv_val_ne
  have := congrArg (MvPolynomial.aeval (fun j : Fin (r + 1) => diffJet f j.val)) hpderiv_ren
  rw [MvPolynomial.aeval_rename, hcomp_emb] at this
  exact this.symm.trans h0

/-- **Intrinsic Commuting Differential `K`-Derivation (Formalizing Écalle's Alien Derivations):**
A `K`-derivation `δ : Derivation K L L` that commutes with the base derivation `D` of `L`:
`δ (x′) = (δ x)′` for all `x ∈ L`. In Écalle's resurgent calculus, each pointed alien derivation
`e^{-ω u} Δ_ω` is a `ℂ(u)`-derivation commuting with `d/du`.

Crucially, this definition is **100% intrinsic to `(K, L, D)` and `f`**: it makes NO reference to
any algebraic differential equation or linearized variational operator `L_f`, avoiding circularity
when `f` is D-transcendental. -/
@[expose] def IsCommutingDiffDeriv (K : Type*) {L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] [Differential L] (δ : Derivation K L L) : Prop :=
  ∀ x : L, δ (x′) = (δ x)′

lemma commutingDiffDeriv_diffJet {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] [Differential L] {δ : Derivation K L L}
    (hδ : IsCommutingDiffDeriv K δ) (x : L) (n : ℕ) :
    δ (diffJet x n) = diffJet (δ x) n := by
  induction n with
  | zero => simp [diffJet]
  | succ n ih => rw [diffJet_succ, diffJet_succ, hδ, ih]

/-- Multivariate chain rule for ANY `K`-derivation `δ : Derivation K L L` applied to a polynomial
`P : MvPolynomial ι K` evaluated at `v : ι → L`. -/
lemma derivation_aeval_mvPolynomial {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    {ι : Type*} [Fintype ι] (δ : Derivation K L L) (v : ι → L) (P : MvPolynomial ι K) :
    δ (MvPolynomial.aeval v P) =
      ∑ j : ι, MvPolynomial.aeval v (MvPolynomial.pderiv j P) * δ (v j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [Derivation.map_algebraMap]
  | add Q₁ Q₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X Q i hQ =>
    rw [map_mul, MvPolynomial.aeval_X, δ.leibniz, smul_eq_mul, smul_eq_mul, hQ]
    have hsum : ∑ j : ι, MvPolynomial.aeval v (MvPolynomial.pderiv j (Q * MvPolynomial.X i)) * δ (v j) =
        MvPolynomial.aeval v Q * δ (v i) +
        v i * ∑ j : ι, MvPolynomial.aeval v (MvPolynomial.pderiv j Q) * δ (v j) := by
      have hterm : ∀ j : ι,
          MvPolynomial.aeval v (MvPolynomial.pderiv j (Q * MvPolynomial.X i)) * δ (v j) =
          (if j = i then MvPolynomial.aeval v Q * δ (v i) else 0) +
          v i * (MvPolynomial.aeval v (MvPolynomial.pderiv j Q) * δ (v j)) := by
        intro j
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X]
        by_cases hji : j = i
        · subst hji; simp; ring
        · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hji), hji]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_ite_eq']
      simp
    rw [hsum]

/-- If `f` satisfies a polynomial ADE `P(f, f′, ..., f^{(r)}) = 0` over `K`, then for EVERY
commuting differential `K`-derivation `δ`, the image `δ f` lies in the first-order linearized
variational kernel `ker(L_P)`. -/
theorem commutingDiffDeriv_mem_variational_ker
    {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] [Differential L]
    {r : ℕ} {f : L} {P : MvPolynomial (Fin (r + 1)) K}
    (hPval : MvPolynomial.aeval (fun j : Fin (r + 1) => diffJet f j.val) P = 0)
    {δ : Derivation K L L} (hδ : IsCommutingDiffDeriv K δ) :
    linearDiffOp
      (fun j : Fin (r + 1) =>
        MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet f i.val) (MvPolynomial.pderiv j P))
      (δ f) = 0 := by
  have h := derivation_aeval_mvPolynomial δ (fun j : Fin (r + 1) => diffJet f j.val) P
  rw [hPval, map_zero] at h
  rw [linearDiffOp]
  have hconv : ∀ j : Fin (r + 1),
      MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet f i.val) (MvPolynomial.pderiv j P) *
        diffJet (δ f) j.val =
      MvPolynomial.aeval (fun i : Fin (r + 1) => diffJet f i.val) (MvPolynomial.pderiv j P) *
        δ (diffJet f j.val) := fun j => by
    rw [commutingDiffDeriv_diffJet hδ f j.val]
  simp_rw [hconv]
  exact h.symm

/-- **Quantitative ADE-Order Lower Bound from Intrinsic Alien-Derivation Rank (`m ≤ r`):**
Let `K → L` be a characteristic-0 differential field extension and `f ∈ L`. Suppose `f` admits `m`
intrinsic commuting differential `K`-derivations `δ_k : Derivation K L L` (`δ_k ∘ D = D ∘ δ_k`)
whose images `δ_k f` are linearly independent over `constSubfield L`. Then EVERY nonzero polynomial
ADE `P` of order `r` over `K` satisfied by `f` must have order **`m ≤ r`**.

This theorem is completely non-circular: the hypothesis mentions only `f` and commuting
`K`-derivations on `(L, D)`, with no reference to `P` or its variational operator. -/
theorem ade_order_ge_alien_rank
    {K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L] [Differential L]
    {f : L} {m r : ℕ}
    (δ : Fin m → Derivation K L L)
    (hδ : ∀ k : Fin m, IsCommutingDiffDeriv K (δ k))
    (hind : LinearIndependent (constSubfield L) (fun k : Fin m => δ k f))
    (P : MvPolynomial (Fin (r + 1)) K) (hP0 : P ≠ 0)
    (hPval : MvPolynomial.aeval (fun j : Fin (r + 1) => diffJet f j.val) P = 0) :
    m ≤ r := by
  obtain ⟨r₀, hr₀_le, Q, _, hQval, hQsep⟩ := minimal_ade_separant_ne_zero hP0 hPval
  let a : Fin (r₀ + 1) → L := fun j =>
    MvPolynomial.aeval (fun i : Fin (r₀ + 1) => diffJet f i.val) (MvPolynomial.pderiv j Q)
  have hker : ∀ k : Fin m, linearDiffOp a (δ k f) = 0 := fun k =>
    commutingDiffDeriv_mem_variational_ker hQval (hδ k)
  exact (linearDiffOp_ker_card_le a hQsep (fun k => δ k f) hind hker).trans hr₀_le

/-- **Intrinsic Non-Circular D-Transcendence Criterion from Unbounded Alien-Derivation Rank:**
If for every `m : ℕ` there exist `m` commuting differential `K`-derivations `δ_k` whose images
`δ_k f` are linearly independent over `constSubfield L`, then `f` is **D-transcendental over `K`**. -/
theorem dTrans_of_unbounded_alien_rank
    {K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L] [Differential L]
    {f : L}
    (hunb : ∀ m : ℕ, ∃ δ : Fin m → Derivation K L L,
      (∀ k : Fin m, IsCommutingDiffDeriv K (δ k)) ∧
      LinearIndependent (constSubfield L) (fun k : Fin m => δ k f)) :
    IsDTransOver K f := by
  rintro ⟨r, P, hP0, hPval⟩
  obtain ⟨δ, hδ, hind⟩ := hunb (r + 1)
  have hle := ade_order_ge_alien_rank δ hδ hind P hP0 hPval
  omega

/-! ### 4.3 Concrete Exponential Stokes / Instanton Modes on `(U, ∞)` -/

/-- A concrete real-analytic exponential Stokes / instanton mode on `(U, ∞)` with Borel action
`ω : ℝ`, algebraic prefactor exponent `α : ℝ`, and nonzero leading Stokes amplitude `c : ℂ`:
`h(u) ~ c · e^{-ω u} · u^{-α}` as `u → +∞` (equivalently `e^{ω u} u^α h(u) → c ≠ 0`). -/
@[expose] def IsStokesMode (U : ℝ) (ω α : ℝ) (c : ℂ) (h : ℝ → ℂ) : Prop :=
  AnalyticOnNhd ℝ h (Set.Ioi U) ∧
  c ≠ 0 ∧
  Filter.Tendsto (fun u : ℝ => ((Real.exp (ω * u) * u ^ α : ℝ) : ℂ) * h u)
    Filter.atTop (𝓝 c)

/-- Exponential Stokes modes at pairwise distinct Borel actions `ω_1, ..., ω_m ∈ ℝ` are
`ℂ`-linearly independent on `(U, ∞)`. -/
theorem stokesModes_linearIndependent_complex
    {U : ℝ} {m : ℕ} {ω α : Fin m → ℝ} {c : Fin m → ℂ} {h : Fin m → ℝ → ℂ}
    (hω : Function.Injective ω)
    (hmode : ∀ k : Fin m, IsStokesMode U (ω k) (α k) (c k) (h k))
    (d : Fin m → ℂ)
    (hzero : ∀ u ∈ Set.Ioi U, ∑ k : Fin m, d k * h k u = 0) :
    ∀ k : Fin m, d k = 0 := by
  classical
  by_contra hne
  push Not at hne
  let S : Finset (Fin m) := Finset.univ.filter (fun k => d k ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image S ω hSne
  have hdk₀ : d k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hterm_lim : ∀ k ∈ S,
      Filter.Tendsto
        (fun u : ℝ =>
          ((Real.exp (ω k₀ * u) * u ^ (α k₀) : ℝ) : ℂ) * (d k * h k u))
        Filter.atTop (𝓝 (if k = k₀ then d k₀ * c k₀ else 0)) := by
    intro k hk
    by_cases hkk₀ : k = k₀
    · subst hkk₀
      simp only [↓reduceIte]
      have h1 := ((hmode k).2.2).const_mul (d k)
      refine h1.congr fun u => ?_
      ring
    · simp only [hkk₀, ↓reduceIte]
      have hle : ω k₀ ≤ ω k := hk₀_min k hk
      have hne_ω : ω k₀ ≠ ω k := fun heq => hkk₀ (hω heq.symm)
      have hΔ : 0 < ω k - ω k₀ := sub_pos.mpr (lt_of_le_of_ne hle hne_ω)
      have hdecay_real :
          Filter.Tendsto (fun u : ℝ => u ^ (α k₀ - α k) * Real.exp (-(ω k - ω k₀) * u))
            Filter.atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α k₀ - α k) (ω k - ω k₀) hΔ
      have hdecay_C :
          Filter.Tendsto
            (fun u : ℝ => ((u ^ (α k₀ - α k) * Real.exp (-(ω k - ω k₀) * u) : ℝ) : ℂ))
            Filter.atTop (𝓝 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).comp hdecay_real
      have hprod := (hdecay_C.mul (hmode k).2.2).const_mul (d k)
      simp only [zero_mul, mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      have hpow_eq : u ^ (α k₀ - α k) * u ^ (α k) = u ^ (α k₀) := by
        rw [← Real.rpow_add hu, sub_add_cancel]
      have hexp_eq : Real.exp (-(ω k - ω k₀) * u) * Real.exp (ω k * u) = Real.exp (ω k₀ * u) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hreal :
          (u ^ (α k₀ - α k) * Real.exp (-(ω k - ω k₀) * u)) *
            (Real.exp (ω k * u) * u ^ (α k)) =
          Real.exp (ω k₀ * u) * u ^ (α k₀) := by
        calc (u ^ (α k₀ - α k) * Real.exp (-(ω k - ω k₀) * u)) *
              (Real.exp (ω k * u) * u ^ (α k))
            = (Real.exp (-(ω k - ω k₀) * u) * Real.exp (ω k * u)) *
              (u ^ (α k₀ - α k) * u ^ (α k)) := by ring
          _ = Real.exp (ω k₀ * u) * u ^ (α k₀) := by rw [hexp_eq, hpow_eq]
      calc d k * (((u ^ (α k₀ - α k) * Real.exp (-(ω k - ω k₀) * u) : ℝ) : ℂ) *
            (((Real.exp (ω k * u) * u ^ (α k) : ℝ) : ℂ) * h k u))
          = d k * ((((u ^ (α k₀ - α k) * Real.exp (-(ω k - ω k₀) * u)) *
              (Real.exp (ω k * u) * u ^ (α k)) : ℝ) : ℂ) * h k u) := by
              push_cast; ring
        _ = ((Real.exp (ω k₀ * u) * u ^ (α k₀) : ℝ) : ℂ) * (d k * h k u) := by
              rw [hreal]; ring
  have hsum_lim :
      Filter.Tendsto
        (fun u : ℝ => ∑ k ∈ S,
          ((Real.exp (ω k₀ * u) * u ^ (α k₀) : ℝ) : ℂ) * (d k * h k u))
        Filter.atTop (𝓝 (d k₀ * c k₀)) := by
    have h1 := tendsto_finset_sum_aux S hterm_lim
    have hsum_eq : ∑ k ∈ S, (if k = k₀ then d k₀ * c k₀ else (0 : ℂ)) = d k₀ * c k₀ := by
      rw [Finset.sum_ite_eq' S k₀]
      simp [hk₀_mem]
    rwa [hsum_eq] at h1
  have hsum_zero :
      Filter.Tendsto
        (fun u : ℝ => ∑ k ∈ S,
          ((Real.exp (ω k₀ * u) * u ^ (α k₀) : ℝ) : ℂ) * (d k * h k u))
        Filter.atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop U] with u hu
    rw [← Finset.mul_sum]
    have hSsum : ∑ k ∈ S, d k * h k u = ∑ k : Fin m, d k * h k u := by
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hkS => ?_
      have hdk : d k = 0 := by
        by_contra hnz
        exact hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnz⟩)
      simp [hdk]
    rw [hSsum, hzero u hu, mul_zero]
  have h0 : d k₀ * c k₀ = 0 := tendsto_nhds_unique hsum_lim hsum_zero
  exact mul_ne_zero hdk₀ (hmode k₀).2.1 h0

/-- Exponential Stokes modes at pairwise distinct Borel actions `ω_1, ..., ω_m ∈ ℝ` are linearly
independent in `RayMero U` over its constant subfield `constSubfield (RayMero U) = ℂ`. -/
theorem stokesModes_linearIndependent
    {U : ℝ} {m : ℕ} {ω α : Fin m → ℝ} {c : Fin m → ℂ} {h : Fin m → ℝ → ℂ}
    (hω : Function.Injective ω)
    (hmode : ∀ k : Fin m, IsStokesMode U (ω k) (α k) (c k) (h k)) :
    letI := rayMeroDifferential U
    LinearIndependent (constSubfield (RayMero U))
      (fun k : Fin m => toRayMero U (h k) (hmode k).1) := by
  let _ := rayMeroDifferential U
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum
  have hconst : ∀ k : Fin m, ∃ z : ℂ, (coeff k : RayMero U) = algebraMap ℂ (RayMero U) z :=
    fun k => (rayMero_deriv_eq_zero_iff U (coeff k : RayMero U)).mp (coeff k).2
  choose d hd using hconst
  have hsum_R :
      ∑ k : Fin m,
        algebraMap ℂ (RayAnalytic U) (d k) * RayAnalytic.ofAnalytic (h k) (hmode k).1 = 0 := by
    apply IsFractionRing.injective (RayAnalytic U) (RayMero U)
    rw [RingHom.map_zero, ringHom_map_sum_aux]
    have hterm : ∀ k : Fin m,
        algebraMap (RayAnalytic U) (RayMero U)
          (algebraMap ℂ (RayAnalytic U) (d k) * RayAnalytic.ofAnalytic (h k) (hmode k).1) =
        coeff k • toRayMero U (h k) (hmode k).1 := fun k => by
      rw [RingHom.map_mul, ← IsScalarTower.algebraMap_apply ℂ (RayAnalytic U) (RayMero U), ← hd k]
      rfl
    simp_rw [hterm]
    exact hsum
  have hzero_pt : ∀ u ∈ Set.Ioi U, ∑ k : Fin m, d k * h k u = 0 := fun u hu => by
    have hv := congrArg (fun a : RayAnalytic U => a.1 ⟨u, hu⟩) hsum_R
    have heval :
        (∑ k : Fin m,
          algebraMap ℂ (RayAnalytic U) (d k) * RayAnalytic.ofAnalytic (h k) (hmode k).1).1 ⟨u, hu⟩ =
        ∑ k : Fin m, d k * h k u := by
      have hfin : ∀ (s : Finset (Fin m)) (g : Fin m → RayAnalytic U),
          (∑ k ∈ s, g k).1 ⟨u, hu⟩ = ∑ k ∈ s, (g k).1 ⟨u, hu⟩ := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact congrArg₂ (· + ·) rfl ih
      rw [hfin]
      refine Finset.sum_congr rfl fun k _ => rfl
    rw [heval] at hv
    exact hv
  have hd0 := stokesModes_linearIndependent_complex hω hmode d hzero_pt
  intro k
  apply Subtype.ext
  rw [hd k, hd0 k, RingHom.map_zero]
  rfl

/-- Concrete first-order linearized variational operator `L_P(h)(u)` of a polynomial ADE
`P ∈ ℂ[u][Y_0, ..., Y_r]` evaluated along a real-analytic function `F : ℝ → ℂ`. -/
@[expose] def analyticVariationalOp {r : ℕ}
    (P : MvPolynomial (Fin (r + 1)) (Polynomial ℂ)) (F h : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∑ j : Fin (r + 1),
    MvPolynomial.eval₂ (Polynomial.aeval (u : ℂ)).toRingHom
      (fun i : Fin (r + 1) => iteratedDeriv i.val F u) (MvPolynomial.pderiv j P) *
    iteratedDeriv j.val h u

/-- **Quantitative ADE-Order Lower Bound from Linearized Stokes Modes (`m ≤ r`):**
Suppose `F : ℝ → ℂ` is real-analytic on `(U, ∞)` and satisfies a polynomial ADE
`P ∈ ℂ[u][Y_0, ..., Y_r]` whose top separant `∂P/∂X_r` does not vanish identically along `F` on
`(U, ∞)` (guaranteed automatically for any minimal-degree ADE by `minimal_ade_separant_ne_zero`).
Then ANY `m` real-analytic exponential Stokes / instanton modes `h_k(u) ~ c_k e^{-ω_k u} u^{-α_k}`
at pairwise distinct Borel actions `ω_k` lying in the first-order linearized variational kernel
`ker(L_P)` satisfy **`m ≤ r`**.

**Mathematical precision (Painlevé I vs. `Γ(u)`, Borel lattice rank vs. `dim ker L_F`, and
`PakPrimes.HigherOrderStokes`):**
- Why the invariant is the dimension of the **first-order linearized variational kernel
  `ker(L_P)`** rather than the rank of the Borel singularity lattice: BOTH Painlevé I
  (`y'' = 6y² + u`, order-2 tame) and `Γ(u)` (wild) have rank-1 Borel lattices `{m ω₁}`. In
  Painlevé I, however, the higher `m ≥ 2` singularities are **nonlinear multi-instantons**
  satisfying inhomogeneous equations `L_P(h_m) = ∑_{j+k=m} 6 h_j h_k` (NOT `L_P(h_m) = 0`), so
  `dim ker(L_P) = 2 ≤ r` stays bounded by the order. By contrast, for `Γ(u)`, Euler products, and
  mock/false theta series, all `m ≥ 1` poles enter linearly in `ker(L_P)`.
- Connection to `PakPrimes.HigherOrderStokes.higher_order_stokes_vandermonde_no_ade_zero`: for
  isolated Borel pole combs, minimizing `Y`-total-degree forces lower-pole shift operators
  `L_op (polePoly m) (ω m) Pmin` to vanish identically, so the Taylor shift (`h_shift_sum`)
  eliminates all nonlinear cross-terms from earlier poles `m < n` and rules out Painlevé-type
  nonlinear multi-instanton cancellation.
- Classical context: this generalizes the Picard–Vessiot / differential Galois dimension bound
  for linear ODEs (`dim ker L = r`) to nonlinear ADEs via their linearized variational equation
  (the Lie-algebra / tangent level of Malgrange's differential Galois groupoid).
- Non-circularity: this theorem is a conditional bound *given* an ADE `P` and its variational
  operator `L_P`; for an **intrinsic, non-circular** D-transcendence criterion that does NOT
  presuppose any ADE or `L_P`, see `ade_order_ge_alien_rank`, `dTrans_of_unbounded_alien_rank`,
  and `dTrans_of_unbounded_stokes_rank`. -/
theorem ade_order_ge_stokes_rank
    {U : ℝ} {r m : ℕ} {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Set.Ioi U))
    (P : MvPolynomial (Fin (r + 1)) (Polynomial ℂ))
    (hsep : ∃ u₀ ∈ Set.Ioi U,
      MvPolynomial.eval₂ (Polynomial.aeval (u₀ : ℂ)).toRingHom
        (fun i : Fin (r + 1) => iteratedDeriv i.val F u₀)
        (MvPolynomial.pderiv (Fin.last r) P) ≠ 0)
    {ω α : Fin m → ℝ} {c : Fin m → ℂ} {h : Fin m → ℝ → ℂ}
    (hω : Function.Injective ω)
    (hmode : ∀ k : Fin m, IsStokesMode U (ω k) (α k) (c k) (h k))
    (hker : ∀ k : Fin m, ∀ u ∈ Set.Ioi U, analyticVariationalOp P F (h k) u = 0) :
    m ≤ r := by
  let _ := RayAnalytic.instDifferential (U := U)
  let _ := rayMeroDifferential U
  have hDA : DifferentialAlgebra (RayAnalytic U) (RayMero U) :=
    fracFieldDifferentialAlgebra (RayAnalytic U) (RayMero U)
  let aR : Fin (r + 1) → RayAnalytic U := fun j =>
    MvPolynomial.eval₂ (Polynomial.aeval (RayAnalytic.coord U)).toRingHom
      (fun i : Fin (r + 1) =>
        RayAnalytic.ofAnalytic (iteratedDeriv i.val F)
          (RayAnalytic.analyticOnNhd_iteratedDeriv F hF i.val))
      (MvPolynomial.pderiv j P)
  let a : Fin (r + 1) → RayMero U := fun j => algebraMap (RayAnalytic U) (RayMero U) (aR j)
  have hval_eval : ∀ (u : ℝ) (hu : u ∈ Set.Ioi U)
      (R : MvPolynomial (Fin (r + 1)) (Polynomial ℂ)),
      (MvPolynomial.eval₂ (Polynomial.aeval (RayAnalytic.coord U)).toRingHom
        (fun i : Fin (r + 1) =>
          RayAnalytic.ofAnalytic (iteratedDeriv i.val F)
            (RayAnalytic.analyticOnNhd_iteratedDeriv F hF i.val)) R).1 ⟨u, hu⟩ =
      MvPolynomial.eval₂ (Polynomial.aeval (u : ℂ)).toRingHom
        (fun i : Fin (r + 1) => iteratedDeriv i.val F u) R := by
    intro u hu R
    induction R using MvPolynomial.induction_on with
    | C q =>
      simp only [MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
      | monomial k z =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
        have hpow : ∀ n : ℕ, ((RayAnalytic.coord U) ^ n).1 ⟨u, hu⟩ = (u : ℂ) ^ n := fun n => by
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [pow_succ, pow_succ]
            change ((RayAnalytic.coord U) ^ n).1 ⟨u, hu⟩ * (RayAnalytic.coord U).1 ⟨u, hu⟩ = _
            rw [ihn]; rfl
        change z * ((RayAnalytic.coord U) ^ k).1 ⟨u, hu⟩ = z * (u : ℂ) ^ k
        rw [hpow k]
    | add R₁ R₂ h₁ h₂ =>
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | mul_X R₁ i h₁ =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      exact congrArg₂ (· * ·) h₁ rfl
  have ha_lead : a (Fin.last r) ≠ 0 := by
    intro h0
    have hR0 : aR (Fin.last r) = 0 :=
      IsFractionRing.injective (RayAnalytic U) (RayMero U) (h0.trans (RingHom.map_zero _).symm)
    obtain ⟨u₀, hu₀, hne₀⟩ := hsep
    have hv := congrArg (fun x : RayAnalytic U => x.1 ⟨u₀, hu₀⟩) hR0
    rw [hval_eval u₀ hu₀ (MvPolynomial.pderiv (Fin.last r) P)] at hv
    exact hne₀ hv
  have hker_mero : ∀ k : Fin m, linearDiffOp a (toRayMero U (h k) (hmode k).1) = 0 := by
    intro k
    have hjet : ∀ j : Fin (r + 1),
        diffJet (toRayMero U (h k) (hmode k).1) j.val =
        toRayMero U (iteratedDeriv j.val (h k))
          (RayAnalytic.analyticOnNhd_iteratedDeriv (h k) (hmode k).1 j.val) := fun j => by
      dsimp only [toRayMero]
      rw [diffJet_algebraMap, RayAnalytic.diffJet_ofAnalytic]
    have hsum_R :
        ∑ j : Fin (r + 1),
          aR j * RayAnalytic.ofAnalytic (iteratedDeriv j.val (h k))
            (RayAnalytic.analyticOnNhd_iteratedDeriv (h k) (hmode k).1 j.val) = 0 := by
      refine RayAnalytic.ext_val fun ⟨u, hu⟩ => ?_
      have hfin : ∀ (s : Finset (Fin (r + 1))) (g : Fin (r + 1) → RayAnalytic U),
          (∑ j ∈ s, g j).1 ⟨u, hu⟩ = ∑ j ∈ s, (g j).1 ⟨u, hu⟩ := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons b s hb ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact congrArg₂ (· + ·) rfl ih
      rw [hfin]
      have hterm : ∀ j : Fin (r + 1),
          (aR j * RayAnalytic.ofAnalytic (iteratedDeriv j.val (h k))
            (RayAnalytic.analyticOnNhd_iteratedDeriv (h k) (hmode k).1 j.val)).1 ⟨u, hu⟩ =
          MvPolynomial.eval₂ (Polynomial.aeval (u : ℂ)).toRingHom
            (fun i : Fin (r + 1) => iteratedDeriv i.val F u) (MvPolynomial.pderiv j P) *
          iteratedDeriv j.val (h k) u := fun j => by
        change (aR j).1 ⟨u, hu⟩ * iteratedDeriv j.val (h k) u = _
        rw [hval_eval u hu (MvPolynomial.pderiv j P)]
      simp_rw [hterm]
      exact hker k u hu
    rw [linearDiffOp]
    have hconv : ∀ j : Fin (r + 1),
        a j * diffJet (toRayMero U (h k) (hmode k).1) j.val =
        algebraMap (RayAnalytic U) (RayMero U)
          (aR j * RayAnalytic.ofAnalytic (iteratedDeriv j.val (h k))
            (RayAnalytic.analyticOnNhd_iteratedDeriv (h k) (hmode k).1 j.val)) := fun j => by
      rw [hjet j, RingHom.map_mul]; rfl
    simp_rw [hconv]
    rw [← ringHom_map_sum_aux, hsum_R, RingHom.map_zero]
  have hind := stokesModes_linearIndependent hω hmode
  exact linearDiffOp_ker_card_le a ha_lead
    (fun k => toRayMero U (h k) (hmode k).1) hind hker_mero

/-- **Concrete Intrinsic (Non-Circular) D-Transcendence Criterion via Stokes Modes on `(U, ∞)`:**
If `F : ℝ → ℂ` is real-analytic on `(U, ∞)` and, for every `m : ℕ`, `toRayMero U F hF` admits
`m` commuting differential `(rayRatFunc U)`-derivations `δ_k` (Écalle's pointed alien derivations)
whose images `δ_k (toRayMero U F hF)` are concrete exponential Stokes modes at pairwise distinct
Borel actions `ω_1, ..., ω_m ∈ ℝ`, then **`F` satisfies NO nonzero polynomial ADE over `ℂ[u]` on
`(U, ∞)`**. -/
theorem dTrans_of_unbounded_stokes_rank
    {U : ℝ} {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Set.Ioi U))
    (hunb : ∀ m : ℕ,
      letI := rayMeroDifferential U
      ∃ (δ : Fin m → Derivation (rayRatFunc U) (RayMero U) (RayMero U))
        (ω α : Fin m → ℝ) (c : Fin m → ℂ) (h : Fin m → ℝ → ℂ)
        (hmode : ∀ k : Fin m, IsStokesMode U (ω k) (α k) (c k) (h k)),
        (∀ k : Fin m, IsCommutingDiffDeriv (rayRatFunc U) (δ k)) ∧
        Function.Injective ω ∧
        ∀ k : Fin m, δ k (toRayMero U F hF) = toRayMero U (h k) (hmode k).1) :
    ¬ SatisfiesAnalyticADEOn (Set.Ioi U) F := by
  intro hF_ade
  let _ := rayMeroDifferential U
  have hDAlg : IsDAlgOver (rayRatFunc U) (toRayMero U F hF) :=
    (satisfiesAnalyticADEOn_Ioi_iff_isDAlgOver U F hF).mp hF_ade
  have hDTrans : IsDTransOver (rayRatFunc U) (toRayMero U F hF) := by
    apply dTrans_of_unbounded_alien_rank
    intro m
    obtain ⟨δ, ω, α, c, h, hmode, hδ, hω, hδ_eq⟩ := hunb m
    refine ⟨δ, hδ, ?_⟩
    have hfun : (fun k : Fin m => δ k (toRayMero U F hF)) =
        (fun k : Fin m => toRayMero U (h k) (hmode k).1) := funext hδ_eq
    rw [hfun]
    exact stokesModes_linearIndependent hω hmode
  exact hDTrans hDAlg

/-! ### 4.4 Joint Differential Independence, Kolchin Absorption & Compositional Spectral Obstructions -/

/-- **Joint Differential Independence (`JointDIndep`):**
A tuple `F : Fin k → L` in a differential field `(L, D)` is jointly differentially independent
over `K` if the entire infinite jet family `{(i, n) ↦ D^n (F i)}` is algebraically independent
over `K`. -/
@[expose] def JointDIndep (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential L] {k : ℕ} (F : Fin k → L) : Prop :=
  AlgebraicIndependent K (fun p : Fin k × ℕ => diffJet (F p.1) p.2)

/-- Equivalent characterization of `JointDIndep K F`: no nonzero multivariate polynomial in
`Fin k × Fin (r + 1)` variables over `K` vanishes on `(i, j) ↦ diffJet (F i) j`. -/
theorem jointDIndep_iff_no_mvPoly
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Differential L]
    {k : ℕ} (F : Fin k → L) :
    JointDIndep K F ↔
    ∀ (r : ℕ) (P : MvPolynomial (Fin k × Fin (r + 1)) K),
      MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) P = 0 →
      P = 0 := by
  classical
  constructor
  · intro hind r P hPval
    let emb : Fin k × Fin (r + 1) → Fin k × ℕ := fun p => (p.1, p.2.val)
    have hemb_inj : Function.Injective emb := fun a b h => by
      cases a; cases b
      simp only [emb, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext h.2)
    have hQval : MvPolynomial.aeval (fun p : Fin k × ℕ => diffJet (F p.1) p.2)
        (MvPolynomial.rename emb P) = 0 := by
      rw [MvPolynomial.aeval_rename]
      exact hPval
    have hQ0 : MvPolynomial.rename emb P = 0 := hind.eq_zero_of_aeval_eq_zero _ hQval
    exact MvPolynomial.rename_injective emb hemb_inj (by simpa using hQ0)
  · intro hno
    rw [JointDIndep, algebraicIndependent_iff]
    intro Q hQ
    by_contra hQ0
    let r : ℕ := Q.vars.sup (Prod.snd : Fin k × ℕ → ℕ)
    have hvars : ∀ p ∈ Q.vars, p.2 < r + 1 := fun p hp =>
      Nat.lt_succ_of_le (Finset.le_sup (f := (Prod.snd : Fin k × ℕ → ℕ)) hp)
    let emb : Fin k × Fin (r + 1) → Fin k × ℕ := fun p => (p.1, p.2.val)
    let proj : Fin k × ℕ → Fin k × Fin (r + 1) := fun p =>
      (p.1, if h : p.2 < r + 1 then ⟨p.2, h⟩ else ⟨0, Nat.zero_lt_succ r⟩)
    let P : MvPolynomial (Fin k × Fin (r + 1)) K := MvPolynomial.rename proj Q
    have hren : MvPolynomial.rename emb P = Q := by
      rw [MvPolynomial.rename_rename, Q.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.rename_monomial]
      refine congrArg (fun d => MvPolynomial.monomial d (Q.coeff m)) ?_
      rw [← Finsupp.sum_single m, Finsupp.mapDomain_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp only
      rw [Finsupp.mapDomain_single]
      have hpv : p ∈ Q.vars := (MvPolynomial.mem_vars_iff_mem_support p).mpr ⟨m, hm, hp⟩
      have hplt : p.2 < r + 1 := hvars p hpv
      have hcomp : emb (proj p) = p := by
        cases p with
        | mk i n =>
          simp only [emb, proj, hplt, ↓reduceDIte]
      rw [Function.comp_apply, hcomp]
    have hP0 : P ≠ 0 := fun h0 => hQ0 (by rw [← hren, h0, map_zero])
    have hPval : MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) P = 0 := by
      have := congrArg (MvPolynomial.aeval (fun p : Fin k × ℕ => diffJet (F p.1) p.2)) hren
      rw [MvPolynomial.aeval_rename] at this
      exact this.trans hQ
    exact hP0 (hno r P hPval)

/-- **Minimal-Degree Joint ADE Non-Degenerate Component Extraction:**
For any nonzero joint ADE `P : MvPolynomial (Fin k × Fin (r + 1)) K` over a char-0 field `K`
vanishing on `F : Fin k → L`, there exist a nonzero minimal-degree joint ADE `Q` of order `≤ r`,
a component `i₀ : Fin k`, and a maximal active order `r₀ ≤ r` for component `i₀` such that:
1. `aeval (jointJet F) (pderiv (i₀, r₀) Q) ≠ 0`, and
2. `pderiv (i₀, j) Q = 0` for every `j > r₀`. -/
theorem minimal_joint_ade_exists_nondeg_component
    {K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L] [Differential L]
    {k r : ℕ} {F : Fin k → L}
    {P : MvPolynomial (Fin k × Fin (r + 1)) K} (hP0 : P ≠ 0)
    (hPval : MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) P = 0) :
    ∃ (Q : MvPolynomial (Fin k × Fin (r + 1)) K) (i₀ : Fin k) (r₀ : ℕ) (hr₀ : r₀ ≤ r),
      Q ≠ 0 ∧
      MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) Q = 0 ∧
      MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val)
        (MvPolynomial.pderiv (i₀, ⟨r₀, Nat.lt_succ_of_le hr₀⟩) Q) ≠ 0 ∧
      ∀ j : Fin (r + 1), r₀ < j.val → MvPolynomial.pderiv (i₀, j) Q = 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ R : MvPolynomial (Fin k × Fin (r + 1)) K,
      R.totalDegree = d ∧ R ≠ 0 ∧
      MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) R = 0 :=
    ⟨P.totalDegree, P, rfl, hP0, hPval⟩
  obtain ⟨Q, hdeg, hQ0, hQval⟩ := Nat.find_spec hex
  have hvars_ne : Q.vars.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have htd : Q.totalDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro m hm
      have hz : m.sum (fun _ e => e) = 0 := by
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpv : p ∈ Q.vars := (MvPolynomial.mem_vars_iff_mem_support p).mpr ⟨m, hm, hp⟩
        rw [hemp] at hpv
        exact absurd hpv (Finset.notMem_empty p)
      omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
    have hc0 : Q.coeff 0 ≠ 0 := fun h0 => hQ0 (hC.trans (by rw [h0, map_zero]))
    have hev : algebraMap K L (Q.coeff 0) = 0 := by
      have := hQval; rw [hC, MvPolynomial.aeval_C] at this; exact this
    exact hc0 ((algebraMap K L).injective (hev.trans (map_zero _).symm))
  obtain ⟨⟨i₀, j₁⟩, hij₁⟩ := hvars_ne
  let S₀ : Finset (Fin k × Fin (r + 1)) := Q.vars.filter (fun p => p.1 = i₀)
  have hS₀_ne : S₀.Nonempty := ⟨(i₀, j₁), Finset.mem_filter.mpr ⟨hij₁, rfl⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_sup⟩ := Finset.exists_mem_eq_sup S₀ hS₀_ne (fun p => p.2.val)
  have hp₀_vars : p₀ ∈ Q.vars := (Finset.mem_filter.mp hp₀_mem).1
  have hp₀_fst : p₀.1 = i₀ := (Finset.mem_filter.mp hp₀_mem).2
  let r₀ : ℕ := p₀.2.val
  have hr₀ : r₀ ≤ r := Nat.lt_succ_iff.mp p₀.2.isLt
  have hp₀_eq : p₀ = (i₀, ⟨r₀, Nat.lt_succ_of_le hr₀⟩) := Prod.ext hp₀_fst (Fin.ext rfl)
  let Q' : MvPolynomial (Fin k × Fin (r + 1)) K := MvPolynomial.pderiv p₀ Q
  have hpderiv_ne : Q' ≠ 0 := pderiv_ne_zero_of_mem_vars hp₀_vars
  have hpderiv_td : Q'.totalDegree < Q.totalDegree := totalDegree_pderiv_lt hpderiv_ne
  have hpderiv_val_ne₀ :
      MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) Q' ≠ 0 := by
    intro h0
    have hex' : ∃ R : MvPolynomial (Fin k × Fin (r + 1)) K,
        R.totalDegree = Q'.totalDegree ∧ R ≠ 0 ∧
        MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) R = 0 :=
      ⟨Q', rfl, hpderiv_ne, h0⟩
    exact Nat.find_min hex (lt_of_lt_of_eq hpderiv_td hdeg) hex'
  have hpderiv_val_ne :
      MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val)
        (MvPolynomial.pderiv (i₀, ⟨r₀, Nat.lt_succ_of_le hr₀⟩) Q) ≠ 0 := by
    rwa [← hp₀_eq]
  refine ⟨Q, i₀, r₀, hr₀, hQ0, hQval, hpderiv_val_ne, ?_⟩
  intro j hj
  apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  intro hmem
  have hmemS : (i₀, j) ∈ S₀ := Finset.mem_filter.mpr ⟨hmem, rfl⟩
  have hle : j.val ≤ S₀.sup (fun p => p.2.val) := Finset.le_sup (f := fun p => p.2.val) hmemS
  rw [hp₀_sup] at hle
  omega

private lemma isDiffClosed_finset_sup {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L]
    {ι : Type*} (s : Finset ι) (f : ι → IntermediateField K L)
    (hf : ∀ i ∈ s, IsDiffClosed (f i)) :
    IsDiffClosed (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiffClosed_bot
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    exact isDiffClosed_sup (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma algebraicIndependent_of_trdeg_adjoin_eq
    {K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L]
    {ι : Type} [Fintype ι] (v : ι → L)
    (htr : (Fintype.card ι : Cardinal) ≤
      Cardinal.lift (trdeg K (IntermediateField.adjoin K (Set.range v)))) :
    AlgebraicIndependent K v := by
  classical
  by_contra hdep
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨P, hPval, hP0⟩ := hdep
  have hex : ∃ d : ℕ, ∃ Q : MvPolynomial ι K,
      Q.totalDegree = d ∧ Q ≠ 0 ∧ MvPolynomial.aeval v Q = 0 :=
    ⟨P.totalDegree, P, rfl, hP0, hPval⟩
  obtain ⟨Q, hdeg, hQ0, hQval⟩ := Nat.find_spec hex
  have hvars_ne : Q.vars.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have htd : Q.totalDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro m hm
      have hz : m.sum (fun _ e => e) = 0 := by
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hiv : i ∈ Q.vars := (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩
        rw [hemp] at hiv
        exact absurd hiv (Finset.notMem_empty i)
      omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
    have hc0 : Q.coeff 0 ≠ 0 := fun h0 => hQ0 (hC.trans (by rw [h0, map_zero]))
    have hev : algebraMap K L (Q.coeff 0) = 0 := by
      have := hQval; rw [hC, MvPolynomial.aeval_C] at this; exact this
    exact hc0 ((algebraMap K L).injective (hev.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ := hvars_ne
  let S₀ : Set L := v '' {j : ι | j ≠ i₀}
  let E₀ : IntermediateField K L := IntermediateField.adjoin K S₀
  let E : IntermediateField K L := IntermediateField.adjoin K (Set.range v)
  have hE₀E : E₀ ≤ E := IntermediateField.adjoin_le_iff.mpr fun x ⟨j, _, hx⟩ =>
    IntermediateField.subset_adjoin K (Set.range v) ⟨j, hx⟩
  let _ : Algebra E₀ E := (IntermediateField.inclusion hE₀E).toRingHom.toAlgebra
  have _ : IsScalarTower K E₀ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let valUni : ι → Polynomial E₀ := fun j =>
    if hj : j = i₀ then Polynomial.X
    else Polynomial.C ⟨v j, IntermediateField.subset_adjoin K S₀ ⟨j, hj, rfl⟩⟩
  let toUni : MvPolynomial ι K →+* Polynomial E₀ :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap K E₀)) valUni
  have htoUni_eval : ∀ R : MvPolynomial ι K,
      Polynomial.aeval (v i₀) (toUni R) = MvPolynomial.aeval v R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C c =>
      simp only [toUni, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.aeval_C,
        MvPolynomial.aeval_C]
      rfl
    | add R₁ R₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X R₁ j h₁ =>
      simp only [map_mul, MvPolynomial.aeval_X, h₁]
      congr 1
      dsimp only [toUni, valUni]
      rw [MvPolynomial.eval₂Hom_X']
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj]
  have htoUni_deriv : ∀ R : MvPolynomial ι K,
      (toUni R).derivative = toUni (MvPolynomial.pderiv i₀ R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C c => simp [toUni]
    | add R₁ R₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X R₁ j h₁ =>
      rw [map_mul, Polynomial.derivative_mul, h₁, MvPolynomial.pderiv_mul, map_add, map_mul]
      dsimp only [toUni, valUni]
      rw [MvPolynomial.eval₂Hom_X']
      by_cases hj : j = i₀
      · subst hj
        simp only [↓reduceDIte, Polynomial.derivative_X, mul_one, MvPolynomial.pderiv_X_self]
      · simp only [hj, ↓reduceDIte, Polynomial.derivative_C, mul_zero, add_zero,
          MvPolynomial.pderiv_X_of_ne hj, map_zero, mul_zero, add_zero]
  have hq_ne : toUni Q ≠ 0 := by
    intro h0
    have hderiv0 : (toUni Q).derivative = 0 := by rw [h0, Polynomial.derivative_zero]
    have hpderiv_ne : MvPolynomial.pderiv i₀ Q ≠ 0 := pderiv_ne_zero_of_mem_vars hi₀
    have hpderiv_td : (MvPolynomial.pderiv i₀ Q).totalDegree < Q.totalDegree :=
      totalDegree_pderiv_lt hpderiv_ne
    have hval0 : MvPolynomial.aeval v (MvPolynomial.pderiv i₀ Q) = 0 := by
      rw [← htoUni_eval, ← htoUni_deriv, hderiv0, map_zero]
    have hlt : (MvPolynomial.pderiv i₀ Q).totalDegree < Nat.find hex := hdeg ▸ hpderiv_td
    exact Nat.find_min hex hlt ⟨MvPolynomial.pderiv i₀ Q, rfl, hpderiv_ne, hval0⟩
  have hvi₀_alg : IsAlgebraic E₀ (v i₀) := ⟨toUni Q, hq_ne, (htoUni_eval Q).trans hQval⟩
  have hE_alg : Algebra.IsAlgebraic E₀ E := by
    have hE_le : E ≤ (IntermediateField.adjoin E₀ ({v i₀} : Set L)).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = i₀
      · subst hj; exact IntermediateField.subset_adjoin E₀ ({v j} : Set L) rfl
      · exact (IntermediateField.adjoin E₀ ({v i₀} : Set L)).algebraMap_mem
          ⟨v j, IntermediateField.subset_adjoin K S₀ ⟨j, hj, rfl⟩⟩
    have : Algebra.IsAlgebraic E₀ (IntermediateField.adjoin E₀ ({v i₀} : Set L)) :=
      IntermediateField.isAlgebraic_adjoin_simple hvi₀_alg.isIntegral
    refine ⟨fun x => ?_⟩
    have hx' : x.1 ∈ IntermediateField.adjoin E₀ ({v i₀} : Set L) := hE_le x.2
    have halg_L : IsAlgebraic E₀ x.1 :=
      (Algebra.IsAlgebraic.isAlgebraic (R := E₀)
        (⟨x.1, hx'⟩ : IntermediateField.adjoin E₀ ({v i₀} : Set L))).algHom
        (IntermediateField.val _)
    obtain ⟨p, hp0, hpv⟩ := halg_L
    refine ⟨p, hp0, ?_⟩
    apply Subtype.ext
    have hcomp : ∀ r : Polynomial E₀,
        (IntermediateField.val E) (Polynomial.aeval x r) = Polynomial.aeval x.1 r := by
      intro r
      induction r using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | monomial n c =>
        simp only [Polynomial.aeval_monomial, map_mul, map_pow]
        rfl
    exact (hcomp p).trans hpv
  have htr_E0_E : trdeg E₀ E = 0 := trdeg_eq_zero_of_isAlgebraic
  have htr_eq : trdeg K E = trdeg K E₀ := by
    rw [← trdeg_add_eq K (↥E₀) (A := ↥E), htr_E0_E, add_zero]
  let finS₀ : Finset L := (Finset.univ.erase i₀).image v
  have hS₀_eq : S₀ = (finS₀ : Set L) := by
    ext x
    simp only [S₀, finS₀, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true]
  have hfinS₀_card : finS₀.card ≤ Fintype.card ι - 1 := by
    calc finS₀.card ≤ (Finset.univ.erase i₀).card := Finset.card_image_le
      _ = Fintype.card ι - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
  have htr_upper : Cardinal.lift (trdeg K E) ≤ ((Fintype.card ι - 1 : ℕ) : Cardinal) := by
    have h1 : trdeg K E ≤ (finS₀.card : Cardinal) := by
      rw [htr_eq]
      exact (trdeg_intermediateField_adjoin_le (K := K) S₀).trans_eq
        (by rw [hS₀_eq]; simp)
    have h2 : trdeg K E ≤ ((Fintype.card ι - 1 : ℕ) : Cardinal) :=
      h1.trans (Nat.cast_le.mpr hfinS₀_card)
    calc Cardinal.lift (trdeg K E)
        ≤ Cardinal.lift ((Fintype.card ι - 1 : ℕ) : Cardinal) := Cardinal.lift_le.mpr h2
      _ = ((Fintype.card ι - 1 : ℕ) : Cardinal) := Cardinal.lift_natCast _
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hnat : Fintype.card ι ≤ Fintype.card ι - 1 :=
    Nat.cast_le.mp (htr.trans htr_upper)
  omega

/-- **Kolchin Differential-Transcendence Absorption (`jointDIndep_over_dAlg_extension_iff`):**
Adjoining ANY subfield `M ≤ dAlgSubfield K L` of D-algebraic elements (for instance, the entire
quasi-modular / modular differential field `ℂ(q, E₂, E₄, E₆, η, θ₂, θ₃, θ₄)`) NEVER destroys joint
differential independence:
`JointDIndep M F ↔ JointDIndep K F`. -/
theorem jointDIndep_over_dAlg_extension_iff
    {K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L]
    {M : IntermediateField K L} (hM : M ≤ dAlgSubfield K L)
    {k : ℕ} (F : Fin k → L) :
    JointDIndep M F ↔ JointDIndep K F := by
  classical
  constructor
  · intro hM_ind
    rw [JointDIndep, algebraicIndependent_iff] at hM_ind ⊢
    intro P hP
    let Q : MvPolynomial (Fin k × ℕ) M := MvPolynomial.map (algebraMap K M) P
    have hQval : MvPolynomial.aeval (fun p : Fin k × ℕ => diffJet (F p.1) p.2) Q = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hP
    have hQ0 : Q = 0 := hM_ind Q hQval
    apply MvPolynomial.ext
    intro m
    have := congrArg (fun R => R.coeff m) hQ0
    have hcz : (0 : MvPolynomial (Fin k × ℕ) M).coeff m = 0 := by simp
    have hczK : (0 : MvPolynomial (Fin k × ℕ) K).coeff m = 0 := by simp
    rw [MvPolynomial.coeff_map, hcz] at this
    rw [hczK]
    exact (algebraMap K M).injective (this.trans (map_zero _).symm)
  · intro hK_ind
    rw [jointDIndep_iff_no_mvPoly]
    intro r P hPval
    by_contra hP0
    let coeffs : Finset L := P.support.image (fun m => (P.coeff m : L))
    let E : IntermediateField K L := coeffs.sup (fun c => diffFieldGen K c)
    have hE_diff : IsDiffClosed E :=
      isDiffClosed_finset_sup coeffs (fun c => diffFieldGen K c)
        (fun c _ => isDiffClosed_diffFieldGen c)
    have hE_trdeg_lt : trdeg K E < Cardinal.aleph0 := by
      refine trdeg_finset_sup_lt_aleph0 coeffs (fun c => diffFieldGen K c) fun c hc => ?_
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc
      exact (isDAlgOver_iff_trdeg_diffFieldGen_lt_aleph0 _).mp (hM (P.coeff m).2)
    obtain ⟨d, hd_eq⟩ := Cardinal.lt_aleph0.mp hE_trdeg_lt
    have hcoeff_mem : ∀ m : (Fin k × Fin (r + 1)) →₀ ℕ, (P.coeff m : L) ∈ E := fun m => by
      by_cases hm : m ∈ P.support
      · exact (Finset.le_sup (f := fun c => diffFieldGen K c)
          (Finset.mem_image.mpr ⟨m, hm, rfl⟩)) (mem_diffFieldGen _)
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        exact E.zero_mem
    let PE : MvPolynomial (Fin k × Fin (r + 1)) E :=
      ∑ m ∈ P.support, MvPolynomial.monomial m ⟨(P.coeff m : L), hcoeff_mem m⟩
    have hPE0 : PE ≠ 0 := by
      have hne : P.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp; apply hP0; apply MvPolynomial.ext; intro m
        have hcz : (0 : MvPolynomial (Fin k × Fin (r + 1)) M).coeff m = 0 := by simp
        rw [hcz]; by_contra hc
        have hm := MvPolynomial.mem_support_iff.mpr hc
        rw [hemp] at hm; exact Finset.notMem_empty m hm
      obtain ⟨m₀, hm₀⟩ := hne
      intro h0
      have hc := congrArg (fun R => R.coeff m₀) h0
      have hcz : (0 : MvPolynomial (Fin k × Fin (r + 1)) E).coeff m₀ = 0 := by simp
      simp only [PE, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hcz] at hc
      rw [Finset.sum_eq_single m₀ (fun m _ hne => by simp [hne]) (fun h => absurd hm₀ h)] at hc
      simp only [↓reduceIte] at hc
      exact (MvPolynomial.mem_support_iff.mp hm₀)
        (Subtype.ext (congrArg (Subtype.val : E → L) hc))
    have hPEval : MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) PE = 0 := by
      have hEq : MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) PE =
          MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) P := by
        conv_rhs => rw [P.as_sum]
        simp only [PE, map_sum, MvPolynomial.aeval_monomial]
        refine Finset.sum_congr rfl fun m _ => rfl
      rw [hEq, hPval]
    -- Extract minimal-degree non-degenerate component `(i₀, r₀)` over `E`
    have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    obtain ⟨Q, i₀, r₀, hr₀_le, hQ0, hQval, hQsep, hQtop⟩ :=
      minimal_joint_ade_exists_nondeg_component hPE0 hPEval
    -- Define the finite generator sets `S_t` and intermediate fields `C_t`
    let B : ℕ → IntermediateField K L := fun N =>
      IntermediateField.adjoin K
        ((E : Set L) ∪
          {x : L | ∃ (i : Fin k) (j : ℕ), i ≠ i₀ ∧ j ≤ N ∧ x = diffJet (F i) j} ∪
          {x : L | ∃ j : ℕ, j < r₀ ∧ x = diffJet (F i₀) j})
    let C : ℕ → IntermediateField K L := fun t =>
      IntermediateField.adjoin K (((B (r + t) : Set L)) ∪ {diffJet (F i₀) r₀})
    -- Step 1: `diffJet (F i₀) r₀` is algebraic over `B r` via `Q`
    have halg_r₀ : IsAlgebraic (B r) (diffJet (F i₀) r₀) := by
      have hEB : E ≤ B r := fun x hx =>
        IntermediateField.subset_adjoin K _ (Or.inl (Or.inl hx))
      let _ : Algebra E (B r) := (IntermediateField.inclusion hEB).toRingHom.toAlgebra
      let j₀ : Fin (r + 1) := ⟨r₀, Nat.lt_succ_of_le hr₀_le⟩
      let valUni : Fin k × Fin (r + 1) → Polynomial (B r) := fun p =>
        if p = (i₀, j₀) then Polynomial.X
        else if h1 : p.1 ≠ i₀ then
          Polynomial.C ⟨diffJet (F p.1) p.2.val,
            IntermediateField.subset_adjoin K _
              (Or.inl (Or.inr ⟨p.1, p.2.val, h1, Nat.lt_succ_iff.mp p.2.isLt, rfl⟩))⟩
        else if h2 : p.2.val < r₀ then
          Polynomial.C ⟨diffJet (F p.1) p.2.val,
            IntermediateField.subset_adjoin K _
              (Or.inr ⟨p.2.val, h2, by rw [not_not.mp h1]⟩)⟩
        else 0
      let toUni : MvPolynomial (Fin k × Fin (r + 1)) E →+* Polynomial (B r) :=
        MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap E (B r))) valUni
      have hQvars_ok : ∀ p ∈ Q.vars,
          p = (i₀, j₀) ∨ p.1 ≠ i₀ ∨ p.2.val < r₀ := by
        intro p hp
        by_cases h1 : p.1 ≠ i₀
        · exact Or.inr (Or.inl h1)
        · have hpi : p.1 = i₀ := not_not.mp h1
          by_cases hlt : p.2.val < r₀
          · exact Or.inr (Or.inr hlt)
          · by_cases heq : p.2.val = r₀
            · exact Or.inl (Prod.ext hpi (Fin.ext heq))
            · exfalso
              have hgt : r₀ < p.2.val := by omega
              have hpz : MvPolynomial.pderiv (i₀, p.2) Q = 0 := hQtop p.2 hgt
              have hp_eq : (i₀, p.2) = p := Prod.ext hpi.symm rfl
              rw [hp_eq] at hpz
              exact pderiv_ne_zero_of_mem_vars hp hpz
      have htoUni_eval : ∀ R : MvPolynomial (Fin k × Fin (r + 1)) E,
          (∀ p ∈ R.vars, p = (i₀, j₀) ∨ p.1 ≠ i₀ ∨ p.2.val < r₀) →
          Polynomial.aeval (diffJet (F i₀) r₀) (toUni R) =
          MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) R := by
        intro R hR
        rw [R.as_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul]
        congr 1
        · simp only [toUni, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.aeval_C,
            MvPolynomial.aeval_C]
          rfl
        · rw [Finsupp.prod, map_prod, map_prod, map_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [map_pow, map_pow, map_pow]
          congr 1
          have hpv : p ∈ R.vars := (MvPolynomial.mem_vars_iff_mem_support p).mpr ⟨m, hm, hp⟩
          dsimp only [toUni, valUni]
          rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
          rcases hR p hpv with rfl | h1 | h2
          · simp [j₀]
          · have hne : p ≠ (i₀, j₀) := fun heq => h1 (congrArg Prod.fst heq)
            simp [hne, h1]
          · by_cases heq : p = (i₀, j₀)
            · subst heq; simp [j₀] at h2
            · by_cases h1' : p.1 ≠ i₀
              · simp [heq, h1']
              · simp [heq, h1', h2]
      have htoUni_deriv : ∀ R : MvPolynomial (Fin k × Fin (r + 1)) E,
          (toUni R).derivative = toUni (MvPolynomial.pderiv (i₀, j₀) R) := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C c => simp [toUni]
        | add R₁ R₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X R₁ p h₁ =>
          rw [map_mul, Polynomial.derivative_mul, h₁, MvPolynomial.pderiv_mul, map_add, map_mul]
          dsimp only [toUni]
          rw [MvPolynomial.eval₂Hom_X']
          by_cases hp : p = (i₀, j₀)
          · subst hp
            simp only [valUni, ↓reduceIte, Polynomial.derivative_X, MvPolynomial.pderiv_X_self,
              mul_one]
          · have hd0 : (valUni p).derivative = 0 := by
              dsimp only [valUni]
              split_ifs <;> simp
            simp only [hd0, mul_zero, add_zero, MvPolynomial.pderiv_X_of_ne hp, map_zero]
      have hvars_pderiv : ∀ p ∈ (MvPolynomial.pderiv (i₀, j₀) Q).vars,
          p = (i₀, j₀) ∨ p.1 ≠ i₀ ∨ p.2.val < r₀ := by
        intro p hp
        obtain ⟨m, hm_supp, hm_p⟩ := (MvPolynomial.mem_vars_iff_mem_support p).mp hp
        have hc := MvPolynomial.mem_support_iff.mp hm_supp
        rw [MvPolynomial.coeff_pderiv] at hc
        have hQ_supp : m + Finsupp.single (i₀, j₀) 1 ∈ Q.support :=
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc)
        have hm_p' : p ∈ (m + Finsupp.single (i₀, j₀) 1).support := by
          rw [Finsupp.mem_support_iff] at hm_p ⊢
          rw [Finsupp.add_apply]
          omega
        exact hQvars_ok p ((MvPolynomial.mem_vars_iff_mem_support p).mpr ⟨_, hQ_supp, hm_p'⟩)
      have hq_ne : toUni Q ≠ 0 := by
        intro h0
        have hderiv0 : (toUni Q).derivative = 0 := by rw [h0, Polynomial.derivative_zero]
        have hval0 := htoUni_eval (MvPolynomial.pderiv (i₀, j₀) Q) hvars_pderiv
        rw [← htoUni_deriv, hderiv0, map_zero] at hval0
        exact hQsep hval0.symm
      exact ⟨toUni Q, hq_ne, (htoUni_eval Q hQvars_ok).trans hQval⟩
    -- Step 2: `B N ≤ B (N + 1)` and `C t ≤ C (t + 1)` and `∀ x ∈ B N, x′ ∈ C (N - r + 1)`
    have hB_mono : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → B N₁ ≤ B N₂ := fun {N₁ N₂} hle => by
      dsimp only [B]
      rw [IntermediateField.adjoin_le_iff]
      rintro x ((hx | ⟨i, j, hi, hj, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact IntermediateField.subset_adjoin K _ (Or.inl (Or.inl hx))
      · exact IntermediateField.subset_adjoin K _ (Or.inl (Or.inr ⟨i, j, hi, hj.trans hle, rfl⟩))
      · exact IntermediateField.subset_adjoin K _ (Or.inr ⟨j, hj, rfl⟩)
    have hC_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → C t₁ ≤ C t₂ := fun {t₁ t₂} hle => by
      dsimp only [C]
      rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · exact IntermediateField.subset_adjoin K _ (Or.inl (hB_mono (Nat.add_le_add_left hle r) hx))
      · exact IntermediateField.subset_adjoin K _ (Or.inr hx)
    have hB_deriv_C : ∀ t : ℕ, ∀ x ∈ B (r + t), x′ ∈ C (t + 1) := by
      intro t
      refine deriv_mem_of_adjoin_subset ?_ ?_
      · rintro x ((hx | ⟨i, j, hi, hj, rfl⟩) | ⟨j, hj, rfl⟩)
        · exact IntermediateField.subset_adjoin K _
            (Or.inl (IntermediateField.subset_adjoin K _ (Or.inl (Or.inl hx))))
        · exact IntermediateField.subset_adjoin K _
            (Or.inl (IntermediateField.subset_adjoin K _
              (Or.inl (Or.inr ⟨i, j, hi, by omega, rfl⟩))))
        · exact IntermediateField.subset_adjoin K _
            (Or.inl (IntermediateField.subset_adjoin K _ (Or.inr ⟨j, hj, rfl⟩)))
      · rintro x ((hx | ⟨i, j, hi, hj, rfl⟩) | ⟨j, hj, rfl⟩)
        · exact IntermediateField.subset_adjoin K _
            (Or.inl (IntermediateField.subset_adjoin K _ (Or.inl (Or.inl (hE_diff x hx)))))
        · rw [← diffJet_succ]
          exact IntermediateField.subset_adjoin K _
            (Or.inl (IntermediateField.subset_adjoin K _
              (Or.inl (Or.inr ⟨i, j + 1, hi, by omega, rfl⟩))))
        · rw [← diffJet_succ]
          by_cases hlt : j + 1 < r₀
          · exact IntermediateField.subset_adjoin K _
              (Or.inl (IntermediateField.subset_adjoin K _ (Or.inr ⟨j + 1, hlt, rfl⟩)))
          · have heq : j + 1 = r₀ := by omega
            rw [heq]
            exact IntermediateField.subset_adjoin K _ (Or.inr rfl)
    have hr₀_succ_mem : diffJet (F i₀) (r₀ + 1) ∈ C 1 := by
      rw [diffJet_succ]
      have hBrC1 : B r ≤ C 1 := fun x hx =>
        IntermediateField.subset_adjoin K _ (Or.inl (hB_mono (by omega) hx))
      have haC1 : diffJet (F i₀) r₀ ∈ C 1 := IntermediateField.subset_adjoin K _ (Or.inr rfl)
      exact deriv_mem_of_isAlgebraic_and_coeff_deriv_mem hBrC1 (hB_deriv_C 0) haC1 halg_r₀
    have hC_deriv : ∀ t : ℕ, ∀ x ∈ C t, x′ ∈ C (t + 1) := fun t => by
      refine deriv_mem_of_adjoin_subset ?_ ?_
      · rintro x (hx | hx)
        · exact IntermediateField.subset_adjoin K _ (Or.inl (hB_mono (by omega) hx))
        · exact IntermediateField.subset_adjoin K _ (Or.inr hx)
      · rintro x (hx | hx)
        · exact hB_deriv_C t x hx
        · rw [Set.mem_singleton_iff] at hx
          rw [hx, ← diffJet_succ]
          exact hC_mono (by omega) hr₀_succ_mem
    have hjet_mem : ∀ t : ℕ, diffJet (F i₀) (r₀ + t) ∈ C t := fun t => by
      induction t with
      | zero => simpa using IntermediateField.subset_adjoin K _ (Or.inr rfl)
      | succ t ih =>
        rw [← Nat.add_assoc, diffJet_succ]
        exact hC_deriv t _ ih
    let t : ℕ := d + (k - 1) * r + 1
    have hjet_all_mem : ∀ p : Fin k × Fin (r₀ + t + 1), diffJet (F p.1) p.2.val ∈ C t := by
      rintro ⟨i, j⟩
      by_cases hi : i = i₀
      · subst hi
        by_cases hj : j.val < r₀
        · exact IntermediateField.subset_adjoin K _
            (Or.inl (IntermediateField.subset_adjoin K _ (Or.inr ⟨j.val, hj, rfl⟩)))
        · have hs : j.val - r₀ ≤ t := by omega
          have heq : j.val = r₀ + (j.val - r₀) := by omega
          rw [heq]
          exact hC_mono hs (hjet_mem (j.val - r₀))
      · exact IntermediateField.subset_adjoin K _
          (Or.inl (IntermediateField.subset_adjoin K _
            (Or.inl (Or.inr ⟨i, j.val, hi, by omega, rfl⟩))))
    let vJet : Fin k × Fin (r₀ + t + 1) → C t := fun p => ⟨diffJet (F p.1) p.2.val, hjet_all_mem p⟩
    have hvJet_ind : AlgebraicIndependent K vJet := by
      have hind_L : AlgebraicIndependent K (fun p : Fin k × Fin (r₀ + t + 1) => diffJet (F p.1) p.2.val) :=
        hK_ind.comp (fun p : Fin k × Fin (r₀ + t + 1) => (p.1, p.2.val))
          (fun a b h => by
            cases a; cases b
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1 (Fin.ext h.2))
      rw [algebraicIndependent_iff] at hind_L ⊢
      intro R hR
      apply hind_L R
      have := congrArg (IntermediateField.val (C t)) hR
      rw [map_zero] at this
      have hcomp : ∀ Q' : MvPolynomial (Fin k × Fin (r₀ + t + 1)) K,
          IntermediateField.val (C t) (MvPolynomial.aeval vJet Q') =
          MvPolynomial.aeval (fun p : Fin k × Fin (r₀ + t + 1) => diffJet (F p.1) p.2.val) Q' := by
        intro Q'
        induction Q' using MvPolynomial.induction_on with
        | C c => simp
        | add R₁ R₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X R₁ p h₁ => simp only [map_mul, MvPolynomial.aeval_X, h₁]; rfl
      exact (hcomp R).symm.trans this
    have htr_lower : ((k * (r₀ + t + 1) : ℕ) : Cardinal) ≤ Cardinal.lift (trdeg K (C t)) := by
      have hcard : #(Fin k × Fin (r₀ + t + 1)) = ((k * (r₀ + t + 1) : ℕ) : Cardinal) := by
        simp [Cardinal.mk_fintype]
      have h1 := hvJet_ind.lift_cardinalMk_le_trdeg
      rw [hcard, Cardinal.lift_natCast] at h1
      exact h1
    let finSet : Finset L :=
      ((Finset.univ.erase i₀ ×ˢ Finset.range (r + t + 1)).image (fun p => diffJet (F p.1) p.2)) ∪
      ((Finset.range (r₀ + 1)).image (fun j => diffJet (F i₀) j))
    have hC_le : C t ≤ E ⊔ IntermediateField.adjoin K (finSet : Set L) := by
      dsimp only [C]
      rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · have hBle : B (r + t) ≤ E ⊔ IntermediateField.adjoin K (finSet : Set L) := by
          dsimp only [B]
          rw [IntermediateField.adjoin_le_iff]
          rintro y ((hy | ⟨i, j, hi, hj, rfl⟩) | ⟨j, hj, rfl⟩)
          · exact (le_sup_left : E ≤ _) hy
          · refine (le_sup_right : IntermediateField.adjoin K (finSet : Set L) ≤ _)
              (IntermediateField.subset_adjoin K _ ?_)
            exact Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(i, j),
                Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩,
                  Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩, rfl⟩))
          · refine (le_sup_right : IntermediateField.adjoin K (finSet : Set L) ≤ _)
              (IntermediateField.subset_adjoin K _ ?_)
            exact Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩))
        exact hBle hx
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        refine (le_sup_right : IntermediateField.adjoin K (finSet : Set L) ≤ _)
          (IntermediateField.subset_adjoin K _ ?_)
        exact Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r₀, Finset.mem_range.mpr (Nat.lt_succ_self r₀), rfl⟩))
    have hfin_card : finSet.card ≤ (k - 1) * (r + t + 1) + (r₀ + 1) := by
      calc finSet.card
          ≤ ((Finset.univ.erase i₀ ×ˢ Finset.range (r + t + 1)).image _).card +
            ((Finset.range (r₀ + 1)).image _).card := Finset.card_union_le _ _
        _ ≤ (Finset.univ.erase i₀ ×ˢ Finset.range (r + t + 1)).card +
            (Finset.range (r₀ + 1)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = (k - 1) * (r + t + 1) + (r₀ + 1) := by
            rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin, Finset.card_range, Finset.card_range]
    have htr_upper : Cardinal.lift (trdeg K (C t)) ≤
        ((d + ((k - 1) * (r + t + 1) + (r₀ + 1)) : ℕ) : Cardinal) := by
      have h1 : trdeg K (C t) ≤ trdeg K E + trdeg K (IntermediateField.adjoin K (finSet : Set L)) :=
        (trdeg_le_of_le hC_le).trans (trdeg_sup_le _ _)
      have h2 : trdeg K (IntermediateField.adjoin K (finSet : Set L)) ≤ (finSet.card : Cardinal) := by
        simpa [Cardinal.mk_coe_finset] using trdeg_intermediateField_adjoin_le (K := K) (finSet : Set L)
      have h3 : trdeg K (C t) ≤ ((d + ((k - 1) * (r + t + 1) + (r₀ + 1)) : ℕ) : Cardinal) := by
        calc trdeg K (C t) ≤ trdeg K E + (finSet.card : Cardinal) :=
              h1.trans (add_le_add_right h2 _)
          _ = (d : Cardinal) + (finSet.card : Cardinal) := by rw [hd_eq]
          _ ≤ (d : Cardinal) + (((k - 1) * (r + t + 1) + (r₀ + 1) : ℕ) : Cardinal) :=
              add_le_add_right (Nat.cast_le.mpr hfin_card) _
          _ = ((d + ((k - 1) * (r + t + 1) + (r₀ + 1)) : ℕ) : Cardinal) := by push_cast; rfl
      calc Cardinal.lift (trdeg K (C t))
          ≤ Cardinal.lift ((d + ((k - 1) * (r + t + 1) + (r₀ + 1)) : ℕ) : Cardinal) :=
            Cardinal.lift_le.mpr h3
        _ = ((d + ((k - 1) * (r + t + 1) + (r₀ + 1)) : ℕ) : Cardinal) := Cardinal.lift_natCast _
    have hnat : k * (r₀ + t + 1) ≤ d + ((k - 1) * (r + t + 1) + (r₀ + 1)) :=
      Nat.cast_le.mp (htr_lower.trans htr_upper)
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by
      subst hk0; exact Fin.elim0 i₀
    let k' : ℕ := k - 1
    have hk_eq : k = k' + 1 := (Nat.sub_add_cancel hk_pos).symm
    have hnat' : (k' + 1) * (r₀ + t + 1) ≤ d + (k' * (r + t + 1) + (r₀ + 1)) := by
      simpa only [k', ← hk_eq] using hnat
    have hfail : d + (k' * (r + t + 1) + (r₀ + 1)) < (k' + 1) * (r₀ + t + 1) := by
      dsimp only [t, k']
      nlinarith
    omega

/-- Shifting each component of a jointly D-independent tuple by D-algebraic elements preserves
joint differential independence. -/
theorem jointDIndep_add_dAlg
    {K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L]
    {k : ℕ} {F t : Fin k → L}
    (hF : JointDIndep K F) (ht : ∀ i : Fin k, IsDAlgOver K (t i)) :
    JointDIndep K (fun i => F i + t i) := by
  classical
  let M : IntermediateField K L := dAlgSubfield K L
  have hM_diff : IsDiffClosed M := isDiffClosed_dAlgSubfield
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  rw [← jointDIndep_over_dAlg_extension_iff (le_refl M)]
  have hFM : JointDIndep M F := (jointDIndep_over_dAlg_extension_iff (le_refl M) F).mpr hF
  rw [jointDIndep_iff_no_mvPoly]
  intro r P hPval
  have ht_jet : ∀ (i : Fin k) (j : ℕ), diffJet (t i) j ∈ M := fun i j => by
    induction j with
    | zero => exact ht i
    | succ j ih => rw [diffJet_succ]; exact hM_diff _ ih
  have hadd_jet : ∀ (i : Fin k) (j : ℕ), diffJet (F i + t i) j = diffJet (F i) j + diffJet (t i) j := by
    intro i j
    induction j with
    | zero => rfl
    | succ j ih => rw [diffJet_succ, diffJet_succ, diffJet_succ, ih, Differential.deriv.map_add]
  let vF : Fin k × Fin (r + 1) → L := fun p => diffJet (F p.1) p.2.val
  let vG : Fin k × Fin (r + 1) → L := fun p => diffJet (F p.1 + t p.1) p.2.val
  have hfield_eq : IntermediateField.adjoin M (Set.range vG) =
      IntermediateField.adjoin M (Set.range vF) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨p, rfl⟩
      dsimp only [vG]
      rw [hadd_jet]
      exact (IntermediateField.adjoin M (Set.range vF)).add_mem
        (IntermediateField.subset_adjoin M _ ⟨p, rfl⟩)
        ((IntermediateField.adjoin M (Set.range vF)).algebraMap_mem ⟨diffJet (t p.1) p.2.val, ht_jet p.1 p.2.val⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨p, rfl⟩
      have hsub : vF p = vG p - diffJet (t p.1) p.2.val := by
        dsimp only [vF, vG]; rw [hadd_jet]; ring
      rw [hsub]
      exact (IntermediateField.adjoin M (Set.range vG)).sub_mem
        (IntermediateField.subset_adjoin M _ ⟨p, rfl⟩)
        ((IntermediateField.adjoin M (Set.range vG)).algebraMap_mem ⟨diffJet (t p.1) p.2.val, ht_jet p.1 p.2.val⟩)
  have hvF_ind : AlgebraicIndependent M vF :=
    hFM.comp (fun p : Fin k × Fin (r + 1) => (p.1, p.2.val))
      (fun a b h => by
        cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2))
  have htr_F : (Fintype.card (Fin k × Fin (r + 1)) : Cardinal) ≤
      Cardinal.lift (trdeg M (IntermediateField.adjoin M (Set.range vF))) := by
    let vF' : Fin k × Fin (r + 1) → IntermediateField.adjoin M (Set.range vF) :=
      fun p => ⟨vF p, IntermediateField.subset_adjoin M _ ⟨p, rfl⟩⟩
    have hvF'_ind : AlgebraicIndependent M vF' := by
      rw [algebraicIndependent_iff] at hvF_ind ⊢
      intro R hR
      apply hvF_ind R
      have := congrArg (IntermediateField.val _) hR
      rw [map_zero] at this
      have hcomp : ∀ Q' : MvPolynomial (Fin k × Fin (r + 1)) M,
          IntermediateField.val _ (MvPolynomial.aeval vF' Q') = MvPolynomial.aeval vF Q' := by
        intro Q'
        induction Q' using MvPolynomial.induction_on with
        | C c => simp
        | add R₁ R₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X R₁ p h₁ => simp only [map_mul, MvPolynomial.aeval_X, h₁]; rfl
      exact (hcomp R).symm.trans this
    have h1 := hvF'_ind.lift_cardinalMk_le_trdeg
    rwa [Cardinal.mk_fintype, Cardinal.lift_natCast] at h1
  rw [← hfield_eq] at htr_F
  have hvG_ind : AlgebraicIndependent M vG := algebraicIndependent_of_trdeg_adjoin_eq vG htr_F
  exact hvG_ind.eq_zero_of_aeval_eq_zero P hPval

/-- Multiplying each component of a jointly D-independent tuple by nonzero D-algebraic factors
(e.g. modular / eta-quotient prefactors) preserves joint differential independence. -/
theorem jointDIndep_mul_dAlg
    {K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L]
    [Differential K] [Differential L] [DifferentialAlgebra K L]
    {k : ℕ} {F t : Fin k → L}
    (hF : JointDIndep K F) (ht : ∀ i : Fin k, IsDAlgOver K (t i)) (ht0 : ∀ i : Fin k, t i ≠ 0) :
    JointDIndep K (fun i => t i * F i) := by
  classical
  let M : IntermediateField K L := dAlgSubfield K L
  have hM_diff : IsDiffClosed M := isDiffClosed_dAlgSubfield
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  rw [← jointDIndep_over_dAlg_extension_iff (le_refl M)]
  have hFM : JointDIndep M F := (jointDIndep_over_dAlg_extension_iff (le_refl M) F).mpr hF
  rw [jointDIndep_iff_no_mvPoly]
  intro r P hPval
  have ht_jet : ∀ (i : Fin k) (j : ℕ), diffJet (t i) j ∈ M := fun i j => by
    induction j with
    | zero => exact ht i
    | succ j ih => rw [diffJet_succ]; exact hM_diff _ ih
  have htinv_jet : ∀ (i : Fin k) (j : ℕ), diffJet (t i)⁻¹ j ∈ M := fun i j => by
    induction j with
    | zero => exact M.inv_mem (ht i)
    | succ j ih => rw [diffJet_succ]; exact hM_diff _ ih
  let vF : Fin k × Fin (r + 1) → L := fun p => diffJet (F p.1) p.2.val
  let vG : Fin k × Fin (r + 1) → L := fun p => diffJet (t p.1 * F p.1) p.2.val
  have hfield_eq : IntermediateField.adjoin M (Set.range vG) =
      IntermediateField.adjoin M (Set.range vF) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      dsimp only [vG]
      rw [diffJet_mul]
      refine (IntermediateField.adjoin M (Set.range vF)).sum_mem fun l hl => ?_
      have hlj : l < r + 1 := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) j.isLt
      refine (IntermediateField.adjoin M (Set.range vF)).mul_mem ?_
        (IntermediateField.subset_adjoin M _ ⟨(i, ⟨l, hlj⟩), rfl⟩)
      exact (IntermediateField.adjoin M (Set.range vF)).algebraMap_mem
        ⟨(Nat.choose j.val l : L) * diffJet (t i) (j.val - l),
          M.mul_mem (M.natCast_mem _) (ht_jet i (j.val - l))⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      have hFi : F i = (t i)⁻¹ * (t i * F i) := by rw [← mul_assoc, inv_mul_cancel₀ (ht0 i), one_mul]
      dsimp only [vF]
      rw [hFi, diffJet_mul]
      refine (IntermediateField.adjoin M (Set.range vG)).sum_mem fun l hl => ?_
      have hlj : l < r + 1 := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) j.isLt
      refine (IntermediateField.adjoin M (Set.range vG)).mul_mem ?_
        (IntermediateField.subset_adjoin M _ ⟨(i, ⟨l, hlj⟩), rfl⟩)
      exact (IntermediateField.adjoin M (Set.range vG)).algebraMap_mem
        ⟨(Nat.choose j.val l : L) * diffJet (t i)⁻¹ (j.val - l),
          M.mul_mem (M.natCast_mem _) (htinv_jet i (j.val - l))⟩
  have hvF_ind : AlgebraicIndependent M vF :=
    hFM.comp (fun p : Fin k × Fin (r + 1) => (p.1, p.2.val))
      (fun a b h => by
        cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2))
  have htr_F : (Fintype.card (Fin k × Fin (r + 1)) : Cardinal) ≤
      Cardinal.lift (trdeg M (IntermediateField.adjoin M (Set.range vF))) := by
    let vF' : Fin k × Fin (r + 1) → IntermediateField.adjoin M (Set.range vF) :=
      fun p => ⟨vF p, IntermediateField.subset_adjoin M _ ⟨p, rfl⟩⟩
    have hvF'_ind : AlgebraicIndependent M vF' := by
      rw [algebraicIndependent_iff] at hvF_ind ⊢
      intro R hR
      apply hvF_ind R
      have := congrArg (IntermediateField.val _) hR
      rw [map_zero] at this
      have hcomp : ∀ Q' : MvPolynomial (Fin k × Fin (r + 1)) M,
          IntermediateField.val _ (MvPolynomial.aeval vF' Q') = MvPolynomial.aeval vF Q' := by
        intro Q'
        induction Q' using MvPolynomial.induction_on with
        | C c => simp
        | add R₁ R₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X R₁ p h₁ => simp only [map_mul, MvPolynomial.aeval_X, h₁]; rfl
      exact (hcomp R).symm.trans this
    have h1 := hvF'_ind.lift_cardinalMk_le_trdeg
    rwa [Cardinal.mk_fintype, Cardinal.lift_natCast] at h1
  rw [← hfield_eq] at htr_F
  have hvG_ind : AlgebraicIndependent M vG := algebraicIndependent_of_trdeg_adjoin_eq vG htr_F
  exact hvG_ind.eq_zero_of_aeval_eq_zero P hPval

private lemma fin_sum_trunc {M : Type*} [AddCommMonoid M] {r₀ r : ℕ} (hr₀ : r₀ ≤ r)
    (f : Fin (r + 1) → M) (hf : ∀ j : Fin (r + 1), r₀ < j.val → f j = 0) :
    ∑ j : Fin (r + 1), f j = ∑ j : Fin (r₀ + 1), f (Fin.castLE (Nat.succ_le_succ hr₀) j) := by
  classical
  let emb : Fin (r₀ + 1) → Fin (r + 1) := Fin.castLE (Nat.succ_le_succ hr₀)
  have hemb_inj : Function.Injective emb := fun a b h =>
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  symm
  calc ∑ j : Fin (r₀ + 1), f (emb j)
      = ∑ j ∈ Finset.univ.image emb, f j :=
          (Finset.sum_image (f := f) (g := emb) fun _ _ _ _ h => hemb_inj h).symm
    _ = ∑ j : Fin (r + 1), f j := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
          have hgt : r₀ < j.val := by
            by_contra hle
            push Not at hle
            exact hj_not (Finset.mem_image.mpr
              ⟨⟨j.val, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          exact hf j hgt

/-- **Quantitative Joint ADE-Order Lower Bound from Component-Selective Alien Derivations:**
Suppose each component `F i` (`i : Fin k`) admits `m i` intrinsic commuting differential
`K`-derivations `δ i s` that annihilate every other component (`δ i s (F i') = 0` for `i' ≠ i`)
and whose images `fun s => δ i s (F i)` are linearly independent over `constSubfield L`.
Then for EVERY nonzero joint ADE `P` of order `r` over `K` satisfied by `F`, there exists an
active component `i₀ : Fin k` with **`m i₀ ≤ r`**. -/
theorem joint_ade_order_ge_min_alien_rank
    {K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L] [Differential L]
    {k r : ℕ} {F : Fin k → L} {m : Fin k → ℕ}
    (δ : ∀ i : Fin k, Fin (m i) → Derivation K L L)
    (hδ : ∀ (i : Fin k) (s : Fin (m i)), IsCommutingDiffDeriv K (δ i s))
    (hsel : ∀ (i i' : Fin k), i' ≠ i → ∀ s : Fin (m i), δ i s (F i') = 0)
    (hind : ∀ i : Fin k, LinearIndependent (constSubfield L) (fun s : Fin (m i) => δ i s (F i)))
    (P : MvPolynomial (Fin k × Fin (r + 1)) K) (hP0 : P ≠ 0)
    (hPval : MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) P = 0) :
    ∃ i₀ : Fin k, m i₀ ≤ r := by
  obtain ⟨Q, i₀, r₀, hr₀_le, _, hQval, hQsep, hQtop⟩ :=
    minimal_joint_ade_exists_nondeg_component hP0 hPval
  let a : Fin (r₀ + 1) → L := fun j =>
    MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val)
      (MvPolynomial.pderiv (i₀, Fin.castLE (Nat.succ_le_succ hr₀_le) j) Q)
  have ha_lead : a (Fin.last r₀) ≠ 0 := by
    dsimp only [a]
    have hidx : Fin.castLE (Nat.succ_le_succ hr₀_le) (Fin.last r₀) =
        ⟨r₀, Nat.lt_succ_of_le hr₀_le⟩ := Fin.ext rfl
    rw [hidx]
    exact hQsep
  have hker : ∀ s : Fin (m i₀), linearDiffOp a (δ i₀ s (F i₀)) = 0 := by
    intro s
    have h := derivation_aeval_mvPolynomial (δ i₀ s)
      (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val) Q
    rw [hQval, map_zero] at h
    rw [Fintype.sum_prod_type] at h
    have hkill_other : ∀ i : Fin k, i ≠ i₀ →
        ∑ j : Fin (r + 1),
          MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val)
            (MvPolynomial.pderiv (i, j) Q) * δ i₀ s (diffJet (F i) j.val) = 0 := by
      intro i hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [commutingDiffDeriv_diffJet (hδ i₀ s) (F i) j.val, hsel i₀ i hi s, diffJet_zero_val,
        mul_zero]
    rw [Finset.sum_eq_single i₀ (fun i _ hi => hkill_other i hi) (fun hm => absurd (Finset.mem_univ _) hm)] at h
    have hsplit :
        ∑ j : Fin (r + 1),
          MvPolynomial.aeval (fun p : Fin k × Fin (r + 1) => diffJet (F p.1) p.2.val)
            (MvPolynomial.pderiv (i₀, j) Q) * δ i₀ s (diffJet (F i₀) j.val) =
        linearDiffOp a (δ i₀ s (F i₀)) := by
      rw [fin_sum_trunc hr₀_le _ (fun j hj => by rw [hQtop j hj, map_zero, zero_mul])]
      rw [linearDiffOp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [commutingDiffDeriv_diffJet (hδ i₀ s) (F i₀)]
      rfl
    rw [hsplit] at h
    exact h.symm
  exact ⟨i₀, (linearDiffOp_ker_card_le a ha_lead (fun s => δ i₀ s (F i₀)) (hind i₀) hker).trans hr₀_le⟩

/-- **Intrinsic Compositional Joint Differential Independence from Selective Alien Derivations:**
If for every `m : ℕ` and every component `i : Fin k`, `F i` admits `m` component-selective
commuting differential `K`-derivations whose images on `F i` are linearly independent over
`constSubfield L`, then **`JointDIndep K F`**. -/
theorem joint_dIndep_of_selective_alien_derivs
    {K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L] [Differential L]
    {k : ℕ} {F : Fin k → L}
    (hunb : ∀ (m : ℕ) (i : Fin k), ∃ δ : Fin m → Derivation K L L,
      (∀ s : Fin m, IsCommutingDiffDeriv K (δ s)) ∧
      (∀ i' : Fin k, i' ≠ i → ∀ s : Fin m, δ s (F i') = 0) ∧
      LinearIndependent (constSubfield L) (fun s : Fin m => δ s (F i))) :
    JointDIndep K F := by
  rw [jointDIndep_iff_no_mvPoly]
  intro r P hPval
  by_contra hP0
  choose δ hδ hsel hind using hunb (r + 1)
  obtain ⟨i₀, hle⟩ := joint_ade_order_ge_min_alien_rank δ hδ hsel hind P hP0 hPval
  omega

/-- Concrete `i₀`-th component first-order linearized variational operator `L_{P, i₀}(h)(u)` of a
joint polynomial ADE `P ∈ ℂ[u][Y_{i,j}]` evaluated along `F : Fin k → ℝ → ℂ`. -/
@[expose] def analyticJointVariationalOp {k r : ℕ}
    (P : MvPolynomial (Fin k × Fin (r + 1)) (Polynomial ℂ))
    (F : Fin k → ℝ → ℂ) (i₀ : Fin k) (h : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∑ j : Fin (r + 1),
    MvPolynomial.eval₂ (Polynomial.aeval (u : ℂ)).toRingHom
      (fun p : Fin k × Fin (r + 1) => iteratedDeriv p.2.val (F p.1) u)
      (MvPolynomial.pderiv (i₀, j) P) *
    iteratedDeriv j.val h u

/-- **Concrete Quantitative Joint ADE-Order Lower Bound (`m ≤ r`) on `(U, ∞)`:**
If `F : Fin k → ℝ → ℂ` is real-analytic on `(U, ∞)` and `P ∈ ℂ[u][Y_{i,j}]` is a joint polynomial
ADE of order `r` whose `i₀`-th component has active order `r₀ ≤ r` (`∂P/∂Y_{i₀, r₀}` does not
vanish identically along `F` on `(U, ∞)` and `∂P/∂Y_{i₀, j} = 0` for `j > r₀`), then ANY `m`
distinct-action exponential Stokes modes in `ker(L_{P, i₀})` satisfy **`m ≤ r`**. -/
theorem joint_ade_order_ge_min_stokes_rank
    {U : ℝ} {k r r₀ m : ℕ} (hr₀ : r₀ ≤ r)
    {F : Fin k → ℝ → ℂ} (hF : ∀ i : Fin k, AnalyticOnNhd ℝ (F i) (Set.Ioi U))
    (P : MvPolynomial (Fin k × Fin (r + 1)) (Polynomial ℂ)) (i₀ : Fin k)
    (hsep : ∃ u₀ ∈ Set.Ioi U,
      MvPolynomial.eval₂ (Polynomial.aeval (u₀ : ℂ)).toRingHom
        (fun p : Fin k × Fin (r + 1) => iteratedDeriv p.2.val (F p.1) u₀)
        (MvPolynomial.pderiv (i₀, ⟨r₀, Nat.lt_succ_of_le hr₀⟩) P) ≠ 0)
    (htop : ∀ j : Fin (r + 1), r₀ < j.val → MvPolynomial.pderiv (i₀, j) P = 0)
    {ω α : Fin m → ℝ} {c : Fin m → ℂ} {h : Fin m → ℝ → ℂ}
    (hω : Function.Injective ω)
    (hmode : ∀ s : Fin m, IsStokesMode U (ω s) (α s) (c s) (h s))
    (hker : ∀ s : Fin m, ∀ u ∈ Set.Ioi U, analyticJointVariationalOp P F i₀ (h s) u = 0) :
    m ≤ r := by
  let _ := RayAnalytic.instDifferential (U := U)
  let _ := rayMeroDifferential U
  have hDA : DifferentialAlgebra (RayAnalytic U) (RayMero U) :=
    fracFieldDifferentialAlgebra (RayAnalytic U) (RayMero U)
  let aR : Fin (r₀ + 1) → RayAnalytic U := fun j =>
    MvPolynomial.eval₂ (Polynomial.aeval (RayAnalytic.coord U)).toRingHom
      (fun p : Fin k × Fin (r + 1) =>
        RayAnalytic.ofAnalytic (iteratedDeriv p.2.val (F p.1))
          (RayAnalytic.analyticOnNhd_iteratedDeriv (F p.1) (hF p.1) p.2.val))
      (MvPolynomial.pderiv (i₀, Fin.castLE (Nat.succ_le_succ hr₀) j) P)
  let a : Fin (r₀ + 1) → RayMero U := fun j => algebraMap (RayAnalytic U) (RayMero U) (aR j)
  have hval_eval : ∀ (u : ℝ) (hu : u ∈ Set.Ioi U)
      (R : MvPolynomial (Fin k × Fin (r + 1)) (Polynomial ℂ)),
      (MvPolynomial.eval₂ (Polynomial.aeval (RayAnalytic.coord U)).toRingHom
        (fun p : Fin k × Fin (r + 1) =>
          RayAnalytic.ofAnalytic (iteratedDeriv p.2.val (F p.1))
            (RayAnalytic.analyticOnNhd_iteratedDeriv (F p.1) (hF p.1) p.2.val)) R).1 ⟨u, hu⟩ =
      MvPolynomial.eval₂ (Polynomial.aeval (u : ℂ)).toRingHom
        (fun p : Fin k × Fin (r + 1) => iteratedDeriv p.2.val (F p.1) u) R := by
    intro u hu R
    induction R using MvPolynomial.induction_on with
    | C q =>
      simp only [MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
      | monomial d z =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
        have hpow : ∀ n : ℕ, ((RayAnalytic.coord U) ^ n).1 ⟨u, hu⟩ = (u : ℂ) ^ n := fun n => by
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [pow_succ, pow_succ]
            change ((RayAnalytic.coord U) ^ n).1 ⟨u, hu⟩ * (RayAnalytic.coord U).1 ⟨u, hu⟩ = _
            rw [ihn]; rfl
        change z * ((RayAnalytic.coord U) ^ d).1 ⟨u, hu⟩ = z * (u : ℂ) ^ d
        rw [hpow d]
    | add R₁ R₂ h₁ h₂ =>
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | mul_X R₁ p h₁ =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      exact congrArg₂ (· * ·) h₁ rfl
  have ha_lead : a (Fin.last r₀) ≠ 0 := by
    intro h0
    have hR0 : aR (Fin.last r₀) = 0 :=
      IsFractionRing.injective (RayAnalytic U) (RayMero U) (h0.trans (RingHom.map_zero _).symm)
    obtain ⟨u₀, hu₀, hne₀⟩ := hsep
    have hv := congrArg (fun x : RayAnalytic U => x.1 ⟨u₀, hu₀⟩) hR0
    have hidx : Fin.castLE (Nat.succ_le_succ hr₀) (Fin.last r₀) = ⟨r₀, Nat.lt_succ_of_le hr₀⟩ :=
      Fin.ext rfl
    dsimp only [aR] at hv
    rw [hidx, hval_eval u₀ hu₀] at hv
    exact hne₀ hv
  have hker_mero : ∀ s : Fin m, linearDiffOp a (toRayMero U (h s) (hmode s).1) = 0 := by
    intro s
    have hjet : ∀ j : Fin (r₀ + 1),
        diffJet (toRayMero U (h s) (hmode s).1) j.val =
        toRayMero U (iteratedDeriv j.val (h s))
          (RayAnalytic.analyticOnNhd_iteratedDeriv (h s) (hmode s).1 j.val) := fun j => by
      dsimp only [toRayMero]
      rw [diffJet_algebraMap, RayAnalytic.diffJet_ofAnalytic]
    have hsum_R :
        ∑ j : Fin (r₀ + 1),
          aR j * RayAnalytic.ofAnalytic (iteratedDeriv j.val (h s))
            (RayAnalytic.analyticOnNhd_iteratedDeriv (h s) (hmode s).1 j.val) = 0 := by
      refine RayAnalytic.ext_val fun ⟨u, hu⟩ => ?_
      have hfin : ∀ (t : Finset (Fin (r₀ + 1))) (g : Fin (r₀ + 1) → RayAnalytic U),
          (∑ j ∈ t, g j).1 ⟨u, hu⟩ = ∑ j ∈ t, (g j).1 ⟨u, hu⟩ := by
        intro t g
        induction t using Finset.cons_induction with
        | empty => rfl
        | cons b t hb ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact congrArg₂ (· + ·) rfl ih
      rw [hfin]
      have hterm : ∀ j : Fin (r₀ + 1),
          (aR j * RayAnalytic.ofAnalytic (iteratedDeriv j.val (h s))
            (RayAnalytic.analyticOnNhd_iteratedDeriv (h s) (hmode s).1 j.val)).1 ⟨u, hu⟩ =
          MvPolynomial.eval₂ (Polynomial.aeval (u : ℂ)).toRingHom
            (fun p : Fin k × Fin (r + 1) => iteratedDeriv p.2.val (F p.1) u)
            (MvPolynomial.pderiv (i₀, Fin.castLE (Nat.succ_le_succ hr₀) j) P) *
          iteratedDeriv j.val (h s) u := fun j => by
        change (aR j).1 ⟨u, hu⟩ * iteratedDeriv j.val (h s) u = _
        rw [hval_eval u hu]
      simp_rw [hterm]
      have hfull := hker s u hu
      rw [analyticJointVariationalOp] at hfull
      have htrunc :
          ∑ j : Fin (r₀ + 1),
            MvPolynomial.eval₂ (Polynomial.aeval (u : ℂ)).toRingHom
              (fun p : Fin k × Fin (r + 1) => iteratedDeriv p.2.val (F p.1) u)
              (MvPolynomial.pderiv (i₀, Fin.castLE (Nat.succ_le_succ hr₀) j) P) *
            iteratedDeriv j.val (h s) u =
          ∑ j : Fin (r + 1),
            MvPolynomial.eval₂ (Polynomial.aeval (u : ℂ)).toRingHom
              (fun p : Fin k × Fin (r + 1) => iteratedDeriv p.2.val (F p.1) u)
              (MvPolynomial.pderiv (i₀, j) P) *
            iteratedDeriv j.val (h s) u := by
        symm
        exact fin_sum_trunc hr₀
          (fun j : Fin (r + 1) =>
            MvPolynomial.eval₂ (Polynomial.aeval (u : ℂ)).toRingHom
              (fun p : Fin k × Fin (r + 1) => iteratedDeriv p.2.val (F p.1) u)
              (MvPolynomial.pderiv (i₀, j) P) * iteratedDeriv j.val (h s) u)
          (fun j hj => by rw [htop j hj, MvPolynomial.eval₂_zero, zero_mul])
      exact htrunc.trans hfull
    rw [linearDiffOp]
    have hconv : ∀ j : Fin (r₀ + 1),
        a j * diffJet (toRayMero U (h s) (hmode s).1) j.val =
        algebraMap (RayAnalytic U) (RayMero U)
          (aR j * RayAnalytic.ofAnalytic (iteratedDeriv j.val (h s))
            (RayAnalytic.analyticOnNhd_iteratedDeriv (h s) (hmode s).1 j.val)) := fun j => by
      rw [hjet j, RingHom.map_mul]; rfl
    simp_rw [hconv]
    rw [← ringHom_map_sum_aux, hsum_R, RingHom.map_zero]
  have hind := stokesModes_linearIndependent hω hmode
  exact (linearDiffOp_ker_card_le a ha_lead
    (fun s => toRayMero U (h s) (hmode s).1) hind hker_mero).trans hr₀

/-- **Concrete Intrinsic Joint Differential Independence from Disjoint Stokes Spectra on `(U, ∞)`:**
If `F : Fin k → ℝ → ℂ` are real-analytic on `(U, ∞)` and, for every `m : ℕ` and every component
`i : Fin k`, `F i` carries `m` component-selective commuting `(rayRatFunc U)`-derivations
(alien derivations supported on component `i`'s disjoint Stokes spectrum) whose images on `F i`
are concrete distinct-action exponential Stokes modes, then `fun i => toRayMero U (F i) (hF i)` is
**jointly differentially independent over `rayRatFunc U = ℂ(u)`** (and by Kolchin absorption
`jointDIndep_over_dAlg_extension_iff`, also over the entire D-algebraic / modular subfield!). -/
theorem joint_dIndep_of_disjoint_stokes_spectra
    {U : ℝ} {k : ℕ} {F : Fin k → ℝ → ℂ} (hF : ∀ i : Fin k, AnalyticOnNhd ℝ (F i) (Set.Ioi U))
    (hunb : ∀ (m : ℕ) (i : Fin k),
      letI := rayMeroDifferential U
      ∃ (δ : Fin m → Derivation (rayRatFunc U) (RayMero U) (RayMero U))
        (ω α : Fin m → ℝ) (c : Fin m → ℂ) (h : Fin m → ℝ → ℂ)
        (hmode : ∀ s : Fin m, IsStokesMode U (ω s) (α s) (c s) (h s)),
        (∀ s : Fin m, IsCommutingDiffDeriv (rayRatFunc U) (δ s)) ∧
        (∀ i' : Fin k, i' ≠ i → ∀ s : Fin m, δ s (toRayMero U (F i') (hF i')) = 0) ∧
        Function.Injective ω ∧
        ∀ s : Fin m, δ s (toRayMero U (F i) (hF i)) = toRayMero U (h s) (hmode s).1) :
    letI := rayMeroDifferential U
    JointDIndep (rayRatFunc U) (fun i : Fin k => toRayMero U (F i) (hF i)) := by
  let _ := rayMeroDifferential U
  apply joint_dIndep_of_selective_alien_derivs
  intro m i
  obtain ⟨δ, ω, α, c, h, hmode, hδ, hsel, hω, hδ_eq⟩ := hunb m i
  refine ⟨δ, hδ, hsel, ?_⟩
  have hfun : (fun s : Fin m => δ s (toRayMero U (F i) (hF i))) =
      (fun s : Fin m => toRayMero U (h s) (hmode s).1) := funext hδ_eq
  rw [hfun]
  exact stokesModes_linearIndependent hω hmode

/-- **Coupled Asymptotic Variational Order Bound with Exponentially Suppressed Cross-Components:**
Suppose `∑_{i : Fin k} ∑_{j : Fin (r + 1)} a i j u * iteratedDeriv j (h s i) u = 0` is a genuinely
coupled real-analytic linearized variational system on `(U, ∞)` where:
- on a dominant component `i₀ : Fin k`, the coefficients satisfy `u^{-β} a i₀ j u → c_j` as
  `u → +∞` with at least one `c_j ≠ 0`;
- for `m` pairwise distinct Borel actions `ω : Fin m → ℝ`, the `i₀`-th component of each solution
  `h s` is a jet-order-`r` Stokes mode `iteratedDeriv j (h s i₀) u ~ (-ω s)^j C_s e^{-ω s u} u^{-α s}`
  (`C_s ≠ 0`), while all cross-component terms `i ≠ i₀` are strictly subdominant
  (`u^{-β} e^{ω s u} u^{α s} * (a i j u * iteratedDeriv j (h s i) u) → 0`).

Then **`m ≤ r`**: each `-ω s` is forced to be a root of the nonzero characteristic polynomial
`∑_{j=0}^r c_j X^j` of degree `≤ r`. -/
theorem joint_dIndep_of_asymptotic_separated_stokes
    {U : ℝ} {k r m : ℕ} {i₀ : Fin k} {β : ℝ}
    {a : Fin k → Fin (r + 1) → ℝ → ℂ} {c : Fin (r + 1) → ℂ}
    (hc_ne : ∃ j : Fin (r + 1), c j ≠ 0)
    (ha_lim : ∀ j : Fin (r + 1),
      Filter.Tendsto (fun u : ℝ => ((u ^ (-β) : ℝ) : ℂ) * a i₀ j u) Filter.atTop (𝓝 (c j)))
    {ω α : Fin m → ℝ} {C : Fin m → ℂ} {h : Fin m → Fin k → ℝ → ℂ}
    (hω : Function.Injective ω)
    (hC : ∀ s : Fin m, C s ≠ 0)
    (hdom : ∀ (s : Fin m) (j : Fin (r + 1)),
      Filter.Tendsto
        (fun u : ℝ =>
          ((Real.exp (ω s * u) * u ^ (α s) : ℝ) : ℂ) * iteratedDeriv j.val (h s i₀) u)
        Filter.atTop (𝓝 (((-(ω s : ℂ)) ^ j.val) * C s)))
    (hcross : ∀ (s : Fin m) (i : Fin k), i ≠ i₀ → ∀ j : Fin (r + 1),
      Filter.Tendsto
        (fun u : ℝ =>
          ((u ^ (-β) * (Real.exp (ω s * u) * u ^ (α s)) : ℝ) : ℂ) *
            (a i j u * iteratedDeriv j.val (h s i) u))
        Filter.atTop (𝓝 0))
    (hsys : ∀ (s : Fin m), ∀ u ∈ Set.Ioi U,
      ∑ i : Fin k, ∑ j : Fin (r + 1), a i j u * iteratedDeriv j.val (h s i) u = 0) :
    m ≤ r := by
  classical
  let q : Polynomial ℂ := ∑ j : Fin (r + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
  have hq_coeff : ∀ n : ℕ, q.coeff n = if h : n < r + 1 then c ⟨n, h⟩ else 0 := by
    intro n
    dsimp only [q]
    have hsum_coeff : (∑ j : Fin (r + 1), Polynomial.C (c j) * Polynomial.X ^ j.val).coeff n =
        ∑ j : Fin (r + 1), (Polynomial.C (c j) * Polynomial.X ^ j.val).coeff n := by
      simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff ℂ n) _ Finset.univ
    rw [hsum_coeff]
    by_cases hn : n < r + 1
    · simp only [hn, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j _ hjne
        have hne : n ≠ j.val := fun heq => hjne (Fin.ext heq.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hn, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : n ≠ j.val := fun heq => hn (heq ▸ j.isLt)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  have hq_ne : q ≠ 0 := by
    obtain ⟨j, hj⟩ := hc_ne
    intro h0
    have := congrArg (fun p : Polynomial ℂ => p.coeff j.val) h0
    simp only [hq_coeff, j.isLt, ↓reduceDIte, Polynomial.coeff_zero] at this
    exact hj this
  have hq_deg : q.natDegree ≤ r := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hq_coeff]
    have hnot : ¬ n < r + 1 := by omega
    simp [hnot]
  have hroots : ∀ s : Fin m, (-(ω s : ℂ)) ∈ q.roots := by
    intro s
    rw [Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
    have hdom_sum :
        Filter.Tendsto
          (fun u : ℝ =>
            ∑ j : Fin (r + 1),
              ((u ^ (-β) * (Real.exp (ω s * u) * u ^ (α s)) : ℝ) : ℂ) *
                (a i₀ j u * iteratedDeriv j.val (h s i₀) u))
          Filter.atTop (𝓝 (∑ j : Fin (r + 1), c j * ((-(ω s : ℂ)) ^ j.val * C s))) := by
      refine tendsto_finset_sum_aux Finset.univ fun j _ => ?_
      have hmul := (ha_lim j).mul (hdom s j)
      refine hmul.congr fun u => ?_
      push_cast
      ring
    have hcross_sum : ∀ i : Fin k, i ≠ i₀ →
        Filter.Tendsto
          (fun u : ℝ =>
            ∑ j : Fin (r + 1),
              ((u ^ (-β) * (Real.exp (ω s * u) * u ^ (α s)) : ℝ) : ℂ) *
                (a i j u * iteratedDeriv j.val (h s i) u))
          Filter.atTop (𝓝 0) := by
      intro i hi
      simpa using tendsto_finset_sum_aux Finset.univ fun j _ => hcross s i hi j
    have htot_lim :
        Filter.Tendsto
          (fun u : ℝ =>
            ∑ i : Fin k, ∑ j : Fin (r + 1),
              ((u ^ (-β) * (Real.exp (ω s * u) * u ^ (α s)) : ℝ) : ℂ) *
                (a i j u * iteratedDeriv j.val (h s i) u))
          Filter.atTop (𝓝 (∑ j : Fin (r + 1), c j * ((-(ω s : ℂ)) ^ j.val * C s))) := by
      have h1 : Filter.Tendsto
          (fun u : ℝ =>
            ∑ i : Fin k, ∑ j : Fin (r + 1),
              ((u ^ (-β) * (Real.exp (ω s * u) * u ^ (α s)) : ℝ) : ℂ) *
                (a i j u * iteratedDeriv j.val (h s i) u))
          Filter.atTop
          (𝓝 (∑ i : Fin k,
            if i = i₀ then ∑ j : Fin (r + 1), c j * ((-(ω s : ℂ)) ^ j.val * C s) else 0)) := by
        refine tendsto_finset_sum_aux Finset.univ fun i _ => ?_
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte]; exact hdom_sum
        · simp only [hi, ↓reduceIte]; exact hcross_sum i hi
      simpa [Finset.sum_ite_eq'] using h1
    have htot_zero :
        Filter.Tendsto
          (fun u : ℝ =>
            ∑ i : Fin k, ∑ j : Fin (r + 1),
              ((u ^ (-β) * (Real.exp (ω s * u) * u ^ (α s)) : ℝ) : ℂ) *
                (a i j u * iteratedDeriv j.val (h s i) u))
          Filter.atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop U] with u hu
      have hfac :
          ∑ i : Fin k, ∑ j : Fin (r + 1),
            ((u ^ (-β) * (Real.exp (ω s * u) * u ^ (α s)) : ℝ) : ℂ) *
              (a i j u * iteratedDeriv j.val (h s i) u) =
          ((u ^ (-β) * (Real.exp (ω s * u) * u ^ (α s)) : ℝ) : ℂ) *
            ∑ i : Fin k, ∑ j : Fin (r + 1), a i j u * iteratedDeriv j.val (h s i) u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      rw [hfac, hsys s u hu, mul_zero]
    have hval0 : ∑ j : Fin (r + 1), c j * ((-(ω s : ℂ)) ^ j.val * C s) = 0 :=
      tendsto_nhds_unique htot_lim htot_zero
    have heval : q.eval (-(ω s : ℂ)) * C s = 0 := by
      dsimp only [q]
      have heval_sum :
          (∑ j : Fin (r + 1), Polynomial.C (c j) * Polynomial.X ^ j.val).eval (-(ω s : ℂ)) =
          ∑ j : Fin (r + 1), (Polynomial.C (c j) * Polynomial.X ^ j.val).eval (-(ω s : ℂ)) := by
        simpa only [Polynomial.coe_evalRingHom] using
          map_sum (Polynomial.evalRingHom (-(ω s : ℂ))) _ Finset.univ
      rw [heval_sum, Finset.sum_mul]
      have hconv : ∀ j : Fin (r + 1),
          (Polynomial.C (c j) * Polynomial.X ^ j.val).eval (-(ω s : ℂ)) * C s =
          c j * ((-(ω s : ℂ)) ^ j.val * C s) := fun j => by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        ring
      simp_rw [hconv]
      exact hval0
    exact (mul_eq_zero.mp heval).resolve_right (hC s)
  have hinj_neg : Function.Injective (fun s : Fin m => (-(ω s : ℂ))) := fun s₁ s₂ heq =>
    hω (Complex.ofReal_injective (neg_inj.mp heq))
  have hsub : (Finset.univ.image (fun s : Fin m => (-(ω s : ℂ)))).val ≤ q.roots := by
    rw [Multiset.le_iff_subset (Finset.nodup _)]
    intro z hz
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
    exact hroots s
  calc m = (Finset.univ : Finset (Fin m)).card := by simp
    _ = (Finset.univ.image (fun s : Fin m => (-(ω s : ℂ)))).card :=
        (Finset.card_image_of_injective _ hinj_neg).symm
    _ ≤ q.roots.card := Multiset.card_le_card hsub
    _ ≤ q.natDegree := Polynomial.card_roots' q
    _ ≤ r := hq_deg

end StokesSpectrumObstruction

end
end PakPrimes.StokesSpectralAlgebra
