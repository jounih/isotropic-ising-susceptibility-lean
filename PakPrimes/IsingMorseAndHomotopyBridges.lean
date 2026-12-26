module

public import PakPrimes.IsingEndToEnd
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Bridges 2 & 3 Closers for the 2D Ising Susceptibility (`IsingEndToEnd`)

Closes Bridges 2 and 3 of `PakPrimes.IsingEndToEnd` cleanly in Lean 4.36.0 / Mathlib with
zero `sorry`, zero custom axioms, zero `native_decide`, and zero `@[extern]`:

1. **Section 1 — Shared Rank-One Determinant Identity & Constrained Hessian (`det H_Q = p D^(p-1)`):**
   - `det_add_rankOne`: division-free multilinearity formula for `det (A + c ⊗ v)`.
   - `det_constrained_ising_hessian_eq`: exact determinant `det (D • (I_{p-1} + J_{p-1})) = p * D^(p-1)`
     and `det (I_{p-1} + J_{p-1}) = p` for all `p ≥ 1`.

2. **Section 2 — Bridge 3: Zero-Manifold Piola-Identity Torus Homotopy, Closed-Form Symmetric
   Jacobian & Lower-Sector Holomorphicity (`n < p`):**
   - `liftTorus`, `isingAuxG`, `isingAuxGDeriv`: exact periodic auxiliary function
     `g(w) = √(1 - q^2) sin w / (1 - q cos w)` with `|g(w)| ≤ 1`, `g(±arccos q) = ±1`, and
     strict monotonicity on `(-arccos q, arccos q)`.
   - `isingTorusHomotopy`, `isingTorusHomotopyJac`, and **`det_isingTorusHomotopy_eq`**:
     exact closed-form symmetric Jacobian determinant
     `det J = n⁻¹ ∑_{j=1}^n ∏_{k ≠ j} (1 - i t δ g'(w_k))`.
   - `piola_divergence_eq_zero`: exact Piola identity `∑_b ∂_{w_b} (adj(J)_{b,a}) = 0`
     via permutation-swap involution and Clairaut mixed-partial symmetry.
   - **`torus_homotopy_integral_eq_of_piola`**: elementary zero-manifold torus homotopy
     invariance via Jacobi's formula, Piola divergence identity, Fubini, and 1D periodic FTC.
   - `isingConstrainedIntegrand`, `isingConstrainedSectorIntegral`, and
     **`bridge3_lower_sector_homotopy_data`**: constructs `(V_n, G_n)` on the deformed torus
     `Φ_1(w) = w + i δ B(w)` for every odd `1 ≤ n < p` (`p ≥ 5` prime, `p ∤ j`) via the
     3-region compactness argument (`no_all_equal_stationary_pole_lt_prime` +
     `chebyshev_velocity_covariance_pos_of_not_all_eq` + `isingGamma_endpoint_re_lb`) and
     feeds directly into `IsingEndToEnd.lower_sectors_holomorphic_at_prime_root`.

3. **Section 3 — Bridge 2: Exact Saddle Derivatives, Unconditional Mehta–Hermite Spherical
   Integral & Explicit Morse Chart:**
   - All 6 exact dispersion derivatives at `(α, 0)`: `γ_ε = 2`, `γ_w = i`, `γ_{ww} = 2 D`,
     `γ_{wε} = 2 c / u`, `γ_{εε} = 2 (1 - D)`, `γ_{www} = 6 i c^2 / u^2`.
   - Unconditional proof of **`mehta_hermite_sphere_integral_eq`** via monic probabilists'
     Hermite polynomials `probHermite`, IBP orthogonality, Andréief's identity, orthogonal
     splitting `ℝ^p ≃ ℝ × V₀`, and Mathlib's `Measure.measurePreserving_homeomorphUnitSphereProd`.
   - Explicit Morse angular prefactor `isingMorseAngularPrefactor` (`∫ c₀ = isingSaddleAngConst`),
     explicit polydisk radius lemma, exact Morse denominator `isingMorseDenom` with quadratic
     Taylor decomposition `L = 2 p ε + D r² + R`, `‖R‖ ≤ C_R (ε² + ε r + r³)`, non-vanishing,
     outer annulus lower bound, and **`bridge2_morse_chart_data`** feeding directly into
     `IsingEndToEnd.nonlinear_morse_saddle_blowup`.

4. **Section 4 — Concrete Non-Degenerate In-File Witnesses.**
-/

set_option maxHeartbeats 1600000

public section

namespace IsingEndToEnd.Bridges

open scoped BigOperators Matrix ComplexOrder Interval Topology
open Complex Real Matrix Filter MeasureTheory Set IsingProp21 IsingEndToEnd

/-! ## Section 1: Division-Free Rank-One Determinant Lemma & Constrained Ising Hessian -/

section RankOneDeterminantAndHessian

private lemma det_eq_sum_row {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (M : Matrix n n R) :
    M.det = ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : R) * ∏ i : n, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp [Matrix.transpose_apply]

private lemma differentiableAt_finsetProd {ι : Type*} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {A : Type*} [NormedCommRing A] [NormedAlgebra 𝕜 A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (s : Finset ι) {f : ι → E → A} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) :
    DifferentiableAt 𝕜 (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiff_finsetProd {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {n : WithTop ℕ∞} {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiffOn_finsetProd {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {n : WithTop ℕ∞} {f : ι → E → ℂ} {U : Set E}
    (hf : ∀ i ∈ s, ContDiffOn ℂ n (f i) U) :
    ContDiffOn ℂ n (fun y => ∏ i ∈ s, f i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiffOn_const]
  | insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma differentiableOn_finsetProd' {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {f : ι → E → ℂ} {U : Set E}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun y => ∏ i ∈ s, f i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Division-Free Rank-One Update Determinant Formula:**
For any finite square matrix `A` and vectors `c, v`,
`det (A + c ⊗ v) = det A + ∑ i, c i * det (A.updateRow i v)`.
Works over any commutative ring with zero invertibility assumptions on `A`. -/
theorem det_add_rankOne {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (A : Matrix n n R) (c v : n → R) :
    Matrix.det (Matrix.of fun i j => A i j + c i * v j) =
      Matrix.det A + ∑ i : n, c i * Matrix.det (A.updateRow i v) := by
  classical
  have hgen : ∀ s : Finset n,
      Matrix.det (Matrix.of fun i j => A i j + if i ∈ s then c i * v j else 0) =
        Matrix.det A + ∑ i ∈ s, c i * Matrix.det (A.updateRow i v) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte, add_zero, Finset.sum_empty]
      rfl
    | @insert a s ha ih =>
      let M : Matrix n n R := Matrix.of fun i j => A i j + if i ∈ s then c i * v j else 0
      have hupd : (Matrix.of fun i j => A i j + if i ∈ insert a s then c i * v j else 0) =
          M.updateRow a (M a + c a • v) := by
        ext i j
        by_cases hia : i = a
        · subst hia
          simp [M, ha, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · simp [M, hia, Matrix.updateRow_ne]
      have hM_a : M a = A a := by
        ext j; simp [M, ha]
      have hkill : Matrix.det (M.updateRow a v) = Matrix.det (A.updateRow a v) := by
        -- Peel off every row `k ∈ s` (`k ≠ a`) by subtracting `c k • row a` (= `c k • v`)!
        have hpeel : ∀ t : Finset n, a ∉ t →
            Matrix.det ((Matrix.of fun i j => A i j + if i ∈ t then c i * v j else 0).updateRow a v) =
            Matrix.det (A.updateRow a v) := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            intro _
            congr 1; ext i j
            by_cases hia : i = a <;> simp [hia]
          | @insert b t hb iht =>
            intro ha_bt
            have hab : b ≠ a := fun h => ha_bt (h ▸ Finset.mem_insert_self b t)
            have hat : a ∉ t := fun h => ha_bt (Finset.mem_insert_of_mem h)
            let Mt : Matrix n n R :=
              (Matrix.of fun i j => A i j + if i ∈ t then c i * v j else 0).updateRow a v
            have hstep : ((Matrix.of fun i j => A i j + if i ∈ insert b t then c i * v j else 0).updateRow a v) =
                Mt.updateRow b (Mt b + c b • Mt a) := by
              ext i j
              by_cases hib : i = b
              · subst hib
                simp [Mt, hab, hb, Matrix.updateRow_self, Matrix.updateRow_ne, Pi.add_apply,
                  Pi.smul_apply, smul_eq_mul]
              · by_cases hia : i = a
                · subst hia; simp [Mt, hib, Matrix.updateRow_self, Matrix.updateRow_ne]
                · simp [Mt, hib, hia, Matrix.updateRow_ne]
            rw [hstep, Matrix.det_updateRow_add_smul_self Mt hab (c b)]
            exact iht hat
        exact hpeel s ha
      rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
        hkill, ih, Finset.sum_insert ha]
      ring
  have h := hgen Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- Explicit constrained Ising quadratic Hessian matrix `H_Q = D • (I_{p-1} + J_{p-1})`. -/
@[expose] def isingConstrainedHessian (p : ℕ) (D : ℂ) : Matrix (Fin (p - 1)) (Fin (p - 1)) ℂ :=
  Matrix.of fun i j => D * ((if i = j then (1 : ℂ) else 0) + 1)

/-- Explicit constrained torus Gram matrix `G_p = I_{p-1} + J_{p-1} = ιᵀ ι`
for the embedding `ι : ℝ^{p-1} → V₀ ⊂ ℝ^p`. -/
@[expose] def isingConstrainedGram (p : ℕ) : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ :=
  Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) + 1

private lemma det_diag_add_rankOne_const {m : ℕ} {R : Type*} [CommRing R] (a b : R) :
    Matrix.det (Matrix.of fun i j : Fin m => (if i = j then a else 0) + b) =
      a ^ m + (m : R) * b * a ^ (m - 1) := by
  let A : Matrix (Fin m) (Fin m) R := Matrix.diagonal (fun _ => a)
  have hM : (Matrix.of fun i j : Fin m => (if i = j then a else 0) + b) =
      Matrix.of fun i j : Fin m => A i j + b * (1 : R) := by
    ext i j; simp [A, Matrix.diagonal_apply]
  rw [hM, det_add_rankOne]
  have hdetA : Matrix.det A = a ^ m := by
    simp [A, Matrix.det_diagonal]
  have hupd : ∀ i : Fin m, Matrix.det (A.updateRow i (fun _ => (1 : R))) = a ^ (m - 1) := by
    intro i
    rw [det_eq_sum_row]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Matrix.updateRow_self, one_mul]
      have hprod : (∏ j ∈ Finset.univ.erase i, (A.updateRow i fun _ => 1) j j) =
          ∏ _j ∈ Finset.univ.erase i, a :=
        Finset.prod_congr rfl fun j hj => by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [A, Matrix.updateRow_ne hji]
      rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
    · intro σ _ hσ1
      have hne : ∃ j : Fin m, j ≠ i ∧ σ j ≠ j := by
        by_contra hall
        push Not at hall
        apply hσ1; ext j
        by_cases hji : j = i
        · subst hji
          have h1 : σ j = j := by
            by_contra hsi
            exact hsi (σ.injective (hall (σ j) hsi))
          simp [h1]
        · exact congrArg Fin.val (hall j hji)
      obtain ⟨j, hji, hσj⟩ := hne
      have h0 : (∏ k : Fin m, (A.updateRow i fun _ => 1) k (σ k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by
          simp [A, Matrix.updateRow_ne hji, Ne.symm hσj])
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hdetA, hupd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Bridge 2 Exact Constrained Hessian Determinant:**
For every `p ≥ 1` and `D : ℂ`, `det (D • (I_{p-1} + J_{p-1})) = p * D^(p - 1)`. -/
public theorem det_constrained_ising_hessian_eq {p : ℕ} (hp : 1 ≤ p) (D : ℂ) :
    Matrix.det (isingConstrainedHessian p D) = (p : ℂ) * D ^ (p - 1) := by
  have hM : isingConstrainedHessian p D =
      Matrix.of fun i j : Fin (p - 1) => (if i = j then D else 0) + D := by
    ext i j; simp [isingConstrainedHessian]; split_ifs <;> ring
  rw [hM, det_diag_add_rankOne_const]
  cases p with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp
    | succ k =>
      have hk : k + 1 - 1 = k := by omega
      simp only [Nat.add_sub_cancel, hk, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring

/-- **Exact Gram Determinant of the Constrained Torus Embedding `ι : ℝ^{p-1} → V₀`:**
`det (I_{p-1} + J_{p-1}) = p` for every `p ≥ 1`. -/
public theorem det_isingConstrainedGram_eq {p : ℕ} (hp : 1 ≤ p) :
    Matrix.det (isingConstrainedGram p) = (p : ℝ) := by
  rw [isingConstrainedGram, det_diag_add_rankOne_const]
  simp only [one_pow, mul_one]
  cases p with
  | zero => omega
  | succ m => simp [add_comm]

end RankOneDeterminantAndHessian

/-! ## Section 2: Bridge 3 — Zero-Manifold Piola-Identity Torus Homotopy & Closed-Form Jacobian -/

section Bridge3PiolaAndJacobian

/-- Lift a `(n - 1)`-tuple `w : Fin (n - 1) → ℝ` to the zero-sum hyperplane `V₀ ⊂ ℝ^n`:
sets the first `n - 1` coordinates to `w` and the last coordinate to `-∑ a, w a`. -/
@[expose] def liftTorus (n : ℕ) (w : Fin (n - 1) → ℝ) : Fin n → ℝ := fun k =>
  if h : k.val < n - 1 then w ⟨k.val, h⟩ else -∑ a : Fin (n - 1), w a

/-- Complex lift `Fin (n - 1) → ℂ` to the complex zero-sum hyperplane `∑_k Z_k = 0`. -/
@[expose] def liftTorusC (n : ℕ) (z : Fin (n - 1) → ℂ) : Fin n → ℂ := fun k =>
  if h : k.val < n - 1 then z ⟨k.val, h⟩ else -∑ a : Fin (n - 1), z a

lemma sum_liftTorus_eq_zero {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → ℝ) :
    ∑ k : Fin n, liftTorus n w k = 0 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast : liftTorus n w last = -∑ a : Fin (n - 1), w a := by
    simp [liftTorus, last]
  have hrest : (∑ k ∈ Finset.univ.erase last, liftTorus n w k) = ∑ a : Fin (n - 1), w a := by
    refine Finset.sum_bij (fun k hk => ⟨k.val, by
        have hne : k ≠ last := (Finset.mem_erase.mp hk).1
        have hlt := k.isLt
        have hne_val : k.val ≠ n - 1 := fun hv => hne (Fin.ext hv)
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k₁ _ k₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun a _ => ⟨⟨a.val, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩, by ext; rfl⟩)
      (fun k hk => by
        have hne : k ≠ last := (Finset.mem_erase.mp hk).1
        have hlt : k.val < n - 1 := by
          have := k.isLt; have hne_val : k.val ≠ n - 1 := fun hv => hne (Fin.ext hv); omega
        simp [liftTorus, hlt])
  rw [hlast, hrest, neg_add_cancel]

lemma sum_liftTorusC_eq_zero {n : ℕ} (hn : 1 ≤ n) (z : Fin (n - 1) → ℂ) :
    ∑ k : Fin n, liftTorusC n z k = 0 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast : liftTorusC n z last = -∑ a : Fin (n - 1), z a := by
    simp [liftTorusC, last]
  have hrest : (∑ k ∈ Finset.univ.erase last, liftTorusC n z k) = ∑ a : Fin (n - 1), z a := by
    refine Finset.sum_bij (fun k hk => ⟨k.val, by
        have hne : k ≠ last := (Finset.mem_erase.mp hk).1
        have hlt := k.isLt
        have hne_val : k.val ≠ n - 1 := fun hv => hne (Fin.ext hv)
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k₁ _ k₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun a _ => ⟨⟨a.val, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩, by ext; rfl⟩)
      (fun k hk => by
        have hne : k ≠ last := (Finset.mem_erase.mp hk).1
        have hlt : k.val < n - 1 := by
          have := k.isLt; have hne_val : k.val ≠ n - 1 := fun hv => hne (Fin.ext hv); omega
        simp [liftTorusC, hlt])
  rw [hlast, hrest, neg_add_cancel]

lemma liftTorus_update_shift (n : ℕ) (w : Fin (n - 1) → ℝ) (i : Fin (n - 1)) (c : ℝ) (k : Fin n) :
    liftTorus n (Function.update w i (w i + c)) k =
      if k.val = i.val then liftTorus n w k + c
      else if k.val < n - 1 then liftTorus n w k
      else liftTorus n w k - c := by
  by_cases hlt : k.val < n - 1
  · simp only [liftTorus, hlt, ↓reduceDIte]
    by_cases hki : k.val = i.val
    · have heq : (⟨k.val, hlt⟩ : Fin (n - 1)) = i := Fin.ext hki
      simp [hki]
    · have hne : (⟨k.val, hlt⟩ : Fin (n - 1)) ≠ i := fun h => hki (congrArg Fin.val h)
      simp [hki, hne]
  · have hne : k.val ≠ i.val := fun h => hlt (h ▸ i.isLt)
    simp only [liftTorus, hlt, hne, ↓reduceDIte, ↓reduceIte]
    have hsum : ∑ a : Fin (n - 1), Function.update w i (w i + c) a =
        (∑ a : Fin (n - 1), w a) + c := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
      simp only [Function.update_self]
      have hrest : (∑ a ∈ Finset.univ.erase i, Function.update w i (w i + c) a) =
          ∑ a ∈ Finset.univ.erase i, w a :=
        Finset.sum_congr rfl fun a ha => Function.update_of_ne (Finset.mem_erase.mp ha).1 _ _
      rw [hrest]; ring
    rw [hsum]; ring

lemma liftTorusC_update_shift (n : ℕ) (z : Fin (n - 1) → ℂ) (i : Fin (n - 1)) (c : ℂ) (k : Fin n) :
    liftTorusC n (Function.update z i (z i + c)) k =
      if k.val = i.val then liftTorusC n z k + c
      else if k.val < n - 1 then liftTorusC n z k
      else liftTorusC n z k - c := by
  by_cases hlt : k.val < n - 1
  · simp only [liftTorusC, hlt, ↓reduceDIte]
    by_cases hki : k.val = i.val
    · have heq : (⟨k.val, hlt⟩ : Fin (n - 1)) = i := Fin.ext hki
      simp [hki]
    · have hne : (⟨k.val, hlt⟩ : Fin (n - 1)) ≠ i := fun h => hki (congrArg Fin.val h)
      simp [hki, hne]
  · have hne : k.val ≠ i.val := fun h => hlt (h ▸ i.isLt)
    simp only [liftTorusC, hlt, hne, ↓reduceDIte, ↓reduceIte]
    have hsum : ∑ a : Fin (n - 1), Function.update z i (z i + c) a =
        (∑ a : Fin (n - 1), z a) + c := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)]
      simp only [Function.update_self]
      have hrest : (∑ a ∈ Finset.univ.erase i, Function.update z i (z i + c) a) =
          ∑ a ∈ Finset.univ.erase i, z a :=
        Finset.sum_congr rfl fun a ha => Function.update_of_ne (Finset.mem_erase.mp ha).1 _ _
      rw [hrest]; ring
    rw [hsum]; ring

/-- Auxiliary smooth `2π`-periodic odd function `g_q(w) = √(1 - q^2) sin w / (1 - q cos w)`
for `q = 2 cos α - 1 ∈ (-1, 1)` used in the closed-torus homotopy `Φ_t(w) = w + i t δ B(w)`. -/
@[expose] noncomputable def isingAuxG (q w : ℝ) : ℝ :=
  Real.sqrt (1 - q ^ 2) * Real.sin w / (1 - q * Real.cos w)

/-- Exact derivative `g_q'(w) = √(1 - q^2) (cos w - q) / (1 - q cos w)^2`. -/
@[expose] noncomputable def isingAuxGDeriv (q w : ℝ) : ℝ :=
  Real.sqrt (1 - q ^ 2) * (Real.cos w - q) / (1 - q * Real.cos w) ^ 2

lemma one_sub_q_cos_pos {q : ℝ} (hq : |q| < 1) (w : ℝ) : 0 < 1 - q * Real.cos w := by
  have h1 : |q * Real.cos w| < 1 := by
    rw [abs_mul]
    calc |q| * |Real.cos w| ≤ |q| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one w) (abs_nonneg q)
      _ = |q| := mul_one _
      _ < 1 := hq
  linarith [(abs_lt.mp h1).2]

lemma isingAuxG_periodic (q w : ℝ) : isingAuxG q (w + 2 * Real.pi) = isingAuxG q w := by
  simp [isingAuxG, Real.sin_add_two_pi, Real.cos_add_two_pi]

lemma isingAuxG_sub_two_pi (q w : ℝ) : isingAuxG q (w - 2 * Real.pi) = isingAuxG q w := by
  simp [isingAuxG, Real.sin_sub_two_pi, Real.cos_sub_two_pi]

lemma isingAuxG_neg (q w : ℝ) : isingAuxG q (-w) = -isingAuxG q w := by
  simp [isingAuxG, Real.sin_neg, Real.cos_neg, neg_div]

lemma isingAuxG_hasDerivAt {q : ℝ} (hq : |q| < 1) (w : ℝ) :
    HasDerivAt (isingAuxG q) (isingAuxGDeriv q w) w := by
  have hden_pos : 0 < 1 - q * Real.cos w := one_sub_q_cos_pos hq w
  have hnum : HasDerivAt (fun t => Real.sqrt (1 - q ^ 2) * Real.sin t)
      (Real.sqrt (1 - q ^ 2) * Real.cos w) w :=
    (Real.hasDerivAt_sin w).const_mul _
  have hden : HasDerivAt (fun t => 1 - q * Real.cos t) (q * Real.sin w) w := by
    have h1 := ((Real.hasDerivAt_cos w).const_mul q).const_sub (1 : ℝ)
    convert h1 using 1; ring
  have hdiv := hnum.div hden hden_pos.ne'
  refine hdiv.congr_deriv ?_
  unfold isingAuxGDeriv
  have hsc : Real.sin w ^ 2 + Real.cos w ^ 2 = 1 := Real.sin_sq_add_cos_sq w
  field_simp [hden_pos.ne']
  congr 1
  linear_combination -q * hsc

lemma isingAuxG_contDiff {q : ℝ} (hq : |q| < 1) : ContDiff ℝ ⊤ (isingAuxG q) := by
  unfold isingAuxG
  exact (contDiff_const.mul Real.contDiff_sin).div
    (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos))
    fun w => (one_sub_q_cos_pos hq w).ne'

lemma isingAuxG_abs_le_one {q : ℝ} (hq : |q| < 1) (w : ℝ) : |isingAuxG q w| ≤ 1 := by
  have hden_pos : 0 < 1 - q * Real.cos w := one_sub_q_cos_pos hq w
  have h1q : 0 ≤ 1 - q ^ 2 := by nlinarith [abs_lt.mp hq]
  unfold isingAuxG
  rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq hden_pos.le]
  apply Real.sqrt_le_sqrt
  rw [sq_abs, mul_pow, Real.sq_sqrt h1q]
  have hsc : Real.sin w ^ 2 = 1 - Real.cos w ^ 2 := by linarith [Real.sin_sq_add_cos_sq w]
  rw [hsc]
  have hid : (1 - q * Real.cos w) ^ 2 - (1 - q ^ 2) * (1 - Real.cos w ^ 2) = (Real.cos w - q) ^ 2 := by ring
  nlinarith [sq_nonneg (Real.cos w - q)]

lemma isingAuxG_at_arccos {q : ℝ} (hq : |q| < 1) : isingAuxG q (Real.arccos q) = 1 := by
  have hq_mem : q ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp hq).1.le, (abs_lt.mp hq).2.le⟩
  have h1q : 0 < 1 - q ^ 2 := by nlinarith [abs_lt.mp hq]
  unfold isingAuxG
  rw [Real.sin_arccos, Real.cos_arccos hq_mem.1 hq_mem.2, Real.mul_self_sqrt h1q.le]
  have : 1 - q * q = 1 - q ^ 2 := by ring
  rw [this, div_self h1q.ne']

lemma isingAuxG_at_neg_arccos {q : ℝ} (hq : |q| < 1) : isingAuxG q (-Real.arccos q) = -1 := by
  rw [isingAuxG_neg, isingAuxG_at_arccos hq]

lemma isingAuxG_strictMonoOn {q : ℝ} (hq : |q| < 1) :
    StrictMonoOn (isingAuxG q) (Ioo (-Real.arccos q) (Real.arccos q)) := by
  have hq_mem : q ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp hq).1.le, (abs_lt.mp hq).2.le⟩
  have h1q : 0 < 1 - q ^ 2 := by nlinarith [abs_lt.mp hq]
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun w _ => (isingAuxG_hasDerivAt hq w).continuousAt.continuousWithinAt) ?_
  intro w hw
  rw [interior_Ioo] at hw
  rw [(isingAuxG_hasDerivAt hq w).deriv]
  unfold isingAuxGDeriv
  have hcos_gt : q < Real.cos w := by
    have habs : |w| < Real.arccos q := abs_lt.mpr hw
    have hlt := Real.strictAntiOn_cos ⟨abs_nonneg w, habs.le.trans (Real.arccos_le_pi q)⟩
      ⟨Real.arccos_nonneg q, Real.arccos_le_pi q⟩ habs
    rw [Real.cos_abs, Real.cos_arccos hq_mem.1 hq_mem.2] at hlt
    exact hlt
  have hden := one_sub_q_cos_pos hq w
  exact div_pos (mul_pos (Real.sqrt_pos.mpr h1q) (sub_pos.mpr hcos_gt)) (pow_pos hden 2)

/-- Closed-torus homotopy `Φ_t(w)_a = w_a + i (t δ) B_a(liftTorus n w)` on `Fin (n - 1) → ℝ`. -/
@[expose] noncomputable def isingTorusHomotopy (n : ℕ) (q t δ : ℝ)
    (w : Fin (n - 1) → ℝ) : Fin (n - 1) → ℂ := fun a =>
  (w a : ℂ) + Complex.I * ((t * δ : ℝ) : ℂ) *
    (torusDisplacementB n (isingAuxG q) (liftTorus n w) ⟨a.val, by omega⟩ : ℂ)

/-- Explicit `(n - 1) × (n - 1)` Jacobian matrix `D_w Φ_t(w)` of `isingTorusHomotopy`. -/
@[expose] noncomputable def isingTorusHomotopyJac (n : ℕ) (q t δ : ℝ)
    (w : Fin (n - 1) → ℝ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
  Matrix.of fun a b =>
    (if a = b then 1 - Complex.I * ((t * δ : ℝ) : ℂ) * (isingAuxGDeriv q (liftTorus n w ⟨a.val, by omega⟩) : ℂ) else 0) +
      (Complex.I * ((t * δ : ℝ) : ℂ) / (n : ℂ)) *
        ((isingAuxGDeriv q (liftTorus n w ⟨b.val, by omega⟩) : ℂ) -
          (isingAuxGDeriv q (liftTorus n w ⟨n - 1, by have := a.isLt; omega⟩) : ℂ))

/-- **Bridge 3 Closed-Form Symmetric Jacobian Determinant (`det_isingTorusHomotopy_eq`):**
For every `n ≥ 1`, `q, t, δ : ℝ`, and `w : Fin (n - 1) → ℝ`,
`det (D_w Φ_t(w)) = n⁻¹ ∑_{j : Fin n} ∏_{k ≠ j} (1 - i t δ g_q'(liftTorus n w k))`.
Proved unconditionally via a bordered `n × n` column reduction and `det_add_rankOne` (zero division
by the diagonal entries!). -/
public theorem det_isingTorusHomotopy_eq {n : ℕ} (hn : 1 ≤ n) (q t δ : ℝ)
    (w : Fin (n - 1) → ℝ) :
    Matrix.det (isingTorusHomotopyJac n q t δ w) =
      ((n : ℂ)⁻¹) * ∑ j : Fin n,
        ∏ k ∈ Finset.univ.erase j,
          (1 - Complex.I * ((t * δ : ℝ) : ℂ) * (isingAuxGDeriv q (liftTorus n w k) : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let d : Fin n → ℂ := fun k =>
    1 - Complex.I * ((t * δ : ℝ) : ℂ) * (isingAuxGDeriv q (liftTorus n w k) : ℂ)
  let last : Fin n := ⟨n - 1, by omega⟩
  -- Build the bordered `n × n` matrix `B`:
  -- row `i < n - 1`: `δ_{i, j} d_i - d_j / n`; row `last`: `1`.
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if i = last then (1 : ℂ)
    else (if i = j then d i else 0) - d j / (n : ℂ)
  -- Step 1: `det B = det (isingTorusHomotopyJac n q t δ w)` by subtracting col `last` from every col `j ≠ last`.
  have hdet_B_eq_J : Matrix.det B = Matrix.det (isingTorusHomotopyJac n q t δ w) := by
    let B' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      if j = last then B i last else B i j - B i last
    have hB_eq_B' : Matrix.det B = Matrix.det B' := by
      have hcol : ∀ s : Finset (Fin n), last ∉ s →
          Matrix.det (Matrix.of fun i j => if j ∈ s then B i j - B i last else B i j) =
            Matrix.det B := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; rfl
        | @insert c s hc ih =>
          intro hlast_cs
          have hcl : c ≠ last := fun h => hlast_cs (h ▸ Finset.mem_insert_self c s)
          have hlast_s : last ∉ s := fun h => hlast_cs (Finset.mem_insert_of_mem h)
          let Ms : Matrix (Fin n) (Fin n) ℂ :=
            Matrix.of fun i j => if j ∈ s then B i j - B i last else B i j
          have hstep : (Matrix.of fun i j => if j ∈ insert c s then B i j - B i last else B i j) =
              Ms.updateCol c (fun i => Ms i c + (-1 : ℂ) * Ms i last) := by
            ext i j
            by_cases hjc : j = c
            · subst hjc
              simp [Ms, hc, hlast_s, Matrix.updateCol_self, sub_eq_add_neg]
            · simp [Ms, hjc, Matrix.updateCol_ne]
          rw [hstep]
          have hdet_upd : Matrix.det (Ms.updateCol c (fun i => Ms i c + (-1 : ℂ) * Ms i last)) =
              Matrix.det Ms := by
            rw [← Matrix.det_transpose, ← Matrix.updateRow_transpose]
            have h1 := Matrix.det_updateRow_add_smul_self Msᵀ hcl (-1 : ℂ)
            rw [Matrix.det_transpose] at h1
            rw [← h1]
            congr 2
          rw [hdet_upd]
          exact ih hlast_s
      have h := hcol (Finset.univ.erase last) (Finset.notMem_erase last Finset.univ)
      rw [← h]
      congr 1; ext i j
      by_cases hjl : j = last <;> simp [B', hjl]
    rw [hB_eq_B']
    -- Expand `det B'` directly: row `last` has `1` at `last` and `0` elsewhere!
    rw [det_eq_sum_row, det_eq_sum_row]
    -- Restrict permutations of `Fin n` to those fixing `last` (since `B' last j = 0` for `j ≠ last`)!
    have hlast_row : ∀ j : Fin n, B' last j = if j = last then 1 else 0 := by
      intro j; by_cases hjl : j = last <;> simp [B', B, hjl]
    let embPerm : Equiv.Perm (Fin (n - 1)) → Equiv.Perm (Fin n) := fun τ =>
      { toFun := fun k => if h : k.val < n - 1 then ⟨(τ ⟨k.val, h⟩).val, by have := (τ ⟨k.val, h⟩).isLt; omega⟩ else last
        invFun := fun k => if h : k.val < n - 1 then ⟨(τ.symm ⟨k.val, h⟩).val, by have := (τ.symm ⟨k.val, h⟩).isLt; omega⟩ else last
        left_inv := fun k => by
          by_cases h : k.val < n - 1
          · simp [h]
          · have hk : k = last := Fin.ext (by have := k.isLt; dsimp only [last]; omega)
            simp [hk, last]
        right_inv := fun k => by
          by_cases h : k.val < n - 1
          · simp [h]
          · have hk : k = last := Fin.ext (by have := k.isLt; dsimp only [last]; omega)
            simp [hk, last] }
    have hemb_sign : ∀ τ : Equiv.Perm (Fin (n - 1)), Equiv.Perm.sign (embPerm τ) = Equiv.Perm.sign τ := by
      let φ : Equiv.Perm (Fin (n - 1)) →* Equiv.Perm (Fin n) :=
        { toFun := embPerm
          map_one' := by
            ext k; by_cases h : k.val < n - 1
            · simp [embPerm, h]
            · have hk : k.val = n - 1 := by have := k.isLt; omega
              simp [embPerm, last, hk]
          map_mul' := fun τ₁ τ₂ => by
            ext k; by_cases h : k.val < n - 1
            · simp [embPerm, h]
            · simp [embPerm, h, last] }
      intro τ
      change Equiv.Perm.sign (φ τ) = Equiv.Perm.sign τ
      induction τ using Equiv.Perm.swap_induction_on with
      | one => simp
      | swap_mul f x y hxy ih =>
        rw [map_mul, map_mul, map_mul, ih]
        congr 1
        have hsw : φ (Equiv.swap x y) =
            Equiv.swap ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ := by
          ext k
          by_cases h : k.val < n - 1
          · change (embPerm (Equiv.swap x y) k).val =
              (Equiv.swap ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ k).val
            simp only [embPerm, Equiv.coe_fn_mk, h, ↓reduceDIte]
            by_cases hkx : k.val = x.val
            · have h2 : k = ⟨x.val, by have := x.isLt; omega⟩ := Fin.ext hkx
              simp [h2]
            · by_cases hky : k.val = y.val
              · have h2 : k = ⟨y.val, by have := y.isLt; omega⟩ := Fin.ext hky
                simp [h2]
              · have h1x : (⟨k.val, h⟩ : Fin (n - 1)) ≠ x := fun e => hkx (congrArg Fin.val e)
                have h1y : (⟨k.val, h⟩ : Fin (n - 1)) ≠ y := fun e => hky (congrArg Fin.val e)
                have h2x : k ≠ ⟨x.val, by have := x.isLt; omega⟩ := fun e => hkx (congrArg Fin.val e)
                have h2y : k ≠ ⟨y.val, by have := y.isLt; omega⟩ := fun e => hky (congrArg Fin.val e)
                simp [Equiv.swap_apply_of_ne_of_ne, h1x, h1y, h2x, h2y]
          · have hk : k = last := Fin.ext (by have := k.isLt; dsimp only [last]; omega)
            have hx : k ≠ ⟨x.val, by have := x.isLt; omega⟩ := fun e => h (by rw [e]; exact x.isLt)
            have hy : k ≠ ⟨y.val, by have := y.isLt; omega⟩ := fun e => h (by rw [e]; exact y.isLt)
            rw [Equiv.swap_apply_of_ne_of_ne hx hy]
            simp [φ, embPerm, hk, last]
        have hxy' : (⟨x.val, by have := x.isLt; omega⟩ : Fin n) ≠ ⟨y.val, by have := y.isLt; omega⟩ :=
          fun e => hxy (Fin.ext (by simpa using congrArg Fin.val e))
        rw [hsw, Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap hxy']
    -- Filter sum over `Fin n` perms to `{σ | σ last = last}`
    have hfilt : (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, B' i (σ i)) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ last = last),
          (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, B' i (σ i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin n) => σ last = last)]
      have hzero : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ¬ σ last = last),
          (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, B' i (σ i)) = 0 := by
        refine Finset.sum_eq_zero fun σ hσ => ?_
        have hne : σ last ≠ last := (Finset.mem_filter.mp hσ).2
        have hp0 : (∏ i : Fin n, B' i (σ i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ last) (by simp [hlast_row, hne])
        rw [hp0, mul_zero]
      rw [hzero, add_zero]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun τ _ => embPerm τ) ?_ ?_ ?_ ?_
    · intro τ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [embPerm, last]⟩
    · intro τ₁ _ τ₂ _ h
      ext a
      have h1 := congrArg (fun σ : Equiv.Perm (Fin n) => (σ ⟨a.val, by have := a.isLt; omega⟩).val) h
      simpa [embPerm, a.isLt] using h1
    · intro σ hσ
      have hfix : σ last = last := (Finset.mem_filter.mp hσ).2
      have hfix_inv : σ.symm last = last := by
        have := congrArg σ.symm hfix; simpa using this.symm
      let τ : Equiv.Perm (Fin (n - 1)) :=
        { toFun := fun a => ⟨(σ ⟨a.val, by have := a.isLt; omega⟩).val, by
            have hne : σ ⟨a.val, by have := a.isLt; omega⟩ ≠ last := by
              intro h; have := σ.injective (h.trans hfix.symm)
              have := congrArg Fin.val this; dsimp [last] at this; have := a.isLt; omega
            have := (σ ⟨a.val, by have := a.isLt; omega⟩).isLt
            have hne_val : (σ ⟨a.val, by have := a.isLt; omega⟩).val ≠ n - 1 := fun hv => hne (Fin.ext hv)
            omega⟩
          invFun := fun a => ⟨(σ.symm ⟨a.val, by have := a.isLt; omega⟩).val, by
            have hne : σ.symm ⟨a.val, by have := a.isLt; omega⟩ ≠ last := by
              intro h; have := σ.symm.injective (h.trans hfix_inv.symm)
              have := congrArg Fin.val this; dsimp [last] at this; have := a.isLt; omega
            have := (σ.symm ⟨a.val, by have := a.isLt; omega⟩).isLt
            have hne_val : (σ.symm ⟨a.val, by have := a.isLt; omega⟩).val ≠ n - 1 := fun hv => hne (Fin.ext hv)
            omega⟩
          left_inv := fun a => by ext; simp
          right_inv := fun a => by ext; simp }
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      ext k
      by_cases h : k.val < n - 1
      · simp [embPerm, τ, h]
      · have hk : k = last := Fin.ext (by have := k.isLt; dsimp only [last]; omega)
        simp [embPerm, hk, last, hfix]
    · intro τ _
      rw [hemb_sign τ]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
      have hlast_f : B' last (embPerm τ last) = 1 := by
        have hfix : embPerm τ last = last := by simp [embPerm, last]
        simp [hfix, hlast_row]
      rw [hlast_f, one_mul]
      refine Finset.prod_bij (fun a _ => ⟨a.val, by have := a.isLt; omega⟩)
        (fun a _ => Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [last] at this; have := a.isLt; omega, Finset.mem_univ _⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k hk => ⟨⟨k.val, by
            have hne : k ≠ last := (Finset.mem_erase.mp hk).1
            have := k.isLt; have hne_v : k.val ≠ n - 1 := fun hv => hne (Fin.ext hv); omega⟩,
          Finset.mem_univ _, by ext; rfl⟩)
        (fun a _ => ?_)
      have ha_ne : (⟨a.val, by have := a.isLt; omega⟩ : Fin n) ≠ last := fun h => by
        have := congrArg Fin.val h; dsimp [last] at this; have := a.isLt; omega
      have hτa_ne : (⟨(τ a).val, by have := (τ a).isLt; omega⟩ : Fin n) ≠ last := fun h => by
        have := congrArg Fin.val h; dsimp [last] at this; have := (τ a).isLt; omega
      have hemb_a : embPerm τ ⟨a.val, by have := a.isLt; omega⟩ = ⟨(τ a).val, by have := (τ a).isLt; omega⟩ := by
        ext; simp [embPerm, a.isLt]
      rw [hemb_a]
      simp only [B', B, isingTorusHomotopyJac, Matrix.of_apply, hτa_ne, ha_ne, ↓reduceIte]
      have heq_iff : ((⟨a.val, by have := a.isLt; omega⟩ : Fin n) = ⟨(τ a).val, by have := (τ a).isLt; omega⟩) ↔ a = τ a :=
        ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      simp only [heq_iff, d, last]
      split_ifs with hat
      · have hval : (⟨(τ a).val, by have := (τ a).isLt; omega⟩ : Fin n) = ⟨a.val, by have := a.isLt; omega⟩ :=
          Fin.ext (show (τ a).val = a.val from congrArg Fin.val hat.symm)
        rw [hval]; ring
      · ring
  -- Step 2: Compute `det B` directly via `det_add_rankOne`!
  rw [← hdet_B_eq_J]
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if i = last then (1 : ℂ) else if i = j then d i else 0
  let c : Fin n → ℂ := fun i => if i = last then 0 else -((n : ℂ)⁻¹)
  have hB_split : B = Matrix.of fun i j => A i j + c i * d j := by
    ext i j
    dsimp only [B, A, c, Matrix.of_apply]
    by_cases hil : i = last
    · simp only [hil, ↓reduceIte, zero_mul, add_zero]
    · simp only [hil, ↓reduceIte, div_eq_mul_inv]; ring
  rw [hB_split, det_add_rankOne]
  -- `det A = ∏_{k ≠ last} d k` (only `σ = 1` survives in `det_eq_sum_row`!)
  have hdet_A : Matrix.det A = ∏ k ∈ Finset.univ.erase last, d k := by
    rw [det_eq_sum_row, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
      simp only [A, Matrix.of_apply, ↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    · intro σ _ hσ1
      have hne : ∃ i : Fin n, i ≠ last ∧ σ i ≠ i := by
        by_contra hall; push Not at hall; apply hσ1; ext i
        by_cases hil : i = last
        · rw [hil]
          have h1 : σ last = last := by
            by_contra hsi
            exact hsi (σ.injective (hall (σ last) hsi))
          simp [h1]
        · exact congrArg Fin.val (hall i hil)
      obtain ⟨i, hil, hσi⟩ := hne
      have h0 : (∏ k : Fin n, A k (σ k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [A, hil, Ne.symm hσi])
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- For `a ≠ last`, `det (A.updateRow a d) = ∏_{k ≠ last} d k - ∏_{k ≠ a} d k`!
  have hdet_upd : ∀ a : Fin n, a ≠ last →
      Matrix.det (A.updateRow a d) =
        (∏ k ∈ Finset.univ.erase last, d k) - (∏ k ∈ Finset.univ.erase a, d k) := by
    intro a hal
    rw [det_eq_sum_row]
    have hsupp : ∀ σ : Equiv.Perm (Fin n),
        σ ≠ 1 → σ ≠ Equiv.swap a last →
        (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin n, (A.updateRow a d) k (σ k) = 0 := by
      intro σ hσ1 hσsw
      have hne : ∃ i : Fin n, i ≠ a ∧ i ≠ last ∧ σ i ≠ i := by
        by_contra hall; push Not at hall
        have hmap : σ a = a ∨ σ a = last := by
          by_contra hnot; push Not at hnot
          have h1 := hall (σ a) hnot.1 hnot.2
          exact hnot.1 (σ.injective h1)
        rcases hmap with haa | hal'
        · apply hσ1; ext i
          by_cases hia : i = a
          · rw [hia, haa]; rfl
          · by_cases hil : i = last
            · rw [hil]
              have hsi_l : σ last = last := by
                by_contra hsi
                have hne_a : σ last ≠ a := fun h => hal (σ.injective (h.trans haa.symm)).symm
                exact hsi (σ.injective (hall (σ last) hne_a hsi))
              simp [hsi_l]
            · exact congrArg Fin.val (hall i hia hil)
        · apply hσsw; ext i
          by_cases hia : i = a
          · rw [hia, hal', Equiv.swap_apply_left]
          · by_cases hil : i = last
            · rw [hil]
              have hsi_a : σ last = a := by
                by_contra hne_a
                have hne_l : σ last ≠ last := fun h => hal (σ.injective (hal'.trans h.symm))
                exact hne_l (σ.injective (hall (σ last) hne_a hne_l))
              rw [hsi_a, Equiv.swap_apply_right]
            · rw [hall i hia hil, Equiv.swap_apply_of_ne_of_ne hia hil]
      obtain ⟨i, hia, hil, hσi⟩ := hne
      have h0 : (∏ k : Fin n, (A.updateRow a d) k (σ k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [A, Matrix.updateRow_ne hia, hil, Ne.symm hσi])
      rw [h0, mul_zero]
    have hsw_ne1 : Equiv.swap a last ≠ (1 : Equiv.Perm (Fin n)) := by
      intro h; have := congrArg (fun σ : Equiv.Perm (Fin n) => σ a) h
      simp [Equiv.swap_apply_left] at this; exact hal this.symm
    rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin n)) (Equiv.swap a last) hsw_ne1.symm
      (fun σ _ h => hsupp σ h.1 h.2)
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    have hterm1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) : ℂ) *
        ∏ k : Fin n, (A.updateRow a d) k ((1 : Equiv.Perm (Fin n)) k) =
        ∏ k ∈ Finset.univ.erase last, d k := by
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
      have hl : (A.updateRow a d) last last = 1 := by simp [A, Matrix.updateRow_ne hal.symm]
      rw [hl, one_mul]
      refine Finset.prod_congr rfl fun k hk => ?_
      by_cases hka : k = a
      · subst hka; simp [Matrix.updateRow_self]
      · simp [A, Matrix.updateRow_ne hka, (Finset.mem_erase.mp hk).1]
    have hterm2 : (Equiv.Perm.sign (Equiv.swap a last) : ℂ) *
        ∏ k : Fin n, (A.updateRow a d) k (Equiv.swap a last k) =
        -(∏ k ∈ Finset.univ.erase a, d k) := by
      rw [Equiv.Perm.sign_swap hal]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last),
        ← Finset.mul_prod_erase (Finset.univ.erase last) _ (Finset.mem_erase.mpr ⟨hal, Finset.mem_univ a⟩)]
      have hl : (A.updateRow a d) last (Equiv.swap a last last) = 1 := by
        simp [A, Matrix.updateRow_ne hal.symm]
      have ha_val : (A.updateRow a d) a (Equiv.swap a last a) = d last := by
        simp [Matrix.updateRow_self, Equiv.swap_apply_left]
      rw [hl, one_mul, ha_val]
      rw [← Finset.mul_prod_erase (Finset.univ.erase a) d
        (Finset.mem_erase.mpr ⟨hal.symm, Finset.mem_univ last⟩)]
      congr 1
      rw [Finset.erase_right_comm]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkl : k ≠ last := (Finset.mem_erase.mp hk).1
      have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [A, Matrix.updateRow_ne hka, hkl, Equiv.swap_apply_of_ne_of_ne hka hkl]
    rw [hterm1, hterm2, sub_eq_add_neg]
  -- Assemble the sum over `i : Fin n`!
  rw [hdet_A, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
  simp only [c, ↓reduceIte, zero_mul, zero_add]
  have hsum_er : (∑ i ∈ Finset.univ.erase last,
      (if i = last then (0 : ℂ) else -((n : ℂ)⁻¹)) * Matrix.det (A.updateRow i d)) =
      ∑ i ∈ Finset.univ.erase last,
        (-((n : ℂ)⁻¹)) * ((∏ k ∈ Finset.univ.erase last, d k) - (∏ k ∈ Finset.univ.erase i, d k)) :=
    Finset.sum_congr rfl fun i hi => by
      have hil : i ≠ last := (Finset.mem_erase.mp hi).1
      simp only [hil, ↓reduceIte, hdet_upd i hil]
  rw [hsum_er, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n => ∏ k ∈ Finset.univ.erase j, d k)
    (Finset.mem_univ last)]
  have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hn1]
  field_simp [hn0]
  ring

/-! ### Zero-Manifold Piola Identity & Torus Homotopy Invariance -/

/-- Coordinate Jacobian matrix `J(ψ, w)_{a, b} = ∂_{w_b} (ψ_a)(w)` using `fderiv ℝ`. -/
@[expose] noncomputable def torusJac {m : ℕ} (ψ : (Fin m → ℝ) → (Fin m → ℂ))
    (w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b => fderiv ℝ (fun v : Fin m → ℝ => ψ v a) w (Pi.single b (1 : ℝ))

private lemma hasDerivAt_update_coord {m : ℕ} (w : Fin m → ℝ) (b : Fin m) :
    HasDerivAt (fun r : ℝ => Function.update w b r) (Pi.single b (1 : ℝ)) (w b) := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hjb : j = b
  · subst hjb
    convert hasDerivAt_id (w j) using 1
    · ext r; simp
    · simp
  · simpa [Function.update_of_ne hjb, Pi.single_eq_of_ne hjb] using hasDerivAt_const (w b) (w j)

private lemma hasDerivAt_comp_update {m : ℕ} {f : (Fin m → ℝ) → ℂ} {w : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f w) (b : Fin m) :
    HasDerivAt (fun r : ℝ => f (Function.update w b r)) (fderiv ℝ f w (Pi.single b 1)) (w b) := by
  have h1 : HasFDerivAt (fun r : ℝ => Function.update w b r)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Pi.single b (1 : ℝ))) (w b) :=
    (hasDerivAt_update_coord w b).hasFDerivAt
  have h2 : HasFDerivAt f (fderiv ℝ f w) (Function.update w b (w b)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  have hcomp := h2.comp (w b) h1
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using hcomp.hasDerivAt

private lemma hasFDerivAt_fderiv_apply_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (u : E) :
    HasFDerivAt (fun y => fderiv ℝ f y u)
      ((ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp x hf1.hasFDerivAt

/-- **Clairaut Mixed-Partial Symmetry** for any `C²` function `f : (Fin m → ℝ) → ℂ`. -/
private lemma clairaut_fderiv_single {m : ℕ} {f : (Fin m → ℝ) → ℂ} {w : Fin m → ℝ}
    (hf : ContDiffAt ℝ 2 f w) (b c : Fin m) :
    fderiv ℝ (fun v => fderiv ℝ f v (Pi.single c 1)) w (Pi.single b 1) =
    fderiv ℝ (fun v => fderiv ℝ f v (Pi.single b 1)) w (Pi.single c 1) := by
  rw [(hasFDerivAt_fderiv_apply_const hf (Pi.single c 1)).fderiv,
    (hasFDerivAt_fderiv_apply_const hf (Pi.single b 1)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single b 1) (Pi.single c 1)

private lemma hasDerivAt_finset_prod_general {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f f' : ι → ℝ → ℂ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i x) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, f' i x * ∏ j ∈ s.erase i, f j x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℂ)
  | @insert a s ha ih =>
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [hfun]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine (h1.mul h2).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
    ring

/-- **Jacobi's Formula for the Derivative of a Determinant:**
For any `C¹` family of square matrices `M : ℝ → Matrix (Fin m) (Fin m) ℂ`,
`d/dt det (M t) = ∑ a, ∑ b, adjugate (M t) b a * M' t a b`. -/
lemma jacobi_hasDerivAt_det {m : ℕ} {M M' : ℝ → Matrix (Fin m) (Fin m) ℂ} {t : ℝ}
    (hM : ∀ a b : Fin m, HasDerivAt (fun s => M s a b) (M' t a b) t) :
    HasDerivAt (fun s => Matrix.det (M s))
      (∑ a : Fin m, ∑ b : Fin m, Matrix.adjugate (M t) b a * M' t a b) t := by
  have hdet_fun : (fun s => Matrix.det (M s)) =
      fun s => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ a : Fin m, M s a (σ a) := by
    ext s; exact det_eq_sum_row (M s)
  rw [hdet_fun]
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin m))))
    fun σ _ => (hasDerivAt_finset_prod_general Finset.univ
      (f := fun a s => M s a (σ a)) (f' := fun a s => M' s a (σ a))
      (fun a _ => hM a (σ a))).const_mul (Equiv.Perm.sign σ : ℂ)
  refine hsum.congr_deriv ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hadj : ∀ b : Fin m, Matrix.adjugate (M t) b a =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ a = b),
        (Equiv.Perm.sign σ : ℂ) * ∏ k ∈ Finset.univ.erase a, M t k (σ k) := by
    intro b
    rw [Matrix.adjugate_apply, det_eq_sum_row,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin m) => σ a = b)]
    have hzero : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => ¬ σ a = b),
        (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin m, ((M t).updateRow a (Pi.single b 1)) k (σ k)) = 0 :=
      Finset.sum_eq_zero fun σ hσ => by
        have hne : σ a ≠ b := (Finset.mem_filter.mp hσ).2
        have hp0 : (∏ k : Fin m, ((M t).updateRow a (Pi.single b 1)) k (σ k)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a)
            (by simp [Matrix.updateRow_self, Pi.single_eq_of_ne hne])
        rw [hp0, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hEq : σ a = b := (Finset.mem_filter.mp hσ).2
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [Matrix.updateRow_self, hEq, Pi.single_eq_same, one_mul]
    exact Finset.prod_congr rfl fun k hk => by simp [Matrix.updateRow_ne (Finset.mem_erase.mp hk).1]
  simp_rw [hadj, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin m) => σ a)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ hσ => ?_
  have hEq : σ a = b := (Finset.mem_filter.mp hσ).2
  rw [hEq]; ring

/-- **Zero-Manifold Piola Identity (`piola_divergence_eq_zero`):**
For any `C²` map `ψ : (Fin m → ℝ) → (Fin m → ℂ)` with Jacobian `J = torusJac ψ`, for every
`a : Fin m` and `w : Fin m → ℝ`:
`∑ b : Fin m, ∂_{w_b} (adjugate (J w) b a) = 0`.
Proved unconditionally via permutation-swap involution `σ ↔ σ * swap a i` and Clairaut symmetry. -/
public theorem piola_divergence_eq_zero {m : ℕ} {ψ : (Fin m → ℝ) → (Fin m → ℂ)}
    (hψ : ContDiff ℝ 2 ψ) (a : Fin m) (w : Fin m → ℝ) :
    ∑ b : Fin m, fderiv ℝ (fun v => Matrix.adjugate (torusJac ψ v) b a) w (Pi.single b 1) = 0 := by
  have hψ_coord : ∀ k : Fin m, ContDiff ℝ 2 (fun v => ψ v k) := fun k =>
    (contDiff_apply ℝ (fun _ : Fin m => ℂ) k).comp hψ
  have hJ_diff : ∀ k c : Fin m, DifferentiableAt ℝ (fun v => torusJac ψ v k c) w := fun k c =>
    (hasFDerivAt_fderiv_apply_const (hψ_coord k).contDiffAt (Pi.single c 1)).differentiableAt
  -- Step 1: Express `adj(J v)_{b, a}` as a sum over `σ` with `σ a = b` and differentiate in `w_b`.
  have hadj_deriv : ∀ b : Fin m,
      fderiv ℝ (fun v => Matrix.adjugate (torusJac ψ v) b a) w (Pi.single b 1) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ a = b),
          (Equiv.Perm.sign σ : ℂ) *
            ∑ i ∈ Finset.univ.erase a,
              fderiv ℝ (fun v => torusJac ψ v i (σ i)) w (Pi.single (σ a) 1) *
                ∏ k ∈ (Finset.univ.erase a).erase i, torusJac ψ w k (σ k) := by
    intro b
    have hadj_eq : (fun v => Matrix.adjugate (torusJac ψ v) b a) =
        fun v => ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ a = b),
          (Equiv.Perm.sign σ : ℂ) * ∏ k ∈ Finset.univ.erase a, torusJac ψ v k (σ k) := by
      ext v
      rw [Matrix.adjugate_apply, det_eq_sum_row,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin m) => σ a = b)]
      have hzero : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => ¬ σ a = b),
          (Equiv.Perm.sign σ : ℂ) *
            ∏ k : Fin m, ((torusJac ψ v).updateRow a (Pi.single b 1)) k (σ k)) = 0 :=
        Finset.sum_eq_zero fun σ hσ => by
          have hne : σ a ≠ b := (Finset.mem_filter.mp hσ).2
          have hp0 : (∏ k : Fin m, ((torusJac ψ v).updateRow a (Pi.single b 1)) k (σ k)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ a)
              (by simp [Matrix.updateRow_self, Pi.single_eq_of_ne hne])
          rw [hp0, mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hEq : σ a = b := (Finset.mem_filter.mp hσ).2
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [Matrix.updateRow_self, hEq, Pi.single_eq_same, one_mul]
      exact Finset.prod_congr rfl fun k hk => by simp [Matrix.updateRow_ne (Finset.mem_erase.mp hk).1]
    have hdiff_adj : DifferentiableAt ℝ (fun v => Matrix.adjugate (torusJac ψ v) b a) w := by
      rw [hadj_eq]
      refine DifferentiableAt.fun_sum fun σ _ =>
        (differentiableAt_finsetProd (𝕜 := ℝ) (Finset.univ.erase a)
          (f := fun k v => torusJac ψ v k (σ k)) fun k _ => hJ_diff k (σ k)).const_mul _
    have hd1 := hasDerivAt_comp_update hdiff_adj b
    have hd2 : HasDerivAt (fun r => Matrix.adjugate (torusJac ψ (Function.update w b r)) b a)
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ a = b),
          (Equiv.Perm.sign σ : ℂ) *
            ∑ i ∈ Finset.univ.erase a,
              fderiv ℝ (fun v => torusJac ψ v i (σ i)) w (Pi.single (σ a) 1) *
                ∏ k ∈ (Finset.univ.erase a).erase i, torusJac ψ w k (σ k)) (w b) := by
      have hfun_r : (fun r => Matrix.adjugate (torusJac ψ (Function.update w b r)) b a) =
          fun r => ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ a = b),
            (Equiv.Perm.sign σ : ℂ) * ∏ k ∈ Finset.univ.erase a, torusJac ψ (Function.update w b r) k (σ k) :=
        funext fun r => congrFun hadj_eq (Function.update w b r)
      rw [hfun_r]
      have hsum := HasDerivAt.fun_sum
        (u := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ a = b))
        (fun σ _ => (hasDerivAt_finset_prod_general (Finset.univ.erase a)
          (f := fun k r => torusJac ψ (Function.update w b r) k (σ k))
          (f' := fun k _ => fderiv ℝ (fun v => torusJac ψ v k (σ k)) w (Pi.single b 1))
          (fun k _ => hasDerivAt_comp_update (hJ_diff k (σ k)) b)).const_mul (Equiv.Perm.sign σ : ℂ))
      refine hsum.congr_deriv ?_
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hEq : σ a = b := (Finset.mem_filter.mp hσ).2
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hEq, Function.update_eq_self]
    exact hd1.unique hd2
  -- Step 2: Reassemble fiberwise sum over `b` into full sum over `σ`, swap with `i ≠ a`, cancel via `σ * swap a i`!
  simp_rw [hadj_deriv]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin m) => σ a)
    (fun _ _ => Finset.mem_univ _)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hia : i ≠ a := (Finset.mem_erase.mp hi).1
  -- Involution `σ ↦ σ * Equiv.swap a i` negates every term!
  let T : Equiv.Perm (Fin m) → ℂ := fun σ =>
    (Equiv.Perm.sign σ : ℂ) *
      (fderiv ℝ (fun v => torusJac ψ v i (σ i)) w (Pi.single (σ a) 1) *
        ∏ k ∈ (Finset.univ.erase a).erase i, torusJac ψ w k (σ k))
  have hneg : ∀ σ : Equiv.Perm (Fin m), T (σ * Equiv.swap a i) = -T σ := by
    intro σ
    dsimp only [T]
    rw [map_mul, Equiv.Perm.sign_swap hia.symm]
    simp only [Units.val_neg, Int.cast_neg,
      mul_neg, mul_one, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    have hcl : fderiv ℝ (fun v => torusJac ψ v i (σ a)) w (Pi.single (σ i) 1) =
        fderiv ℝ (fun v => torusJac ψ v i (σ i)) w (Pi.single (σ a) 1) := by
      dsimp only [torusJac, Matrix.of_apply]
      exact clairaut_fderiv_single (hψ_coord i).contDiffAt (σ i) (σ a)
    have hprod : (∏ k ∈ (Finset.univ.erase a).erase i, torusJac ψ w k (σ (Equiv.swap a i k))) =
        ∏ k ∈ (Finset.univ.erase a).erase i, torusJac ψ w k (σ k) :=
      Finset.prod_congr rfl fun k hk => by
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [Equiv.swap_apply_of_ne_of_ne hka hki]
    rw [hcl, hprod]; ring
  have hinv : (∑ σ : Equiv.Perm (Fin m), T (σ * Equiv.swap a i)) = ∑ σ : Equiv.Perm (Fin m), T σ :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a i)) _ _ fun _ => rfl
  have h2 : (∑ σ : Equiv.Perm (Fin m), T σ) + ∑ σ : Equiv.Perm (Fin m), T σ = 0 := by
    conv_lhs => rhs; rw [← hinv]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun σ _ => by rw [hneg σ, add_neg_cancel]
  have hS : (2 : ℂ) * (∑ σ : Equiv.Perm (Fin m), T σ) = 0 := by linear_combination h2
  exact (mul_eq_zero.mp hS).resolve_left two_ne_zero

/-- Helper: Fubini + 1D FTC on `angleCube m`: for any `C¹` function `g : (Fin m → ℝ) → ℂ`
that is `2π`-periodic in coordinate `b` (`g (update w b π) = g (update w b (-π))`),
`∫ w in angleCube m, ∂_{w_b} g(w) = 0`. -/
private lemma setIntegral_angleCube_partial_eq_zero {m : ℕ} (b : Fin m)
    {g : (Fin m → ℝ) → ℂ}
    (hg_diff : ∀ w ∈ angleCube m, DifferentiableAt ℝ g w)
    (hg'_cont : ContinuousOn (fun w => fderiv ℝ g w (Pi.single b 1)) (angleCube m))
    (hg_per : ∀ w ∈ angleCube m,
      g (Function.update w b Real.pi) = g (Function.update w b (-Real.pi))) :
    ∫ w : Fin m → ℝ in angleCube m, fderiv ℝ g w (Pi.single b 1) = 0 := by
  cases m with
  | zero => exact Fin.elim0 b
  | succ k =>
    -- Split `Fin (k + 1) → ℝ ≃ ℝ × (Fin k → ℝ)` at index `b` using `MeasurableEquiv.piFinSuccAbove`!
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) b
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) b
    have hpre : e ⁻¹' (Icc (-Real.pi) Real.pi ×ˢ angleCube k) = angleCube (k + 1) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_prod, angleCube, Set.mem_univ_pi]
      have he1 : (e w).1 = w b := rfl
      have he2 : ∀ j : Fin k, (e w).2 j = w (b.succAbove j) := fun _ => rfl
      rw [he1]
      constructor
      · rintro ⟨hb_mem, hrest⟩ i
        by_cases hib : i = b
        · subst hib; exact hb_mem
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hib
          exact hrest j
      · intro hw
        exact ⟨hw b, fun j => hw (b.succAbove j)⟩
    have hpull := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin k → ℝ) => fderiv ℝ g (e.symm p) (Pi.single b 1))
      (Icc (-Real.pi) Real.pi ×ˢ angleCube k)
    simp only [MeasurableEquiv.symm_apply_apply, hpre] at hpull
    rw [hpull]
    have hprod_meas : ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))).restrict
        (Icc (-Real.pi) Real.pi ×ˢ angleCube k) =
        ((volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)).prod
          ((volume : Measure (Fin k → ℝ)).restrict (angleCube k)) :=
      (Measure.prod_restrict _ _).symm
    rw [hprod_meas]
    have he_symm_cont : Continuous (e.symm : ℝ × (Fin k → ℝ) → Fin (k + 1) → ℝ) := by
      refine continuous_pi fun i => ?_
      change Continuous (fun p : ℝ × (Fin k → ℝ) => b.insertNth (α := fun _ => ℝ) p.1 p.2 i)
      by_cases hib : i = b
      · subst hib; simpa using continuous_fst
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hib
        simpa [Function.comp_def, hib] using (continuous_apply j).comp continuous_snd
    -- Apply Fubini (`MeasureTheory.integral_prod_symm`) on the compact rectangle!
    have hint_prod : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        fderiv ℝ g (e.symm p) (Pi.single b 1))
        (((volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)).prod
          ((volume : Measure (Fin k → ℝ)).restrict (angleCube k))) := by
      rw [← hprod_meas]
      have hcomp : IsCompact (Icc (-Real.pi) Real.pi ×ˢ angleCube k) :=
        isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      have hcont_p : ContinuousOn (fun p : ℝ × (Fin k → ℝ) =>
          fderiv ℝ g (e.symm p) (Pi.single b 1)) (Icc (-Real.pi) Real.pi ×ˢ angleCube k) := by
        refine hg'_cont.comp he_symm_cont.continuousOn ?_
        intro p hp
        have : e (e.symm p) ∈ Icc (-Real.pi) Real.pi ×ˢ angleCube k := by simpa using hp
        exact hpre ▸ this
      exact hcont_p.integrableOn_compact hcomp
    rw [MeasureTheory.integral_prod_symm _ hint_prod]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    -- Now the inner integral is `∫ r in Icc (-π) π, ∂_{w_b} g (insertNth b r y) = g(π) - g(-π) = 0`!
    have hIcc_eq_Ioc : (∫ r : ℝ in Icc (-Real.pi) Real.pi,
        fderiv ℝ g (e.symm (r, y)) (Pi.single b 1)) =
        ∫ r : ℝ in (-Real.pi)..Real.pi, fderiv ℝ g (e.symm (r, y)) (Pi.single b 1) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hIcc_eq_Ioc]
    have he_upd : ∀ r : ℝ, e.symm (r, y) = Function.update (e.symm (0, y)) b r := by
      intro r; ext i
      change b.insertNth (α := fun _ => ℝ) r y i =
        Function.update (b.insertNth (α := fun _ => ℝ) 0 y) b r i
      by_cases hib : i = b
      · subst hib; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hib
        simp [hib]
    have hmem_cube : ∀ r ∈ Icc (-Real.pi) Real.pi, e.symm (r, y) ∈ angleCube (k + 1) := by
      intro r hr
      have : e (e.symm (r, y)) ∈ Icc (-Real.pi) Real.pi ×ˢ angleCube k := by
        simpa using (⟨hr, hy⟩ : (r, y) ∈ Icc (-Real.pi) Real.pi ×ˢ angleCube k)
      exact hpre ▸ this
    have hftc : (∫ r : ℝ in (-Real.pi)..Real.pi, fderiv ℝ g (e.symm (r, y)) (Pi.single b 1)) =
        g (e.symm (Real.pi, y)) - g (e.symm (-Real.pi, y)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => g (e.symm (r, y))) ?_ ?_
      · intro r hr
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hr
        have hd := hasDerivAt_comp_update (hg_diff (e.symm (r, y)) (hmem_cube r hr)) b
        have hrb : e.symm (r, y) b = r := by
          change b.insertNth (α := fun _ => ℝ) r y b = r; simp
        rw [hrb] at hd
        refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        dsimp only
        rw [he_upd s, he_upd r, Function.update_idem]
      · refine ContinuousOn.intervalIntegrable_of_Icc (by linarith [Real.pi_pos]) ?_
        refine hg'_cont.comp ?_ (fun r hr => hmem_cube r hr)
        exact (he_symm_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    rw [hftc, he_upd Real.pi, he_upd (-Real.pi)]
    have h0_mem : e.symm (0, y) ∈ angleCube (k + 1) :=
      hmem_cube 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    rw [hg_per (e.symm (0, y)) h0_mem, sub_self]

/-- **Bridge 3 Core — Zero-Manifold Piola-Identity Torus Homotopy Invariance:**
Let `U ⊆ (Fin m → ℂ)` be open, `F : (Fin m → ℂ) → ℂ` be holomorphic on `U` and `2π`-periodic
in each coordinate, and `Φ : ℝ → (Fin m → ℝ) → (Fin m → ℂ)` be a `C²` torus-equivariant
homotopy (`Φ t (update w i (w i + 2π)) = update (Φ t w) i (Φ t w i + 2π)`) mapping
`[0, 1] × angleCube m` into `U`. Then:
`∫ w in angleCube m, F (Φ 0 w) * det (torusJac (Φ 0) w) = ∫ w in angleCube m, F (Φ 1 w) * det (torusJac (Φ 1) w)`.
Proved 100% unconditionally without manifold differential forms! -/
public theorem torus_homotopy_integral_eq_of_piola {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {F : (Fin m → ℂ) → ℂ} (hF : ContDiffOn ℂ 1 F U)
    (hF_per : ∀ z : Fin m → ℂ, ∀ i : Fin m,
      F (Function.update z i (z i + (2 * Real.pi : ℂ))) = F z)
    {Φ : ℝ → (Fin m → ℝ) → (Fin m → ℂ)}
    (hΦ_smooth : ContDiff ℝ 2 (Function.uncurry Φ))
    (hΦ_shift : ∀ t w i,
      Φ t (Function.update w i (w i + 2 * Real.pi)) =
        Function.update (Φ t w) i (Φ t w i + (2 * Real.pi : ℂ)))
    (hΦ_U : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ angleCube m, Φ t w ∈ U) :
    ∫ w in angleCube m, F (Φ 0 w) * Matrix.det (torusJac (Φ 0) w) =
    ∫ w in angleCube m, F (Φ 1 w) * Matrix.det (torusJac (Φ 1) w) := by
  have hF_diff : DifferentiableOn ℂ F U := hF.differentiableOn one_ne_zero
  -- Step 1: Smoothness of time-slices, coordinate derivatives, and time derivatives.
  have hΦ_t : ∀ t : ℝ, ContDiff ℝ 2 (Φ t) := fun t =>
    hΦ_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hΦ_coord : ∀ a : Fin m, ContDiff ℝ 2 (fun p : ℝ × (Fin m → ℝ) => Φ p.1 p.2 a) := fun a =>
    (contDiff_apply ℝ (fun _ : Fin m => ℂ) a).comp hΦ_smooth
  let dtPhi : ℝ → (Fin m → ℝ) → (Fin m → ℂ) := fun t w a =>
    fderiv ℝ (fun p : ℝ × (Fin m → ℝ) => Φ p.1 p.2 a) (t, w) (1, 0)
  let J : ℝ → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℂ := fun t w => torusJac (Φ t) w
  have hJ_uncurry : ∀ t w a b,
      J t w a b = fderiv ℝ (fun p : ℝ × (Fin m → ℝ) => Φ p.1 p.2 a) (t, w) (0, Pi.single b 1) := by
    intro t w a b
    have hcomp : HasFDerivAt (fun v : Fin m → ℝ => Φ t v a)
        ((fderiv ℝ (fun p : ℝ × (Fin m → ℝ) => Φ p.1 p.2 a) (t, w)).comp
          (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))) w :=
      ((hΦ_coord a).contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp w
        ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))
    rw [show J t w a b = fderiv ℝ (fun v => Φ t v a) w (Pi.single b 1) from rfl, hcomp.fderiv]
    rfl
  have hdtPhi_hasDeriv : ∀ t w a, HasDerivAt (fun s => Φ s w a) (dtPhi t w a) t := by
    intro t w a
    have h1 : HasDerivAt (fun s : ℝ => (s, w)) (1, (0 : Fin m → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
    exact ((hΦ_coord a).contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t h1
  have hdtPhi_cont : ∀ a, Continuous (fun p : ℝ × (Fin m → ℝ) => dtPhi p.1 p.2 a) := fun a => by
    have h1 := ((hΦ_coord a).continuous_fderiv (by norm_num))
    exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Fin m → ℝ))).continuous.comp h1
  have hJ_cont : ∀ a b, Continuous (fun p : ℝ × (Fin m → ℝ) => J p.1 p.2 a b) := fun a b => by
    have h1 := ((hΦ_coord a).continuous_fderiv (by norm_num))
    have heq : (fun p : ℝ × (Fin m → ℝ) => J p.1 p.2 a b) =
        fun p => fderiv ℝ (fun q : ℝ × (Fin m → ℝ) => Φ q.1 q.2 a) p (0, Pi.single b 1) := by
      ext p; exact hJ_uncurry p.1 p.2 a b
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), Pi.single b (1 : ℝ))).continuous.comp h1
  -- Step 2: Mixed-partial symmetry `∂_t (J t w a b) = ∂_{w_b} (dtPhi t w a)`!
  have hJ_hasDeriv_t : ∀ t w a b,
      HasDerivAt (fun s => J s w a b)
        (fderiv ℝ (fun v => dtPhi t v a) w (Pi.single b 1)) t := by
    intro t w a b
    have h2 : ContDiffAt ℝ 2 (fun p : ℝ × (Fin m → ℝ) => Φ p.1 p.2 a) (t, w) :=
      (hΦ_coord a).contDiffAt
    have hfd_t := hasFDerivAt_fderiv_apply_const h2 ((0 : ℝ), Pi.single b (1 : ℝ))
    have hline_t : HasDerivAt (fun s : ℝ => (s, w)) ((1 : ℝ), (0 : Fin m → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
    have hd_t : HasDerivAt (fun s => J s w a b)
        (fderiv ℝ (fderiv ℝ (fun p : ℝ × (Fin m → ℝ) => Φ p.1 p.2 a)) (t, w)
          ((1 : ℝ), 0) (0, Pi.single b 1)) t := by
      have hfun : (fun s => J s w a b) =
          fun s => fderiv ℝ (fun p : ℝ × (Fin m → ℝ) => Φ p.1 p.2 a) (s, w) (0, Pi.single b 1) :=
        funext fun s => hJ_uncurry s w a b
      rw [hfun]
      simpa [Function.comp_def] using hfd_t.comp_hasDerivAt t hline_t
    have hfd_w := hasFDerivAt_fderiv_apply_const h2 ((1 : ℝ), (0 : Fin m → ℝ))
    have hcomp_w : HasFDerivAt (fun v => dtPhi t v a)
        (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Fin m → ℝ))).comp
          (fderiv ℝ (fderiv ℝ (fun p : ℝ × (Fin m → ℝ) => Φ p.1 p.2 a)) (t, w))).comp
          (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))) w :=
      hfd_w.comp w ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))
    refine hd_t.congr_deriv ?_
    rw [hcomp_w.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.inr_apply]
    exact (h2.isSymmSndFDerivAt (by simp)).eq ((1 : ℝ), 0) (0, Pi.single b 1)
  -- Step 3: Define the Piola flux `V t b w = F (Φ t w) * ∑ a, adj(J t w) b a * dtPhi t w a`
  let V : ℝ → Fin m → (Fin m → ℝ) → ℂ := fun t b w =>
    F (Φ t w) * ∑ a : Fin m, Matrix.adjugate (J t w) b a * dtPhi t w a
  have hF_diff_R : ∀ z ∈ U, DifferentiableAt ℝ F z := fun z hz =>
    (hF_diff.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ
  have hF_fderiv_C : ∀ z ∈ U, ∀ v : Fin m → ℂ,
      fderiv ℝ F z v = ∑ c : Fin m, fderiv ℂ F z (Pi.single c 1) * v c := by
    intro z hz v
    have hdC : DifferentiableAt ℂ F z := hF_diff.differentiableAt (hU.mem_nhds hz)
    have hres : fderiv ℝ F z v = fderiv ℂ F z v := by
      have := (hdC.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [this]; rfl
    rw [hres]
    have hv : v = ∑ c : Fin m, v c • Pi.single c (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, mul_comm]
  -- Pointwise time-derivative identity for `I_pt t w = F (Φ t w) * det (J t w)`
  have hpoint_deriv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ angleCube m,
      HasDerivAt (fun s => F (Φ s w) * Matrix.det (J s w))
        (∑ b : Fin m, fderiv ℝ (V t b) w (Pi.single b 1)) t := by
    intro t ht w hw
    have hU_tw : Φ t w ∈ U := hΦ_U t ht w hw
    have hd_Φ : HasDerivAt (fun s => Φ s w) (dtPhi t w) t :=
      hasDerivAt_pi.mpr fun a => hdtPhi_hasDeriv t w a
    have hd_F : HasDerivAt (fun s => F (Φ s w)) (fderiv ℝ F (Φ t w) (dtPhi t w)) t :=
      (hF_diff_R (Φ t w) hU_tw).hasFDerivAt.comp_hasDerivAt t hd_Φ
    have hd_det : HasDerivAt (fun s => Matrix.det (J s w))
        (∑ a : Fin m, ∑ b : Fin m, Matrix.adjugate (J t w) b a *
          fderiv ℝ (fun v => dtPhi t v a) w (Pi.single b 1)) t :=
      jacobi_hasDerivAt_det (M := fun s => J s w)
        (M' := fun s a b => fderiv ℝ (fun v => dtPhi s v a) w (Pi.single b 1))
        (fun a b => hJ_hasDeriv_t t w a b)
    refine (hd_F.mul hd_det).congr_deriv ?_
    have hV_deriv : ∀ b : Fin m,
        fderiv ℝ (V t b) w (Pi.single b 1) =
          (fderiv ℝ F (Φ t w) (fun c => J t w c b)) *
            (∑ a : Fin m, Matrix.adjugate (J t w) b a * dtPhi t w a) +
          F (Φ t w) *
            (∑ a : Fin m, fderiv ℝ (fun v => Matrix.adjugate (J t v) b a) w (Pi.single b 1) * dtPhi t w a +
             ∑ a : Fin m, Matrix.adjugate (J t w) b a * fderiv ℝ (fun v => dtPhi t v a) w (Pi.single b 1)) := by
      intro b
      have hd_F_w : DifferentiableAt ℝ (fun v => F (Φ t v)) w :=
        (hF_diff_R (Φ t w) hU_tw).comp w ((hΦ_t t).contDiffAt.differentiableAt (by norm_num))
      have hd_adj_w : ∀ a, DifferentiableAt ℝ (fun v => Matrix.adjugate (J t v) b a) w := by
        intro a
        have hJ_d : ∀ k c, DifferentiableAt ℝ (fun v => J t v k c) w := fun k c =>
          (hasFDerivAt_fderiv_apply_const
            ((contDiff_apply ℝ (fun _ : Fin m => ℂ) k).comp (hΦ_t t)).contDiffAt
            (Pi.single c 1)).differentiableAt
        have heq : (fun v => Matrix.adjugate (J t v) b a) =
            fun v => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) *
              ∏ k : Fin m, ((J t v).updateRow a (Pi.single b 1)) k (σ k) := by
          ext v; rw [Matrix.adjugate_apply, det_eq_sum_row]
        rw [heq]
        refine DifferentiableAt.fun_sum fun σ _ =>
          (differentiableAt_finsetProd (𝕜 := ℝ) Finset.univ
            (f := fun k v => ((J t v).updateRow a (Pi.single b 1)) k (σ k)) fun k _ => ?_).const_mul _
        by_cases hka : k = a
        · subst hka; simp [Matrix.updateRow_self]
        · simpa [Matrix.updateRow_ne hka] using hJ_d k (σ k)
      have hd_dtΦ_w : ∀ a, DifferentiableAt ℝ (fun v => dtPhi t v a) w := fun a =>
        ((hasFDerivAt_fderiv_apply_const (hΦ_coord a).contDiffAt ((1 : ℝ), (0 : Fin m → ℝ))).comp w
          ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))).differentiableAt
      have hd_sum_w : DifferentiableAt ℝ (fun v => ∑ a : Fin m, Matrix.adjugate (J t v) b a * dtPhi t v a) w :=
        DifferentiableAt.fun_sum fun a _ => (hd_adj_w a).mul (hd_dtΦ_w a)
      have hd_V_1 : HasDerivAt (fun r => V t b (Function.update w b r)) (fderiv ℝ (V t b) w (Pi.single b 1)) (w b) :=
        hasDerivAt_comp_update (hd_F_w.mul hd_sum_w) b
      have hd_F_b : HasDerivAt (fun r => F (Φ t (Function.update w b r)))
          (fderiv ℝ F (Φ t w) (fun c => J t w c b)) (w b) := by
        have h1 : HasDerivAt (fun r => Φ t (Function.update w b r)) (fun c => J t w c b) (w b) := by
          rw [hasDerivAt_pi]
          intro c
          exact hasDerivAt_comp_update
            (((contDiff_apply ℝ (fun _ : Fin m => ℂ) c).comp (hΦ_t t)).contDiffAt.differentiableAt
              (by norm_num)) b
        have h2 := (hF_diff_R (Φ t (Function.update w b (w b)))
          (by simpa [Function.update_eq_self] using hU_tw)).hasFDerivAt.comp_hasDerivAt (w b) h1
        simpa [Function.comp_def, Function.update_eq_self] using h2
      have hd_sum_b : HasDerivAt
          (fun r => ∑ a : Fin m, Matrix.adjugate (J t (Function.update w b r)) b a *
            dtPhi t (Function.update w b r) a)
          (∑ a : Fin m, fderiv ℝ (fun v => Matrix.adjugate (J t v) b a) w (Pi.single b 1) * dtPhi t w a +
           ∑ a : Fin m, Matrix.adjugate (J t w) b a * fderiv ℝ (fun v => dtPhi t v a) w (Pi.single b 1))
          (w b) := by
        rw [← Finset.sum_add_distrib]
        refine HasDerivAt.fun_sum fun a _ => ?_
        have h1 := hasDerivAt_comp_update (hd_adj_w a) b
        have h2 := hasDerivAt_comp_update (hd_dtΦ_w a) b
        simpa [Function.update_eq_self] using h1.fun_mul h2
      have hd_V_2 : HasDerivAt (fun r => V t b (Function.update w b r))
          ((fderiv ℝ F (Φ t w) (fun c => J t w c b)) *
              (∑ a : Fin m, Matrix.adjugate (J t w) b a * dtPhi t w a) +
            F (Φ t w) *
              (∑ a : Fin m, fderiv ℝ (fun v => Matrix.adjugate (J t v) b a) w (Pi.single b 1) * dtPhi t w a +
               ∑ a : Fin m, Matrix.adjugate (J t w) b a * fderiv ℝ (fun v => dtPhi t v a) w (Pi.single b 1))) (w b) := by
        simpa [V, Function.update_eq_self] using hd_F_b.fun_mul hd_sum_b
      exact hd_V_1.unique hd_V_2
    simp_rw [hV_deriv, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpiola_zero : (∑ b : Fin m, ∑ a : Fin m,
        fderiv ℝ (fun v => Matrix.adjugate (J t v) b a) w (Pi.single b 1) * dtPhi t w a) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.sum_mul, piola_divergence_eq_zero (hΦ_t t) a w, zero_mul]
    have hterm1 : (∑ b : Fin m, fderiv ℝ F (Φ t w) (fun c => J t w c b) *
          ∑ a : Fin m, Matrix.adjugate (J t w) b a * dtPhi t w a) =
        fderiv ℝ F (Φ t w) (dtPhi t w) * Matrix.det (J t w) := by
      simp_rw [hF_fderiv_C (Φ t w) hU_tw]
      have hlhs : (∑ b : Fin m, (∑ c : Fin m, fderiv ℂ F (Φ t w) (Pi.single c 1) * J t w c b) *
            (∑ a : Fin m, Matrix.adjugate (J t w) b a * dtPhi t w a)) =
          ∑ c : Fin m, ∑ a : Fin m, fderiv ℂ F (Φ t w) (Pi.single c 1) * dtPhi t w a *
            (∑ b : Fin m, J t w c b * Matrix.adjugate (J t w) b a) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hlhs, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hmul_adj : ∀ a : Fin m,
          (∑ b : Fin m, J t w c b * Matrix.adjugate (J t w) b a) =
            if c = a then Matrix.det (J t w) else 0 := by
        intro a
        have h := congrFun (congrFun (Matrix.mul_adjugate (J t w)) c) a
        simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
      simp_rw [hmul_adj]
      rw [Finset.sum_eq_single c]
      · simp
      · intro a _ hac; simp [Ne.symm hac]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [Finset.sum_add_distrib, hpiola_zero, zero_add, hterm1]
    congr 2
    rw [Finset.sum_comm]
  -- Step 4: Periodicity of `V t b` in coordinate `b`!
  have hJ_per : ∀ t w i, J t (Function.update w i (w i + 2 * Real.pi)) = J t w := by
    intro t w i
    ext a b
    have hshift_eq : (fun v => Φ t (Function.update v i (v i + 2 * Real.pi)) a) =
        fun v => Φ t v a + (if a = i then (2 * Real.pi : ℂ) else 0) := by
      ext v
      rw [hΦ_shift t v i]
      by_cases hai : a = i <;> simp [hai]
    have hT : HasFDerivAt (fun v : Fin m → ℝ => Function.update v i (v i + 2 * Real.pi))
        (ContinuousLinearMap.id ℝ (Fin m → ℝ)) w := by
      have hfun : (fun v : Fin m → ℝ => Function.update v i (v i + 2 * Real.pi)) =
          fun v => v + Pi.single i (2 * Real.pi) := by
        ext v j; by_cases hji : j = i <;> simp [hji]
      rw [hfun]
      exact (hasFDerivAt_id w).add_const _
    have h1 := (((contDiff_apply ℝ (fun _ : Fin m => ℂ) a).comp (hΦ_t t)).contDiffAt.differentiableAt
      (by norm_num)).hasFDerivAt.comp w hT
    have h2 : HasFDerivAt (fun v => Φ t (Function.update v i (v i + 2 * Real.pi)) a)
        (fderiv ℝ (fun v => Φ t v a) w) w := by
      rw [hshift_eq]
      exact (((contDiff_apply ℝ (fun _ : Fin m => ℂ) a).comp (hΦ_t t)).contDiffAt.differentiableAt
        (by norm_num)).hasFDerivAt.add_const _
    have hfeq : fderiv ℝ (fun v => Φ t v a) (Function.update w i (w i + 2 * Real.pi)) =
        fderiv ℝ (fun v => Φ t v a) w := by
      have := h1.unique h2
      simpa [Function.comp_def] using this
    exact congrArg (fun L => L (Pi.single b 1)) hfeq
  have hdtPhi_per : ∀ t w i a, dtPhi t (Function.update w i (w i + 2 * Real.pi)) a = dtPhi t w a := by
    intro t w i a
    have h1 := hdtPhi_hasDeriv t (Function.update w i (w i + 2 * Real.pi)) a
    have h2 : HasDerivAt (fun s => Φ s (Function.update w i (w i + 2 * Real.pi)) a) (dtPhi t w a) t := by
      have hfun : (fun s => Φ s (Function.update w i (w i + 2 * Real.pi)) a) =
          fun s => Φ s w a + (if a = i then (2 * Real.pi : ℂ) else 0) := by
        ext s; rw [hΦ_shift s w i]; by_cases hai : a = i <;> simp [hai]
      rw [hfun]
      exact (hdtPhi_hasDeriv t w a).add_const _
    exact h1.unique h2
  have hV_per : ∀ t b w,
      V t b (Function.update w b Real.pi) = V t b (Function.update w b (-Real.pi)) := by
    intro t b w
    let w0 := Function.update w b (-Real.pi)
    have hpi_eq : Function.update w b Real.pi = Function.update w0 b (w0 b + 2 * Real.pi) := by
      ext j
      by_cases hjb : j = b
      · subst hjb; simp [w0]; ring
      · simp [w0, hjb]
    rw [hpi_eq]
    dsimp only [V]
    rw [hΦ_shift t w0 b, hF_per (Φ t w0) b, hJ_per t w0 b]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [hdtPhi_per t w0 b a]
  -- Step 5: Differentiate `I(t) := ∫ w in angleCube m, F (Φ t w) * det (J t w)` on `t ∈ [0, 1]`
  have hopen_pre : IsOpen {p : ℝ × (Fin m → ℝ) | Φ p.1 p.2 ∈ U} :=
    hU.preimage hΦ_smooth.continuous
  have hη_ex : ∃ η > 0, ∀ t ∈ Ioo (-η) (1 + η), ∀ w ∈ angleCube m, Φ t w ∈ U := by
    have htube : ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ > 0,
        Metric.ball t δ ×ˢ angleCube m ⊆ {p : ℝ × (Fin m → ℝ) | Φ p.1 p.2 ∈ U} := by
      intro t ht
      have h1 : {t} ×ˢ angleCube m ⊆ {p : ℝ × (Fin m → ℝ) | Φ p.1 p.2 ∈ U} := by
        rintro ⟨s, w⟩ ⟨hs, hw⟩
        rw [Set.mem_singleton_iff] at hs; subst hs; exact hΦ_U s ht w hw
      obtain ⟨V_t, W_t, hVt_open, hWt_open, ht_Vt, hcube_Wt, hprod_sub⟩ :=
        generalized_tube_lemma isCompact_singleton (isCompact_univ_pi fun _ => isCompact_Icc)
          hopen_pre h1
      obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hVt_open t (ht_Vt rfl)
      exact ⟨δ, hδ_pos, (Set.prod_mono hball_sub hcube_Wt).trans hprod_sub⟩
    choose δ hδ_pos hδ_sub using htube
    let W_open : Set ℝ := ⋃ t : Icc (0 : ℝ) 1, Metric.ball t.1 (δ t.1 t.2)
    have hW_open : IsOpen W_open := isOpen_iUnion fun _ => Metric.isOpen_ball
    have hIcc_W : Icc (0 : ℝ) 1 ⊆ W_open := fun t ht =>
      Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_pos t ht)⟩
    have hW_U : ∀ t ∈ W_open, ∀ w ∈ angleCube m, Φ t w ∈ U := by
      intro t ht w hw
      obtain ⟨⟨t₀, ht₀⟩, hball⟩ := Set.mem_iUnion.mp ht
      exact hδ_sub t₀ ht₀ (show (t, w) ∈ Metric.ball t₀ (δ t₀ ht₀) ×ˢ angleCube m from ⟨hball, hw⟩)
    obtain ⟨η0, hη0_pos, h0_sub⟩ := Metric.isOpen_iff.mp hW_open 0 (hIcc_W ⟨le_rfl, zero_le_one⟩)
    obtain ⟨η1, hη1_pos, h1_sub⟩ := Metric.isOpen_iff.mp hW_open 1 (hIcc_W ⟨zero_le_one, le_rfl⟩)
    refine ⟨min η0 η1, lt_min hη0_pos hη1_pos, fun t ht w hw => hW_U t ?_ w hw⟩
    by_cases h0 : t < 0
    · exact h0_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h0]; linarith [ht.1, min_le_left η0 η1])
    · by_cases h1 : 1 < t
      · exact h1_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h1)]; linarith [ht.2, min_le_right η0 η1])
      · exact hIcc_W ⟨not_lt.mp h0, not_lt.mp h1⟩
  obtain ⟨η, hη_pos, hη_U⟩ := hη_ex
  let g_int : ℝ → (Fin m → ℝ) → ℂ := fun t w => F (Φ t w) * Matrix.det (J t w)
  let g_der : ℝ → (Fin m → ℝ) → ℂ := fun t w =>
    fderiv ℝ F (Φ t w) (dtPhi t w) * Matrix.det (J t w) +
      F (Φ t w) * ∑ a : Fin m, ∑ b : Fin m,
        Matrix.adjugate (J t w) b a * fderiv ℝ (fun v => dtPhi t v a) w (Pi.single b 1)
  have hg_der_cont : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => g_der p.1 p.2)
      (Ioo (-η) (1 + η) ×ˢ angleCube m) := by
    have hfdC : ContinuousOn (fderiv ℂ F) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
    have hF_cont : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => F (Φ p.1 p.2))
        (Ioo (-η) (1 + η) ×ˢ angleCube m) :=
      hF.continuousOn.comp hΦ_smooth.continuous.continuousOn fun p hp => hη_U p.1 hp.1 p.2 hp.2
    have hdet_cont : Continuous (fun p : ℝ × (Fin m → ℝ) => Matrix.det (J p.1 p.2)) := by
      have heq : (fun p : ℝ × (Fin m → ℝ) => Matrix.det (J p.1 p.2)) =
          fun p => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ a : Fin m, J p.1 p.2 a (σ a) := by
        ext p; exact det_eq_sum_row _
      rw [heq]
      exact continuous_finsetSum _ fun σ _ =>
        continuous_const.mul (continuous_finsetProd _ fun a _ => hJ_cont a (σ a))
    have hadj_cont : ∀ b a, Continuous (fun p : ℝ × (Fin m → ℝ) => Matrix.adjugate (J p.1 p.2) b a) := by
      intro b a
      have heq : (fun p : ℝ × (Fin m → ℝ) => Matrix.adjugate (J p.1 p.2) b a) =
          fun p => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) *
            ∏ k : Fin m, ((J p.1 p.2).updateRow a (Pi.single b 1)) k (σ k) := by
        ext p; rw [Matrix.adjugate_apply, det_eq_sum_row]
      rw [heq]
      refine continuous_finsetSum _ fun σ _ =>
        continuous_const.mul (continuous_finsetProd _ fun k _ => ?_)
      by_cases hka : k = a
      · subst hka; simpa [Matrix.updateRow_self] using continuous_const
      · simpa [Matrix.updateRow_ne hka] using hJ_cont k (σ k)
    have hd2_cont : ∀ a b, Continuous (fun p : ℝ × (Fin m → ℝ) =>
        fderiv ℝ (fun v => dtPhi p.1 v a) p.2 (Pi.single b 1)) := by
      intro a b
      have h2' : Continuous (fun p : ℝ × (Fin m → ℝ) =>
          fderiv ℝ (fderiv ℝ (fun q : ℝ × (Fin m → ℝ) => Φ q.1 q.2 a)) p) :=
        ((hΦ_coord a).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
      have heq : (fun p : ℝ × (Fin m → ℝ) => fderiv ℝ (fun v => dtPhi p.1 v a) p.2 (Pi.single b 1)) =
          fun p => fderiv ℝ (fderiv ℝ (fun q : ℝ × (Fin m → ℝ) => Φ q.1 q.2 a)) p
            (0, Pi.single b 1) (1, 0) := by
        ext ⟨t, w⟩
        have hfd_w := hasFDerivAt_fderiv_apply_const
          ((hΦ_coord a).contDiffAt (x := (t, w))) ((1 : ℝ), (0 : Fin m → ℝ))
        have hcomp_w : HasFDerivAt (fun v => dtPhi t v a)
            (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Fin m → ℝ))).comp
              (fderiv ℝ (fderiv ℝ (fun p : ℝ × (Fin m → ℝ) => Φ p.1 p.2 a)) (t, w))).comp
              (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ))) w :=
          hfd_w.comp w ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))
        rw [hcomp_w.fderiv]; rfl
      rw [heq]
      have hmid : Continuous (fun p : ℝ × (Fin m → ℝ) =>
          fderiv ℝ (fderiv ℝ (fun q : ℝ × (Fin m → ℝ) => Φ q.1 q.2 a)) p ((0 : ℝ), Pi.single b (1 : ℝ))) := by
        simpa [Function.comp_def] using
          (ContinuousLinearMap.apply ℝ ((ℝ × (Fin m → ℝ)) →L[ℝ] ℂ) ((0 : ℝ), Pi.single b (1 : ℝ))).continuous.comp h2'
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Fin m → ℝ))).continuous.comp hmid
    have hF'_cont : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => fderiv ℝ F (Φ p.1 p.2) (dtPhi p.1 p.2))
        (Ioo (-η) (1 + η) ×ˢ angleCube m) := by
      have heq_on : Set.EqOn (fun p : ℝ × (Fin m → ℝ) => fderiv ℝ F (Φ p.1 p.2) (dtPhi p.1 p.2))
          (fun p => ∑ c : Fin m, fderiv ℂ F (Φ p.1 p.2) (Pi.single c 1) * dtPhi p.1 p.2 c)
          (Ioo (-η) (1 + η) ×ˢ angleCube m) :=
        fun p hp => hF_fderiv_C (Φ p.1 p.2) (hη_U p.1 hp.1 p.2 hp.2) (dtPhi p.1 p.2)
      refine (continuousOn_finsetSum _ fun c _ => ?_).congr heq_on
      have h1 : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => fderiv ℂ F (Φ p.1 p.2) (Pi.single c 1))
          (Ioo (-η) (1 + η) ×ˢ angleCube m) :=
        (ContinuousLinearMap.apply ℂ ℂ (Pi.single c (1 : ℂ))).continuous.comp_continuousOn
          (hfdC.comp hΦ_smooth.continuous.continuousOn
            fun p (hp : p ∈ Ioo (-η) (1 + η) ×ˢ angleCube m) => hη_U p.1 hp.1 p.2 hp.2)
      exact h1.mul (hdtPhi_cont c).continuousOn
    exact (hF'_cont.mul hdet_cont.continuousOn).add
      (hF_cont.mul (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
        (hadj_cont b a).continuousOn.mul (hd2_cont a b).continuousOn))
  have hI_deriv0 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ∫ w in angleCube m, g_int s w) 0 t := by
    intro t ht
    have ht_mem : t ∈ Ioo (-η) (1 + η) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht_mem
    have hcl_sub : Metric.closedBall t (r / 2) ⊆ Ioo (-η) (1 + η) :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hcomp_prod : IsCompact (Metric.closedBall t (r / 2) ×ˢ angleCube m) :=
      (isCompact_closedBall t (r / 2)).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    obtain ⟨M, hM⟩ := hcomp_prod.exists_bound_of_continuousOn
      (hg_der_cont.mono (Set.prod_mono hcl_sub Subset.rfl))
    have hball_sub : Metric.ball t (r / 2) ⊆ Ioo (-η) (1 + η) :=
      Metric.ball_subset_closedBall.trans hcl_sub
    have hK_fin : (volume : Measure (Fin m → ℝ)) (angleCube m) ≠ ⊤ :=
      (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
    have : IsFiniteMeasure ((volume : Measure (Fin m → ℝ)).restrict (angleCube m)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK_fin.lt_top⟩
    have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (volume : Measure (Fin m → ℝ)).restrict (angleCube m))
      (F := g_int) (F' := g_der) (x₀ := t) (s := Metric.ball t (r / 2))
      (bound := fun _ => max M 0)
      (Metric.ball_mem_nhds t (half_pos hr_pos))
      (by
        filter_upwards [Metric.ball_mem_nhds t (half_pos hr_pos)] with s hs
        have hs' : s ∈ Ioo (-η) (1 + η) := hball_sub hs
        have hc : ContinuousOn (g_int s) (angleCube m) := by
          have h1 : ContinuousOn (fun w => F (Φ s w)) (angleCube m) :=
            hF.continuousOn.comp (hΦ_t s).continuous.continuousOn fun w hw => hη_U s hs' w hw
          have h2 : Continuous (fun w => Matrix.det (J s w)) := by
            have heq : (fun w => Matrix.det (J s w)) =
                fun w => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ a : Fin m, J s w a (σ a) := by
              ext w; exact det_eq_sum_row _
            rw [heq]
            exact continuous_finsetSum _ fun σ _ =>
              continuous_const.mul (continuous_finsetProd _ fun a _ =>
                (hJ_cont a (σ a)).comp (continuous_const.prodMk continuous_id))
          exact h1.mul h2.continuousOn
        exact hc.aestronglyMeasurable (measurableSet_angleCube m))
      (by
        have hc : ContinuousOn (g_int t) (angleCube m) := by
          have h1 : ContinuousOn (fun w => F (Φ t w)) (angleCube m) :=
            hF.continuousOn.comp (hΦ_t t).continuous.continuousOn fun w hw => hη_U t ht_mem w hw
          have h2 : Continuous (fun w => Matrix.det (J t w)) := by
            have heq : (fun w => Matrix.det (J t w)) =
                fun w => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ a : Fin m, J t w a (σ a) := by
              ext w; exact det_eq_sum_row _
            rw [heq]
            exact continuous_finsetSum _ fun σ _ =>
              continuous_const.mul (continuous_finsetProd _ fun a _ =>
                (hJ_cont a (σ a)).comp (continuous_const.prodMk continuous_id))
          exact h1.mul h2.continuousOn
        exact hc.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc))
      (by
        have hc : ContinuousOn (g_der t) (angleCube m) :=
          hg_der_cont.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨ht_mem, hw⟩
        exact hc.aestronglyMeasurable (measurableSet_angleCube m))
      (by
        filter_upwards [ae_restrict_mem (measurableSet_angleCube m)] with w hw s hs
        exact (hM (s, w) ⟨Metric.ball_subset_closedBall hs, hw⟩).trans (le_max_left M 0))
      (integrable_const _)
      (by
        filter_upwards [ae_restrict_mem (measurableSet_angleCube m)] with w hw s hs
        have hU_sw : Φ s w ∈ U := hη_U s (hball_sub hs) w hw
        have hd_Φ : HasDerivAt (fun s' => Φ s' w) (dtPhi s w) s :=
          hasDerivAt_pi.mpr fun a => hdtPhi_hasDeriv s w a
        have hd_F : HasDerivAt (fun s' => F (Φ s' w)) (fderiv ℝ F (Φ s w) (dtPhi s w)) s :=
          (hF_diff_R (Φ s w) hU_sw).hasFDerivAt.comp_hasDerivAt s hd_Φ
        have hd_det : HasDerivAt (fun s' => Matrix.det (J s' w))
            (∑ a : Fin m, ∑ b : Fin m, Matrix.adjugate (J s w) b a *
              fderiv ℝ (fun v => dtPhi s v a) w (Pi.single b 1)) s :=
          jacobi_hasDerivAt_det (M := fun s' => J s' w)
            (M' := fun s' a b => fderiv ℝ (fun v => dtPhi s' v a) w (Pi.single b 1))
            (fun a b => hJ_hasDeriv_t s w a b)
        exact hd_F.mul hd_det)
    refine hd_int.2.congr_deriv ?_
    have hpt_eq : Set.EqOn (g_der t) (fun w => ∑ b : Fin m, fderiv ℝ (V t b) w (Pi.single b 1))
        (angleCube m) := by
      intro w hw
      have h1 := hpoint_deriv t ht w hw
      have hU_tw : Φ t w ∈ U := hΦ_U t ht w hw
      have hd_Φ : HasDerivAt (fun s => Φ s w) (dtPhi t w) t :=
        hasDerivAt_pi.mpr fun a => hdtPhi_hasDeriv t w a
      have hd_F : HasDerivAt (fun s => F (Φ s w)) (fderiv ℝ F (Φ t w) (dtPhi t w)) t :=
        (hF_diff_R (Φ t w) hU_tw).hasFDerivAt.comp_hasDerivAt t hd_Φ
      have hd_det : HasDerivAt (fun s => Matrix.det (J s w))
          (∑ a : Fin m, ∑ b : Fin m, Matrix.adjugate (J t w) b a *
            fderiv ℝ (fun v => dtPhi t v a) w (Pi.single b 1)) t :=
        jacobi_hasDerivAt_det (M := fun s => J s w)
          (M' := fun s a b => fderiv ℝ (fun v => dtPhi s v a) w (Pi.single b 1))
          (fun a b => hJ_hasDeriv_t t w a b)
      exact h1.unique (hd_F.mul hd_det) |>.symm
    rw [setIntegral_congr_fun (measurableSet_angleCube m) hpt_eq]
    have hV_diff_and_cont : ∀ b : Fin m,
        (∀ w ∈ angleCube m, DifferentiableAt ℝ (V t b) w) ∧
        ContinuousOn (fun w => fderiv ℝ (V t b) w (Pi.single b 1)) (angleCube m) := by
      intro b
      have hfdC : ContinuousOn (fderiv ℂ F) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
      have hJ_c1 : ∀ k c, ContDiff ℝ 1 (fun v => J t v k c) := by
        intro k c
        have hφk : ContDiff ℝ 2 (fun v => Φ t v k) :=
          (contDiff_apply ℝ (fun _ : Fin m => ℂ) k).comp (hΦ_t t)
        exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single c (1 : ℝ))).contDiff.comp
          (hφk.fderiv_right (m := 1) (by norm_num))
      have hadj_c1 : ∀ a, ContDiff ℝ 1 (fun v => Matrix.adjugate (J t v) b a) := by
        intro a
        have heq : (fun v => Matrix.adjugate (J t v) b a) =
            fun v => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) *
              ∏ k : Fin m, ((J t v).updateRow a (Pi.single b 1)) k (σ k) := by
          ext v; rw [Matrix.adjugate_apply, det_eq_sum_row]
        rw [heq]
        refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_finsetProd Finset.univ fun k _ => ?_)
        by_cases hka : k = a
        · subst hka; simpa [Matrix.updateRow_self] using contDiff_const
        · simpa [Matrix.updateRow_ne hka] using hJ_c1 k (σ k)
      have hdtΦ_c1 : ∀ a, ContDiff ℝ 1 (fun v => dtPhi t v a) := fun a =>
        ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Fin m → ℝ))).contDiff.comp
          ((hΦ_coord a).fderiv_right (m := 1) (by norm_num))).comp
            (contDiff_const.prodMk contDiff_id)
      have hsum_c1 : ContDiff ℝ 1 (fun v => ∑ a : Fin m, Matrix.adjugate (J t v) b a * dtPhi t v a) :=
        ContDiff.sum fun a _ => (hadj_c1 a).mul (hdtΦ_c1 a)
      have hV_diff : ∀ w ∈ angleCube m, DifferentiableAt ℝ (V t b) w := fun w hw =>
        ((hF_diff_R (Φ t w) (hΦ_U t ht w hw)).comp w
          ((hΦ_t t).contDiffAt.differentiableAt (by norm_num))).mul
          (hsum_c1.contDiffAt.differentiableAt (by norm_num))
      refine ⟨hV_diff, ?_⟩
      have heq_on : Set.EqOn (fun w => fderiv ℝ (V t b) w (Pi.single b 1))
          (fun w =>
            (∑ c : Fin m, fderiv ℂ F (Φ t w) (Pi.single c 1) * J t w c b) *
              (∑ a : Fin m, Matrix.adjugate (J t w) b a * dtPhi t w a) +
            F (Φ t w) * fderiv ℝ (fun v => ∑ a : Fin m, Matrix.adjugate (J t v) b a * dtPhi t v a) w
              (Pi.single b 1)) (angleCube m) := by
        intro w hw
        have hU_tw : Φ t w ∈ U := hΦ_U t ht w hw
        have hd1 := hasDerivAt_comp_update (hV_diff w hw) b
        have hd_F_b : HasDerivAt (fun r => F (Φ t (Function.update w b r)))
            (fderiv ℝ F (Φ t w) (fun c => J t w c b)) (w b) := by
          have h1 : HasDerivAt (fun r => Φ t (Function.update w b r)) (fun c => J t w c b) (w b) := by
            rw [hasDerivAt_pi]; intro c
            exact hasDerivAt_comp_update
              (((contDiff_apply ℝ (fun _ : Fin m => ℂ) c).comp (hΦ_t t)).contDiffAt.differentiableAt
                (by norm_num)) b
          simpa [Function.comp_def, Function.update_eq_self] using
            (hF_diff_R (Φ t (Function.update w b (w b)))
              (by simpa [Function.update_eq_self] using hU_tw)).hasFDerivAt.comp_hasDerivAt (w b) h1
        have hd_S_b := hasDerivAt_comp_update
          ((hsum_c1.contDiffAt (x := w)).differentiableAt (by norm_num)) b
        have h2 : HasDerivAt (fun r => V t b (Function.update w b r))
            ((fderiv ℝ F (Φ t w) (fun c => J t w c b)) *
                (∑ a : Fin m, Matrix.adjugate (J t w) b a * dtPhi t w a) +
              F (Φ t w) * fderiv ℝ (fun v => ∑ a : Fin m, Matrix.adjugate (J t v) b a * dtPhi t v a) w
                (Pi.single b 1)) (w b) := by
          simpa [V, Function.update_eq_self] using hd_F_b.fun_mul hd_S_b
        have huniq := hd1.unique h2
        dsimp only
        rw [huniq, hF_fderiv_C (Φ t w) hU_tw]
      refine ContinuousOn.congr ?_ heq_on
      have hF_c : ContinuousOn (fun w => F (Φ t w)) (angleCube m) :=
        hF.continuousOn.comp (hΦ_t t).continuous.continuousOn fun w hw => hΦ_U t ht w hw
      have h1 : ContinuousOn (fun w => ∑ c : Fin m, fderiv ℂ F (Φ t w) (Pi.single c 1) * J t w c b)
          (angleCube m) :=
        continuousOn_finsetSum _ fun c _ => by
          have ha : ContinuousOn (fun w => fderiv ℂ F (Φ t w) (Pi.single c (1 : ℂ))) (angleCube m) := by
            simpa [Function.comp_def] using
              (ContinuousLinearMap.apply ℂ ℂ (Pi.single c (1 : ℂ))).continuous.comp_continuousOn
                (hfdC.comp (hΦ_t t).continuous.continuousOn fun w hw => hΦ_U t ht w hw)
          exact ha.mul (hJ_c1 c b).continuous.continuousOn
      have h2 : ContinuousOn (fun w => fderiv ℝ (fun v => ∑ a : Fin m, Matrix.adjugate (J t v) b a * dtPhi t v a) w
          (Pi.single b 1)) (angleCube m) := by
        have h2c : Continuous (fun w => fderiv ℝ (fun v => ∑ a : Fin m, Matrix.adjugate (J t v) b a * dtPhi t v a) w
            (Pi.single b (1 : ℝ))) := by
          simpa [Function.comp_def] using
            (ContinuousLinearMap.apply ℝ ℂ (Pi.single b (1 : ℝ))).continuous.comp
              (hsum_c1.continuous_fderiv one_ne_zero)
        exact h2c.continuousOn
      exact (h1.mul hsum_c1.continuous.continuousOn).add (hF_c.mul h2)
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun b _ =>
        setIntegral_angleCube_partial_eq_zero b (hV_diff_and_cont b).1 (hV_diff_and_cont b).2
          (fun w _ => hV_per t b w)
    · intro b _
      exact (hV_diff_and_cont b).2.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  -- Step 6: MVT on `[0, 1]` gives `I 1 = I 0`!
  exact (Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) 1)
    (f := fun s => ∫ w in angleCube m, g_int s w)
    (fun t ht => (hI_deriv0 t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have hd := hI_deriv0 t ht
      have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t :=
        uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht
      rw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin huniq]
      simp)
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩).symm

/-! ### Physical Constrained `n`-Particle Sector Integral & Unconditional Bridge 3 Discharge -/

/-- Exact constrained `n`-particle integrand on the `(n - 1)`-torus
(after integrating out the zero-sum delta constraint `w_n = -∑_{a < n-1} w_a`). -/
@[expose] noncomputable def isingConstrainedIntegrand (n : ℕ) (s : ℂ)
    (z : Fin (n - 1) → ℂ) : ℂ :=
  let Z := liftTorusC n z
  let Γ := fun k : Fin n => isingDisp s (Z k)
  let L := ∑ k : Fin n, Γ k
  (isingPrefactorAt s / (n.factorial : ℂ)) *
    ((2 * Real.pi : ℂ) ^ (-(n - 1 : ℕ) : ℤ)) *
    (Complex.cosh (L / 2) / Complex.sinh (L / 2)) *
    (∏ k : Fin n, (Complex.sinh (Γ k))⁻¹) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      isingPairKernel (Z p.1) (Z p.2) (Γ p.1) (Γ p.2) ^ 2)

/-- Exact constrained `n`-particle Ising sector integral `X_n(s)` on `angleCube (n - 1)`. -/
@[expose] noncomputable def isingConstrainedSectorIntegral (n : ℕ) (s : ℂ) : ℂ :=
  ∫ w : Fin (n - 1) → ℝ in angleCube (n - 1),
    isingConstrainedIntegrand n s (fun a => (w a : ℂ))

lemma isingConstrainedIntegrand_periodic (n : ℕ) (s : ℂ) (z : Fin (n - 1) → ℂ) (i : Fin (n - 1)) :
    isingConstrainedIntegrand n s (Function.update z i (z i + (2 * Real.pi : ℂ))) =
      isingConstrainedIntegrand n s z := by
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
      isingDisp s (liftTorusC n (Function.update z i (z i + (2 * Real.pi : ℂ))) k) =
        isingDisp s (liftTorusC n z k) := fun k => by
    unfold isingDisp; rw [hcos_eq k]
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
    have hsin_int : ∀ (z : ℂ) (k : ℤ),
        Complex.sin (z + (k : ℂ) * (Real.pi : ℂ)) ^ 2 = Complex.sin z ^ 2 := by
      intro z k
      induction k using Int.induction_on with
      | zero => simp
      | succ j ih =>
        rw [show ((((j : ℤ) + 1 : ℤ) : ℂ)) * (Real.pi : ℂ) = ((j : ℤ) : ℂ) * (Real.pi : ℂ) + (Real.pi : ℂ) by
            push_cast; ring,
          ← add_assoc, Complex.sin_add_pi, neg_sq]
        simpa [Int.cast_natCast] using ih
      | pred j ih =>
        have hstep : z + (((-(j : ℤ) - 1 : ℤ) : ℂ)) * (Real.pi : ℂ) + (Real.pi : ℂ) =
            z + ((-(j : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) := by push_cast; ring
        have h1 := Complex.sin_add_pi (z + (((-(j : ℤ) - 1 : ℤ) : ℂ)) * (Real.pi : ℂ))
        rw [hstep] at h1
        have h2 : Complex.sin (z + (((-(j : ℤ) - 1 : ℤ) : ℂ)) * (Real.pi : ℂ)) =
            -Complex.sin (z + ((-(j : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ)) := by rw [h1, neg_neg]
        rw [h2, neg_sq]
        simpa [Int.cast_neg, Int.cast_natCast] using ih
    rw [harg, hsin_int]
  unfold isingConstrainedIntegrand
  dsimp only
  simp_rw [hdisp_eq]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold isingPairKernel
  rw [div_pow, div_pow, hsin_sq_eq p.1 p.2]

lemma isingTorusHomotopy_shift {n : ℕ} (hn : 1 ≤ n) (q t δ : ℝ)
    (w : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    isingTorusHomotopy n q t δ (Function.update w i (w i + 2 * Real.pi)) =
      Function.update (isingTorusHomotopy n q t δ w) i
        (isingTorusHomotopy n q t δ w i + (2 * Real.pi : ℂ)) := by
  have hg_eq : ∀ k : Fin n,
      isingAuxG q (liftTorus n (Function.update w i (w i + 2 * Real.pi)) k) =
        isingAuxG q (liftTorus n w k) := by
    intro k
    rw [liftTorus_update_shift]
    split_ifs
    · exact isingAuxG_periodic q _
    · rfl
    · exact isingAuxG_sub_two_pi q _
  have hB_eq : ∀ k : Fin n,
      torusDisplacementB n (isingAuxG q) (liftTorus n (Function.update w i (w i + 2 * Real.pi))) k =
        torusDisplacementB n (isingAuxG q) (liftTorus n w) k := fun k => by
    unfold torusDisplacementB
    simp_rw [hg_eq]
  ext a
  unfold isingTorusHomotopy
  rw [hB_eq ⟨a.val, by omega⟩]
  by_cases hai : a = i
  · subst hai; simp; ring
  · simp [hai]

lemma isingTorusHomotopy_contDiff {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : |q| < 1) (δ : ℝ) :
    ContDiff ℝ 2 (Function.uncurry fun t w => isingTorusHomotopy n q t δ w) := by
  rw [contDiff_pi]
  intro a
  have hlift_cd : ∀ k : Fin n, ContDiff ℝ 2 (fun p : ℝ × (Fin (n - 1) → ℝ) => liftTorus n p.2 k) := by
    intro k
    unfold liftTorus
    split_ifs with h
    · exact ((contDiff_apply ℝ (fun _ : Fin (n - 1) => ℝ) (⟨k.val, h⟩ : Fin (n - 1))).comp contDiff_snd)
    · exact (ContDiff.sum fun b _ => (contDiff_apply ℝ (fun _ : Fin (n - 1) => ℝ) b).comp contDiff_snd).neg
  have hB_cd : ContDiff ℝ 2 (fun p : ℝ × (Fin (n - 1) → ℝ) =>
      torusDisplacementB n (isingAuxG q) (liftTorus n p.2) ⟨a.val, by omega⟩) := by
    unfold torusDisplacementB
    exact ((ContDiff.sum fun k _ => ((isingAuxG_contDiff hq).of_le le_top).comp (hlift_cd k)).div_const _).sub
      (((isingAuxG_contDiff hq).of_le le_top).comp (hlift_cd ⟨a.val, by omega⟩))
  have h1 : ContDiff ℝ 2 (fun p : ℝ × (Fin (n - 1) → ℝ) => (p.2 a : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ (fun _ : Fin (n - 1) => ℝ) a).comp contDiff_snd)
  have h2 : ContDiff ℝ 2 (fun p : ℝ × (Fin (n - 1) → ℝ) =>
      Complex.I * (((p.1 * δ : ℝ) : ℂ)) *
        (torusDisplacementB n (isingAuxG q) (liftTorus n p.2) ⟨a.val, by omega⟩ : ℂ)) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const))).mul
      (Complex.ofRealCLM.contDiff.comp hB_cd)
  exact h1.add h2

lemma torusJac_isingTorusHomotopy {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : |q| < 1) (t δ : ℝ)
    (w : Fin (n - 1) → ℝ) :
    torusJac (isingTorusHomotopy n q t δ) w = isingTorusHomotopyJac n q t δ w := by
  ext a b
  have hcd : ContDiff ℝ 2 (isingTorusHomotopy n q t δ) :=
    (isingTorusHomotopy_contDiff hn hq δ).comp (contDiff_const.prodMk contDiff_id)
  have hcd_a : DifferentiableAt ℝ (fun v => isingTorusHomotopy n q t δ v a) w :=
    ((contDiff_apply ℝ (fun _ : Fin (n - 1) => ℂ) a).comp hcd).contDiffAt.differentiableAt (by norm_num)
  have hd1 := hasDerivAt_comp_update hcd_a b
  -- Compute the directional derivative along `r ↦ Function.update w b r` directly!
  have hlift_d : ∀ k : Fin n,
      HasDerivAt (fun r => liftTorus n (Function.update w b r) k)
        (if k.val = b.val then (1 : ℝ) else if k.val < n - 1 then 0 else -1) (w b) := by
    intro k
    have hfun : (fun r => liftTorus n (Function.update w b r) k) =
        fun r => liftTorus n w k +
          (if k.val = b.val then r - w b else if k.val < n - 1 then 0 else -(r - w b)) := by
      ext r
      have hupd : Function.update w b r = Function.update w b (w b + (r - w b)) := by
        congr 1; ring
      rw [hupd, liftTorus_update_shift]
      split_ifs <;> ring
    rw [hfun]
    by_cases h1 : k.val = b.val
    · simp only [h1, ↓reduceIte]
      simpa using ((hasDerivAt_id (w b)).sub_const (w b)).const_add (liftTorus n w k)
    · by_cases h2 : k.val < n - 1
      · simp only [h1, h2, ↓reduceIte, add_zero]
        exact hasDerivAt_const (w b) (liftTorus n w k)
      · simp only [h1, h2, ↓reduceIte]
        have h0 := (((hasDerivAt_id (w b)).sub_const (w b)).neg).const_add (liftTorus n w k)
        exact h0.congr_deriv (by ring)
  have hg_d : ∀ k : Fin n,
      HasDerivAt (fun r => isingAuxG q (liftTorus n (Function.update w b r) k))
        (isingAuxGDeriv q (liftTorus n w k) *
          (if k.val = b.val then (1 : ℝ) else if k.val < n - 1 then 0 else -1)) (w b) := by
    intro k
    have h1 := (isingAuxG_hasDerivAt hq (liftTorus n (Function.update w b (w b)) k)).comp (w b) (hlift_d k)
    simpa [Function.comp_def, Function.update_eq_self] using h1
  have hsum_d :
      HasDerivAt (fun r => ∑ k : Fin n, isingAuxG q (liftTorus n (Function.update w b r) k))
        (isingAuxGDeriv q (liftTorus n w ⟨b.val, by omega⟩) -
          isingAuxGDeriv q (liftTorus n w ⟨n - 1, by omega⟩)) (w b) := by
    refine (HasDerivAt.fun_sum fun k _ => hg_d k).congr_deriv ?_
    let kb : Fin n := ⟨b.val, by omega⟩
    let kl : Fin n := ⟨n - 1, by omega⟩
    have hne : kb ≠ kl := fun h => by
      have := congrArg Fin.val h; dsimp [kb, kl] at this; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kb),
      ← Finset.add_sum_erase (Finset.univ.erase kb) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ kl⟩)]
    have hrest : (∑ k ∈ (Finset.univ.erase kb).erase kl,
        isingAuxGDeriv q (liftTorus n w k) *
          (if k.val = b.val then (1 : ℝ) else if k.val < n - 1 then 0 else -1)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hkl : k ≠ kl := (Finset.mem_erase.mp hk).1
        have hkb : k ≠ kb := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hv1 : k.val ≠ b.val := fun e => hkb (Fin.ext e)
        have hv2 : k.val < n - 1 := by
          have := k.isLt; have : k.val ≠ n - 1 := fun e => hkl (Fin.ext e); omega
        simp [hv1, hv2]
    rw [hrest, add_zero]
    have hkl_ne : kl.val ≠ b.val := by dsimp [kl]; omega
    simp only [kb, kl, ↓reduceIte, mul_one, hkl_ne, lt_self_iff_false, mul_neg, sub_eq_add_neg]
  have hB_d : HasDerivAt (fun r => torusDisplacementB n (isingAuxG q)
        (liftTorus n (Function.update w b r)) ⟨a.val, by omega⟩)
      ((isingAuxGDeriv q (liftTorus n w ⟨b.val, by omega⟩) -
          isingAuxGDeriv q (liftTorus n w ⟨n - 1, by omega⟩)) / (n : ℝ) -
        (if a = b then isingAuxGDeriv q (liftTorus n w ⟨a.val, by omega⟩) else 0)) (w b) := by
    unfold torusDisplacementB
    refine ((hsum_d.div_const (n : ℝ)).sub (hg_d ⟨a.val, by omega⟩)).congr_deriv ?_
    have h1 : (⟨a.val, by omega⟩ : Fin n).val < n - 1 := a.isLt
    have h2 : ((⟨a.val, by omega⟩ : Fin n).val = b.val) ↔ a = b :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [h2, h1, ↓reduceIte]
    by_cases hab : a = b <;> simp [hab]
  have hw_d : HasDerivAt (fun r => ((Function.update w b r a : ℝ) : ℂ))
      (if a = b then (1 : ℂ) else 0) (w b) := by
    by_cases hab : a = b
    · subst hab; simpa [Function.update_self] using (hasDerivAt_id (w a)).ofReal_comp
    · simpa [Function.update_of_ne hab, hab] using hasDerivAt_const (w b) (w a : ℂ)
  have hd2 := hw_d.add (hB_d.ofReal_comp.const_mul (Complex.I * ((t * δ : ℝ) : ℂ)))
  have huniq := hd1.unique hd2
  change fderiv ℝ (fun v => isingTorusHomotopy n q t δ v a) w (Pi.single b 1) =
    isingTorusHomotopyJac n q t δ w a b
  rw [huniq]
  simp only [isingTorusHomotopyJac, Matrix.of_apply]
  by_cases hab : a = b <;> simp only [hab, ↓reduceIte] <;> push_cast <;> ring

lemma isingTorusHomotopy_zero (n : ℕ) (q δ : ℝ) (w : Fin (n - 1) → ℝ) :
    isingTorusHomotopy n q 0 δ w = fun a => (w a : ℂ) := by
  ext a; simp [isingTorusHomotopy]

lemma det_isingTorusHomotopyJac_zero {n : ℕ} (hn : 1 ≤ n) (q δ : ℝ) (w : Fin (n - 1) → ℝ) :
    Matrix.det (isingTorusHomotopyJac n q 0 δ w) = 1 := by
  rw [det_isingTorusHomotopy_eq hn]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hn0]

/-- **Helper 3A (Global Mean-Velocity Gap `|g_bar(w)| ≤ 1 - c_*` on the Entire Torus):**
For odd `1 ≤ n < p` (`p` prime, `p ∤ j`, `α = 2π j / p ∈ (0, π/2)`, `q = 2 cos α - 1`),
the mean auxiliary function `(1/n) ∑_k g_q(liftTorus n w k)` NEVER attains `±1` anywhere
on the constrained torus (excluded by `no_all_equal_stationary_pole_lt_prime` at `m = 0`),
hence stays uniformly in `[-(1 - c_*), 1 - c_*]` for an explicit `c_* > 0`! -/
lemma isingAuxG_mean_strict_bound {p n : ℕ} (hp : Nat.Prime p) (hn : Odd n) (hnp : n < p)
    (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2)) :
    let q : ℝ := 2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1
    ∃ c_star > 0, ∀ w ∈ angleCube (n - 1),
      |(∑ k : Fin n, isingAuxG q (liftTorus n w k)) / (n : ℝ)| ≤ 1 - c_star := by
  intro q
  set α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  have hn_pos : 0 < n := by obtain ⟨m, rfl⟩ := hn; omega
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
  -- Show `|g_bar(w)| < 1` pointwise for EVERY `w : Fin (n - 1) → ℝ`!
  have hpt_lt : ∀ w : Fin (n - 1) → ℝ,
      |(∑ k : Fin n, isingAuxG q (liftTorus n w k)) / (n : ℝ)| < 1 := by
    intro w
    have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hle1 : |(∑ k : Fin n, isingAuxG q (liftTorus n w k)) / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn_r_pos, div_le_one hn_r_pos]
      calc |∑ k : Fin n, isingAuxG q (liftTorus n w k)|
          ≤ ∑ k : Fin n, |isingAuxG q (liftTorus n w k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ => isingAuxG_abs_le_one hq _
        _ = (n : ℝ) := by simp
    refine lt_of_le_of_ne hle1 fun heq => ?_
    have hcases : (∑ k : Fin n, isingAuxG q (liftTorus n w k)) / (n : ℝ) = 1 ∨
        (∑ k : Fin n, isingAuxG q (liftTorus n w k)) / (n : ℝ) = -1 := eq_or_eq_neg_of_abs_eq heq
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
    -- In both cases, all `g(w_k) = ±1`, hence `n * arccos q = 2π * K`, contradicting `m = 0`!
    have hcontra : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        (∀ k : Fin n, isingAuxG q (liftTorus n w k) = sgn) → False := by
      intro sgn hsgn hall
      have hK : ∃ K : ℤ, (n : ℝ) * Real.arccos q = 2 * Real.pi * (K : ℝ) := by
        rcases hsgn with rfl | rfl
        · have hex : ∀ k : Fin n, ∃ m : ℤ, liftTorus n w k = Real.arccos q + 2 * Real.pi * (m : ℝ) :=
            fun k => (hchar _).1 (hall k)
          choose m hm using hex
          refine ⟨-(∑ k : Fin n, m k), ?_⟩
          have hsum := sum_liftTorus_eq_zero hn_pos w
          simp_rw [hm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum] at hsum
          push_cast; linarith
        · have hex : ∀ k : Fin n, ∃ m : ℤ, liftTorus n w k = -Real.arccos q + 2 * Real.pi * (m : ℝ) :=
            fun k => (hchar _).2 (hall k)
          choose m hm using hex
          refine ⟨∑ k : Fin n, m k, ?_⟩
          have hsum := sum_liftTorus_eq_zero hn_pos w
          simp_rw [hm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum] at hsum
          push_cast; linarith
      obtain ⟨K, hK⟩ := hK
      have hd_eq : Real.arccos q = 2 * Real.pi * (K : ℝ) / (n : ℝ) := by
        rw [eq_div_iff (Nat.cast_ne_zero.mpr hn_pos.ne')]; linarith
      have hcoll : Real.cos (2 * Real.pi * (K : ℝ) / (n : ℝ)) +
          Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) / (n : ℝ)) =
          2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) := by
        rw [← hd_eq, Real.cos_arccos (abs_lt.mp hq).1.le (abs_lt.mp hq).2.le]
        simp only [Int.cast_zero, mul_zero, zero_div, Real.cos_zero]
        dsimp [q, α]; ring
      exact no_all_equal_stationary_pole_lt_prime hp hn hnp j hj K 0 hcoll
    rcases hcases with h1 | hm1
    · have hsum_eq : ∑ k : Fin n, isingAuxG q (liftTorus n w k) = (n : ℝ) :=
        (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hn_pos.ne')).mp h1
      have hall : ∀ k : Fin n, isingAuxG q (liftTorus n w k) = 1 := by
        intro k
        by_contra hne
        have hlt : isingAuxG q (liftTorus n w k) < 1 :=
          lt_of_le_of_ne (le_trans (le_abs_self _) (isingAuxG_abs_le_one hq _)) hne
        have hsum_lt : ∑ i : Fin n, isingAuxG q (liftTorus n w i) < ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_lt_sum (fun i _ => le_trans (le_abs_self _) (isingAuxG_abs_le_one hq _))
            ⟨k, Finset.mem_univ k, hlt⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_lt
        linarith
      exact hcontra 1 (Or.inl rfl) hall
    · have hsum_eq : ∑ k : Fin n, isingAuxG q (liftTorus n w k) = -(n : ℝ) := by
        have := (div_eq_iff (Nat.cast_ne_zero.mpr hn_pos.ne')).mp hm1; linarith
      have hall : ∀ k : Fin n, isingAuxG q (liftTorus n w k) = -1 := by
        intro k
        by_contra hne
        have hgt : -1 < isingAuxG q (liftTorus n w k) :=
          lt_of_le_of_ne (neg_le_of_abs_le (isingAuxG_abs_le_one hq _)) (Ne.symm hne)
        have hsum_gt : ∑ _i : Fin n, (-1 : ℝ) < ∑ i : Fin n, isingAuxG q (liftTorus n w i) :=
          Finset.sum_lt_sum (fun i _ => neg_le_of_abs_le (isingAuxG_abs_le_one hq _))
            ⟨k, Finset.mem_univ k, hgt⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one, hsum_eq] at hsum_gt
        exact lt_irrefl _ hsum_gt
      exact hcontra (-1) (Or.inr rfl) hall
  -- Compactness of `angleCube (n - 1)` upgrades `< 1` to `≤ 1 - c_*`!
  have hcomp : IsCompact (angleCube (n - 1)) := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (angleCube (n - 1)).Nonempty :=
    ⟨fun _ => 0, fun _ _ => ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have hcont : Continuous (fun w : Fin (n - 1) → ℝ =>
      |(∑ k : Fin n, isingAuxG q (liftTorus n w k)) / (n : ℝ)|) := by
    refine continuous_abs.comp ((continuous_finsetSum _ fun k _ => ?_).div_const _)
    have hlift_c : Continuous (fun w : Fin (n - 1) → ℝ => liftTorus n w k) := by
      unfold liftTorus; split_ifs with h
      · exact continuous_apply (⟨k.val, h⟩ : Fin (n - 1))
      · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
    exact (isingAuxG_contDiff hq).continuous.comp hlift_c
  obtain ⟨w₀, hw₀, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨1 - |(∑ k : Fin n, isingAuxG q (liftTorus n w₀ k)) / (n : ℝ)|,
    sub_pos.mpr (hpt_lt w₀), fun w hw => ?_⟩
  have hm : |(∑ k : Fin n, isingAuxG q (liftTorus n w k)) / (n : ℝ)| ≤
      |(∑ k : Fin n, isingAuxG q (liftTorus n w₀ k)) / (n : ℝ)| := hmax hw
  linarith

/-- `liftTorusC` commutes with `isingTorusHomotopy` on ALL `n` coordinates (including the last
coordinate `n - 1`, by exact hyperplane tangency `sum_torusDisplacementB_eq_zero`). -/
lemma liftTorusC_isingTorusHomotopy {n : ℕ} (hn : 1 ≤ n) (q t δ : ℝ)
    (w : Fin (n - 1) → ℝ) (k : Fin n) :
    liftTorusC n (isingTorusHomotopy n q t δ w) k =
      (liftTorus n w k : ℂ) + Complex.I * ((t * δ : ℝ) : ℂ) *
        (torusDisplacementB n (isingAuxG q) (liftTorus n w) k : ℂ) := by
  by_cases hlt : k.val < n - 1
  · simp [liftTorusC, liftTorus, isingTorusHomotopy, hlt]
  · let last : Fin n := ⟨n - 1, by omega⟩
    have hk : k = last := Fin.ext (by have := k.isLt; dsimp [last]; omega)
    rw [hk]
    simp only [liftTorusC, liftTorus, last, lt_self_iff_false, ↓reduceDIte, isingTorusHomotopy,
      Complex.ofReal_neg, Complex.ofReal_sum]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, neg_add]
    congr 1
    have hsumB := sum_torusDisplacementB_eq_zero (by omega : 0 < n) (isingAuxG q) (liftTorus n w)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)] at hsumB
    have hsum_eq : (∑ a : Fin (n - 1),
        (torusDisplacementB n (isingAuxG q) (liftTorus n w) ⟨a.val, by omega⟩ : ℂ)) =
        ∑ j ∈ Finset.univ.erase last,
          (torusDisplacementB n (isingAuxG q) (liftTorus n w) j : ℂ) := by
      refine Finset.sum_bij (fun a _ => ⟨a.val, by omega⟩)
        (fun a _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.val, by
          have hne : j ≠ last := (Finset.mem_erase.mp hj).1
          have := j.isLt; have : j.val ≠ n - 1 := fun e => hne (Fin.ext e); omega⟩,
          Finset.mem_univ _, by ext; rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, ← Complex.ofReal_sum]
    have hneg : -(∑ j ∈ Finset.univ.erase last, torusDisplacementB n (isingAuxG q) (liftTorus n w) j) =
        torusDisplacementB n (isingAuxG q) (liftTorus n w) last := by linarith
    rw [← mul_neg, ← Complex.ofReal_neg, hneg]

/-- **Bridge 3 General Wiring Theorem (`bridge3_lower_sector_of_homotopy_domain`):**
Given ANY `δ > 0` and open neighborhood `V_n ∋ ζ` on which the deformed torus
`isingTorusHomotopy n q t δ` stays inside the slit and pole-free domain (for `t = 1` across `V_n`,
and for `t ∈ [0, 1]` across `Metric.ball 0 1 ∩ V_n`), constructs the explicit integrand
`G_n w s = isingConstrainedIntegrand n s (Φ_1 w) * det (J_1 w)` and proves ALL hypotheses of
`IsingEndToEnd.lower_sectors_holomorphic_at_prime_root` unconditionally via
`torus_homotopy_integral_eq_of_piola` and `det_isingTorusHomotopy_eq`! -/
public theorem bridge3_lower_sector_of_homotopy_domain
    {n : ℕ} (hn : 1 ≤ n) {q δ : ℝ} (hq : |q| < 1) {V_n : Set ℂ} (_hVn_open : IsOpen V_n)
    (hVn_ne0 : ∀ s ∈ V_n, s ≠ 0)
    (hVn_slit4 : ∀ s ∈ V_n, 1 - s ^ 4 ∈ Complex.slitPlane)
    (hslit_end : ∀ s ∈ V_n, ∀ w ∈ angleCube (n - 1), ∀ k : Fin n,
      s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q 1 δ w) k) ∈ isingSlitDomain)
    (hpole_end : ∀ s ∈ V_n, ∀ w ∈ angleCube (n - 1),
      Complex.sinh ((∑ k : Fin n,
        isingDisp s (liftTorusC n (isingTorusHomotopy n q 1 δ w) k)) / 2) ≠ 0)
    (hslit_hom : ∀ s ∈ Metric.ball (0 : ℂ) 1 ∩ V_n, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ w ∈ angleCube (n - 1), ∀ k : Fin n,
        s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k) ∈ isingSlitDomain)
    (hpole_hom : ∀ s ∈ Metric.ball (0 : ℂ) 1 ∩ V_n, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ w ∈ angleCube (n - 1),
        Complex.sinh ((∑ k : Fin n,
          isingDisp s (liftTorusC n (isingTorusHomotopy n q t δ w) k)) / 2) ≠ 0) :
    let G_n : (Fin (n - 1) → ℝ) → ℂ → ℂ := fun w s =>
      isingConstrainedIntegrand n s (isingTorusHomotopy n q 1 δ w) *
        Matrix.det (isingTorusHomotopyJac n q 1 δ w)
    ContinuousOn (Function.uncurry G_n) (angleCube (n - 1) ×ˢ V_n) ∧
    (∀ w ∈ angleCube (n - 1), DifferentiableOn ℂ (G_n w) V_n) ∧
    (∀ s ∈ Metric.ball (0 : ℂ) 1 ∩ V_n,
      isingConstrainedSectorIntegral n s = ∫ w in angleCube (n - 1), G_n w s) := by
  intro G_n
  have hΦ1_cont : Continuous (isingTorusHomotopy n q 1 δ) :=
    ((isingTorusHomotopy_contDiff hn hq δ).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hliftC_cont : ∀ k : Fin n, Continuous (fun z : Fin (n - 1) → ℂ => liftTorusC n z k) := by
    intro k; unfold liftTorusC; split_ifs with h
    · exact continuous_apply (⟨k.val, h⟩ : Fin (n - 1))
    · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
  have hJ1_det_cont : Continuous (fun w : Fin (n - 1) → ℝ =>
      Matrix.det (isingTorusHomotopyJac n q 1 δ w)) := by
    have heq : (fun w : Fin (n - 1) → ℝ => Matrix.det (isingTorusHomotopyJac n q 1 δ w)) =
        fun w => ((n : ℂ)⁻¹) * ∑ j : Fin n,
          ∏ k ∈ Finset.univ.erase j,
            (1 - Complex.I * ((1 * δ : ℝ) : ℂ) * (isingAuxGDeriv q (liftTorus n w k) : ℂ)) :=
      funext fun w => det_isingTorusHomotopy_eq hn q 1 δ w
    rw [heq]
    refine continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_finsetProd _ fun k _ => continuous_const.sub (continuous_const.mul ?_))
    have hlift_c : Continuous (fun w : Fin (n - 1) → ℝ => liftTorus n w k) := by
      unfold liftTorus; split_ifs with h
      · exact continuous_apply (⟨k.val, h⟩ : Fin (n - 1))
      · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
    have hg'_cont : Continuous (isingAuxGDeriv q) := by
      unfold isingAuxGDeriv
      exact (continuous_const.mul (Real.continuous_cos.sub continuous_const)).div
        ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).pow 2)
        fun x => pow_ne_zero 2 (one_sub_q_cos_pos hq x).ne'
    exact Complex.continuous_ofReal.comp (hg'_cont.comp hlift_c)
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Joint continuity on `angleCube (n - 1) ×ˢ V_n`
    have hdisp_c : ∀ k : Fin n, ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        isingDisp p.2 (liftTorusC n (isingTorusHomotopy n q 1 δ p.1) k))
        (angleCube (n - 1) ×ˢ V_n) := by
      intro k
      refine differentiableOn_isingGamma.continuousOn.comp ?_
        fun p hp => hslit_end p.2 hp.2 p.1 hp.1 k
      have hs : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ => p.2 + p.2⁻¹)
          (angleCube (n - 1) ×ˢ V_n) :=
        continuous_snd.continuousOn.add
          (continuous_snd.continuousOn.inv₀ fun p hp => hVn_ne0 p.2 hp.2)
      have hz : Continuous (fun p : (Fin (n - 1) → ℝ) × ℂ =>
          Complex.cos (liftTorusC n (isingTorusHomotopy n q 1 δ p.1) k)) :=
        Complex.continuous_cos.comp ((hliftC_cont k).comp (hΦ1_cont.comp continuous_fst))
      exact hs.sub hz.continuousOn
    have hpref_c : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        isingPrefactorAt p.2 / (n.factorial : ℂ)) (angleCube (n - 1) ×ˢ V_n) := by
      unfold isingPrefactorAt
      have hnum : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
          (1 - p.2 ^ 4) ^ ((1 / 4 : ℝ) : ℂ)) (angleCube (n - 1) ×ˢ V_n) :=
        (continuousOn_const.sub (continuous_snd.continuousOn.pow 4)).cpow_const
          (fun p hp => hVn_slit4 p.2 hp.2)
      exact (hnum.div continuous_snd.continuousOn (fun p hp => hVn_ne0 p.2 hp.2)).div_const _
    have hcoth_c : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        Complex.cosh ((∑ k : Fin n, isingDisp p.2 (liftTorusC n (isingTorusHomotopy n q 1 δ p.1) k)) / 2) /
        Complex.sinh ((∑ k : Fin n, isingDisp p.2 (liftTorusC n (isingTorusHomotopy n q 1 δ p.1) k)) / 2))
        (angleCube (n - 1) ×ˢ V_n) :=
      (Complex.continuous_cosh.comp_continuousOn ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const (2 : ℂ))).div
        (Complex.continuous_sinh.comp_continuousOn ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const (2 : ℂ)))
        fun p hp => hpole_end p.2 hp.2 p.1 hp.1
    have h1b_c : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        ∏ k : Fin n, (Complex.sinh (isingDisp p.2 (liftTorusC n (isingTorusHomotopy n q 1 δ p.1) k)))⁻¹)
        (angleCube (n - 1) ×ˢ V_n) :=
      continuousOn_finsetProd _ fun k _ =>
        (Complex.continuous_sinh.comp_continuousOn (hdisp_c k)).inv₀ fun p hp =>
          sinh_isingGamma_ne_zero (hslit_end p.2 hp.2 p.1 hp.1 k)
    have hpair_c : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        ∏ q' ∈ Finset.univ.filter (fun q' : Fin n × Fin n => q'.1 < q'.2),
          isingPairKernel (liftTorusC n (isingTorusHomotopy n q 1 δ p.1) q'.1)
            (liftTorusC n (isingTorusHomotopy n q 1 δ p.1) q'.2)
            (isingDisp p.2 (liftTorusC n (isingTorusHomotopy n q 1 δ p.1) q'.1))
            (isingDisp p.2 (liftTorusC n (isingTorusHomotopy n q 1 δ p.1) q'.2)) ^ 2)
        (angleCube (n - 1) ×ˢ V_n) :=
      continuousOn_finsetProd _ fun q' _ => ContinuousOn.pow (by
        unfold isingPairKernel
        refine ContinuousOn.div ?_ ?_ fun p hp =>
          ising_pair_sinh_ne_zero_on_slitDomain
            (hslit_end p.2 hp.2 p.1 hp.1 q'.1) (hslit_end p.2 hp.2 p.1 hp.1 q'.2)
        · exact (Complex.continuous_sin.comp
            ((((hliftC_cont q'.1).comp (hΦ1_cont.comp continuous_fst)).sub
              ((hliftC_cont q'.2).comp (hΦ1_cont.comp continuous_fst))).div_const (2 : ℂ))).continuousOn
        · exact Complex.continuous_sinh.comp_continuousOn (((hdisp_c q'.1).add (hdisp_c q'.2)).div_const (2 : ℂ))) 2
    exact ((((hpref_c.mul continuousOn_const).mul hcoth_c).mul h1b_c).mul hpair_c).mul (hJ1_det_cont.comp continuous_fst).continuousOn
  · -- (2) Holomorphicity in `s ∈ V_n` for each `w ∈ angleCube (n - 1)`
    intro w hw
    have hdisp_d : ∀ k : Fin n, DifferentiableOn ℂ (fun s =>
        isingDisp s (liftTorusC n (isingTorusHomotopy n q 1 δ w) k)) V_n := by
      intro k
      refine differentiableOn_isingGamma.comp ?_ (fun s hs => hslit_end s hs w hw k)
      exact (differentiableOn_id.add (differentiableOn_id.inv fun s hs => hVn_ne0 s hs)).sub
        (differentiableOn_const _)
    have hpref_d : DifferentiableOn ℂ (fun s => isingPrefactorAt s / (n.factorial : ℂ)) V_n := by
      unfold isingPrefactorAt
      exact ((((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 4)).cpow_const
        (fun s hs => hVn_slit4 s hs)).div differentiableOn_id hVn_ne0).div_const _
    have hsum_d : DifferentiableOn ℂ (fun s =>
        (∑ k : Fin n, isingDisp s (liftTorusC n (isingTorusHomotopy n q 1 δ w) k)) / 2) V_n :=
      (DifferentiableOn.fun_sum fun k _ => hdisp_d k).div_const (2 : ℂ)
    have hcoth_d : DifferentiableOn ℂ (fun s =>
        Complex.cosh ((∑ k : Fin n, isingDisp s (liftTorusC n (isingTorusHomotopy n q 1 δ w) k)) / 2) /
        Complex.sinh ((∑ k : Fin n, isingDisp s (liftTorusC n (isingTorusHomotopy n q 1 δ w) k)) / 2)) V_n :=
      hsum_d.ccosh.div hsum_d.csinh fun s hs => hpole_end s hs w hw
    have h1b_d : DifferentiableOn ℂ (fun s =>
        ∏ k : Fin n, (Complex.sinh (isingDisp s (liftTorusC n (isingTorusHomotopy n q 1 δ w) k)))⁻¹) V_n :=
      differentiableOn_finsetProd' Finset.univ fun k _ =>
        (hdisp_d k).csinh.inv fun s hs => sinh_isingGamma_ne_zero (hslit_end s hs w hw k)
    have hpair_d : DifferentiableOn ℂ (fun s =>
        ∏ q' ∈ Finset.univ.filter (fun q' : Fin n × Fin n => q'.1 < q'.2),
          isingPairKernel (liftTorusC n (isingTorusHomotopy n q 1 δ w) q'.1)
            (liftTorusC n (isingTorusHomotopy n q 1 δ w) q'.2)
            (isingDisp s (liftTorusC n (isingTorusHomotopy n q 1 δ w) q'.1))
            (isingDisp s (liftTorusC n (isingTorusHomotopy n q 1 δ w) q'.2)) ^ 2) V_n :=
      differentiableOn_finsetProd' _ fun q' _ => (by
        unfold isingPairKernel
        exact (differentiableOn_const _).div (((hdisp_d q'.1).add (hdisp_d q'.2)).div_const (2 : ℂ)).csinh
          fun s hs => ising_pair_sinh_ne_zero_on_slitDomain
            (hslit_end s hs w hw q'.1) (hslit_end s hs w hw q'.2) : DifferentiableOn ℂ _ V_n).pow 2
    exact ((((hpref_d.mul (differentiableOn_const _)).mul hcoth_d).mul h1b_d).mul hpair_d).mul (differentiableOn_const _)
  · -- (3) Exact integral equality on `Metric.ball 0 1 ∩ V_n` via `torus_homotopy_integral_eq_of_piola`!
    intro s hs
    let U_s : Set (Fin (n - 1) → ℂ) :=
      {z | (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n z k) ∈ isingSlitDomain) ∧
        Complex.sinh ((∑ k : Fin n, isingDisp s (liftTorusC n z k)) / 2) ≠ 0}
    have hUs_open : IsOpen U_s := by
      let S1 : Set (Fin (n - 1) → ℂ) :=
        {z | ∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n z k) ∈ isingSlitDomain}
      have h1 : IsOpen S1 := by
        have heq : S1 = ⋂ k : Fin n, {z | s + s⁻¹ - Complex.cos (liftTorusC n z k) ∈ isingSlitDomain} := by
          ext z; simp [S1]
        rw [heq]
        exact isOpen_iInter_of_finite fun k =>
          isingSlitDomain_isOpen.preimage (continuous_const.sub (Complex.continuous_cos.comp (hliftC_cont k)))
      have h2_cont : ContinuousOn (fun z : Fin (n - 1) → ℂ =>
          Complex.sinh ((∑ k : Fin n, isingDisp s (liftTorusC n z k)) / 2)) S1 :=
        Complex.continuous_sinh.comp_continuousOn
          ((continuousOn_finsetSum _ fun k _ =>
            differentiableOn_isingGamma.continuousOn.comp
              (continuous_const.sub (Complex.continuous_cos.comp (hliftC_cont k))).continuousOn
              (fun z (hz : z ∈ S1) => hz k)).div_const (2 : ℂ))
      exact h2_cont.isOpen_inter_preimage h1 isOpen_ne
    have hF_c1 : ContDiffOn ℂ 1 (isingConstrainedIntegrand n s) U_s := by
      have hlift_c1 : ∀ k : Fin n, ContDiff ℂ 1 (fun z : Fin (n - 1) → ℂ => liftTorusC n z k) := by
        intro k; unfold liftTorusC; split_ifs with h
        · exact contDiff_apply ℂ (fun _ : Fin (n - 1) => ℂ) (⟨k.val, h⟩ : Fin (n - 1))
        · exact (ContDiff.sum fun a _ => contDiff_apply ℂ (fun _ : Fin (n - 1) => ℂ) a).neg
      have hgam_c1 : ContDiffOn ℂ 1 isingGamma isingSlitDomain :=
        ((differentiableOn_isingGamma.analyticOnNhd isingSlitDomain_isOpen).contDiffOn
          isingSlitDomain_isOpen.uniqueDiffOn).of_le le_top
      have hdisp_c1 : ∀ k : Fin n, ContDiffOn ℂ 1 (fun z => isingDisp s (liftTorusC n z k)) U_s := fun k =>
        hgam_c1.comp ((contDiff_const.sub ((Complex.contDiff_cos.of_le le_top).comp (hlift_c1 k))).contDiffOn)
          (fun z hz => hz.1 k)
      have hsum_c1 : ContDiffOn ℂ 1 (fun z => (∑ k : Fin n, isingDisp s (liftTorusC n z k)) / 2) U_s :=
        (ContDiffOn.sum fun k _ => hdisp_c1 k).div contDiffOn_const (fun _ _ => two_ne_zero)
      have hcoth_c1 : ContDiffOn ℂ 1 (fun z =>
          Complex.cosh ((∑ k : Fin n, isingDisp s (liftTorusC n z k)) / 2) /
          Complex.sinh ((∑ k : Fin n, isingDisp s (liftTorusC n z k)) / 2)) U_s :=
        ((Complex.contDiff_cosh.of_le le_top).comp_contDiffOn hsum_c1).div
          ((Complex.contDiff_sinh.of_le le_top).comp_contDiffOn hsum_c1) fun z hz => hz.2
      have h1b_c1 : ContDiffOn ℂ 1 (fun z =>
          ∏ k : Fin n, (Complex.sinh (isingDisp s (liftTorusC n z k)))⁻¹) U_s :=
        contDiffOn_finsetProd Finset.univ fun k _ =>
          ((Complex.contDiff_sinh.of_le le_top).comp_contDiffOn (hdisp_c1 k)).inv
            fun z hz => sinh_isingGamma_ne_zero (hz.1 k)
      have hpair_c1 : ContDiffOn ℂ 1 (fun z =>
          ∏ q' ∈ Finset.univ.filter (fun q' : Fin n × Fin n => q'.1 < q'.2),
            isingPairKernel (liftTorusC n z q'.1) (liftTorusC n z q'.2)
              (isingDisp s (liftTorusC n z q'.1)) (isingDisp s (liftTorusC n z q'.2)) ^ 2) U_s :=
        contDiffOn_finsetProd _ fun q' _ => (by
          unfold isingPairKernel
          exact ((Complex.contDiff_sin.of_le le_top).comp_contDiffOn
            ((((hlift_c1 q'.1).sub (hlift_c1 q'.2)).contDiffOn).div contDiffOn_const (fun _ _ => two_ne_zero))).div
            ((Complex.contDiff_sinh.of_le le_top).comp_contDiffOn
              (((hdisp_c1 q'.1).add (hdisp_c1 q'.2)).div contDiffOn_const (fun _ _ => two_ne_zero)))
            fun z hz => ising_pair_sinh_ne_zero_on_slitDomain (hz.1 q'.1) (hz.1 q'.2) : ContDiffOn ℂ 1 _ U_s).pow 2
      exact (((contDiffOn_const.mul hcoth_c1).mul h1b_c1).mul hpair_c1)
    have hpiola := torus_homotopy_integral_eq_of_piola hUs_open hF_c1
      (fun z i => isingConstrainedIntegrand_periodic n s z i)
      (isingTorusHomotopy_contDiff hn hq δ)
      (fun t w i => isingTorusHomotopy_shift hn q t δ w i)
      (fun t ht w hw => ⟨hslit_hom s hs t ht w hw, hpole_hom s hs t ht w hw⟩)
    unfold isingConstrainedSectorIntegral
    calc ∫ w in angleCube (n - 1), isingConstrainedIntegrand n s (fun a => (w a : ℂ))
        = ∫ w in angleCube (n - 1),
            isingConstrainedIntegrand n s (isingTorusHomotopy n q 0 δ w) *
              Matrix.det (torusJac (isingTorusHomotopy n q 0 δ) w) :=
          setIntegral_congr_fun (measurableSet_angleCube _) fun w _ => by
            rw [isingTorusHomotopy_zero, torusJac_isingTorusHomotopy hn hq 0 δ w,
              det_isingTorusHomotopyJac_zero hn q δ w, mul_one]
      _ = ∫ w in angleCube (n - 1),
            isingConstrainedIntegrand n s (isingTorusHomotopy n q 1 δ w) *
              Matrix.det (torusJac (isingTorusHomotopy n q 1 δ) w) := hpiola
      _ = ∫ w in angleCube (n - 1), G_n w s :=
          setIntegral_congr_fun (measurableSet_angleCube _) fun w _ => by
            rw [torusJac_isingTorusHomotopy hn hq 1 δ w]

lemma sinh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.sinh z ≠ 0 := by
  rw [Complex.sinh]
  refine div_ne_zero (sub_ne_zero.mpr fun h => ?_) two_ne_zero
  have hn := congrArg norm h
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at hn
  have hlt : Real.exp (-z.re) < Real.exp z.re := Real.exp_lt_exp.mpr (by linarith)
  linarith

lemma one_sub_pow4_mem_slitPlane_of_Ioo {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    1 - Complex.exp (Complex.I * (α : ℂ)) ^ 4 ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have hpow : Complex.exp (Complex.I * (α : ℂ)) ^ 4 =
      Complex.exp (((4 * α : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpow, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  have h4a_pos : 0 < 4 * α := by linarith [hα.1]
  have h4a_lt : 4 * α < 2 * Real.pi := by linarith [hα.2]
  have hcos_lt : Real.cos (4 * α) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
    rw [Real.cos_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
    have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  linarith

lemma im_add_inv_neg_of_norm_lt_one_im_pos {s : ℂ} (hs_im : 0 < s.im)
    (hs_norm : ‖s‖ < 1) : (s + s⁻¹).im < 0 := by
  have hs0 : s ≠ 0 := by intro h0; subst h0; simp at hs_im
  have hnsq_pos : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs0
  have hnsq_lt1 : Complex.normSq s < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg s]
  rw [Complex.add_im, Complex.inv_im]
  have hfac : 1 < (Complex.normSq s)⁻¹ := one_lt_inv₀ hnsq_pos |>.mpr hnsq_lt1
  have : -s.im / Complex.normSq s = -s.im * (Complex.normSq s)⁻¹ := by ring
  rw [this]
  nlinarith

lemma cos_ofReal_add_I_mul_parts (x y : ℝ) :
    (Complex.cos ((x : ℂ) + Complex.I * (y : ℂ))).re = Real.cos x * Real.cosh y ∧
    (Complex.cos ((x : ℂ) + Complex.I * (y : ℂ))).im = -(Real.sin x * Real.sinh y) := by
  have h : Complex.cos ((x : ℂ) + Complex.I * (y : ℂ)) =
      ((Real.cos x * Real.cosh y : ℝ) : ℂ) -
        Complex.I * ((Real.sin x * Real.sinh y : ℝ) : ℂ) := by
    rw [Complex.cos_add, mul_comm Complex.I (y : ℂ), Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  rw [h]
  constructor
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring

private lemma real_cosh_re_eq (z : ℂ) :
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
  rw [Complex.cosh, Complex.div_ofNat_re, Complex.add_re, Complex.exp_re, Complex.exp_re,
    Complex.neg_re, Complex.neg_im, Real.cos_neg, Real.cosh_eq]
  ring

lemma real_sinh_cosh_unit_bounds {u : ℝ} (hu : |u| ≤ 1) :
    |Real.sinh u| ≤ 2 * |u| ∧
    0 ≤ Real.cosh u - 1 ∧ Real.cosh u - 1 ≤ 2 * u ^ 2 ∧
    |Real.sinh u - u| ≤ 2 * u ^ 2 := by
  have hcosh_le2 : ∀ t : ℝ, |t| ≤ 1 → Real.cosh t ≤ 2 := by
    intro t ht
    rw [Real.cosh_eq]
    have h1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp ht).2
    have h2 : Real.exp (-t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).1])
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    rcases le_total 0 t with ht0 | ht0
    · have hneg : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · have hpos : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0
      linarith
  have hsinh_bd : ∀ v : ℝ, |v| ≤ 1 → |Real.sinh v| ≤ 2 * |v| := by
    intro v hv
    have hftc : Real.sinh v = ∫ s : ℝ in (0 : ℝ)..1, Real.cosh (s * v) * v := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Real.sinh (t * v)) (Real.cosh (s * v) * v) s := fun s _ => by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_sinh (s * v)).comp s (by simpa using (hasDerivAt_id s).mul_const v)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).mul continuous_const).intervalIntegrable 0 1)
      simpa using h.symm
    rw [hftc]
    calc |∫ s : ℝ in (0 : ℝ)..1, Real.cosh (s * v) * v|
        ≤ ∫ s : ℝ in (0 : ℝ)..1, |Real.cosh (s * v) * v| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _s : ℝ in (0 : ℝ)..1, (2 * |v|) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).mul continuous_const).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun s hs => ?_
          rw [abs_mul, abs_of_pos (Real.cosh_pos _)]
          have hsv : |s * v| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg hs.1]
            exact (mul_le_of_le_one_left (abs_nonneg v) hs.2).trans hv
          exact mul_le_mul_of_nonneg_right (hcosh_le2 _ hsv) (abs_nonneg v)
      _ = 2 * |v| := by simp
  have hcosh_bd : ∀ v : ℝ, |v| ≤ 1 → Real.cosh v - 1 ≤ 2 * v ^ 2 := by
    intro v hv
    have hftc : Real.cosh v - 1 = ∫ s : ℝ in (0 : ℝ)..1, Real.sinh (s * v) * v := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Real.cosh (t * v)) (Real.sinh (s * v) * v) s := fun s _ => by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_cosh (s * v)).comp s (by simpa using (hasDerivAt_id s).mul_const v)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((Real.continuous_sinh.comp (continuous_id.mul continuous_const)).mul continuous_const).intervalIntegrable 0 1)
      simpa using h.symm
    rw [hftc]
    calc ∫ s : ℝ in (0 : ℝ)..1, Real.sinh (s * v) * v
        ≤ ∫ s : ℝ in (0 : ℝ)..1, |Real.sinh (s * v) * v| :=
          intervalIntegral.integral_mono_on zero_le_one
            (((Real.continuous_sinh.comp (continuous_id.mul continuous_const)).mul continuous_const).intervalIntegrable _ _)
            (((Real.continuous_sinh.comp (continuous_id.mul continuous_const)).mul continuous_const).abs.intervalIntegrable _ _)
            fun s _ => le_abs_self _
      _ ≤ ∫ _s : ℝ in (0 : ℝ)..1, (2 * v ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (((Real.continuous_sinh.comp (continuous_id.mul continuous_const)).mul continuous_const).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun s hs => ?_
          rw [abs_mul]
          have hsv : |s * v| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg hs.1]
            exact (mul_le_of_le_one_left (abs_nonneg v) hs.2).trans hv
          have h1 := hsinh_bd (s * v) hsv
          rw [abs_mul, abs_of_nonneg hs.1] at h1
          have h2 : |Real.sinh (s * v)| ≤ 2 * |v| :=
            h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg v) hs.2) (by norm_num))
          calc |Real.sinh (s * v)| * |v| ≤ (2 * |v|) * |v| :=
                mul_le_mul_of_nonneg_right h2 (abs_nonneg v)
            _ = 2 * v ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      _ = 2 * v ^ 2 := by simp
  have hsinh_sub : |Real.sinh u - u| ≤ 2 * u ^ 2 := by
    have hftc : Real.sinh u - u = ∫ s : ℝ in (0 : ℝ)..1, (Real.cosh (s * u) - 1) * u := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Real.sinh (t * u) - t * u) ((Real.cosh (s * u) - 1) * u) s := by
        intro s _
        have h1 : HasDerivAt (fun t : ℝ => Real.sinh (t * u)) (Real.cosh (s * u) * u) s := by
          simpa [Function.comp_def] using
            (Real.hasDerivAt_sinh (s * u)).comp s (by simpa using (hasDerivAt_id s).mul_const u)
        have h2 : HasDerivAt (fun t : ℝ => t * u) (1 * u) s := (hasDerivAt_id s).mul_const u
        exact (h1.sub h2).congr_deriv (by ring)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).sub continuous_const).mul
          continuous_const).intervalIntegrable 0 1)
      simpa using h.symm
    rw [hftc]
    calc |∫ s : ℝ in (0 : ℝ)..1, (Real.cosh (s * u) - 1) * u|
        ≤ ∫ s : ℝ in (0 : ℝ)..1, |(Real.cosh (s * u) - 1) * u| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _s : ℝ in (0 : ℝ)..1, (2 * u ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).sub continuous_const).mul
              continuous_const).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun s hs => ?_
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
          have hsu : |s * u| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg hs.1]
            exact (mul_le_of_le_one_left (abs_nonneg u) hs.2).trans hu
          have h1 := hcosh_bd (s * u) hsu
          have hsu_le : (s * u) ^ 2 ≤ |u| := by
            have hsu1 : |s * u| ≤ |u| := by
              rw [abs_mul, abs_of_nonneg hs.1]; exact mul_le_of_le_one_left (abs_nonneg u) hs.2
            calc (s * u) ^ 2 = |s * u| * |s * u| := by rw [← sq, sq_abs]
              _ ≤ 1 * |u| := mul_le_mul hsu hsu1 (abs_nonneg _) zero_le_one
              _ = |u| := one_mul _
          calc (Real.cosh (s * u) - 1) * |u| ≤ (2 * |u|) * |u| :=
                mul_le_mul_of_nonneg_right (h1.trans (by linarith)) (abs_nonneg u)
            _ = 2 * u ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      _ = 2 * u ^ 2 := by simp
  exact ⟨hsinh_bd u hu, sub_nonneg.mpr (Real.one_le_cosh u), hcosh_bd u hu, hsinh_sub⟩

private lemma mul_sinh_le_mul_of_nonpos {a u : ℝ} (h : a * u ≤ 0) :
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

/-- For every `ζ : ℂ` with `1 < ζ.re`, `ζ ∈ isingSlitDomain`, `(isingGamma ζ).re > 0`, and
`Real.log ζ.re ≤ (isingGamma ζ).re` (by IVT on the vertical segment `u ↦ ζ.re + i u ζ.im`). -/
private lemma isingGamma_re_pos_and_log_lb_of_re_gt_one {ζ : ℂ} (hre : 1 < ζ.re) :
    ζ ∈ isingSlitDomain ∧ 0 < (isingGamma ζ).re ∧ Real.log ζ.re ≤ (isingGamma ζ).re := by
  have hmem : ∀ u : ℝ, ((ζ.re : ℂ) + ((u * ζ.im : ℝ) : ℂ) * Complex.I) ∈ isingSlitDomain := by
    intro u
    exact mem_isingSlitDomain_of_re_gt_neg_one (by simp; linarith) (Or.inr (by simp; linarith))
  have hζ : ζ ∈ isingSlitDomain := by
    have h1 := hmem 1
    simpa [Complex.re_add_im] using h1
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
    rw [hz_re, real_cosh_re_eq] at hcosh
    have hfa : (isingGamma z).re = 0 := h0
    rw [hfa, Real.cosh_zero, one_mul] at hcosh
    linarith [Real.cos_le_one (isingGamma z).im]
  have hf1_pos : 0 < f 1 := by
    by_contra hle; push Not at hle
    have h0_mem : (0 : ℝ) ∈ Icc (f 1) (f 0) := ⟨hle, hf0.le⟩
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' zero_le_one hf_cont h0_mem
    exact hf_ne0 u hu hfu
  have hre_pos : 0 < (isingGamma ζ).re := by
    have heq : ((ζ.re : ℂ) + ((1 * ζ.im : ℝ) : ℂ) * Complex.I) = ζ := by
      simp [Complex.re_add_im]
    simpa [f, heq] using hf1_pos
  have hlog : Real.log ζ.re ≤ (isingGamma ζ).re := by
    have hcosh := congrArg Complex.re (cosh_isingGamma hζ)
    rw [real_cosh_re_eq] at hcosh
    have hle_cosh : ζ.re ≤ Real.cosh (isingGamma ζ).re := by
      rw [← hcosh]
      exact mul_le_of_le_one_right (Real.cosh_pos _).le (Real.cos_le_one _)
    have hcosh_le_exp : Real.cosh (isingGamma ζ).re ≤ Real.exp (isingGamma ζ).re := by
      rw [Real.cosh_eq]
      have : Real.exp (-(isingGamma ζ).re) ≤ Real.exp (isingGamma ζ).re :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hle_exp : ζ.re ≤ Real.exp (isingGamma ζ).re := hle_cosh.trans hcosh_le_exp
    calc Real.log ζ.re ≤ Real.log (Real.exp (isingGamma ζ).re) :=
          Real.log_le_log (by linarith) hle_exp
      _ = (isingGamma ζ).re := Real.log_exp _
  exact ⟨hζ, hre_pos, hlog⟩

/-- **Uniform Vertical Taylor Expansion of `isingGamma` Across Any Compact Interior Band:**
For any compact real subinterval `Icc a b ⊂ (-1, 1)`, there exist `M1, M2 ≥ 0` such that for ALL
`x ∈ Icc a b` and ALL `|y| ≤ 1`, `x + i y ∈ isingSlitDomain`, `|Re γ(x + i y)| ≤ M1 |y|`, and
`|Re γ(x + i y) + y / √(1 - x^2)| ≤ M2 y^2`. -/
lemma isingGamma_vertical_taylor {a b : ℝ} (ha : -1 < a) (_hab : a ≤ b) (hb : b < 1) :
    ∃ M1 ≥ 0, ∃ M2 ≥ 0,
      ∀ x ∈ Icc a b, ∀ y : ℝ, |y| ≤ 1 →
        ((x : ℂ) + (y : ℂ) * Complex.I) ∈ isingSlitDomain ∧
        |(isingGamma ((x : ℂ) + (y : ℂ) * Complex.I)).re| ≤ M1 * |y| ∧
        |(isingGamma ((x : ℂ) + (y : ℂ) * Complex.I)).re + y / Real.sqrt (1 - x ^ 2)| ≤ M2 * y ^ 2 := by
  have hmem : ∀ x ∈ Icc a b, ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) ∈ isingSlitDomain := by
    intro x hx y
    exact mem_isingSlitDomain_of_re_gt_neg_one (by simp; linarith [hx.1]) (Or.inr (by simp; linarith [hx.2]))
  let g1 : ℝ × ℝ → ℂ := fun p => Complex.I / Complex.sinh (isingGamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
  let g2 : ℝ × ℝ → ℂ := fun p =>
    ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) /
      Complex.sinh (isingGamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ^ 3
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-1) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hgam_cont : ContinuousOn (fun p : ℝ × ℝ => isingGamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) K :=
    differentiableOn_isingGamma.continuousOn.comp (by fun_prop) fun p hp => hmem p.1 hp.1 p.2
  have hsinh_ne : ∀ p ∈ K, Complex.sinh (isingGamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ≠ 0 :=
    fun p hp => sinh_isingGamma_ne_zero (hmem p.1 hp.1 p.2)
  have hg1_cont : ContinuousOn g1 K :=
    continuousOn_const.div (Complex.continuous_sinh.comp_continuousOn hgam_cont) hsinh_ne
  have hg2_cont : ContinuousOn g2 K :=
    (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) K).div
      ((Complex.continuous_sinh.comp_continuousOn hgam_cont).pow 3)
      fun p hp => pow_ne_zero 3 (hsinh_ne p hp)
  obtain ⟨M1_raw, hM1_raw⟩ := hK_comp.exists_bound_of_continuousOn hg1_cont
  obtain ⟨M2_raw, hM2_raw⟩ := hK_comp.exists_bound_of_continuousOn hg2_cont
  refine ⟨max M1_raw 0, le_max_right _ _, max M2_raw 0, le_max_right _ _, fun x hx y hy => ?_⟩
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => isingGamma ((x : ℂ) + (s : ℂ) * Complex.I))
      (g1 (x, t)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) Complex.I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
    have hc := (hasDerivAt_isingGamma (hmem x hx t)).scomp t hlin
    simpa [Function.comp_def] using hc.congr_deriv (by simp only [g1, smul_eq_mul]; ring)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => g1 (x, s)) (g2 (x, t)) t := by
    intro t
    have hs_ne : Complex.sinh (isingGamma ((x : ℂ) + (t : ℂ) * Complex.I)) ≠ 0 :=
      sinh_isingGamma_ne_zero (hmem x hx t)
    have hsinh_d : HasDerivAt (fun s : ℝ => Complex.sinh (isingGamma ((x : ℂ) + (s : ℂ) * Complex.I)))
        (Complex.cosh (isingGamma ((x : ℂ) + (t : ℂ) * Complex.I)) * g1 (x, t)) t := by
      simpa [Function.comp_def] using
        ((Complex.hasDerivAt_sinh _).scomp t (hd1 t)).congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hdiv := (hasDerivAt_const t Complex.I).div hsinh_d hs_ne
    refine hdiv.congr_deriv ?_
    rw [cosh_isingGamma (hmem x hx t)]
    dsimp only [g1, g2]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [hs_ne]
    linear_combination -((x : ℂ) + (t : ℂ) * Complex.I) * hI2
  have hg0 : (isingGamma (x : ℂ)).re = 0 := by
    rw [isingGamma_of_real_Ioo (by linarith [hx.1]) (by linarith [hx.2])]; simp
  have hg1_0 : (g1 (x, 0)).re = -(1 / Real.sqrt (1 - x ^ 2)) := by
    dsimp only [g1]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [isingGamma_of_real_Ioo (by linarith [hx.1]) (by linarith [hx.2])]
    have hsinh_val : Complex.sinh (-Complex.I * (Real.arccos x : ℂ)) =
        -Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) := by
      have h1 : -Complex.I * (Real.arccos x : ℂ) = -((Real.arccos x : ℂ) * Complex.I) := by ring
      rw [h1, Complex.sinh_neg, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_arccos]
      ring
    rw [hsinh_val]
    have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2, ha, hb])
    have hdiv_eq : Complex.I / (-Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) =
        ((-(1 / Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) := by
      have hne : (Real.sqrt (1 - x ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
      push_cast
      field_simp [Complex.I_ne_zero, hne]
    rw [hdiv_eq, Complex.ofReal_re]
  have hftc1 : isingGamma ((x : ℂ) + (y : ℂ) * Complex.I) - isingGamma (x : ℂ) =
      ∫ s : ℝ in (0 : ℝ)..1, g1 (x, s * y) * (y : ℂ) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => isingGamma ((x : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I))
          (g1 (x, s * y) * (y : ℂ)) s := by
      intro s _
      have hlin : HasDerivAt (fun t : ℝ => t * y) y s := by simpa using (hasDerivAt_id s).mul_const y
      have hc := (hd1 (s * y)).scomp s hlin
      simpa [Function.comp_def] using hc.congr_deriv (by simp [Complex.real_smul, mul_comm])
    have hc : ContinuousOn (fun s : ℝ => g1 (x, s * y) * (y : ℂ)) (Icc 0 1) :=
      (hg1_cont.comp (continuousOn_const.prodMk (by fun_prop : ContinuousOn (fun s : ℝ => s * y) (Icc 0 1)))
        fun s hs => ⟨hx, abs_le.mp (by
          rw [abs_mul, abs_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (abs_nonneg y) hs.2).trans hy)⟩).mul continuousOn_const
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc zero_le_one)
    simpa using h.symm
  have hbd1 : |(isingGamma ((x : ℂ) + (y : ℂ) * Complex.I)).re| ≤ max M1_raw 0 * |y| := by
    have hre_eq : (isingGamma ((x : ℂ) + (y : ℂ) * Complex.I)).re =
        (isingGamma ((x : ℂ) + (y : ℂ) * Complex.I) - isingGamma (x : ℂ)).re := by
      rw [Complex.sub_re, hg0, sub_zero]
    rw [hre_eq, hftc1]
    refine (Complex.abs_re_le_norm _).trans ?_
    calc ‖∫ s : ℝ in (0 : ℝ)..1, g1 (x, s * y) * (y : ℂ)‖
        ≤ ∫ s : ℝ in (0 : ℝ)..1, ‖g1 (x, s * y) * (y : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _s : ℝ in (0 : ℝ)..1, (max M1_raw 0 * |y|) := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun s hs => ?_
          · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
            exact ((hg1_cont.comp (continuousOn_const.prodMk (by fun_prop : ContinuousOn (fun s : ℝ => s * y) (Icc 0 1)))
              fun s hs => ⟨hx, abs_le.mp (by
                rw [abs_mul, abs_of_nonneg hs.1]
                exact (mul_le_of_le_one_left (abs_nonneg y) hs.2).trans hy)⟩).mul continuousOn_const).norm
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hmemK : (x, s * y) ∈ K := ⟨hx, abs_le.mp (by
              rw [abs_mul, abs_of_nonneg hs.1]
              exact (mul_le_of_le_one_left (abs_nonneg y) hs.2).trans hy)⟩
            exact mul_le_mul_of_nonneg_right ((hM1_raw _ hmemK).trans (le_max_left _ _)) (abs_nonneg y)
      _ = max M1_raw 0 * |y| := by simp
  have hftc2 : isingGamma ((x : ℂ) + (y : ℂ) * Complex.I) - isingGamma (x : ℂ) -
      (y : ℂ) * g1 (x, 0) =
      ∫ s : ℝ in (0 : ℝ)..1, (g1 (x, s * y) - g1 (x, 0)) * (y : ℂ) := by
    have hsplit : (fun s : ℝ => (g1 (x, s * y) - g1 (x, 0)) * (y : ℂ)) =
        fun s => g1 (x, s * y) * (y : ℂ) - g1 (x, 0) * (y : ℂ) := by ext s; ring
    have hc1 : IntervalIntegrable (fun s : ℝ => g1 (x, s * y) * (y : ℂ)) volume 0 1 :=
      ((hg1_cont.comp (continuousOn_const.prodMk (by fun_prop : ContinuousOn (fun s : ℝ => s * y) (Icc 0 1)))
        fun s hs => ⟨hx, abs_le.mp (by
          rw [abs_mul, abs_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (abs_nonneg y) hs.2).trans hy)⟩).mul
        continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    rw [hsplit, intervalIntegral.integral_sub hc1 intervalIntegrable_const, ← hftc1]
    simp; ring
  have hg1_diff_bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖g1 (x, s * y) - g1 (x, 0)‖ ≤ max M2_raw 0 * |y| := by
    intro s hs
    have hftc_g1 : g1 (x, s * y) - g1 (x, 0) =
        ∫ u : ℝ in (0 : ℝ)..1, g2 (x, u * (s * y)) * ((s * y : ℝ) : ℂ) := by
      have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => g1 (x, t * (s * y))) (g2 (x, u * (s * y)) * ((s * y : ℝ) : ℂ)) u := by
        intro u _
        have hlin : HasDerivAt (fun t : ℝ => t * (s * y)) (s * y) u := by
          simpa using (hasDerivAt_id u).mul_const (s * y)
        have hc := (hd2 (u * (s * y))).scomp u hlin
        simpa [Function.comp_def] using hc.congr_deriv (by simp [Complex.real_smul, mul_comm])
      have hc : ContinuousOn (fun u : ℝ => g2 (x, u * (s * y)) * ((s * y : ℝ) : ℂ)) (Icc 0 1) :=
        (hg2_cont.comp (continuousOn_const.prodMk (by fun_prop : ContinuousOn (fun u : ℝ => u * (s * y)) (Icc 0 1)))
          fun u hu => ⟨hx, abs_le.mp (by
            rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg hs.1]
            have h1 : u * (s * |y|) ≤ 1 * (1 * |y|) :=
              mul_le_mul hu.2 (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg y))
                (mul_nonneg hs.1 (abs_nonneg y)) zero_le_one
            linarith)⟩).mul continuousOn_const
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc zero_le_one)
      simpa using h.symm
    rw [hftc_g1]
    calc ‖∫ u : ℝ in (0 : ℝ)..1, g2 (x, u * (s * y)) * ((s * y : ℝ) : ℂ)‖
        ≤ ∫ u : ℝ in (0 : ℝ)..1, ‖g2 (x, u * (s * y)) * ((s * y : ℝ) : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _u : ℝ in (0 : ℝ)..1, (max M2_raw 0 * |y|) := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun u hu => ?_
          · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
            exact ((hg2_cont.comp (continuousOn_const.prodMk (by fun_prop : ContinuousOn (fun u : ℝ => u * (s * y)) (Icc 0 1)))
              fun u hu => ⟨hx, abs_le.mp (by
                rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg hs.1]
                have h1 : u * (s * |y|) ≤ 1 * (1 * |y|) :=
                  mul_le_mul hu.2 (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg y))
                    (mul_nonneg hs.1 (abs_nonneg y)) zero_le_one
                linarith)⟩).mul continuousOn_const).norm
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
            have hmemK : (x, u * (s * y)) ∈ K := ⟨hx, abs_le.mp (by
              rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg hs.1]
              have h1 : u * (s * |y|) ≤ 1 * (1 * |y|) :=
                mul_le_mul hu.2 (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg y))
                  (mul_nonneg hs.1 (abs_nonneg y)) zero_le_one
              linarith)⟩
            have h1 : ‖g2 (x, u * (s * y))‖ ≤ max M2_raw 0 := (hM2_raw _ hmemK).trans (le_max_left _ _)
            have h2 : s * |y| ≤ |y| := mul_le_of_le_one_left (abs_nonneg y) hs.2
            exact mul_le_mul h1 h2 (mul_nonneg hs.1 (abs_nonneg y)) (le_max_right _ _)
      _ = max M2_raw 0 * |y| := by simp
  have hbd2 : |(isingGamma ((x : ℂ) + (y : ℂ) * Complex.I)).re + y / Real.sqrt (1 - x ^ 2)| ≤
      max M2_raw 0 * y ^ 2 := by
    have hre_eq : (isingGamma ((x : ℂ) + (y : ℂ) * Complex.I)).re + y / Real.sqrt (1 - x ^ 2) =
        (isingGamma ((x : ℂ) + (y : ℂ) * Complex.I) - isingGamma (x : ℂ) - (y : ℂ) * g1 (x, 0)).re := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hg0, hg1_0]
      ring
    rw [hre_eq, hftc2]
    refine (Complex.abs_re_le_norm _).trans ?_
    calc ‖∫ s : ℝ in (0 : ℝ)..1, (g1 (x, s * y) - g1 (x, 0)) * (y : ℂ)‖
        ≤ ∫ s : ℝ in (0 : ℝ)..1, ‖(g1 (x, s * y) - g1 (x, 0)) * (y : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _s : ℝ in (0 : ℝ)..1, (max M2_raw 0 * y ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun s hs => ?_
          · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
            exact (((hg1_cont.comp (continuousOn_const.prodMk (by fun_prop : ContinuousOn (fun s : ℝ => s * y) (Icc 0 1)))
              fun s hs => ⟨hx, abs_le.mp (by
                rw [abs_mul, abs_of_nonneg hs.1]
                exact (mul_le_of_le_one_left (abs_nonneg y) hs.2).trans hy)⟩).sub
              continuousOn_const).mul continuousOn_const).norm
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc ‖g1 (x, s * y) - g1 (x, 0)‖ * |y| ≤ (max M2_raw 0 * |y|) * |y| :=
                  mul_le_mul_of_nonneg_right (hg1_diff_bd s hs) (abs_nonneg y)
              _ = max M2_raw 0 * y ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      _ = max M2_raw 0 * y ^ 2 := by simp
  exact ⟨hmem x hx y, hbd1, hbd2⟩

lemma inv_sqrt_one_sub_sq_lipschitz {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ L > 0, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |1 / Real.sqrt (1 - u ^ 2) - 1 / Real.sqrt (1 - v ^ 2)| ≤ L * |u - v| := by
  set m : ℝ := min (1 - a ^ 2) (1 - b ^ 2)
  have hm_pos : 0 < m := lt_min (by nlinarith) (by nlinarith)
  have h1m : ∀ x ∈ Icc a b, m ≤ 1 - x ^ 2 := by
    intro x hx
    have ha_le : m ≤ 1 - a ^ 2 := min_le_left _ _
    have hb_le : m ≤ 1 - b ^ 2 := min_le_right _ _
    rcases le_total x 0 with hx0 | hx0
    · have : x ^ 2 ≤ a ^ 2 := by nlinarith [hx.1]
      linarith
    · have : x ^ 2 ≤ b ^ 2 := by nlinarith [hx.2]
      linarith
  refine ⟨1 / (m * Real.sqrt m), by positivity, fun u hu v hv => ?_⟩
  have hsu : Real.sqrt m ≤ Real.sqrt (1 - u ^ 2) := Real.sqrt_le_sqrt (h1m u hu)
  have hsv : Real.sqrt m ≤ Real.sqrt (1 - v ^ 2) := Real.sqrt_le_sqrt (h1m v hv)
  have hsu_pos : 0 < Real.sqrt (1 - u ^ 2) := lt_of_lt_of_le (Real.sqrt_pos.mpr hm_pos) hsu
  have hsv_pos : 0 < Real.sqrt (1 - v ^ 2) := lt_of_lt_of_le (Real.sqrt_pos.mpr hm_pos) hsv
  have hsum_pos : 0 < Real.sqrt (1 - v ^ 2) + Real.sqrt (1 - u ^ 2) := by positivity
  have hid : 1 / Real.sqrt (1 - u ^ 2) - 1 / Real.sqrt (1 - v ^ 2) =
      (u + v) * (u - v) /
        (Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) *
          (Real.sqrt (1 - v ^ 2) + Real.sqrt (1 - u ^ 2))) := by
    have hsq_diff : Real.sqrt (1 - v ^ 2) ^ 2 - Real.sqrt (1 - u ^ 2) ^ 2 = (u + v) * (u - v) := by
      rw [Real.sq_sqrt (by linarith [h1m v hv]), Real.sq_sqrt (by linarith [h1m u hu])]; ring
    field_simp [hsu_pos.ne', hsv_pos.ne', hsum_pos.ne']
    nlinarith [hsq_diff]
  have hden_pos : 0 < Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) *
      (Real.sqrt (1 - v ^ 2) + Real.sqrt (1 - u ^ 2)) :=
    mul_pos (mul_pos hsu_pos hsv_pos) hsum_pos
  rw [hid, abs_div, abs_mul, abs_of_pos hden_pos]
  have huv_le : |u + v| ≤ 2 := by
    have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv_abs : |v| < 1 := abs_lt.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    calc |u + v| ≤ |u| + |v| := abs_add_le u v
      _ ≤ 2 := by linarith
  have hden_ge : 2 * (m * Real.sqrt m) ≤
      Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) *
        (Real.sqrt (1 - v ^ 2) + Real.sqrt (1 - u ^ 2)) := by
    have hprod : m ≤ Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) := by
      calc m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm_pos.le).symm
        _ ≤ Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) :=
          mul_le_mul hsu hsv (Real.sqrt_nonneg _) hsu_pos.le
    have hsum : 2 * Real.sqrt m ≤ Real.sqrt (1 - v ^ 2) + Real.sqrt (1 - u ^ 2) := by linarith
    calc 2 * (m * Real.sqrt m) = m * (2 * Real.sqrt m) := by ring
      _ ≤ (Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2)) *
            (Real.sqrt (1 - v ^ 2) + Real.sqrt (1 - u ^ 2)) :=
          mul_le_mul hprod hsum (by positivity) (by positivity)
  calc |u + v| * |u - v| / (Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) *
          (Real.sqrt (1 - v ^ 2) + Real.sqrt (1 - u ^ 2)))
      ≤ (2 * |u - v|) / (2 * (m * Real.sqrt m)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right huv_le (abs_nonneg _))
          (by positivity) hden_ge
    _ = 1 / (m * Real.sqrt m) * |u - v| := by field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']

/-- **Band-Edge Sign Coercivity:** Whenever `|g_bar| ≤ 1 - c_*` (`0 < c_* ≤ 1`) and
`|cos x - q| ≤ (1 - |q|) * √(c_* / 2)`, we have `sin x * (g_bar - g_q(x)) ≤ -(1 - |q|) * c_* / 4`. -/
private lemma isingAuxG_band_edge_sign {q c_star g_bar x : ℝ} (hq : |q| < 1)
    (hc0 : 0 < c_star) (hc1 : c_star ≤ 1) (hbar : |g_bar| ≤ 1 - c_star)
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
    have hsq_le : (1 - c_star / 2) ^ 2 ≤ |isingAuxG q x| ^ 2 := by
      rw [sq_abs]; nlinarith
    have hnn : 0 ≤ 1 - c_star / 2 := by linarith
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

/-- Self-contained finite-subcover tube lemma for a compact slice `{p₀} × K ⊆ W` (`W` open). -/
lemma compact_tube_open {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {W : Set (Y × X)} (hW : IsOpen W) {p₀ : Y} {K : Set X} (hK : IsCompact K)
    (hKW : ∀ x ∈ K, (p₀, x) ∈ W) :
    ∃ U : Set Y, IsOpen U ∧ p₀ ∈ U ∧ ∃ O : Set X, IsOpen O ∧ K ⊆ O ∧ U ×ˢ O ⊆ W := by
  have hex : ∀ x : K, ∃ U : Set Y, ∃ V : Set X, IsOpen U ∧ IsOpen V ∧ p₀ ∈ U ∧ x.1 ∈ V ∧ U ×ˢ V ⊆ W :=
    fun x => isOpen_prod_iff.mp hW p₀ x.1 (hKW x.1 x.2)
  choose Uf Vf hUf_o hVf_o hp0 hxV hUV using hex
  have hcov : K ⊆ ⋃ x : K, Vf x := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover Vf hVf_o hcov
  refine ⟨⋂ x ∈ s, Uf x, isOpen_biInter_finset fun x _ => hUf_o x,
    Set.mem_iInter₂.mpr fun x _ => hp0 x,
    ⋃ x ∈ s, Vf x, isOpen_biUnion fun x _ => hVf_o x, hs, ?_⟩
  rintro ⟨y, z⟩ ⟨hy, hz⟩
  obtain ⟨x, hx_s, hz_V⟩ := Set.mem_iUnion₂.mp hz
  exact hUV x ⟨Set.mem_iInter₂.mp hy x hx_s, hz_V⟩

/-- Principal angle reduction into `[-π, π)` preserving `cos`, `sin`, and `isingAuxG q`, and
landing strictly in `(-arccos q, arccos q)` whenever `q < cos x`. -/
lemma principalAngle_props {q : ℝ} (hq : |q| < 1) (x : ℝ) :
    let m : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
    let x' : ℝ := x - 2 * Real.pi * (m : ℝ)
    x' ∈ Ico (-Real.pi) Real.pi ∧
    Real.cos x' = Real.cos x ∧
    Real.sin x' = Real.sin x ∧
    isingAuxG q x' = isingAuxG q x ∧
    (q < Real.cos x → x' ∈ Ioo (-Real.arccos q) (Real.arccos q)) := by
  intro m x'
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hm_le : (m : ℝ) ≤ (x + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hm_lt : (x + Real.pi) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : 2 * Real.pi * (m : ℝ) ≤ x + Real.pi := by
    have := (le_div_iff₀ h2pi).mp hm_le; linarith
  have h2 : x + Real.pi < 2 * Real.pi * ((m : ℝ) + 1) := by
    have := (div_lt_iff₀ h2pi).mp hm_lt; linarith
  have hIco : x' ∈ Ico (-Real.pi) Real.pi := ⟨by dsimp [x']; linarith, by dsimp [x']; linarith⟩
  have hx_eq : x' = x + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by dsimp [x']; push_cast; ring
  have hcos : Real.cos x' = Real.cos x := by rw [hx_eq, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin x' = Real.sin x := by rw [hx_eq, Real.sin_add_int_mul_two_pi]
  have hg : isingAuxG q x' = isingAuxG q x := by unfold isingAuxG; rw [hcos, hsin]
  refine ⟨hIco, hcos, hsin, hg, fun hq_lt => ?_⟩
  have hcos_gt : Real.cos (Real.arccos q) < Real.cos |x'| := by
    rw [Real.cos_arccos (abs_lt.mp hq).1.le (abs_lt.mp hq).2.le, Real.cos_abs, hcos]; exact hq_lt
  have habs_lt : |x'| < Real.arccos q := by
    by_contra hge; push Not at hge
    have hle := Real.strictAntiOn_cos.antitoneOn
      ⟨Real.arccos_nonneg q, Real.arccos_le_pi q⟩
      ⟨abs_nonneg x', abs_le.mpr ⟨hIco.1, hIco.2.le⟩⟩ hge
    linarith
  exact abs_lt.mp habs_lt

/-- Region 1 (Band-Edge Coercivity) helper for `bridge3_lower_sector_homotopy_data`. -/
private lemma bridge3_region1_band_edge {n : ℕ} (hn1 : 1 ≤ n)
    {C₀ q c_star c₁ η₁ η a_int M1_1 C E t δ : ℝ} (hq : |q| < 1)
    (hc_star_pos : 0 < c_star) (hc_star_le1 : c_star ≤ 1)
    (hc1_eq : c₁ = (1 - |q|) * c_star / 4) (hc1_pos : 0 < c₁)
    (hC0_q : q = C₀ - 1) (hη1_band : η₁ ≤ (1 - |q|) * Real.sqrt (c_star / 2))
    (hη_pos : 0 < η) (hη_le_η1 : η ≤ η₁) (hη_le_32 : η ≤ 1 / 32)
    (hM1_1_nn : 0 ≤ M1_1)
    (hη_dom : 4 * (n : ℝ) * M1_1 + 1 ≤ c₁ / (8 * Real.sqrt (2 * η)))
    (hvt1 : ∀ x ∈ Icc a_int (1 - η₁ / 2), ∀ y : ℝ, |y| ≤ 1 →
      ((x : ℂ) + (y : ℂ) * Complex.I) ∈ isingSlitDomain ∧
      |(isingGamma ((x : ℂ) + (y : ℂ) * Complex.I)).re| ≤ M1_1 * |y| ∧
      |(isingGamma ((x : ℂ) + (y : ℂ) * Complex.I)).re + y / Real.sqrt (1 - x ^ 2)| ≤
        (0 : ℝ) + |(isingGamma ((x : ℂ) + (y : ℂ) * Complex.I)).re + y / Real.sqrt (1 - x ^ 2)|)
    {s : ℂ} (hC_eq : (s + s⁻¹).re = C) (hE_eq : -(s + s⁻¹).im = E)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hδ_pos : 0 < δ) (_h2δ_le_half : 2 * δ ≤ 1 / 2)
    (hδ_le_η16 : δ ≤ η / 16) (hC_le_η4 : |C - C₀| ≤ η / 4)
    (hE_nn : 0 ≤ E) (hE_le_η4 : E ≤ η / 4) (hEt_pos : 0 < E + t * δ)
    {w : Fin (n - 1) → ℝ}
    (hgbar : |(∑ k : Fin n, isingAuxG q (liftTorus n w k)) / (n : ℝ)| ≤ 1 - c_star)
    (hB_le2 : ∀ k : Fin n, |torusDisplacementB n (isingAuxG q) (liftTorus n w) k| ≤ 2)
    (hζ_re_gt : ∀ k : Fin n,
      -1 < (s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k)).re)
    (hζ_re_aint : ∀ k : Fin n,
      a_int ≤ (s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k)).re)
    (hcosh_le_η : ∀ k : Fin n,
      Real.cosh (t * δ * torusDisplacementB n (isingAuxG q) (liftTorus n w) k) - 1 ≤ η / 4)
    (hk₀_ex : ∃ k₀ : Fin n, |Real.cos (liftTorus n w k₀) - q| ≤ η) :
    (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k) ∈ isingSlitDomain) ∧
    Complex.sinh ((∑ k : Fin n,
      isingDisp s (liftTorusC n (isingTorusHomotopy n q t δ w) k)) / 2) ≠ 0 := by
  let x : Fin n → ℝ := fun k => liftTorus n w k
  let B : Fin n → ℝ := fun k => torusDisplacementB n (isingAuxG q) x k
  let y : Fin n → ℝ := fun k => t * δ * B k
  let ζk : Fin n → ℂ := fun k => s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k)
  have htδ_nn : 0 ≤ t * δ := mul_nonneg ht0 hδ_pos.le
  have htδ_le_δ : t * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le ht1
  have hy_abs : ∀ k : Fin n, |y k| ≤ 2 * (t * δ) := fun k => by
    dsimp only [y]; rw [abs_mul, abs_of_nonneg htδ_nn]
    linarith [mul_le_mul_of_nonneg_left (hB_le2 k) htδ_nn]
  have hy_le1 : ∀ k : Fin n, |y k| ≤ 1 := fun k => by linarith [hy_abs k, htδ_le_δ, hδ_le_η16, hη_le_32]
  have hζk_re : ∀ k : Fin n, (ζk k).re = C - Real.cos (x k) * Real.cosh (y k) := fun k => by
    dsimp only [ζk, x, y, B]
    rw [liftTorusC_isingTorusHomotopy hn1, mul_assoc, ← Complex.ofReal_mul, Complex.sub_re,
      hC_eq, (cos_ofReal_add_I_mul_parts _ _).1]
  have hζk_im : ∀ k : Fin n, (ζk k).im = -E + Real.sin (x k) * Real.sinh (y k) := fun k => by
    dsimp only [ζk, x, y, B]
    rw [liftTorusC_isingTorusHomotopy hn1, mul_assoc, ← Complex.ofReal_mul, Complex.sub_im,
      (cos_ofReal_add_I_mul_parts _ _).2]
    linarith
  have hsinh_bd : ∀ k : Fin n, |Real.sinh (y k)| ≤ 4 * (t * δ) := fun k =>
    (real_sinh_cosh_unit_bounds (hy_le1 k)).1.trans (by linarith [hy_abs k])
  have hζk_im_upper : ∀ k : Fin n, (ζk k).im ≤ 4 * (t * δ) := fun k => by
    rw [hζk_im k]
    have h1 : Real.sin (x k) * Real.sinh (y k) ≤ 4 * (t * δ) := by
      calc Real.sin (x k) * Real.sinh (y k) ≤ |Real.sin (x k) * Real.sinh (y k)| := le_abs_self _
        _ = |Real.sin (x k)| * |Real.sinh (y k)| := abs_mul _ _
        _ ≤ 1 * (4 * (t * δ)) := mul_le_mul (Real.abs_sin_le_one _) (hsinh_bd k) (abs_nonneg _) zero_le_one
        _ = 4 * (t * δ) := one_mul _
    linarith
  have hζk_im_abs : ∀ k : Fin n, |(ζk k).im| ≤ E + 4 * (t * δ) := fun k => by
    rw [hζk_im k]
    have h1 : |Real.sin (x k)| * |Real.sinh (y k)| ≤ 4 * (t * δ) := by
      calc |Real.sin (x k)| * |Real.sinh (y k)|
          ≤ 1 * (4 * (t * δ)) := mul_le_mul (Real.abs_sin_le_one _) (hsinh_bd k) (abs_nonneg _) zero_le_one
        _ = 4 * (t * δ) := one_mul _
    calc |-E + Real.sin (x k) * Real.sinh (y k)|
        ≤ |-E| + |Real.sin (x k) * Real.sinh (y k)| := abs_add_le _ _
      _ = E + |Real.sin (x k)| * |Real.sinh (y k)| := by rw [abs_neg, abs_of_nonneg hE_nn, abs_mul]
      _ ≤ E + 4 * (t * δ) := by linarith
  have hband_im : ∀ k : Fin n, |Real.cos (x k) - q| ≤ η₁ → (ζk k).im ≤ -E - c₁ * (t * δ) := by
    intro k hk
    have hsign := isingAuxG_band_edge_sign hq hc_star_pos hc_star_le1 hgbar (hk.trans hη1_band)
    have hmul : Real.sin (x k) * y k ≤ -(c₁ * (t * δ)) := by
      have : Real.sin (x k) * y k = (t * δ) * (Real.sin (x k) * B k) := by dsimp [y]; ring
      rw [this, hc1_eq]; dsimp [B, torusDisplacementB]; nlinarith
    have hle := mul_sinh_le_mul_of_nonpos (show Real.sin (x k) * y k ≤ 0 by nlinarith)
    rw [hζk_im k]; linarith
  have hcos_cosh_bd : ∀ k : Fin n, |Real.cos (x k) * (Real.cosh (y k) - 1)| ≤ η / 4 := fun k => by
    have hnn : 0 ≤ Real.cosh (y k) - 1 := sub_nonneg.mpr (Real.one_le_cosh _)
    rw [abs_mul, abs_of_nonneg hnn]
    exact (mul_le_mul (Real.abs_cos_le_one _) (hcosh_le_η k) hnn zero_le_one).trans (by linarith)
  have hpart : ∀ k : Fin n, ζk k ∈ isingSlitDomain ∧ -4 * M1_1 * (t * δ) ≤ (isingGamma (ζk k)).re := by
    intro k
    by_cases h1 : |Real.cos (x k) - q| ≤ η₁
    · have him_neg : (ζk k).im < 0 := by
        have := hband_im k h1
        rcases eq_or_lt_of_le hE_nn with rfl | hEp
        · have htδ_p : 0 < t * δ := by linarith
          nlinarith
        · nlinarith
      have hmem : ζk k ∈ isingSlitDomain :=
        mem_isingSlitDomain_of_re_gt_neg_one (hζ_re_gt k) (Or.inl him_neg)
      exact ⟨hmem, by nlinarith [(isingGamma_re_pos_and_sinh_lb_of_im_neg hmem him_neg).1]⟩
    · push Not at h1
      have hne : Real.cos (x k) ≠ q := fun h => by rw [h, sub_self, abs_zero] at h1; linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcos_lt : Real.cos (x k) < q - η₁ := by
          rw [abs_of_neg (sub_neg.mpr hlt)] at h1; linarith
        have hre_gt1 : 1 < (ζk k).re := by
          rw [hζk_re k]
          have hrew : C - Real.cos (x k) * Real.cosh (y k) =
              (C - C₀) + (1 + q - Real.cos (x k)) - Real.cos (x k) * (Real.cosh (y k) - 1) := by
            rw [hC0_q]; ring
          rw [hrew]
          linarith [(abs_le.mp hC_le_η4).1, (abs_le.mp (hcos_cosh_bd k)).2, hη_le_η1]
        have hres := isingGamma_re_pos_and_log_lb_of_re_gt_one hre_gt1
        exact ⟨hres.1, by nlinarith [hres.2.1]⟩
      · have hcos_gt : q + η₁ < Real.cos (x k) := by
          rw [abs_of_pos (sub_pos.mpr hgt)] at h1; linarith
        have hre_le : (ζk k).re ≤ 1 - η₁ / 2 := by
          rw [hζk_re k]
          have hrew : C - Real.cos (x k) * Real.cosh (y k) =
              (C - C₀) + (1 + q - Real.cos (x k)) - Real.cos (x k) * (Real.cosh (y k) - 1) := by
            rw [hC0_q]; ring
          rw [hrew]
          linarith [(abs_le.mp hC_le_η4).2, (abs_le.mp (hcos_cosh_bd k)).1, hη_le_η1]
        have hmem : ζk k ∈ isingSlitDomain :=
          mem_isingSlitDomain_of_re_gt_neg_one (hζ_re_gt k) (Or.inr (by linarith))
        rcases lt_or_ge (ζk k).im 0 with him_neg | him_nn
        · exact ⟨hmem, by nlinarith [(isingGamma_re_pos_and_sinh_lb_of_im_neg hmem him_neg).1]⟩
        · have him_le1 : |(ζk k).im| ≤ 1 := by
            rw [abs_of_nonneg him_nn]; linarith [hζk_im_upper k, htδ_le_δ, hδ_le_η16, hη_le_32]
          have hvt := hvt1 (ζk k).re ⟨hζ_re_aint k, hre_le⟩ (ζk k).im him_le1
          rw [Complex.re_add_im] at hvt
          have habs : |(isingGamma (ζk k)).re| ≤ M1_1 * (4 * (t * δ)) :=
            hvt.2.1.trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg him_nn]; exact hζk_im_upper k) hM1_1_nn)
          exact ⟨hmem, by linarith [(abs_le.mp habs).1]⟩
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  have hk₀_im_le : (ζk k₀).im ≤ -E - c₁ * (t * δ) := hband_im k₀ (hk₀.trans hη_le_η1)
  have hk₀_im_neg : (ζk k₀).im < 0 := by
    rcases eq_or_lt_of_le hE_nn with rfl | hEp
    · have htδ_p : 0 < t * δ := by linarith
      nlinarith
    · nlinarith
  have hk₀_close : ‖ζk k₀ - 1‖ ≤ 2 * η := by
    have hre_sub : |(ζk k₀ - 1).re| ≤ (3 / 2) * η := by
      rw [Complex.sub_re, Complex.one_re, hζk_re k₀]
      have hrew : C - Real.cos (x k₀) * Real.cosh (y k₀) - 1 =
          (C - C₀) + (q - Real.cos (x k₀)) - Real.cos (x k₀) * (Real.cosh (y k₀) - 1) := by
        rw [hC0_q]; ring
      rw [hrew]
      calc |(C - C₀) + (q - Real.cos (x k₀)) - Real.cos (x k₀) * (Real.cosh (y k₀) - 1)|
          ≤ |(C - C₀) + (q - Real.cos (x k₀))| + |Real.cos (x k₀) * (Real.cosh (y k₀) - 1)| := abs_sub _ _
        _ ≤ |C - C₀| + |q - Real.cos (x k₀)| + η / 4 := by
            linarith [abs_add_le (C - C₀) (q - Real.cos (x k₀)), hcos_cosh_bd k₀]
        _ ≤ η / 4 + η + η / 4 := by rw [abs_sub_comm q]; linarith
        _ = (3 / 2) * η := by ring
    have him_sub : |(ζk k₀ - 1).im| ≤ η / 2 := by
      rw [Complex.sub_im, Complex.one_im, sub_zero]
      exact (hζk_im_abs k₀).trans (by linarith [htδ_le_δ, hδ_le_η16])
    calc ‖ζk k₀ - 1‖ ≤ |(ζk k₀ - 1).re| + |(ζk k₀ - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (3 / 2) * η + η / 2 := add_le_add hre_sub him_sub
      _ = 2 * η := by ring
  have hlb_k₀ := (isingGamma_endpoint_re_lb (hpart k₀).1 hk₀_im_neg (hk₀_close.trans (by linarith))).2
  have hsqrt_pos : 0 < Real.sqrt ‖ζk k₀ - 1‖ :=
    Real.sqrt_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (isingSlitDomain_ne_one (hpart k₀).1)))
  have hk₀_re_lb : (E + c₁ * (t * δ)) / (8 * Real.sqrt (2 * η)) ≤ (isingGamma (ζk k₀)).re := by
    have habs_im : E + c₁ * (t * δ) ≤ |(ζk k₀).im| := by rw [abs_of_neg hk₀_im_neg]; linarith
    calc (E + c₁ * (t * δ)) / (8 * Real.sqrt (2 * η))
        ≤ |(ζk k₀).im| / (8 * Real.sqrt (2 * η)) :=
          div_le_div_of_nonneg_right habs_im (by positivity)
      _ ≤ |(ζk k₀).im| / (8 * Real.sqrt ‖ζk k₀ - 1‖) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk₀_close) (by norm_num))
      _ ≤ (isingGamma (ζk k₀)).re := hlb_k₀
  refine ⟨fun k => (hpart k).1, sinh_ne_zero_of_re_pos ?_⟩
  rw [Complex.div_ofNat_re, Complex.re_sum]
  refine half_pos ?_
  simp only [isingDisp]
  change 0 < ∑ k : Fin n, (isingGamma (ζk k)).re
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hrest : -4 * (n : ℝ) * M1_1 * (t * δ) ≤
      ∑ k ∈ Finset.univ.erase k₀, (isingGamma (ζk k)).re := by
    calc -4 * (n : ℝ) * M1_1 * (t * δ)
        ≤ ((n - 1 : ℕ) : ℝ) * (-4 * M1_1 * (t * δ)) := by
          have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          nlinarith [mul_nonneg hM1_1_nn htδ_nn]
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
    rcases eq_or_lt_of_le hE_nn with rfl | hEp
    · have htδ_p : 0 < t * δ := by linarith
      rw [zero_div]; linarith
    · have : 0 < E / (8 * Real.sqrt (2 * η)) := div_pos hEp (by positivity)
      linarith
  linarith

/-- Region 2 (Exterior Dominance) helper for `bridge3_lower_sector_homotopy_data`. -/
private lemma bridge3_region2_exterior {n : ℕ} (hn1 : 1 ≤ n)
    {C₀ q η a_int M1_2 C E t δ : ℝ}
    (hC0_q : q = C₀ - 1) (hη_pos : 0 < η) (hM1_2_nn : 0 ≤ M1_2)
    (hvt2 : ∀ x ∈ Icc a_int (1 - η / 2), ∀ y : ℝ, |y| ≤ 1 →
      ((x : ℂ) + (y : ℂ) * Complex.I) ∈ isingSlitDomain ∧
      |(isingGamma ((x : ℂ) + (y : ℂ) * Complex.I)).re| ≤ M1_2 * |y|)
    {s : ℂ} (hC_eq : (s + s⁻¹).re = C) (hE_eq : -(s + s⁻¹).im = E)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hδ_pos : 0 < δ) (h2δ_le_half : 2 * δ ≤ 1 / 2)
    (hδ_le_log : δ ≤ Real.log (1 + η / 2) / (8 * (n : ℝ) * M1_2 + 1))
    (hC_le_η4 : |C - C₀| ≤ η / 4) (hE_nn : 0 ≤ E)
    {w : Fin (n - 1) → ℝ}
    (hB_le2 : ∀ k : Fin n, |torusDisplacementB n (isingAuxG q) (liftTorus n w) k| ≤ 2)
    (hζ_re_gt : ∀ k : Fin n,
      -1 < (s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k)).re)
    (hζ_re_aint : ∀ k : Fin n,
      a_int ≤ (s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k)).re)
    (hcosh_le_η : ∀ k : Fin n,
      Real.cosh (t * δ * torusDisplacementB n (isingAuxG q) (liftTorus n w) k) - 1 ≤ η / 4)
    (haway : ∀ k : Fin n, η < |Real.cos (liftTorus n w k) - q|)
    (hk₀_ex : ∃ k₀ : Fin n, Real.cos (liftTorus n w k₀) < q - η) :
    (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k) ∈ isingSlitDomain) ∧
    Complex.sinh ((∑ k : Fin n,
      isingDisp s (liftTorusC n (isingTorusHomotopy n q t δ w) k)) / 2) ≠ 0 := by
  let x : Fin n → ℝ := fun k => liftTorus n w k
  let B : Fin n → ℝ := fun k => torusDisplacementB n (isingAuxG q) x k
  let y : Fin n → ℝ := fun k => t * δ * B k
  let ζk : Fin n → ℂ := fun k => s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k)
  have htδ_nn : 0 ≤ t * δ := mul_nonneg ht0 hδ_pos.le
  have htδ_le_δ : t * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le ht1
  have hy_abs : ∀ k : Fin n, |y k| ≤ 2 * (t * δ) := fun k => by
    dsimp only [y]; rw [abs_mul, abs_of_nonneg htδ_nn]
    linarith [mul_le_mul_of_nonneg_left (hB_le2 k) htδ_nn]
  have hy_le1 : ∀ k : Fin n, |y k| ≤ 1 := fun k => by linarith [hy_abs k, htδ_le_δ, h2δ_le_half]
  have hζk_re : ∀ k : Fin n, (ζk k).re = C - Real.cos (x k) * Real.cosh (y k) := fun k => by
    dsimp only [ζk, x, y, B]
    rw [liftTorusC_isingTorusHomotopy hn1, mul_assoc, ← Complex.ofReal_mul, Complex.sub_re,
      hC_eq, (cos_ofReal_add_I_mul_parts _ _).1]
  have hζk_im : ∀ k : Fin n, (ζk k).im = -E + Real.sin (x k) * Real.sinh (y k) := fun k => by
    dsimp only [ζk, x, y, B]
    rw [liftTorusC_isingTorusHomotopy hn1, mul_assoc, ← Complex.ofReal_mul, Complex.sub_im,
      (cos_ofReal_add_I_mul_parts _ _).2]
    linarith
  have hsinh_bd : ∀ k : Fin n, |Real.sinh (y k)| ≤ 4 * (t * δ) := fun k =>
    (real_sinh_cosh_unit_bounds (hy_le1 k)).1.trans (by linarith [hy_abs k])
  have hζk_im_upper : ∀ k : Fin n, (ζk k).im ≤ 4 * (t * δ) := fun k => by
    rw [hζk_im k]
    have h1 : Real.sin (x k) * Real.sinh (y k) ≤ 4 * (t * δ) := by
      calc Real.sin (x k) * Real.sinh (y k) ≤ |Real.sin (x k) * Real.sinh (y k)| := le_abs_self _
        _ = |Real.sin (x k)| * |Real.sinh (y k)| := abs_mul _ _
        _ ≤ 1 * (4 * (t * δ)) := mul_le_mul (Real.abs_sin_le_one _) (hsinh_bd k) (abs_nonneg _) zero_le_one
        _ = 4 * (t * δ) := one_mul _
    linarith
  have hcos_cosh_bd : ∀ k : Fin n, |Real.cos (x k) * (Real.cosh (y k) - 1)| ≤ η / 4 := fun k => by
    have hnn : 0 ≤ Real.cosh (y k) - 1 := sub_nonneg.mpr (Real.one_le_cosh _)
    rw [abs_mul, abs_of_nonneg hnn]
    exact (mul_le_mul (Real.abs_cos_le_one _) (hcosh_le_η k) hnn zero_le_one).trans (by linarith)
  have hpart2 : ∀ k : Fin n, ζk k ∈ isingSlitDomain ∧ -4 * M1_2 * δ ≤ (isingGamma (ζk k)).re := by
    intro k
    have hne : Real.cos (x k) ≠ q := fun h => by have := haway k; rw [h, sub_self, abs_zero] at this; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcos_lt : Real.cos (x k) < q - η := by
        have := haway k; rw [abs_of_neg (sub_neg.mpr hlt)] at this; linarith
      have hre_gt1 : 1 < (ζk k).re := by
        rw [hζk_re k]
        have hrew : C - Real.cos (x k) * Real.cosh (y k) =
            (C - C₀) + (1 + q - Real.cos (x k)) - Real.cos (x k) * (Real.cosh (y k) - 1) := by
          rw [hC0_q]; ring
        rw [hrew]; linarith [(abs_le.mp hC_le_η4).1, (abs_le.mp (hcos_cosh_bd k)).2]
      have hres := isingGamma_re_pos_and_log_lb_of_re_gt_one hre_gt1
      exact ⟨hres.1, by nlinarith [hres.2.1]⟩
    · have hcos_gt : q + η < Real.cos (x k) := by
        have := haway k; rw [abs_of_pos (sub_pos.mpr hgt)] at this; linarith
      have hre_le : (ζk k).re ≤ 1 - η / 2 := by
        rw [hζk_re k]
        have hrew : C - Real.cos (x k) * Real.cosh (y k) =
            (C - C₀) + (1 + q - Real.cos (x k)) - Real.cos (x k) * (Real.cosh (y k) - 1) := by
          rw [hC0_q]; ring
        rw [hrew]; linarith [(abs_le.mp hC_le_η4).2, (abs_le.mp (hcos_cosh_bd k)).1]
      have hmem : ζk k ∈ isingSlitDomain :=
        mem_isingSlitDomain_of_re_gt_neg_one (hζ_re_gt k) (Or.inr (by linarith))
      rcases lt_or_ge (ζk k).im 0 with him_neg | him_nn
      · exact ⟨hmem, by nlinarith [(isingGamma_re_pos_and_sinh_lb_of_im_neg hmem him_neg).1]⟩
      · have him_le1 : |(ζk k).im| ≤ 1 := by
          rw [abs_of_nonneg him_nn]; linarith [hζk_im_upper k, htδ_le_δ, h2δ_le_half]
        have hvt := hvt2 (ζk k).re ⟨hζ_re_aint k, hre_le⟩ (ζk k).im him_le1
        rw [Complex.re_add_im] at hvt
        have habs : |(isingGamma (ζk k)).re| ≤ M1_2 * (4 * δ) :=
          hvt.2.trans (mul_le_mul_of_nonneg_left
            (by rw [abs_of_nonneg him_nn]; linarith [hζk_im_upper k, htδ_le_δ]) hM1_2_nn)
        exact ⟨hmem, by linarith [(abs_le.mp habs).1]⟩
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  have hk₀_re_ge : 1 + η / 2 ≤ (ζk k₀).re := by
    rw [hζk_re k₀]
    have hrew : C - Real.cos (x k₀) * Real.cosh (y k₀) =
        (C - C₀) + (1 + q - Real.cos (x k₀)) - Real.cos (x k₀) * (Real.cosh (y k₀) - 1) := by
      rw [hC0_q]; ring
    rw [hrew]; linarith [(abs_le.mp hC_le_η4).1, (abs_le.mp (hcos_cosh_bd k₀)).2]
  have hk₀_lb : Real.log (1 + η / 2) ≤ (isingGamma (ζk k₀)).re :=
    (Real.log_le_log (by linarith) hk₀_re_ge).trans
      (isingGamma_re_pos_and_log_lb_of_re_gt_one (by linarith)).2.2
  refine ⟨fun k => (hpart2 k).1, sinh_ne_zero_of_re_pos ?_⟩
  rw [Complex.div_ofNat_re, Complex.re_sum]
  refine half_pos ?_
  simp only [isingDisp]
  change 0 < ∑ k : Fin n, (isingGamma (ζk k)).re
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hrest : -4 * (n : ℝ) * M1_2 * δ ≤
      ∑ k ∈ Finset.univ.erase k₀, (isingGamma (ζk k)).re := by
    calc -4 * (n : ℝ) * M1_2 * δ
        ≤ ((n - 1 : ℕ) : ℝ) * (-4 * M1_2 * δ) := by
          have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          nlinarith [mul_nonneg hM1_2_nn hδ_pos.le]
      _ = ∑ _k ∈ Finset.univ.erase k₀, (-4 * M1_2 * δ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.univ.erase k₀, (isingGamma (ζk k)).re :=
          Finset.sum_le_sum fun k _ => (hpart2 k).2
  have hlog_pos : 0 < Real.log (1 + η / 2) := Real.log_pos (by linarith)
  have hδ_small : 4 * (n : ℝ) * M1_2 * δ ≤ Real.log (1 + η / 2) / 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ) * M1_2 + 1)).mp hδ_le_log
    nlinarith
  linarith

/-- Region 3 (Interior Chebyshev Velocity Covariance) helper for `bridge3_lower_sector_homotopy_data`. -/
private lemma bridge3_region3_interior {n : ℕ} (hn1 : 1 ≤ n)
    {C₀ q η a_int M2_2 L_inv m_sqrt c_cheb r_C C E t δ : ℝ}
    (hq_lo : -1 < q) (hC0_q : q = C₀ - 1) (ha_int_eq : a_int = (q - 1) / 2)
    (hη_pos : 0 < η)
    (hM2_2_nn : 0 ≤ M2_2) (hL_inv_pos : 0 < L_inv) (hm_sqrt_pos : 0 < m_sqrt)
    (hc_cheb_pos : 0 < c_cheb) (hrC_pos : 0 < r_C)
    (hvt2 : ∀ x ∈ Icc a_int (1 - η / 2), ∀ y : ℝ, |y| ≤ 1 →
      ((x : ℂ) + (y : ℂ) * Complex.I) ∈ isingSlitDomain ∧
      |(isingGamma ((x : ℂ) + (y : ℂ) * Complex.I)).re + y / Real.sqrt (1 - x ^ 2)| ≤ M2_2 * y ^ 2)
    (hL_inv : ∀ u ∈ Icc a_int (1 - η / 2), ∀ v ∈ Icc a_int (1 - η / 2),
      |1 / Real.sqrt (1 - u ^ 2) - 1 / Real.sqrt (1 - v ^ 2)| ≤ L_inv * |u - v|)
    (hsqrt_lb : ∀ x ∈ Icc a_int (1 - η / 2), m_sqrt ≤ Real.sqrt (1 - x ^ 2))
    {s : ℂ} (hC_eq : (s + s⁻¹).re = C) (hE_eq : -(s + s⁻¹).im = E)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hδ_pos : 0 < δ) (h4δ_le_half : 4 * δ ≤ 1 / 2)
    (hδ_le_c1 : δ ≤ c_cheb * m_sqrt / (64 * (n : ℝ) + 1))
    (hδ_le_c2 : δ ≤ c_cheb / (256 * (n : ℝ) * M2_2 + 1))
    (hδ_le_c3 : δ ≤ c_cheb / (64 * (n : ℝ) * L_inv + 1))
    (hrC_le_c : r_C ≤ c_cheb / (32 * (n : ℝ) * L_inv + 1))
    (hC_sub_C0 : |C - C₀| ≤ r_C) (hC_le_η4 : |C - C₀| ≤ η / 4)
    (hE_nn : 0 ≤ E) (hE_le_half : E ≤ 1 / 2) (hE_le_M2 : E ≤ 1 / (4 * M2_2 + 1))
    (hEt_pos : 0 < E + t * δ)
    {w : Fin (n - 1) → ℝ}
    (hB_le2 : ∀ k : Fin n, |torusDisplacementB n (isingAuxG q) (liftTorus n w) k| ≤ 2)
    (hζ_re_aint : ∀ k : Fin n,
      a_int ≤ (s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k)).re)
    (hcosh_le_η : ∀ k : Fin n,
      Real.cosh (t * δ * torusDisplacementB n (isingAuxG q) (liftTorus n w) k) - 1 ≤ η / 4)
    (hcos_ge : ∀ k : Fin n, q + η ≤ Real.cos (liftTorus n w k))
    (hcov_w : c_cheb ≤ -(∑ k : Fin n,
      (Real.sin (liftTorus n w k) / Real.sqrt (1 - (C₀ - Real.cos (liftTorus n w k)) ^ 2)) *
        torusDisplacementB n (isingAuxG q) (liftTorus n w) k)) :
    (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k) ∈ isingSlitDomain) ∧
    Complex.sinh ((∑ k : Fin n,
      isingDisp s (liftTorusC n (isingTorusHomotopy n q t δ w) k)) / 2) ≠ 0 := by
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : Fin n → ℝ := fun k => liftTorus n w k
  let B : Fin n → ℝ := fun k => torusDisplacementB n (isingAuxG q) x k
  let y : Fin n → ℝ := fun k => t * δ * B k
  let ζk : Fin n → ℂ := fun k => s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k)
  have htδ_nn : 0 ≤ t * δ := mul_nonneg ht0 hδ_pos.le
  have htδ_le_δ : t * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le ht1
  have hy_abs : ∀ k : Fin n, |y k| ≤ 2 * (t * δ) := fun k => by
    dsimp only [y]; rw [abs_mul, abs_of_nonneg htδ_nn]
    linarith [mul_le_mul_of_nonneg_left (hB_le2 k) htδ_nn]
  have hy_le1 : ∀ k : Fin n, |y k| ≤ 1 := fun k => by linarith [hy_abs k, htδ_le_δ, h4δ_le_half]
  have hζk_re : ∀ k : Fin n, (ζk k).re = C - Real.cos (x k) * Real.cosh (y k) := fun k => by
    dsimp only [ζk, x, y, B]
    rw [liftTorusC_isingTorusHomotopy hn1, mul_assoc, ← Complex.ofReal_mul, Complex.sub_re,
      hC_eq, (cos_ofReal_add_I_mul_parts _ _).1]
  have hζk_im : ∀ k : Fin n, (ζk k).im = -E + Real.sin (x k) * Real.sinh (y k) := fun k => by
    dsimp only [ζk, x, y, B]
    rw [liftTorusC_isingTorusHomotopy hn1, mul_assoc, ← Complex.ofReal_mul, Complex.sub_im,
      (cos_ofReal_add_I_mul_parts _ _).2]
    linarith
  have hcosh_diff : ∀ k : Fin n, 0 ≤ Real.cosh (y k) - 1 ∧ Real.cosh (y k) - 1 ≤ 8 * (t * δ) ^ 2 := fun k => by
    have h := real_sinh_cosh_unit_bounds (hy_le1 k)
    have hsq : y k ^ 2 ≤ 4 * (t * δ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hy_abs k) 2
      rw [sq_abs] at this; linarith
    exact ⟨h.2.1, h.2.2.1.trans (by linarith)⟩
  have hsinh_bd : ∀ k : Fin n, |Real.sinh (y k)| ≤ 4 * (t * δ) := fun k =>
    (real_sinh_cosh_unit_bounds (hy_le1 k)).1.trans (by linarith [hy_abs k])
  have hζk_im_abs : ∀ k : Fin n, |(ζk k).im| ≤ E + 4 * (t * δ) := fun k => by
    rw [hζk_im k]
    have h1 : |Real.sin (x k)| * |Real.sinh (y k)| ≤ 4 * (t * δ) := by
      calc |Real.sin (x k)| * |Real.sinh (y k)|
          ≤ 1 * (4 * (t * δ)) := mul_le_mul (Real.abs_sin_le_one _) (hsinh_bd k) (abs_nonneg _) zero_le_one
        _ = 4 * (t * δ) := one_mul _
    calc |-E + Real.sin (x k) * Real.sinh (y k)|
        ≤ |-E| + |Real.sin (x k) * Real.sinh (y k)| := abs_add_le _ _
      _ = E + |Real.sin (x k)| * |Real.sinh (y k)| := by rw [abs_neg, abs_of_nonneg hE_nn, abs_mul]
      _ ≤ E + 4 * (t * δ) := by linarith
  have hterm : ∀ k : Fin n, ζk k ∈ isingSlitDomain ∧
      (E / 2) - (t * δ) * (Real.sin (x k) * B k / Real.sqrt (1 - (C₀ - Real.cos (x k)) ^ 2)) -
        (3 * c_cheb / (8 * (n : ℝ))) * (t * δ) ≤ (isingGamma (ζk k)).re := by
    intro k
    have hre_le : (ζk k).re ≤ 1 - η / 2 := by
      rw [hζk_re k]
      have hcos_diff : |Real.cos (x k) * (Real.cosh (y k) - 1)| ≤ η / 4 := by
        rw [abs_mul, abs_of_nonneg (hcosh_diff k).1]
        exact (mul_le_mul (Real.abs_cos_le_one _) (hcosh_le_η k) (hcosh_diff k).1 zero_le_one).trans (by linarith)
      have hrew : C - Real.cos (x k) * Real.cosh (y k) =
          (C - C₀) + (1 + q - Real.cos (x k)) - Real.cos (x k) * (Real.cosh (y k) - 1) := by
        rw [hC0_q]; ring
      rw [hrew]; linarith [(abs_le.mp hC_le_η4).2, (abs_le.mp hcos_diff).1, hcos_ge k]
    have hre_mem : (ζk k).re ∈ Icc a_int (1 - η / 2) := ⟨hζ_re_aint k, hre_le⟩
    have hx0_mem : C₀ - Real.cos (x k) ∈ Icc a_int (1 - η / 2) :=
      ⟨by rw [ha_int_eq]; linarith [Real.cos_le_one (x k), hq_lo, hC0_q],
        by linarith [hcos_ge k, hC0_q, hη_pos]⟩
    have him_le1 : |(ζk k).im| ≤ 1 := by
      calc |(ζk k).im| ≤ E + 4 * (t * δ) := hζk_im_abs k
        _ ≤ 1 / 2 + 1 / 2 := by linarith [hE_le_half, htδ_le_δ, h4δ_le_half]
        _ = 1 := by norm_num
    have hvt := hvt2 (ζk k).re hre_mem (ζk k).im him_le1
    rw [Complex.re_add_im] at hvt
    refine ⟨hvt.1, ?_⟩
    have htayl : -(ζk k).im / Real.sqrt (1 - (ζk k).re ^ 2) - M2_2 * (ζk k).im ^ 2 ≤
        (isingGamma (ζk k)).re := by
      rw [neg_div]; linarith [(abs_le.mp hvt.2).1]
    have him_sq : (ζk k).im ^ 2 ≤ 2 * E ^ 2 + 32 * (t * δ) ^ 2 := by
      have h1 : |(ζk k).im| ^ 2 ≤ (E + 4 * (t * δ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hζk_im_abs k) 2
      rw [sq_abs] at h1; nlinarith [sq_nonneg (E - 4 * (t * δ))]
    have hM2_E : 2 * M2_2 * E ^ 2 ≤ E / 2 := by
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M2_2 + 1)).mp hE_le_M2
      nlinarith [hE_nn]
    have hM2_tδ : 32 * M2_2 * (t * δ) ^ 2 ≤ (c_cheb / (8 * (n : ℝ))) * (t * δ) := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * (n : ℝ) * M2_2 + 1)).mp hδ_le_c2
      have h2 : 32 * M2_2 * δ ≤ c_cheb / (8 * (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ))]; nlinarith [hδ_pos]
      nlinarith [mul_le_mul_of_nonneg_right h2 htδ_nn,
        mul_le_mul_of_nonneg_left htδ_le_δ (mul_nonneg (by positivity : (0 : ℝ) ≤ 32 * M2_2) htδ_nn)]
    have hM2_tot : M2_2 * (ζk k).im ^ 2 ≤ E / 2 + (c_cheb / (8 * (n : ℝ))) * (t * δ) := by nlinarith
    have hsq_re_pos : 0 < Real.sqrt (1 - (ζk k).re ^ 2) :=
      lt_of_lt_of_le hm_sqrt_pos (hsqrt_lb _ hre_mem)
    have hsq_re_le1 : Real.sqrt (1 - (ζk k).re ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - (ζk k).re ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
    have hE_term : E ≤ E / Real.sqrt (1 - (ζk k).re ^ 2) :=
      (le_div_iff₀ hsq_re_pos).mpr (mul_le_of_le_one_right hE_nn hsq_re_le1)
    set s_k : ℝ := Real.sin (x k) * Real.sinh (y k)
    set s0_k : ℝ := (t * δ) * (Real.sin (x k) * B k)
    have hs_diff : |s_k - s0_k| ≤ 8 * (t * δ) ^ 2 := by
      have hrew : s_k - s0_k = Real.sin (x k) * (Real.sinh (y k) - y k) := by dsimp [s_k, s0_k, y]; ring
      rw [hrew, abs_mul]
      have h1 := (real_sinh_cosh_unit_bounds (hy_le1 k)).2.2.2
      have h2 : y k ^ 2 ≤ 4 * (t * δ) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hy_abs k) 2
        rw [sq_abs] at this; linarith
      calc |Real.sin (x k)| * |Real.sinh (y k) - y k|
          ≤ 1 * (2 * y k ^ 2) := mul_le_mul (Real.abs_sin_le_one _) h1 (abs_nonneg _) zero_le_one
        _ ≤ 8 * (t * δ) ^ 2 := by linarith
    have herr1 : |(s0_k - s_k) / Real.sqrt (1 - (ζk k).re ^ 2)| ≤
        (c_cheb / (8 * (n : ℝ))) * (t * δ) := by
      rw [abs_div, abs_sub_comm, abs_of_pos hsq_re_pos]
      have h1 : 8 * (t * δ) ^ 2 / Real.sqrt (1 - (ζk k).re ^ 2) ≤ (8 * δ / m_sqrt) * (t * δ) := by
        have hdiv : 8 * (t * δ) ^ 2 / Real.sqrt (1 - (ζk k).re ^ 2) ≤ 8 * (t * δ) ^ 2 / m_sqrt :=
          div_le_div_of_nonneg_left (by positivity) hm_sqrt_pos (hsqrt_lb _ hre_mem)
        refine hdiv.trans ?_
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm_sqrt_pos]
        nlinarith [htδ_le_δ, htδ_nn]
      have h2 : 8 * δ / m_sqrt ≤ c_cheb / (8 * (n : ℝ)) := by
        have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (n : ℝ) + 1)).mp hδ_le_c1
        rw [div_le_div_iff₀ hm_sqrt_pos (by positivity : (0 : ℝ) < 8 * (n : ℝ))]; nlinarith [hδ_pos]
      exact ((div_le_div_of_nonneg_right hs_diff hsq_re_pos.le).trans h1).trans
        (mul_le_mul_of_nonneg_right h2 htδ_nn)
    have herr2 : |s0_k * (1 / Real.sqrt (1 - (C₀ - Real.cos (x k)) ^ 2) -
        1 / Real.sqrt (1 - (ζk k).re ^ 2))| ≤ (c_cheb / (8 * (n : ℝ))) * (t * δ) := by
      rw [abs_mul]
      have hs0_bd : |s0_k| ≤ 2 * (t * δ) := by
        dsimp only [s0_k]; rw [abs_mul, abs_of_nonneg htδ_nn, abs_mul]
        calc (t * δ) * (|Real.sin (x k)| * |B k|)
            ≤ (t * δ) * (1 * 2) := mul_le_mul_of_nonneg_left
              (mul_le_mul (Real.abs_sin_le_one _) (hB_le2 k) (abs_nonneg _) zero_le_one) htδ_nn
          _ = 2 * (t * δ) := by ring
      have hre_diff : |(C₀ - Real.cos (x k)) - (ζk k).re| ≤ r_C + 8 * (t * δ) ^ 2 := by
        rw [hζk_re k]
        have hrew : C₀ - Real.cos (x k) - (C - Real.cos (x k) * Real.cosh (y k)) =
            (C₀ - C) + Real.cos (x k) * (Real.cosh (y k) - 1) := by ring
        rw [hrew]
        calc |(C₀ - C) + Real.cos (x k) * (Real.cosh (y k) - 1)|
            ≤ |C₀ - C| + |Real.cos (x k) * (Real.cosh (y k) - 1)| := abs_add_le _ _
          _ ≤ r_C + 8 * (t * δ) ^ 2 := by
              rw [abs_sub_comm, abs_mul, abs_of_nonneg (hcosh_diff k).1]
              have h1 : |Real.cos (x k)| * (Real.cosh (y k) - 1) ≤ 1 * (8 * (t * δ) ^ 2) :=
                mul_le_mul (Real.abs_cos_le_one _) (hcosh_diff k).2 (hcosh_diff k).1 zero_le_one
              linarith
      have hlip := (hL_inv _ hx0_mem _ hre_mem).trans
        (mul_le_mul_of_nonneg_left hre_diff hL_inv_pos.le)
      have hL_rC : 2 * L_inv * r_C ≤ c_cheb / (16 * (n : ℝ)) := by
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (n : ℝ) * L_inv + 1)).mp hrC_le_c
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (n : ℝ))]; nlinarith [hrC_pos]
      have hL_δ : 16 * L_inv * (t * δ) ^ 2 ≤ c_cheb / (16 * (n : ℝ)) := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (n : ℝ) * L_inv + 1)).mp hδ_le_c3
        have hsq_le : (t * δ) ^ 2 ≤ δ / 4 := by nlinarith [htδ_le_δ, h4δ_le_half, htδ_nn]
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (n : ℝ))]; nlinarith [hδ_pos, hL_inv_pos]
      calc |s0_k| * |1 / Real.sqrt (1 - (C₀ - Real.cos (x k)) ^ 2) - 1 / Real.sqrt (1 - (ζk k).re ^ 2)|
          ≤ (2 * (t * δ)) * (L_inv * (r_C + 8 * (t * δ) ^ 2)) :=
            mul_le_mul hs0_bd hlip (abs_nonneg _) (by positivity)
        _ = (2 * L_inv * r_C + 16 * L_inv * (t * δ) ^ 2) * (t * δ) := by ring
        _ ≤ (c_cheb / (16 * (n : ℝ)) + c_cheb / (16 * (n : ℝ))) * (t * δ) :=
            mul_le_mul_of_nonneg_right (add_le_add hL_rC hL_δ) htδ_nn
        _ = (c_cheb / (8 * (n : ℝ))) * (t * δ) := by ring
    have hdecomp : -(ζk k).im / Real.sqrt (1 - (ζk k).re ^ 2) =
        E / Real.sqrt (1 - (ζk k).re ^ 2) -
          (t * δ) * (Real.sin (x k) * B k / Real.sqrt (1 - (C₀ - Real.cos (x k)) ^ 2)) +
          (s0_k - s_k) / Real.sqrt (1 - (ζk k).re ^ 2) +
          s0_k * (1 / Real.sqrt (1 - (C₀ - Real.cos (x k)) ^ 2) -
            1 / Real.sqrt (1 - (ζk k).re ^ 2)) := by
      rw [hζk_im k]; dsimp only [s_k, s0_k]; ring
    rw [hdecomp] at htayl
    have h3 : 3 * c_cheb / (8 * (n : ℝ)) * (t * δ) =
        c_cheb / (8 * (n : ℝ)) * (t * δ) + c_cheb / (8 * (n : ℝ)) * (t * δ) +
          c_cheb / (8 * (n : ℝ)) * (t * δ) := by ring
    linarith [htayl, hM2_tot, hE_term, (abs_le.mp herr1).1, (abs_le.mp herr2).1, h3]
  refine ⟨fun k => (hterm k).1, sinh_ne_zero_of_re_pos ?_⟩
  rw [Complex.div_ofNat_re, Complex.re_sum]
  refine half_pos ?_
  simp only [isingDisp]
  change 0 < ∑ k : Fin n, (isingGamma (ζk k)).re
  have hsum_lb := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hterm k).2
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_lb
  set cov_w : ℝ := -(∑ k : Fin n,
    (Real.sin (x k) / Real.sqrt (1 - (C₀ - Real.cos (x k)) ^ 2)) * B k)
  have hcov_rew : -(∑ k : Fin n, Real.sin (x k) * B k / Real.sqrt (1 - (C₀ - Real.cos (x k)) ^ 2)) =
      cov_w := by
    dsimp only [cov_w]; congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have hsum_simp : (n : ℝ) * (E / 2) -
      (t * δ) * (∑ k : Fin n, Real.sin (x k) * B k / Real.sqrt (1 - (C₀ - Real.cos (x k)) ^ 2)) -
      (n : ℝ) * (3 * c_cheb / (8 * (n : ℝ)) * (t * δ)) =
      (n : ℝ) * E / 2 + (cov_w - 3 * c_cheb / 8) * (t * δ) := by
    have h1 : ∑ k : Fin n, Real.sin (x k) * B k / Real.sqrt (1 - (C₀ - Real.cos (x k)) ^ 2) =
        -cov_w := by linarith [hcov_rew]
    rw [h1]; field_simp [hn_r_pos.ne']; ring
  rw [hsum_simp] at hsum_lb
  have hpos_rhs : 0 < (n : ℝ) * E / 2 + (5 * c_cheb / 8) * (t * δ) := by
    rcases eq_or_lt_of_le hE_nn with rfl | hEp
    · have htδ_p : 0 < t * δ := by linarith
      nlinarith
    · nlinarith
  have : (5 * c_cheb / 8) * (t * δ) ≤ (cov_w - 3 * c_cheb / 8) * (t * δ) :=
    mul_le_mul_of_nonneg_right (by linarith [hcov_w]) htδ_nn
  linarith

/-- Region 4 (Equal-Angle Torsion Tube) helper for `bridge3_lower_sector_homotopy_data`:
constructs the open neighborhood `O_eq ⊇ E_eq` and `r_eq > 0` where slit & non-vanishing `sinh`
hold uniformly for all `s ∈ Metric.ball ζ r_eq`, `t ∈ [0, 1]`, `0 < δ < r_eq`, `w ∈ O_eq`. -/
private lemma bridge3_region4_equal_angle_tube
    {p n : ℕ} (hp : Nat.Prime p) (hn : Odd n) (hnp : n < p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2))
    {c_star : ℝ} (hc_star_pos : 0 < c_star)
    (hgbar_bd : ∀ w ∈ angleCube (n - 1),
      |(∑ k : Fin n, isingAuxG (2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1)
        (liftTorus n w k)) / (n : ℝ)| ≤ 1 - c_star) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
    let q : ℝ := 2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) - 1
    ∃ (O_eq : Set (Fin (n - 1) → ℝ)) (r_eq : ℝ),
      IsOpen O_eq ∧ 0 < r_eq ∧
      (∀ w ∈ angleCube (n - 1),
        (∀ k : Fin n, q ≤ Real.cos (liftTorus n w k)) →
        (∀ i k : Fin n, Real.cos (liftTorus n w i) = Real.cos (liftTorus n w k) ∧
          Real.sin (liftTorus n w i) = Real.sin (liftTorus n w k)) → w ∈ O_eq) ∧
      (∀ s ∈ Metric.ball ζ r_eq, ∀ t ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < r_eq →
        ∀ w ∈ O_eq,
          (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k) ∈ isingSlitDomain) ∧
          Complex.sinh ((∑ k : Fin n,
            isingDisp s (liftTorusC n (isingTorusHomotopy n q t δ w) k)) / 2) ≠ 0) ∧
      IsOpen {p : (ℂ × ℝ) × (Fin (n - 1) → ℝ) | p.1.1 ≠ 0 ∧
        (∀ k : Fin n, p.1.1 + p.1.1⁻¹ -
          Complex.cos (liftTorusC n (isingTorusHomotopy n q 1 p.1.2 p.2) k) ∈ isingSlitDomain) ∧
        Complex.sinh ((∑ k : Fin n,
          isingDisp p.1.1 (liftTorusC n (isingTorusHomotopy n q 1 p.1.2 p.2) k)) / 2) ≠ 0} := by
  intro ζ q
  set α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  set C₀ : ℝ := 2 * Real.cos α
  have hn_pos : 0 < n := by obtain ⟨m, rfl⟩ := hn; omega
  have hn1 : 1 ≤ n := hn_pos
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hcos_lt1 : Real.cos α < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h
  have hq : |q| < 1 := abs_lt.mpr ⟨by dsimp [q, C₀, α]; linarith, by dsimp [q, C₀, α]; linarith⟩
  have hq_lo : -1 < q := (abs_lt.mp hq).1
  have hq_hi : q < 1 := (abs_lt.mp hq).2
  have hζ_eq : ζ = Complex.exp ((α : ℂ) * Complex.I) := by dsimp only [ζ, α]; congr 1; push_cast; ring
  have hζ_ne0 : ζ ≠ 0 := by rw [hζ_eq]; exact Complex.exp_ne_zero _
  have hζ_sum : ζ + ζ⁻¹ = (C₀ : ℂ) := by
    rw [hζ_eq, ← Complex.exp_neg, show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    dsimp [C₀]; push_cast; ring
  have hlift_cont : ∀ k : Fin n, Continuous (fun w : Fin (n - 1) → ℝ => liftTorus n w k) := by
    intro k; unfold liftTorus; split_ifs with h
    · exact continuous_apply (⟨k.val, h⟩ : Fin (n - 1))
    · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
  have hliftC_cont : ∀ k : Fin n, Continuous (fun z : Fin (n - 1) → ℂ => liftTorusC n z k) := by
    intro k; unfold liftTorusC; split_ifs with h
    · exact continuous_apply (⟨k.val, h⟩ : Fin (n - 1))
    · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
  let E_eq : Set (Fin (n - 1) → ℝ) :=
    {w ∈ angleCube (n - 1) |
      (∀ k : Fin n, q ≤ Real.cos (liftTorus n w k)) ∧
      (∀ i k : Fin n, Real.cos (liftTorus n w i) = Real.cos (liftTorus n w k) ∧
        Real.sin (liftTorus n w i) = Real.sin (liftTorus n w k))}
  have hE_eq_comp : IsCompact E_eq := by
    have hcl1 : IsClosed {w : Fin (n - 1) → ℝ | ∀ k : Fin n, q ≤ Real.cos (liftTorus n w k)} := by
      have : {w : Fin (n - 1) → ℝ | ∀ k : Fin n, q ≤ Real.cos (liftTorus n w k)} =
          ⋂ k : Fin n, {w | q ≤ Real.cos (liftTorus n w k)} := by ext w; simp
      rw [this]
      exact isClosed_iInter fun k =>
        isClosed_le continuous_const (Real.continuous_cos.comp (hlift_cont k))
    have hcl2 : IsClosed {w : Fin (n - 1) → ℝ |
        ∀ i k : Fin n, Real.cos (liftTorus n w i) = Real.cos (liftTorus n w k) ∧
          Real.sin (liftTorus n w i) = Real.sin (liftTorus n w k)} := by
      have : {w : Fin (n - 1) → ℝ |
          ∀ i k : Fin n, Real.cos (liftTorus n w i) = Real.cos (liftTorus n w k) ∧
            Real.sin (liftTorus n w i) = Real.sin (liftTorus n w k)} =
          ⋂ i : Fin n, ⋂ k : Fin n,
            ({w | Real.cos (liftTorus n w i) = Real.cos (liftTorus n w k)} ∩
              {w | Real.sin (liftTorus n w i) = Real.sin (liftTorus n w k)}) := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun k =>
        (isClosed_eq (Real.continuous_cos.comp (hlift_cont i))
          (Real.continuous_cos.comp (hlift_cont k))).inter
        (isClosed_eq (Real.continuous_sin.comp (hlift_cont i))
          (Real.continuous_sin.comp (hlift_cont k)))
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right (hcl1.inter hcl2)
  let W_good : Set ((ℂ × ℝ) × (Fin (n - 1) → ℝ)) :=
    {p | p.1.1 ≠ 0 ∧
      (∀ k : Fin n, p.1.1 + p.1.1⁻¹ -
        Complex.cos (liftTorusC n (isingTorusHomotopy n q 1 p.1.2 p.2) k) ∈ isingSlitDomain) ∧
      Complex.sinh ((∑ k : Fin n,
        isingDisp p.1.1 (liftTorusC n (isingTorusHomotopy n q 1 p.1.2 p.2) k)) / 2) ≠ 0}
  have hΦ_joint_cont : Continuous (fun p : (ℂ × ℝ) × (Fin (n - 1) → ℝ) =>
      isingTorusHomotopy n q 1 p.1.2 p.2) := by
    have h_eq : (fun p : (ℂ × ℝ) × (Fin (n - 1) → ℝ) => isingTorusHomotopy n q 1 p.1.2 p.2) =
        fun p => isingTorusHomotopy n q p.1.2 1 p.2 := by
      ext p a; simp [isingTorusHomotopy]
    rw [h_eq]
    exact (isingTorusHomotopy_contDiff hn1 hq 1).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hW_good_open : IsOpen W_good := by
    let S0 : Set ((ℂ × ℝ) × (Fin (n - 1) → ℝ)) := {p | p.1.1 ≠ 0}
    have hS0 : IsOpen S0 := isOpen_ne.preimage (continuous_fst.comp continuous_fst)
    have hσ_cont : ContinuousOn (fun p : (ℂ × ℝ) × (Fin (n - 1) → ℝ) => p.1.1 + p.1.1⁻¹) S0 :=
      (continuous_fst.comp continuous_fst).continuousOn.add
        ((continuous_fst.comp continuous_fst).continuousOn.inv₀ fun _ hp => hp)
    let S1 : Set ((ℂ × ℝ) × (Fin (n - 1) → ℝ)) :=
      S0 ∩ {p | ∀ k : Fin n, p.1.1 + p.1.1⁻¹ -
        Complex.cos (liftTorusC n (isingTorusHomotopy n q 1 p.1.2 p.2) k) ∈ isingSlitDomain}
    have hS1 : IsOpen S1 := by
      have heq : S1 = ⋂ k : Fin n, (S0 ∩ (fun p : (ℂ × ℝ) × (Fin (n - 1) → ℝ) =>
          p.1.1 + p.1.1⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q 1 p.1.2 p.2) k)) ⁻¹'
          isingSlitDomain) := by
        ext p; simp [S1]
        constructor
        · rintro ⟨h0, hk⟩ k; exact ⟨h0, hk k⟩
        · intro h; exact ⟨(h ⟨0, hn_pos⟩).1, fun k => (h k).2⟩
      rw [heq]
      exact isOpen_iInter_of_finite fun k =>
        (hσ_cont.sub (Complex.continuous_cos.comp ((hliftC_cont k).comp hΦ_joint_cont)).continuousOn).isOpen_inter_preimage
          hS0 isingSlitDomain_isOpen
    have hsinh_cont : ContinuousOn (fun p : (ℂ × ℝ) × (Fin (n - 1) → ℝ) =>
        Complex.sinh ((∑ k : Fin n,
          isingDisp p.1.1 (liftTorusC n (isingTorusHomotopy n q 1 p.1.2 p.2) k)) / 2)) S1 :=
      Complex.continuous_sinh.comp_continuousOn
        ((continuousOn_finsetSum _ fun k _ =>
          differentiableOn_isingGamma.continuousOn.comp
            ((hσ_cont.mono fun _ (hp : _ ∈ S1) => hp.1).sub
              (Complex.continuous_cos.comp ((hliftC_cont k).comp hΦ_joint_cont)).continuousOn)
            fun p (hp : p ∈ S1) => hp.2 k).div_const (2 : ℂ))
    have hW_eq : W_good = S1 ∩ (fun p : (ℂ × ℝ) × (Fin (n - 1) → ℝ) =>
        Complex.sinh ((∑ k : Fin n,
          isingDisp p.1.1 (liftTorusC n (isingTorusHomotopy n q 1 p.1.2 p.2) k)) / 2)) ⁻¹' {z | z ≠ 0} := by
      ext p; simp [W_good, S1, S0, and_assoc]
    rw [hW_eq]
    exact hsinh_cont.isOpen_inter_preimage hS1 isOpen_ne
  have hE_eq_in_W : ∀ w ∈ E_eq, ((ζ, (0 : ℝ)), w) ∈ W_good := by
    intro w hw
    have hw_cube : w ∈ angleCube (n - 1) := hw.1
    have hcos_ge : ∀ k : Fin n, q ≤ Real.cos (liftTorus n w k) := hw.2.1
    have hall_cs : ∀ i k : Fin n, Real.cos (liftTorus n w i) = Real.cos (liftTorus n w k) ∧
        Real.sin (liftTorus n w i) = Real.sin (liftTorus n w k) := hw.2.2
    have hΦ0 : ∀ k : Fin n, liftTorusC n (isingTorusHomotopy n q 1 0 w) k = (liftTorus n w k : ℂ) := by
      intro k; rw [liftTorusC_isingTorusHomotopy hn1]; simp
    have hcos_gt : ∀ k : Fin n, q < Real.cos (liftTorus n w k) := by
      intro k
      refine lt_of_le_of_ne (hcos_ge k) fun heq => ?_
      have hg_all : ∀ i : Fin n, isingAuxG q (liftTorus n w i) = isingAuxG q (liftTorus n w k) := by
        intro i; unfold isingAuxG; rw [(hall_cs i k).1, (hall_cs i k).2]
      have hg_sq1 : isingAuxG q (liftTorus n w k) ^ 2 = 1 := by
        have h1q : 0 < 1 - q ^ 2 := by nlinarith [hq_lo, hq_hi]
        have hden : 0 < 1 - q * Real.cos (liftTorus n w k) := one_sub_q_cos_pos hq _
        unfold isingAuxG; rw [div_pow, mul_pow, Real.sq_sqrt h1q.le]
        have hsc : Real.sin (liftTorus n w k) ^ 2 = 1 - Real.cos (liftTorus n w k) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (liftTorus n w k)]
        rw [hsc, ← heq]; field_simp [hden.ne']
      have habs1 : |isingAuxG q (liftTorus n w k)| = 1 := by
        have : |isingAuxG q (liftTorus n w k)| ^ 2 = 1 := by rw [sq_abs, hg_sq1]
        nlinarith [abs_nonneg (isingAuxG q (liftTorus n w k))]
      have hmean : |(∑ i : Fin n, isingAuxG q (liftTorus n w i)) / (n : ℝ)| = 1 := by
        simp_rw [hg_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hn_r_pos.ne']
        exact habs1
      linarith [hgbar_bd w hw_cube]
    have hslit : ∀ k : Fin n, ζ + ζ⁻¹ -
        Complex.cos (liftTorusC n (isingTorusHomotopy n q 1 0 w) k) ∈ isingSlitDomain := by
      intro k
      rw [hΦ0 k, hζ_sum, ← Complex.ofReal_cos, ← Complex.ofReal_sub]
      exact mem_isingSlitDomain_of_re_gt_neg_one
        (by rw [Complex.ofReal_re]; linarith [Real.cos_le_one (liftTorus n w k), hq_lo])
        (Or.inr (by rw [Complex.ofReal_re]; linarith [hcos_gt k]))
    refine ⟨hζ_ne0, hslit, ?_⟩
    set k₀ : Fin n := ⟨0, hn_pos⟩
    set x₀ : ℝ := liftTorus n w k₀
    set φ : ℝ := Real.arccos (C₀ - Real.cos x₀)
    have harg_Ioo : ∀ k : Fin n, -1 < C₀ - Real.cos (liftTorus n w k) ∧
        C₀ - Real.cos (liftTorus n w k) < 1 := fun k =>
      ⟨by linarith [Real.cos_le_one (liftTorus n w k), hq_lo], by linarith [hcos_gt k]⟩
    have hdisp_eq : ∀ k : Fin n,
        isingDisp ζ (liftTorusC n (isingTorusHomotopy n q 1 0 w) k) = -Complex.I * (φ : ℂ) := by
      intro k; unfold isingDisp
      rw [hΦ0 k, hζ_sum, ← Complex.ofReal_cos, ← Complex.ofReal_sub,
        isingGamma_of_real_Ioo (harg_Ioo k).1 (harg_Ioo k).2, (hall_cs k k₀).1]
    have hsum_eq : (∑ k : Fin n, isingDisp ζ (liftTorusC n (isingTorusHomotopy n q 1 0 w) k)) / 2 =
        -(((n : ℝ) * φ / 2 : ℝ) : ℂ) * Complex.I := by
      simp_rw [hdisp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum_eq, neg_mul, Complex.sinh_neg, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    intro hzero
    have hsin0 : Real.sin ((n : ℝ) * φ / 2) = 0 := by
      have h1 : ((Real.sin ((n : ℝ) * φ / 2) : ℝ) : ℂ) * Complex.I = 0 := neg_eq_zero.mp hzero
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right Complex.I_ne_zero)
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨m, hm⟩ := hsin0
    have hφ_eq : φ = 2 * Real.pi * (m : ℝ) / (n : ℝ) := by
      rw [eq_div_iff hn_r_pos.ne']; linarith
    have hex_shift : ∀ k : Fin n, ∃ r : ℤ, liftTorus n w k = x₀ + 2 * Real.pi * (r : ℝ) := by
      intro k
      have hcos_eq : Real.cos (liftTorus n w k) = Real.cos x₀ := (hall_cs k k₀).1
      have hsin_eq : Real.sin (liftTorus n w k) = Real.sin x₀ := (hall_cs k k₀).2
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
        Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) =
        2 * Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) := by
      rw [← hx0_eq, ← hφ_eq]
      dsimp only [φ]
      rw [Real.cos_arccos (harg_Ioo k₀).1.le (harg_Ioo k₀).2.le]
      dsimp only [C₀, α]; ring
    exact no_all_equal_stationary_pole_lt_prime hp hn hnp j hj K m hcoll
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
  have hΦ_eq : isingTorusHomotopy n q t δ w = isingTorusHomotopy n q 1 (t * δ) w := by
    ext a; simp [isingTorusHomotopy]
  rw [hΦ_eq]
  exact ⟨hmem.2.1, hmem.2.2⟩

/-- Step 4 (Region 3 Compactness) helper: uniform Chebyshev velocity covariance lower bound
`c_cheb > 0` on `K_int = (angleCube (n - 1) \ O_eq) ∩ {w | ∀ k, q + η ≤ cos (liftTorus n w k)}`. -/
private lemma bridge3_chebyshev_lower_bound
    {n : ℕ} (hn_pos : 0 < n) {C₀ q η : ℝ} (hC0_pos : 0 < C₀) (hC0_lt2 : C₀ < 2)
    (hC0_q : q = C₀ - 1) (hq : |q| < 1) (hη_pos : 0 < η)
    {O_eq : Set (Fin (n - 1) → ℝ)} (hO_eq_open : IsOpen O_eq)
    (hE_eq_sub : ∀ w ∈ angleCube (n - 1),
      (∀ k : Fin n, q ≤ Real.cos (liftTorus n w k)) →
      (∀ i k : Fin n, Real.cos (liftTorus n w i) = Real.cos (liftTorus n w k) ∧
        Real.sin (liftTorus n w i) = Real.sin (liftTorus n w k)) → w ∈ O_eq) :
    ∃ c_cheb > 0, ∀ w ∈ angleCube (n - 1), w ∉ O_eq →
      (∀ k : Fin n, q + η ≤ Real.cos (liftTorus n w k)) →
      c_cheb ≤ -(∑ k : Fin n,
        (Real.sin (liftTorus n w k) / Real.sqrt (1 - (C₀ - Real.cos (liftTorus n w k)) ^ 2)) *
          torusDisplacementB n (isingAuxG q) (liftTorus n w) k) := by
  have hq_lo : -1 < q := (abs_lt.mp hq).1
  have hlift_cont : ∀ k : Fin n, Continuous (fun w : Fin (n - 1) → ℝ => liftTorus n w k) := by
    intro k; unfold liftTorus; split_ifs with h
    · exact continuous_apply (⟨k.val, h⟩ : Fin (n - 1))
    · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
  let K_int : Set (Fin (n - 1) → ℝ) :=
    (angleCube (n - 1) \ O_eq) ∩ {w | ∀ k : Fin n, q + η ≤ Real.cos (liftTorus n w k)}
  have hK_int_comp : IsCompact K_int := by
    have hcl : IsClosed {w : Fin (n - 1) → ℝ | ∀ k : Fin n, q + η ≤ Real.cos (liftTorus n w k)} := by
      have : {w : Fin (n - 1) → ℝ | ∀ k : Fin n, q + η ≤ Real.cos (liftTorus n w k)} =
          ⋂ k : Fin n, {w | q + η ≤ Real.cos (liftTorus n w k)} := by ext w; simp
      rw [this]
      exact isClosed_iInter fun k =>
        isClosed_le continuous_const (Real.continuous_cos.comp (hlift_cont k))
    exact ((isCompact_univ_pi fun _ => isCompact_Icc).diff hO_eq_open).inter_right hcl
  let cov : (Fin (n - 1) → ℝ) → ℝ := fun w =>
    -(∑ k : Fin n,
      (Real.sin (liftTorus n w k) / Real.sqrt (1 - (C₀ - Real.cos (liftTorus n w k)) ^ 2)) *
        torusDisplacementB n (isingAuxG q) (liftTorus n w) k)
  have hcov_pos : ∀ w ∈ K_int, 0 < cov w := by
    intro w hw
    have hw_cube : w ∈ angleCube (n - 1) := hw.1.1
    have hw_notO : w ∉ O_eq := hw.1.2
    have hcos_ge : ∀ k : Fin n, q + η ≤ Real.cos (liftTorus n w k) := hw.2
    let x' : Fin n → ℝ := fun k =>
      liftTorus n w k - 2 * Real.pi * (⌊(liftTorus n w k + Real.pi) / (2 * Real.pi)⌋ : ℝ)
    have hx'_props := fun k => principalAngle_props hq (liftTorus n w k)
    have hx'_mem : ∀ k : Fin n, x' k ∈ Ioo (-Real.arccos (C₀ - 1)) (Real.arccos (C₀ - 1)) :=
      fun k => by rw [← hC0_q]; exact (hx'_props k).2.2.2.2 (by linarith [hcos_ge k])
    have hx'_not_eq : ¬ ∀ i k : Fin n, x' i = x' k := by
      intro hall
      apply hw_notO
      refine hE_eq_sub w hw_cube (fun k => by linarith [hcos_ge k]) (fun i k => ?_)
      have hci : Real.cos (x' i) = Real.cos (x' k) := by rw [hall i k]
      have hsi : Real.sin (x' i) = Real.sin (x' k) := by rw [hall i k]
      exact ⟨by rw [← (hx'_props i).2.1, ← (hx'_props k).2.1]; exact hci,
        by rw [← (hx'_props i).2.2.1, ← (hx'_props k).2.2.1]; exact hsi⟩
    have hcov_eq : cov w = -(∑ k : Fin n,
        (Real.sin (x' k) / Real.sin (dispersionPhase C₀ (x' k))) *
          torusDisplacementB n (isingAuxG q) x' k) := by
      dsimp only [cov]; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hx'_props k).2.2.1, dispersionPhase, Real.sin_arccos, (hx'_props k).2.1]
      congr 1
      unfold torusDisplacementB
      rw [(hx'_props k).2.2.2.1]
      congr 2
      exact Finset.sum_congr rfl fun i _ => ((hx'_props i).2.2.2.1).symm
    rw [hcov_eq]
    have hq' : |C₀ - 1| < 1 := by rwa [← hC0_q]
    have hcov_pos' := chebyshev_velocity_covariance_pos_of_not_all_eq hn_pos
      (dispVelocity_strictMonoOn hC0_pos hC0_lt2) (isingAuxG_strictMonoOn hq') hx'_mem hx'_not_eq
    simpa [hC0_q] using hcov_pos'
  by_cases hne : K_int.Nonempty
  · have hcov_cont : ContinuousOn cov K_int := by
      refine ContinuousOn.neg (continuousOn_finsetSum _ fun k _ => ContinuousOn.mul ?_ ?_)
      · refine (Real.continuous_sin.comp (hlift_cont k)).continuousOn.div ?_ fun w hw => ?_
        · exact Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.sub ((continuousOn_const.sub
              (Real.continuous_cos.comp (hlift_cont k)).continuousOn).pow 2))
        · have h1 : -1 < C₀ - Real.cos (liftTorus n w k) := by
            linarith [Real.cos_le_one (liftTorus n w k), hq_lo, hC0_q]
          have h2 : C₀ - Real.cos (liftTorus n w k) < 1 := by linarith [hw.2 k, hC0_q]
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

/-- Reusable Regions 1–3 master bound outside ANY open set `O_eq` covering all equal-angle
interior points: constructs explicit `0 < δ < δ_max`, `r_C > 0`, `r_E > 0` such that slit and
collective-pole-free bounds hold for ALL `w ∈ angleCube (n - 1) \ O_eq` whenever
`t ∈ [0, 1]`, `|(s + s⁻¹).re - C₀| ≤ r_C`, `0 ≤ -(s + s⁻¹).im ≤ r_E`, and `0 < -(s + s⁻¹).im + t * δ`. -/
public lemma bridge3_regions123_outside
    {n : ℕ} (hn1 : 1 ≤ n) {C₀ q c_star δ_max : ℝ}
    (hC0_pos : 0 < C₀) (hC0_lt2 : C₀ < 2) (hC0_q : q = C₀ - 1) (hq : |q| < 1)
    (hc_star_pos : 0 < c_star) (hc_star_le1 : c_star ≤ 1) (hδ_max_pos : 0 < δ_max)
    (hgbar_bd : ∀ w ∈ angleCube (n - 1),
      |(∑ k : Fin n, isingAuxG q (liftTorus n w k)) / (n : ℝ)| ≤ 1 - c_star)
    {O_eq : Set (Fin (n - 1) → ℝ)} (hO_eq_open : IsOpen O_eq)
    (hE_eq_sub : ∀ w ∈ angleCube (n - 1),
      (∀ k : Fin n, q ≤ Real.cos (liftTorus n w k)) →
      (∀ i k : Fin n, Real.cos (liftTorus n w i) = Real.cos (liftTorus n w k) ∧
        Real.sin (liftTorus n w i) = Real.sin (liftTorus n w k)) → w ∈ O_eq) :
    ∃ (δ r_C r_E : ℝ), 0 < δ ∧ δ < δ_max ∧ 0 < r_C ∧ 0 < r_E ∧
      ∀ s : ℂ, ∀ t ∈ Icc (0 : ℝ) 1,
        |(s + s⁻¹).re - C₀| ≤ r_C →
        0 ≤ -(s + s⁻¹).im → -(s + s⁻¹).im ≤ r_E →
        0 < -(s + s⁻¹).im + t * δ →
        ∀ w ∈ angleCube (n - 1), w ∉ O_eq →
          (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k) ∈ isingSlitDomain) ∧
          Complex.sinh ((∑ k : Fin n,
            isingDisp s (liftTorusC n (isingTorusHomotopy n q t δ w) k)) / 2) ≠ 0 := by
  have hn_pos : 0 < n := hn1
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hq_lo : -1 < q := (abs_lt.mp hq).1
  have hq_hi : q < 1 := (abs_lt.mp hq).2
  have hB_abs_le2 : ∀ w : Fin (n - 1) → ℝ, ∀ k : Fin n,
      |torusDisplacementB n (isingAuxG q) (liftTorus n w) k| ≤ 2 := by
    intro w k; unfold torusDisplacementB
    have hmean : |(∑ i : Fin n, isingAuxG q (liftTorus n w i)) / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn_r_pos, div_le_one hn_r_pos]
      calc |∑ i : Fin n, isingAuxG q (liftTorus n w i)|
          ≤ ∑ i : Fin n, |isingAuxG q (liftTorus n w i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => isingAuxG_abs_le_one hq _
        _ = (n : ℝ) := by simp
    calc |(∑ i : Fin n, isingAuxG q (liftTorus n w i)) / (n : ℝ) - isingAuxG q (liftTorus n w k)|
        ≤ |(∑ i : Fin n, isingAuxG q (liftTorus n w i)) / (n : ℝ)| +
            |isingAuxG q (liftTorus n w k)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hmean (isingAuxG_abs_le_one hq _)
      _ = 2 := by norm_num
  obtain ⟨c₁, hc1_eq, hc1_pos, η₁, hη1_pos, hη1_band, hη1_q, a_int, ha_int_eq, ha_int_gt, ha_int_le1⟩ :
      ∃ c₁ : ℝ, c₁ = (1 - |q|) * c_star / 4 ∧ 0 < c₁ ∧
      ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ (1 - |q|) * Real.sqrt (c_star / 2) ∧ η₁ ≤ (1 - q) / 4 ∧
      ∃ a_int : ℝ, a_int = (q - 1) / 2 ∧ -1 < a_int ∧ a_int ≤ 1 - η₁ / 2 := by
    have h1q_pos : 0 < 1 - |q| := by linarith
    refine ⟨(1 - |q|) * c_star / 4, rfl, by positivity,
      min ((1 - |q|) * Real.sqrt (c_star / 2)) (min ((1 - q) / 4) (1 / 32)),
      lt_min (mul_pos h1q_pos (Real.sqrt_pos.mpr (by linarith)))
        (lt_min (by linarith) (by norm_num)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (q - 1) / 2, rfl, by linarith, ?_⟩
    have hη_le : min ((1 - |q|) * Real.sqrt (c_star / 2)) (min ((1 - q) / 4) (1 / 32)) ≤ (1 - q) / 4 :=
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
    have hη_v_pos : 0 < η_val := lt_min (half_pos hη1_pos) (lt_min (by norm_num) (by positivity))
    have hden1 : 0 < 8 * (4 * (n : ℝ) * M1_1 + 1) := by positivity
    have hden2 : 0 < 8 * Real.sqrt (2 * η_val) := by positivity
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
    bridge3_chebyshev_lower_bound hn_pos hC0_pos hC0_lt2 hC0_q hq hη_pos hO_eq_open hE_eq_sub
  obtain ⟨δ, hδ_pos, hδ_lt_max, h4δ_le_half, h2δ_le_half, hδ_le_η16, hδ_le_C0, hδ_le_1q,
      hδ_le_log, hδ_le_c1, hδ_le_c2, hδ_le_c3⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < δ_max ∧ 4 * δ ≤ 1 / 2 ∧ 2 * δ ≤ 1 / 2 ∧ δ ≤ η / 16 ∧
        δ ≤ C₀ / 32 ∧ δ ≤ (1 + q) / 32 ∧
        δ ≤ Real.log (1 + η / 2) / (8 * (n : ℝ) * M1_2 + 1) ∧
        δ ≤ c_cheb * m_sqrt / (64 * (n : ℝ) + 1) ∧
        δ ≤ c_cheb / (256 * (n : ℝ) * M2_2 + 1) ∧
        δ ≤ c_cheb / (64 * (n : ℝ) * L_inv + 1) := by
    let b1 : ℝ := min (δ_max / 2) (min (1 / 8) (min (η / 16) (min (C₀ / 32) ((1 + q) / 32))))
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
      ∃ r_C : ℝ, 0 < r_C ∧ r_C ≤ C₀ / 4 ∧ r_C ≤ η / 4 ∧ r_C ≤ (1 + q) / 4 ∧
        r_C ≤ c_cheb / (32 * (n : ℝ) * L_inv + 1) :=
    ⟨min (C₀ / 4) (min (η / 4) (min ((1 + q) / 4) (c_cheb / (32 * (n : ℝ) * L_inv + 1)))),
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
  set C : ℝ := (s + s⁻¹).re
  set E : ℝ := -(s + s⁻¹).im
  have hC_sub_C0 : |C - C₀| ≤ r_C := hC_close
  have htδ_nn : 0 ≤ t * δ := mul_nonneg ht.1 hδ_pos.le
  have htδ_le_δ : t * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le ht.2
  let x : Fin n → ℝ := fun k => liftTorus n w k
  let B : Fin n → ℝ := fun k => torusDisplacementB n (isingAuxG q) x k
  let y : Fin n → ℝ := fun k => t * δ * B k
  let ζk : Fin n → ℂ := fun k => s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k)
  have hy_abs : ∀ k : Fin n, |y k| ≤ 2 * (t * δ) := fun k => by
    dsimp only [y]
    rw [abs_mul, abs_of_nonneg htδ_nn]
    linarith [mul_le_mul_of_nonneg_left (hB_abs_le2 w k) htδ_nn]
  have hy_le1 : ∀ k : Fin n, |y k| ≤ 1 := fun k => by linarith only [hy_abs k, htδ_le_δ, h2δ_le_half]
  have hζk_re : ∀ k : Fin n, (ζk k).re = C - Real.cos (x k) * Real.cosh (y k) := by
    intro k; dsimp only [ζk, C, x, y, B]
    rw [liftTorusC_isingTorusHomotopy hn1, mul_assoc, ← Complex.ofReal_mul, Complex.sub_re,
      (cos_ofReal_add_I_mul_parts _ _).1]
  have hcosh_diff : ∀ k : Fin n, 0 ≤ Real.cosh (y k) - 1 ∧ Real.cosh (y k) - 1 ≤ 8 * (t * δ) ^ 2 := by
    intro k
    have h := real_sinh_cosh_unit_bounds (hy_le1 k)
    have hsq : y k ^ 2 ≤ 4 * (t * δ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hy_abs k) 2
      rw [sq_abs] at this; linarith only [this]
    exact ⟨h.2.1, h.2.2.1.trans (by linarith only [hsq])⟩
  have hsq_8 : 8 * (t * δ) ^ 2 ≤ 2 * δ := by
    have h1 : (t * δ) ^ 2 ≤ δ * (1 / 4) := by nlinarith only [htδ_nn, htδ_le_δ, h2δ_le_half]
    linarith only [h1]
  have hcosh_le_q : ∀ k : Fin n, Real.cosh (y k) - 1 ≤ (1 + q) / 4 := fun k =>
    (hcosh_diff k).2.trans (by linarith only [hsq_8, hδ_le_1q, hq_lo])
  have hcosh_le_η : ∀ k : Fin n, Real.cosh (y k) - 1 ≤ η / 4 := fun k =>
    (hcosh_diff k).2.trans (by linarith only [hsq_8, hδ_le_η16, hη_pos])
  have hcosh_le_C0 : ∀ k : Fin n, Real.cosh (y k) - 1 ≤ C₀ / 4 := fun k =>
    (hcosh_diff k).2.trans (by linarith only [hsq_8, hδ_le_C0, hC0_pos])
  have hζk_re_gt_neg1 : ∀ k : Fin n, -1 < (ζk k).re := by
    intro k; rw [hζk_re k]
    have hc1 : -Real.cosh (y k) ≤ -(Real.cos (x k) * Real.cosh (y k)) := by
      have : Real.cos (x k) * Real.cosh (y k) ≤ 1 * Real.cosh (y k) :=
        mul_le_mul_of_nonneg_right (Real.cos_le_one _) (Real.cosh_pos _).le
      linarith only [this]
    have hC_ge : C₀ - C₀ / 4 ≤ C := by linarith only [(abs_le.mp hC_sub_C0).1, hrC_C0]
    linarith only [hc1, hC_ge, hcosh_le_C0 k, hC0_pos]
  have hζk_re_ge_aint : ∀ k : Fin n, a_int ≤ (ζk k).re := by
    intro k; rw [hζk_re k]
    have hc1 : Real.cos (x k) * Real.cosh (y k) ≤ Real.cosh (y k) :=
      mul_le_of_le_one_left (Real.cosh_pos _).le (Real.cos_le_one _)
    have hC_ge : C₀ - (1 + q) / 4 ≤ C := by linarith only [(abs_le.mp hC_sub_C0).1, hrC_q]
    have hcq := hcosh_le_q k
    rw [ha_int_eq]; linarith only [hc1, hC_ge, hcq, hC0_q]
  have hC_le_η4 : |C - C₀| ≤ η / 4 := hC_sub_C0.trans hrC_η
  have hE_le_η4 : E ≤ η / 4 := hE_le.trans hrE_η
  have hE_le_half : E ≤ 1 / 2 := hE_le.trans hrE_half
  by_cases hcase1 : ∃ k₀ : Fin n, |Real.cos (x k₀) - q| ≤ η
  · exact bridge3_region1_band_edge hn1 hq hc_star_pos hc_star_le1 hc1_eq hc1_pos hC0_q hη1_band
      hη_pos hη_le_η1 hη_le_32 hM1_1_nn hη_dom
      (fun x' hx' y' hy' => ⟨(hvt1 x' hx' y' hy').1, (hvt1 x' hx' y' hy').2.1, by linarith⟩)
      rfl rfl ht.1 ht.2 hδ_pos h2δ_le_half hδ_le_η16 hC_le_η4 hE_nn hE_le_η4 hEt_pos
      (hgbar_bd w hw_cube) (hB_abs_le2 w) hζk_re_gt_neg1 hζk_re_ge_aint hcosh_le_η hcase1
  · push Not at hcase1
    by_cases hcase2 : ∃ k₀ : Fin n, Real.cos (x k₀) < q - η
    · exact bridge3_region2_exterior hn1 hC0_q hη_pos hM1_2_nn
        (fun x' hx' y' hy' => ⟨(hvt2 x' hx' y' hy').1, (hvt2 x' hx' y' hy').2.1⟩)
        rfl rfl ht.1 ht.2 hδ_pos h2δ_le_half hδ_le_log hC_le_η4 hE_nn
        (hB_abs_le2 w) hζk_re_gt_neg1 hζk_re_ge_aint hcosh_le_η hcase1 hcase2
    · push Not at hcase2
      have hcos_ge : ∀ k : Fin n, q + η ≤ Real.cos (x k) := fun k => by
        have h1 := hcase1 k; have h2 := hcase2 k
        rcases le_or_gt q (Real.cos (x k)) with hge | hlt
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at h1; linarith only [h1]
        · rw [abs_of_neg (sub_neg.mpr hlt)] at h1; linarith only [h1, h2]
      exact bridge3_region3_interior hn1 hq_lo hC0_q ha_int_eq hη_pos hM2_2_nn hL_inv_pos hm_sqrt_pos
        hc_cheb_pos hrC_pos
        (fun x' hx' y' hy' => ⟨(hvt2 x' hx' y' hy').1, (hvt2 x' hx' y' hy').2.2⟩)
        hL_inv hsqrt_lb rfl rfl ht.1 ht.2 hδ_pos h4δ_le_half hδ_le_c1 hδ_le_c2 hδ_le_c3
        hrC_c hC_sub_C0 hC_le_η4 hE_nn hE_le_half (hE_le.trans hrE_M2) hEt_pos
        (hB_abs_le2 w) hζk_re_ge_aint hcosh_le_η hcos_ge (hc_cheb_lb w hw_cube hwO hcos_ge)

/-- Steps 3–6 (4-Region Master Bound) helper: given `(c_star, O_eq, r_eq)` from Regions 4,
constructs explicit `(δ, r_C, r_E) > 0` such that the slit and collective-pole-free bounds hold
across ALL `w ∈ angleCube (n - 1)` whenever `s ∈ Metric.ball ζ r_eq`, `t ∈ [0, 1]`,
`|(s + s⁻¹).re - C₀| ≤ r_C`, `0 ≤ -(s + s⁻¹).im ≤ r_E`, and `0 < -(s + s⁻¹).im + t * δ`. -/
private lemma bridge3_four_region_master
    {n : ℕ} (hn1 : 1 ≤ n) {ζ : ℂ} {C₀ q c_star r_eq : ℝ}
    (hC0_pos : 0 < C₀) (hC0_lt2 : C₀ < 2) (hC0_q : q = C₀ - 1) (hq : |q| < 1)
    (hc_star_pos : 0 < c_star) (hc_star_le1 : c_star ≤ 1) (hr_eq_pos : 0 < r_eq)
    (hgbar_bd : ∀ w ∈ angleCube (n - 1),
      |(∑ k : Fin n, isingAuxG q (liftTorus n w k)) / (n : ℝ)| ≤ 1 - c_star)
    {O_eq : Set (Fin (n - 1) → ℝ)} (hO_eq_open : IsOpen O_eq)
    (hE_eq_sub : ∀ w ∈ angleCube (n - 1),
      (∀ k : Fin n, q ≤ Real.cos (liftTorus n w k)) →
      (∀ i k : Fin n, Real.cos (liftTorus n w i) = Real.cos (liftTorus n w k) ∧
        Real.sin (liftTorus n w i) = Real.sin (liftTorus n w k)) → w ∈ O_eq)
    (hO_eq_good : ∀ s ∈ Metric.ball ζ r_eq, ∀ t ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < r_eq →
      ∀ w ∈ O_eq,
        (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k) ∈ isingSlitDomain) ∧
        Complex.sinh ((∑ k : Fin n,
          isingDisp s (liftTorusC n (isingTorusHomotopy n q t δ w) k)) / 2) ≠ 0) :
    ∃ (δ r_C r_E : ℝ), 0 < δ ∧ 0 < r_C ∧ 0 < r_E ∧
      ∀ s ∈ Metric.ball ζ r_eq, ∀ t ∈ Icc (0 : ℝ) 1,
        |(s + s⁻¹).re - C₀| ≤ r_C →
        0 ≤ -(s + s⁻¹).im → -(s + s⁻¹).im ≤ r_E →
        0 < -(s + s⁻¹).im + t * δ →
        ∀ w ∈ angleCube (n - 1),
          (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k) ∈ isingSlitDomain) ∧
          Complex.sinh ((∑ k : Fin n,
            isingDisp s (liftTorusC n (isingTorusHomotopy n q t δ w) k)) / 2) ≠ 0 := by
  obtain ⟨δ, r_C, r_E, hδ_pos, hδ_lt_eq, hrC_pos, hrE_pos, hout⟩ :=
    bridge3_regions123_outside hn1 hC0_pos hC0_lt2 hC0_q hq hc_star_pos hc_star_le1 hr_eq_pos
      hgbar_bd hO_eq_open hE_eq_sub
  refine ⟨δ, r_C, r_E, hδ_pos, hrC_pos, hrE_pos,
    fun s hs_req t ht hC_close hE_nn hE_le hEt_pos w hw_cube => ?_⟩
  by_cases hwO : w ∈ O_eq
  · exact hO_eq_good s hs_req t ht δ hδ_pos hδ_lt_eq w hwO
  · exact hout s t ht hC_close hE_nn hE_le hEt_pos w hw_cube hwO

/-- **Bridge 3 Unconditional Homotopy-Domain Construction (`bridge3_lower_sector_homotopy_data`):**
For EVERY odd prime `p ≥ 5`, primitive `p`-th root `ζ = exp(2π i j / p)` with
`α = 2π j / p ∈ (0, π/2)`, and EVERY odd lower sector `1 ≤ n < p`, unconditionally constructs
an explicit deformation amplitude `δ > 0` and open ball `V_n = Metric.ball ζ r_s` (`r_s > 0`) on
which `isingTorusHomotopy n q t δ` avoids ALL slit cuts and collective poles (via the 4-region
compactness proof: equal-angle torsion exclusion `no_all_equal_stationary_pole_lt_prime`,
band-edge coercivity `isingGamma_endpoint_re_lb`, exterior positivity
`isingGamma_re_pos_and_log_lb_of_re_gt_one`, and interior Chebyshev velocity covariance
`chebyshev_velocity_covariance_pos_of_not_all_eq`), yielding ALL hypotheses of
`IsingEndToEnd.lower_sectors_holomorphic_at_prime_root` with ZERO parameterized analytic assumptions! -/
public theorem bridge3_lower_sector_homotopy_data
    {p n : ℕ} (hp : Nat.Prime p) (hn : Odd n) (hnp : n < p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2)) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
    ∃ (V_n : Set ℂ) (G_n : (Fin (n - 1) → ℝ) → ℂ → ℂ),
      IsOpen V_n ∧ ζ ∈ V_n ∧
      ContinuousOn (Function.uncurry G_n) (angleCube (n - 1) ×ˢ V_n) ∧
      (∀ w ∈ angleCube (n - 1), DifferentiableOn ℂ (G_n w) V_n) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) 1 ∩ V_n,
        isingConstrainedSectorIntegral n s = ∫ w in angleCube (n - 1), G_n w s) := by
  intro ζ
  let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
  let C₀ : ℝ := 2 * Real.cos α
  let q : ℝ := 2 * Real.cos α - 1
  have hC0_q : q = C₀ - 1 := rfl
  have hn_pos : 0 < n := by obtain ⟨m, rfl⟩ := hn; omega
  have hn1 : 1 ≤ n := hn_pos
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hcos_lt1 : Real.cos α < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h
  have hC0_pos : 0 < C₀ := by dsimp only [C₀]; linarith
  have hC0_lt2 : C₀ < 2 := by dsimp only [C₀]; linarith
  have hq : |q| < 1 := abs_lt.mpr ⟨by dsimp only [q]; linarith, by dsimp only [q]; linarith⟩
  have hζ_eq : ζ = Complex.exp ((α : ℂ) * Complex.I) := by
    dsimp only [ζ, α]; congr 1; push_cast; ring
  have hζ_ne0 : ζ ≠ 0 := by rw [hζ_eq]; exact Complex.exp_ne_zero _
  have hζ_im : 0 < ζ.im := by rw [hζ_eq, Complex.exp_ofReal_mul_I_im]; exact hsin_pos
  have hζ_sum : ζ + ζ⁻¹ = (C₀ : ℂ) := by
    rw [hζ_eq, ← Complex.exp_neg,
      show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    dsimp only [C₀]; push_cast; ring
  have hζ_slit4 : 1 - ζ ^ 4 ∈ Complex.slitPlane := by
    have h : ζ = Complex.exp (Complex.I * (α : ℂ)) := by rw [hζ_eq]; congr 1; ring
    rw [h]; exact one_sub_pow4_mem_slitPlane_of_Ioo hα
  -- Step 1: Uniform strict mean bound `|g_bar(w)| ≤ 1 - c_*` on `angleCube (n - 1)`!
  obtain ⟨c_star, hc_star_pos, hc_star_le1, hgbar_bd⟩ :
      ∃ c_star : ℝ, 0 < c_star ∧ c_star ≤ 1 ∧ ∀ w ∈ angleCube (n - 1),
        |(∑ k : Fin n, isingAuxG q (liftTorus n w k)) / (n : ℝ)| ≤ 1 - c_star := by
    obtain ⟨c_star_raw, hc_star_raw, hgbar_raw⟩ := isingAuxG_mean_strict_bound hp hn hnp j hj hα
    exact ⟨min c_star_raw 1, lt_min hc_star_raw one_pos, min_le_right _ _, fun w hw =>
      (hgbar_raw w hw).trans (by linarith [min_le_left c_star_raw 1])⟩
  -- Step 2: Equal-angle tube `(O_eq, r_eq)` + Steps 3–6 Master 4-Region Bound `(δ, r_C, r_E)`!
  obtain ⟨O_eq, r_eq, hO_eq_open, hr_eq_prod_pos, hE_eq_sub, hO_eq_good, hW_good_open⟩ :=
    bridge3_region4_equal_angle_tube hp hn hnp j hj hα hc_star_pos hgbar_bd
  obtain ⟨δ, r_C, r_E, hδ_pos, hrC_pos, hrE_pos, hmaster⟩ :=
    bridge3_four_region_master hn1 hC0_pos hC0_lt2 hC0_q hq hc_star_pos hc_star_le1
      hr_eq_prod_pos hgbar_bd hO_eq_open hE_eq_sub hO_eq_good
  -- Step 7a: Openness of `1 - s ^ 4 ∈ Complex.slitPlane` at `ζ` gives `r_slit4 > 0`!
  have hU_slit4_open : IsOpen {s : ℂ | 1 - s ^ 4 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub (continuous_id.pow 4))
  obtain ⟨r_slit4, hr_slit4_pos, hr_slit4_sub⟩ :=
    Metric.isOpen_iff.mp hU_slit4_open ζ hζ_slit4
  -- Step 7b: Tube lemma at `(ζ, t = 1)` gives `r_end > 0` for `hslit_end` & `hpole_end`!
  let W_end : Set (ℂ × (Fin (n - 1) → ℝ)) :=
    (fun p : ℂ × (Fin (n - 1) → ℝ) => ((p.1, δ), p.2)) ⁻¹'
      {p : (ℂ × ℝ) × (Fin (n - 1) → ℝ) | p.1.1 ≠ 0 ∧
        (∀ k : Fin n, p.1.1 + p.1.1⁻¹ -
          Complex.cos (liftTorusC n (isingTorusHomotopy n q 1 p.1.2 p.2) k) ∈ isingSlitDomain) ∧
        Complex.sinh ((∑ k : Fin n,
          isingDisp p.1.1 (liftTorusC n (isingTorusHomotopy n q 1 p.1.2 p.2) k)) / 2) ≠ 0}
  have hW_end_open : IsOpen W_end :=
    hW_good_open.preimage ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have hζ_end_in : ∀ w ∈ angleCube (n - 1), (ζ, w) ∈ W_end := by
    intro w hw
    have hm := hmaster ζ (Metric.mem_ball_self hr_eq_prod_pos) 1 ⟨zero_le_one, le_rfl⟩
      (by rw [hζ_sum, Complex.ofReal_re, sub_self, abs_zero]; exact hrC_pos.le)
      (by rw [hζ_sum, Complex.ofReal_im, neg_zero])
      (by rw [hζ_sum, Complex.ofReal_im, neg_zero]; exact hrE_pos.le)
      (by rw [hζ_sum, Complex.ofReal_im, neg_zero, zero_add, one_mul]; exact hδ_pos) w hw
    exact ⟨hζ_ne0, hm.1, hm.2⟩
  have hcube_comp : IsCompact (angleCube (n - 1)) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨U_end, hU_end_open, hζ_Uend, O_end, _, hcube_Oend, hUend_sub⟩ :=
    compact_tube_open hW_end_open hcube_comp hζ_end_in
  obtain ⟨r_end, hr_end_pos, hr_end_sub⟩ := Metric.isOpen_iff.mp hU_end_open ζ hζ_Uend
  -- Step 8: Continuity of `s ↦ s + s⁻¹` and `s.im` at `ζ` gives `r_hom > 0`!
  let U_hom1 : Set ℂ := {s : ℂ | 0 < s.im}
  let U_hom2 : Set ℂ :=
    {s : ℂ | s ≠ 0} ∩ (fun s : ℂ => |(s + s⁻¹).re - C₀|) ⁻¹' Iio r_C
  let U_hom3 : Set ℂ :=
    {s : ℂ | s ≠ 0} ∩ (fun s : ℂ => |(s + s⁻¹).im|) ⁻¹' Iio r_E
  let U_hom : Set ℂ := (U_hom1 ∩ U_hom2) ∩ U_hom3
  have hU_hom_open : IsOpen U_hom := by
    have h0 : IsOpen {s : ℂ | s ≠ 0} := isOpen_ne
    have h1 : IsOpen U_hom1 := isOpen_lt continuous_const Complex.continuous_im
    have hσ : ContinuousOn (fun s : ℂ => s + s⁻¹) {s : ℂ | s ≠ 0} :=
      continuousOn_id.add (continuousOn_id.inv₀ fun _ h => h)
    have h2 : IsOpen U_hom2 :=
      (continuous_abs.comp_continuousOn
        ((Complex.continuous_re.comp_continuousOn hσ).sub continuousOn_const)).isOpen_inter_preimage
        h0 isOpen_Iio
    have h3 : IsOpen U_hom3 :=
      (continuous_abs.comp_continuousOn
        (Complex.continuous_im.comp_continuousOn hσ)).isOpen_inter_preimage h0 isOpen_Iio
    exact (h1.inter h2).inter h3
  have hζ_Uhom : ζ ∈ U_hom := by
    refine ⟨⟨hζ_im, hζ_ne0, ?_⟩, hζ_ne0, ?_⟩
    · show |(ζ + ζ⁻¹).re - C₀| < r_C
      rw [hζ_sum, Complex.ofReal_re, sub_self, abs_zero]; exact hrC_pos
    · show |(ζ + ζ⁻¹).im| < r_E
      rw [hζ_sum, Complex.ofReal_im, abs_zero]; exact hrE_pos
  obtain ⟨r_hom, hr_hom_pos, hr_hom_sub⟩ := Metric.isOpen_iff.mp hU_hom_open ζ hζ_Uhom
  -- Step 9: Combine `r_s = min r_slit4 (min r_end (min r_hom r_eq))` and invoke `bridge3_lower_sector_of_homotopy_domain`!
  obtain ⟨r_s, hr_s_pos, hrs_slit4, hrs_end, hrs_hom, hrs_eq⟩ :
      ∃ r_s : ℝ, 0 < r_s ∧ r_s ≤ r_slit4 ∧ r_s ≤ r_end ∧ r_s ≤ r_hom ∧ r_s ≤ r_eq :=
    ⟨min r_slit4 (min r_end (min r_hom r_eq)),
      lt_min hr_slit4_pos (lt_min hr_end_pos (lt_min hr_hom_pos hr_eq_prod_pos)),
      min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  have hVn_ne0 : ∀ s ∈ Metric.ball ζ r_s, s ≠ 0 := fun s hs =>
    (hr_hom_sub (Metric.ball_subset_ball hrs_hom hs)).1.2.1
  have hVn_slit4 : ∀ s ∈ Metric.ball ζ r_s, 1 - s ^ 4 ∈ Complex.slitPlane := fun s hs =>
    hr_slit4_sub (Metric.ball_subset_ball hrs_slit4 hs)
  have hVn_end_pair : ∀ s ∈ Metric.ball ζ r_s, ∀ w ∈ angleCube (n - 1),
      (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q 1 δ w) k) ∈ isingSlitDomain) ∧
      Complex.sinh ((∑ k : Fin n,
        isingDisp s (liftTorusC n (isingTorusHomotopy n q 1 δ w) k)) / 2) ≠ 0 := by
    intro s hs w hw
    have hmem : (s, w) ∈ W_end :=
      hUend_sub ⟨hr_end_sub (Metric.ball_subset_ball hrs_end hs), hcube_Oend hw⟩
    dsimp only [W_end, Set.mem_preimage, Set.mem_ofPred_eq] at hmem
    exact ⟨hmem.2.1, hmem.2.2⟩
  have hhom_pair : ∀ s ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball ζ r_s, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ w ∈ angleCube (n - 1),
        (∀ k : Fin n, s + s⁻¹ - Complex.cos (liftTorusC n (isingTorusHomotopy n q t δ w) k) ∈ isingSlitDomain) ∧
        Complex.sinh ((∑ k : Fin n,
          isingDisp s (liftTorusC n (isingTorusHomotopy n q t δ w) k)) / 2) ≠ 0 := by
    intro s hs t ht w hw
    have hU := hr_hom_sub (Metric.ball_subset_ball hrs_hom hs.2)
    have hnorm : ‖s‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hs.1
    have hE_pos : 0 < -(s + s⁻¹).im :=
      neg_pos.mpr (im_add_inv_neg_of_norm_lt_one_im_pos hU.1.1 hnorm)
    have hE_le : -(s + s⁻¹).im ≤ r_E := by
      have him_lt : |(s + s⁻¹).im| < r_E := hU.2.2
      linarith [(abs_lt.mp him_lt).1]
    exact hmaster s (Metric.ball_subset_ball hrs_eq hs.2) t ht hU.1.2.2.le hE_pos.le hE_le
      (add_pos_of_pos_of_nonneg hE_pos (mul_nonneg ht.1 hδ_pos.le)) w hw
  have hbridge := bridge3_lower_sector_of_homotopy_domain (n := n) hn1 (q := q) (δ := δ) hq
    (V_n := Metric.ball ζ r_s) Metric.isOpen_ball
    hVn_ne0 hVn_slit4
    (fun s hs w hw k => (hVn_end_pair s hs w hw).1 k)
    (fun s hs w hw => (hVn_end_pair s hs w hw).2)
    (fun s hs t ht w hw k => (hhom_pair s hs t ht w hw).1 k)
    (fun s hs t ht w hw => (hhom_pair s hs t ht w hw).2)
  exact ⟨Metric.ball ζ r_s, _, Metric.isOpen_ball, Metric.mem_ball_self hr_s_pos,
    hbridge.1, hbridge.2.1, hbridge.2.2⟩

/-- **Holomorphicity of the Physical Constrained Sector Integral on `isingCollarOpen` (Unconditional):**
For every `n ≥ 1` and every disk-side collar `isingCollarOpen C_min C_max E₀` with `0 < C_min`,
the undeformed physical constrained sector integral `isingConstrainedSectorIntegral n` is
holomorphic throughout `isingCollarOpen C_min C_max E₀`. -/
public theorem isingConstrainedSectorIntegral_differentiableOn_collar
    {n : ℕ} (hn : 1 ≤ n) {C_min C_max E₀ : ℝ} (hC_min : 0 < C_min) :
    DifferentiableOn ℂ (isingConstrainedSectorIntegral n) (isingCollarOpen C_min C_max E₀) := by
  let U : Set ℂ := isingCollarOpen C_min C_max E₀
  have hU_open : IsOpen U := isingCollarOpen_isOpen C_min C_max E₀
  have hne0 : ∀ s ∈ U, s ≠ 0 := fun s hs => isingCollarBar_ne_zero (isingCollarOpen_subset_bar _ _ _ hs)
  have hslit4 : ∀ s ∈ U, 1 - s ^ 4 ∈ Complex.slitPlane := by
    intro s hs
    refine Or.inl ?_
    have hnorm : ‖s ^ 4‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hs.2.2.1 (by norm_num)
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (s ^ 4)]
  have hslit : ∀ s ∈ U, ∀ w : Fin (n - 1) → ℝ, ∀ k : Fin n,
      s + s⁻¹ - Complex.cos (liftTorusC n (fun a => (w a : ℂ)) k) ∈ isingSlitDomain := by
    intro s hs w k
    have hlift_eq : liftTorusC n (fun a => (w a : ℂ)) k = (liftTorus n w k : ℂ) := by
      unfold liftTorusC liftTorus; split_ifs <;> simp
    rw [hlift_eq, ← Complex.ofReal_cos]
    exact mem_isingSlitDomain_of_re_gt_neg_one
      (by rw [Complex.sub_re, Complex.ofReal_re]; linarith [hs.2.2.2.1.1, Real.cos_le_one (liftTorus n w k)])
      (Or.inl (by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; linarith [hs.2.2.2.2.1]))
  have hpole : ∀ s ∈ U, ∀ w : Fin (n - 1) → ℝ,
      Complex.sinh ((∑ k : Fin n, isingDisp s (liftTorusC n (fun a => (w a : ℂ)) k)) / 2) ≠ 0 := by
    intro s hs w
    refine sinh_ne_zero_of_re_pos ?_
    rw [Complex.div_ofNat_re, Complex.re_sum]
    refine half_pos (Finset.sum_pos (fun k _ => ?_) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)))
    have hlift_eq : liftTorusC n (fun a => (w a : ℂ)) k = (liftTorus n w k : ℂ) := by
      unfold liftTorusC liftTorus; split_ifs <;> simp
    have him : (s + s⁻¹ - Complex.cos (liftTorusC n (fun a => (w a : ℂ)) k)).im < 0 := by
      rw [hlift_eq, ← Complex.ofReal_cos, Complex.sub_im, Complex.ofReal_im, sub_zero]
      linarith [hs.2.2.2.2.1]
    exact (isingGamma_re_pos_and_sinh_lb_of_im_neg (hslit s hs w k) him).1
  have hliftC_cont : ∀ k : Fin n, Continuous (fun w : Fin (n - 1) → ℝ =>
      liftTorusC n (fun a => (w a : ℂ)) k) := by
    intro k
    have heq : (fun w : Fin (n - 1) → ℝ => liftTorusC n (fun a => (w a : ℂ)) k) =
        fun w => (liftTorus n w k : ℂ) := by
      ext w; unfold liftTorusC liftTorus; split_ifs <;> simp
    rw [heq]
    refine Complex.continuous_ofReal.comp ?_
    unfold liftTorus; split_ifs with h
    · exact continuous_apply (⟨k.val, h⟩ : Fin (n - 1))
    · exact (continuous_finsetSum _ fun a _ => continuous_apply a).neg
  refine differentiableOn_setIntegral_of_compact_holomorphic
    (isCompact_univ_pi fun _ => isCompact_Icc) (measurableSet_angleCube _)
    ((isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne) hU_open ?_ ?_
  · -- Joint continuity on `angleCube (n - 1) ×ˢ U`
    have hdisp_c : ∀ k : Fin n, ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        isingDisp p.2 (liftTorusC n (fun a => (p.1 a : ℂ)) k)) (angleCube (n - 1) ×ˢ U) := fun k =>
      differentiableOn_isingGamma.continuousOn.comp
        ((continuous_snd.continuousOn.add
          (continuous_snd.continuousOn.inv₀ fun p (hp : p ∈ angleCube (n - 1) ×ˢ U) => hne0 p.2 hp.2)).sub
          (Complex.continuous_cos.comp ((hliftC_cont k).comp continuous_fst)).continuousOn)
        fun p (hp : p ∈ angleCube (n - 1) ×ˢ U) => hslit p.2 hp.2 p.1 k
    have hpref_c : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        isingPrefactorAt p.2 / (n.factorial : ℂ)) (angleCube (n - 1) ×ˢ U) := by
      unfold isingPrefactorAt
      exact (((continuousOn_const.sub (continuous_snd.continuousOn.pow 4)).cpow_const
        fun p (hp : p ∈ angleCube (n - 1) ×ˢ U) => hslit4 p.2 hp.2).div continuous_snd.continuousOn
        fun p (hp : p ∈ angleCube (n - 1) ×ˢ U) => hne0 p.2 hp.2).div_const _
    have hcoth_c : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        Complex.cosh ((∑ k : Fin n, isingDisp p.2 (liftTorusC n (fun a => (p.1 a : ℂ)) k)) / 2) /
        Complex.sinh ((∑ k : Fin n, isingDisp p.2 (liftTorusC n (fun a => (p.1 a : ℂ)) k)) / 2))
        (angleCube (n - 1) ×ˢ U) :=
      (Complex.continuous_cosh.comp_continuousOn
        ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const (2 : ℂ))).div
        (Complex.continuous_sinh.comp_continuousOn
          ((continuousOn_finsetSum _ fun k _ => hdisp_c k).div_const (2 : ℂ)))
        fun p hp => hpole p.2 hp.2 p.1
    have h1b_c : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        ∏ k : Fin n, (Complex.sinh (isingDisp p.2 (liftTorusC n (fun a => (p.1 a : ℂ)) k)))⁻¹)
        (angleCube (n - 1) ×ˢ U) :=
      continuousOn_finsetProd _ fun k _ =>
        (Complex.continuous_sinh.comp_continuousOn (hdisp_c k)).inv₀ fun p hp =>
          sinh_isingGamma_ne_zero (hslit p.2 hp.2 p.1 k)
    have hpair_c : ContinuousOn (fun p : (Fin (n - 1) → ℝ) × ℂ =>
        ∏ q' ∈ Finset.univ.filter (fun q' : Fin n × Fin n => q'.1 < q'.2),
          isingPairKernel (liftTorusC n (fun a => (p.1 a : ℂ)) q'.1)
            (liftTorusC n (fun a => (p.1 a : ℂ)) q'.2)
            (isingDisp p.2 (liftTorusC n (fun a => (p.1 a : ℂ)) q'.1))
            (isingDisp p.2 (liftTorusC n (fun a => (p.1 a : ℂ)) q'.2)) ^ 2)
        (angleCube (n - 1) ×ˢ U) :=
      continuousOn_finsetProd _ fun q' _ => ContinuousOn.pow (by
        unfold isingPairKernel
        refine ContinuousOn.div ?_ ?_ fun p hp =>
          ising_pair_sinh_ne_zero_on_slitDomain (hslit p.2 hp.2 p.1 q'.1) (hslit p.2 hp.2 p.1 q'.2)
        · exact (Complex.continuous_sin.comp
            ((((hliftC_cont q'.1).comp continuous_fst).sub
              ((hliftC_cont q'.2).comp continuous_fst)).div_const (2 : ℂ))).continuousOn
        · exact Complex.continuous_sinh.comp_continuousOn
            (((hdisp_c q'.1).add (hdisp_c q'.2)).div_const (2 : ℂ))) 2
    exact (((hpref_c.mul continuousOn_const).mul hcoth_c).mul h1b_c).mul hpair_c
  · -- Holomorphicity in `s ∈ U` for each `w ∈ angleCube (n - 1)`
    intro w _
    have hdisp_d : ∀ k : Fin n, DifferentiableOn ℂ (fun s =>
        isingDisp s (liftTorusC n (fun a => (w a : ℂ)) k)) U := fun k =>
      differentiableOn_isingGamma.comp
        ((differentiableOn_id.add (differentiableOn_id.inv hne0)).sub (differentiableOn_const _))
        fun s hs => hslit s hs w k
    have hpref_d : DifferentiableOn ℂ (fun s => isingPrefactorAt s / (n.factorial : ℂ)) U := by
      unfold isingPrefactorAt
      exact ((((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 4)).cpow_const
        hslit4).div differentiableOn_id hne0).div_const _
    have hsum_d : DifferentiableOn ℂ (fun s =>
        (∑ k : Fin n, isingDisp s (liftTorusC n (fun a => (w a : ℂ)) k)) / 2) U :=
      (DifferentiableOn.fun_sum fun k _ => hdisp_d k).div_const (2 : ℂ)
    have hcoth_d : DifferentiableOn ℂ (fun s =>
        Complex.cosh ((∑ k : Fin n, isingDisp s (liftTorusC n (fun a => (w a : ℂ)) k)) / 2) /
        Complex.sinh ((∑ k : Fin n, isingDisp s (liftTorusC n (fun a => (w a : ℂ)) k)) / 2)) U :=
      hsum_d.ccosh.div hsum_d.csinh fun s hs => hpole s hs w
    have h1b_d : DifferentiableOn ℂ (fun s =>
        ∏ k : Fin n, (Complex.sinh (isingDisp s (liftTorusC n (fun a => (w a : ℂ)) k)))⁻¹) U :=
      differentiableOn_finsetProd' Finset.univ fun k _ =>
        (hdisp_d k).csinh.inv fun s hs => sinh_isingGamma_ne_zero (hslit s hs w k)
    have hpair_d : DifferentiableOn ℂ (fun s =>
        ∏ q' ∈ Finset.univ.filter (fun q' : Fin n × Fin n => q'.1 < q'.2),
          isingPairKernel (liftTorusC n (fun a => (w a : ℂ)) q'.1)
            (liftTorusC n (fun a => (w a : ℂ)) q'.2)
            (isingDisp s (liftTorusC n (fun a => (w a : ℂ)) q'.1))
            (isingDisp s (liftTorusC n (fun a => (w a : ℂ)) q'.2)) ^ 2) U :=
      differentiableOn_finsetProd' _ fun q' _ => (by
        unfold isingPairKernel
        exact (differentiableOn_const _).div (((hdisp_d q'.1).add (hdisp_d q'.2)).div_const (2 : ℂ)).csinh
          fun s hs => ising_pair_sinh_ne_zero_on_slitDomain
            (hslit s hs w q'.1) (hslit s hs w q'.2) : DifferentiableOn ℂ _ U).pow 2
    exact (((hpref_d.mul (differentiableOn_const _)).mul hcoth_d).mul h1b_d).mul hpair_d

/-- **BRIDGE 3 FULLY DISCHARGED (100% UNCONDITIONAL):**
Directly instantiates `IsingEndToEnd.lower_sectors_holomorphic_at_prime_root` for the physical
constrained lower-sector integrals `X_low n := isingConstrainedSectorIntegral n` on the physical
disk-side collar `U = isingCollarOpen C_min C_max E₀` (`U_bar = isingCollarBar C_min C_max E₀`)
for EVERY prime `p`, primitive `p`-th root `ζ = exp(2π i j / p)` with `2π j / p ∈ (0, π/2)`,
and EVERY collar `0 < C_min < 2 cos(2π j / p) < C_max < 2`, `E₀ > 0` — with ZERO parameterized
analytic hypotheses! -/
public theorem bridge3_lower_sectors_holomorphic_unconditional
    {p : ℕ} (hp : Nat.Prime p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2))
    {C_min C_max E₀ : ℝ} (hC_min : 0 < C_min) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
    let U : Set ℂ := isingCollarOpen C_min C_max E₀
    let U_bar : Set ℂ := isingCollarBar C_min C_max E₀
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
        bridge3_lower_sector_homotopy_data hp hmem.2 hnp j hj hα
      exact ⟨V_n, G_n, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨Set.univ, fun _ _ => 0, fun h => False.elim (hn h)⟩
  choose V_n G_n hVG using hex
  exact lower_sectors_holomorphic_at_prime_root hp j hj (U := U) (U_bar := U_bar)
    (isingCollarOpen_isOpen C_min C_max E₀)
    isingConstrainedSectorIntegral V_n G_n
    (fun n hn => isingConstrainedSectorIntegral_differentiableOn_collar
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1 hC_min)
    (fun n hn => (hVG n hn).1)
    (fun n hn => (hVG n hn).2.1)
    (fun n hn => (hVG n hn).2.2.1)
    (fun n hn => (hVG n hn).2.2.2.1)
    (fun n hn s hs => (hVG n hn).2.2.2.2 s ⟨by
      rw [Metric.mem_ball, dist_zero_right]; exact hs.1.2.2.1, hs.2⟩)

end Bridge3PiolaAndJacobian

/-! ## Section 3: Bridge 2 — Exact Saddle Derivatives, Unconditional Mehta–Hermite Spherical
    Integral & Explicit Morse Chart Data -/

section Bridge2DerivativesAndMehtaHermite

/-! ### Section 3.1: All 6 Exact Dispersion Derivatives at the Physical Equal-Angle Saddle `(α, 0)` -/

/-- Complex dispersion at the radial ray parameter `s(ε) = (1 - ε) * ζ` and angle `w`:
`isingDispRay ζ ε w = isingDisp ((1 - ε) * ζ) w`. -/
@[expose] noncomputable def isingDispRay (ζ ε w : ℂ) : ℂ :=
  isingDisp ((1 - ε) * ζ) w

/-- **Exact Polydisk Slit-Domain Containment (polydisk slit-domain containment):**
For `α ∈ (0, π/2)`, `c = cos α ∈ (0, 1)`, `ζ = exp(i α)`, if `ρ_ε, ρ_w > 0` satisfy
`ρ_ε ≤ 1 / 2` and `3 * ρ_ε + Real.exp ρ_w * ρ_w < (1 - c) / 2`, then for ALL complex
`‖ε‖ ≤ ρ_ε` and `‖z‖ ≤ ρ_w`, `(1 - ε) * ζ ≠ 0` and the dispersion argument
`((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - cos(α + z)` lies in `D(c, (1 - c) / 2) ⊂ isingSlitDomain`! -/
public theorem isingPolydisk_mem_slitDomain {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {ρ_ε ρ_w : ℝ} (hρε_nn : 0 ≤ ρ_ε) (hρε_half : ρ_ε ≤ 1 / 2) (_hρw_nn : 0 ≤ ρ_w)
    (hpolydisk : 3 * ρ_ε + Real.exp ρ_w * ρ_w < (1 - Real.cos α) / 2)
    {ε z : ℂ} (hε : ‖ε‖ ≤ ρ_ε) (hz : ‖z‖ ≤ ρ_w) :
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    (1 - ε) * ζ ≠ 0 ∧
    ‖(((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z)) - (Real.cos α : ℂ)‖ <
      (1 - Real.cos α) / 2 ∧
    (((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z)) ∈ isingSlitDomain := by
  intro ζ
  have hc_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hc_lt1 : Real.cos α < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I α
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  have h1mε_lb : 1 / 2 ≤ ‖1 - ε‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) ε
    rw [norm_one] at hrev; linarith
  have h1mε_ne : 1 - ε ≠ 0 := norm_pos_iff.mp (by linarith)
  have hs_ne : (1 - ε) * ζ ≠ 0 := mul_ne_zero h1mε_ne hζ_ne
  have hζ_sum : ζ + ζ⁻¹ = (2 * Real.cos α : ℂ) := by
    dsimp only [ζ]
    rw [← Complex.exp_neg,
      show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
      show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  -- Bound `‖((1 - ε)ζ + ((1 - ε)ζ)⁻¹) - (ζ + ζ⁻¹)‖ ≤ 3 * ρ_ε`
  have hterm_ε : ‖((1 - ε) * ζ + ((1 - ε) * ζ)⁻¹) - (ζ + ζ⁻¹)‖ ≤ 3 * ρ_ε := by
    have hrew : ((1 - ε) * ζ + ((1 - ε) * ζ)⁻¹) - (ζ + ζ⁻¹) =
        -ε * ζ + (ε / (1 - ε)) * ζ⁻¹ := by
      field_simp [h1mε_ne, hζ_ne]; ring
    rw [hrew]
    calc ‖-ε * ζ + (ε / (1 - ε)) * ζ⁻¹‖
        ≤ ‖-ε * ζ‖ + ‖(ε / (1 - ε)) * ζ⁻¹‖ := norm_add_le _ _
      _ = ‖ε‖ * 1 + (‖ε‖ / ‖1 - ε‖) * 1 := by
          rw [norm_mul, norm_neg, hζ_norm, norm_mul, norm_div, norm_inv, hζ_norm, inv_one]
      _ ≤ ρ_ε + ρ_ε / (1 / 2) := by
          rw [mul_one, mul_one]
          exact add_le_add hε (div_le_div₀ hρε_nn hε (by norm_num) h1mε_lb)
      _ = 3 * ρ_ε := by ring
  -- Bound `‖cos(α + z) - cos α‖ ≤ exp(ρ_w) * ρ_w` via FTC along `t ↦ α + t * z`!
  have hterm_w : ‖Complex.cos ((α : ℂ) + z) - Complex.cos (α : ℂ)‖ ≤ Real.exp ρ_w * ρ_w := by
    have hftc : Complex.cos ((α : ℂ) + z) - Complex.cos (α : ℂ) =
        ∫ t : ℝ in (0 : ℝ)..1, -(Complex.sin ((α : ℂ) + (t : ℂ) * z) * z) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => Complex.cos ((α : ℂ) + (s : ℂ) * z))
            (-(Complex.sin ((α : ℂ) + (t : ℂ) * z) * z)) t := by
        intro t _
        have hlin : HasDerivAt (fun s : ℝ => (α : ℂ) + (s : ℂ) * z) z t := by
          simpa using (((hasDerivAt_id t).ofReal_comp).mul_const z).const_add (α : ℂ)
        exact ((Complex.hasDerivAt_cos _).comp t hlin).congr_deriv (by ring)
      have hint : IntervalIntegrable (fun t : ℝ => -(Complex.sin ((α : ℂ) + (t : ℂ) * z) * z)) volume 0 1 :=
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
    rw [hftc]
    calc ‖∫ t : ℝ in (0 : ℝ)..1, -(Complex.sin ((α : ℂ) + (t : ℂ) * z) * z)‖
        ≤ ∫ t : ℝ in (0 : ℝ)..1, ‖-(Complex.sin ((α : ℂ) + (t : ℂ) * z) * z)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _t : ℝ in (0 : ℝ)..1, (Real.exp ρ_w * ρ_w) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (Continuous.intervalIntegrable (by fun_prop) 0 1) intervalIntegrable_const fun t ht => ?_
          rw [norm_neg, norm_mul]
          have hsin_le : ‖Complex.sin ((α : ℂ) + (t : ℂ) * z)‖ ≤ Real.exp ρ_w := by
            rw [Complex.sin]
            have h1 : ‖Complex.exp (-((α : ℂ) + (t : ℂ) * z) * Complex.I)‖ ≤ Real.exp ρ_w := by
              rw [Complex.norm_exp]
              refine Real.exp_le_exp.mpr ?_
              have hre : (-((α : ℂ) + (t : ℂ) * z) * Complex.I).re = t * z.im := by
                simp [Complex.mul_re]
              rw [hre]
              calc t * z.im ≤ 1 * |z.im| := by
                    have hle : z.im ≤ |z.im| := le_abs_self _
                    nlinarith [ht.1, ht.2, abs_nonneg z.im]
                _ ≤ ‖z‖ := by rw [one_mul]; exact Complex.abs_im_le_norm z
                _ ≤ ρ_w := hz
            have h2 : ‖Complex.exp (((α : ℂ) + (t : ℂ) * z) * Complex.I)‖ ≤ Real.exp ρ_w := by
              rw [Complex.norm_exp]
              refine Real.exp_le_exp.mpr ?_
              have hre : ((((α : ℂ) + (t : ℂ) * z) * Complex.I)).re = -(t * z.im) := by
                simp [Complex.mul_re]
              rw [hre]
              calc -(t * z.im) ≤ 1 * |z.im| := by
                    have hle : -z.im ≤ |z.im| := neg_le_abs _
                    nlinarith [ht.1, ht.2, abs_nonneg z.im]
                _ ≤ ‖z‖ := by rw [one_mul]; exact Complex.abs_im_le_norm z
                _ ≤ ρ_w := hz
            calc ‖(Complex.exp (-((α : ℂ) + (t : ℂ) * z) * Complex.I) -
                    Complex.exp (((α : ℂ) + (t : ℂ) * z) * Complex.I)) * Complex.I / 2‖
                = ‖Complex.exp (-((α : ℂ) + (t : ℂ) * z) * Complex.I) -
                    Complex.exp (((α : ℂ) + (t : ℂ) * z) * Complex.I)‖ / 2 := by
                  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
              _ ≤ (Real.exp ρ_w + Real.exp ρ_w) / 2 :=
                  div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h1 h2)) zero_le_two
              _ = Real.exp ρ_w := by ring
          exact mul_le_mul hsin_le hz (norm_nonneg z) (Real.exp_pos _).le
      _ = Real.exp ρ_w * ρ_w := by simp
  have hdist : ‖(((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z)) - (Real.cos α : ℂ)‖ <
      (1 - Real.cos α) / 2 := by
    have hsplit : (((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z)) - (Real.cos α : ℂ) =
        (((1 - ε) * ζ + ((1 - ε) * ζ)⁻¹) - (ζ + ζ⁻¹)) - (Complex.cos ((α : ℂ) + z) - Complex.cos (α : ℂ)) := by
      rw [hζ_sum, ← Complex.ofReal_cos]; push_cast; ring
    rw [hsplit]
    calc ‖(((1 - ε) * ζ + ((1 - ε) * ζ)⁻¹) - (ζ + ζ⁻¹)) - (Complex.cos ((α : ℂ) + z) - Complex.cos (α : ℂ))‖
        ≤ ‖((1 - ε) * ζ + ((1 - ε) * ζ)⁻¹) - (ζ + ζ⁻¹)‖ + ‖Complex.cos ((α : ℂ) + z) - Complex.cos (α : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ 3 * ρ_ε + Real.exp ρ_w * ρ_w := add_le_add hterm_ε hterm_w
      _ < (1 - Real.cos α) / 2 := hpolydisk
  refine ⟨hs_ne, hdist, mem_isingSlitDomain_of_re_gt_neg_one ?_ (Or.inr ?_)⟩
  · have hre_sub : |((((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z)) - (Real.cos α : ℂ)).re| <
        (1 - Real.cos α) / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hdist
    rw [Complex.sub_re, Complex.ofReal_re] at hre_sub
    linarith [(abs_lt.mp hre_sub).1]
  · intro hre1
    have hre_sub : |((((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z)) - (Real.cos α : ℂ)).re| <
        (1 - Real.cos α) / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hdist
    rw [Complex.sub_re, Complex.ofReal_re, hre1, abs_of_pos (sub_pos.mpr hc_lt1)] at hre_sub
    linarith

/-- **All 6 Exact Physical Saddle Derivatives of `isingDisp` at `(ε, w) = (0, α)`:**
For `α ∈ (0, π/2)`, `ζ = exp(i α)`, `c = cos α`, `u = sin α`, `D = i c / u`:
1. `γ(0, α) = -i α`
2. `∂_ε γ(0, α) = 2`
3. `∂_w γ(0, α) = i`
4. `∂_w² γ(0, α) = 2 D`
5. `∂_ε ∂_w γ(0, α) = 2 c / u`
6. `∂_ε² γ(0, α) = 2 (1 - D)`
7. `∂_w³ γ(0, α) = 6 i c^2 / u^2`.
Proved 100% unconditionally directly from `isingGamma` and `hasDerivAt_isingGamma`! -/
public theorem isingDisp_saddle_six_derivatives {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let c : ℂ := (Real.cos α : ℂ)
    let u : ℂ := (Real.sin α : ℂ)
    let D : ℂ := Complex.I * c / u
    isingDispRay ζ 0 (α : ℂ) = -Complex.I * (α : ℂ) ∧
    HasDerivAt (fun ε => isingDispRay ζ ε (α : ℂ)) 2 0 ∧
    HasDerivAt (fun w => isingDispRay ζ 0 w) Complex.I (α : ℂ) ∧
    HasDerivAt (fun w => deriv (fun z => isingDispRay ζ 0 z) w) (2 * D) (α : ℂ) ∧
    HasDerivAt (fun ε => deriv (fun z => isingDispRay ζ ε z) (α : ℂ)) (2 * c / u) 0 ∧
    HasDerivAt (fun ε => deriv (fun t => isingDispRay ζ t (α : ℂ)) ε) (2 * (1 - D)) 0 ∧
    HasDerivAt (fun w => iteratedDeriv 2 (fun z => isingDispRay ζ 0 z) w)
      (6 * Complex.I * c ^ 2 / u ^ 2) (α : ℂ) := by
  intro ζ c u D
  have hc_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hu_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hc_lt1 : Real.cos α < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h
  have hu_ne : u ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ_sum : ζ + ζ⁻¹ = 2 * c := by
    dsimp only [ζ, c]
    rw [← Complex.exp_neg,
      show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
      show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hζ_diff : -ζ + ζ⁻¹ = -2 * Complex.I * u := by
    dsimp only [ζ, u]
    rw [← Complex.exp_neg,
      show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
      show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hζ_inv : ζ⁻¹ = c - Complex.I * u := by
    dsimp only [ζ, c, u]
    rw [← Complex.exp_neg, show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have harg0 : (1 - (0 : ℂ)) * ζ + ((1 - (0 : ℂ)) * ζ)⁻¹ - Complex.cos (α : ℂ) = c := by
    simp only [sub_zero, one_mul, hζ_sum, ← Complex.ofReal_cos]; dsimp only [c]; ring
  have harg0' : ζ + ζ⁻¹ - Complex.cos (α : ℂ) = c := by simpa using harg0
  have hc_slit : c ∈ isingSlitDomain :=
    mem_isingSlitDomain_of_re_gt_neg_one (by show -1 < Real.cos α; linarith)
      (Or.inr (by show Real.cos α ≠ 1; linarith))
  -- (1) Value `γ(0, α) = -i α`
  have hval : isingDispRay ζ 0 (α : ℂ) = -Complex.I * (α : ℂ) := by
    unfold isingDispRay isingDisp
    rw [harg0]
    dsimp only [c]
    rw [isingGamma_of_real_Ioo (by linarith) hc_lt1,
      Real.arccos_cos hα.1.le (by linarith [hα.2, Real.pi_pos])]
  have hsinh0 : Complex.sinh (isingDispRay ζ 0 (α : ℂ)) = -Complex.I * u := by
    rw [hval, show -Complex.I * (α : ℂ) = -((α : ℂ) * Complex.I) by ring, Complex.sinh_neg,
      Complex.sinh_mul_I, ← Complex.ofReal_sin]
    dsimp only [u]; ring
  have hcosh0 : Complex.cosh (isingDispRay ζ 0 (α : ℂ)) = c := by
    unfold isingDispRay isingDisp; rw [harg0, cosh_isingGamma hc_slit]
  -- Local slit membership in a neighborhood of `(0, α)`!
  have hopen_w : {w : ℂ | ζ + ζ⁻¹ - Complex.cos w ∈ isingSlitDomain} ∈ 𝓝 (α : ℂ) :=
    (isingSlitDomain_isOpen.preimage (by fun_prop)).mem_nhds (by
      show ζ + ζ⁻¹ - Complex.cos (α : ℂ) ∈ isingSlitDomain
      rw [harg0']; exact hc_slit)
  have hopen_ε : {ε : ℂ | 1 - ε ≠ 0 ∧ (1 - ε) * ζ + ((1 - ε) * ζ)⁻¹ - Complex.cos (α : ℂ) ∈ isingSlitDomain} ∈ 𝓝 (0 : ℂ) := by
    have h1 : IsOpen {ε : ℂ | 1 - ε ≠ 0} := isOpen_ne.preimage (by fun_prop)
    have h2 : ContinuousOn (fun ε : ℂ => (1 - ε) * ζ + ((1 - ε) * ζ)⁻¹ - Complex.cos (α : ℂ))
        {ε : ℂ | 1 - ε ≠ 0} :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
        (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).inv₀
          fun ε hε => mul_ne_zero hε hζ_ne) |>.sub continuousOn_const
    exact (h2.isOpen_inter_preimage h1 isingSlitDomain_isOpen).mem_nhds
      ⟨by norm_num, by show (1 - (0 : ℂ)) * ζ + ((1 - (0 : ℂ)) * ζ)⁻¹ - Complex.cos (α : ℂ) ∈ isingSlitDomain; rw [harg0]; exact hc_slit⟩
  -- Explicit formula for `∂_w γ(0, w)` near `w = α`: `sin w / sinh(γ(0, w))`
  have hd_w_nhd : ∀ w ∈ {w : ℂ | ζ + ζ⁻¹ - Complex.cos w ∈ isingSlitDomain},
      HasDerivAt (fun z => isingDispRay ζ 0 z)
        (Complex.sin w / Complex.sinh (isingDispRay ζ 0 w)) w := by
    intro w hw
    have h1 : HasDerivAt (fun z : ℂ => (1 - (0 : ℂ)) * ζ + ((1 - (0 : ℂ)) * ζ)⁻¹ - Complex.cos z)
        (Complex.sin w) w := by
      simpa using (Complex.hasDerivAt_cos w).const_sub _
    have h2 := (hasDerivAt_isingGamma (by simpa using hw)).comp w h1
    refine h2.congr_deriv ?_; unfold isingDispRay isingDisp; ring
  -- Explicit formula for `∂_ε γ(ε, α)` near `ε = 0`: `(-ζ + (1 - ε)⁻² ζ⁻¹) / sinh(γ(ε, α))`
  have hd_ε_nhd : ∀ ε ∈ {ε : ℂ | 1 - ε ≠ 0 ∧ (1 - ε) * ζ + ((1 - ε) * ζ)⁻¹ - Complex.cos (α : ℂ) ∈ isingSlitDomain},
      HasDerivAt (fun t => isingDispRay ζ t (α : ℂ))
        ((-ζ + ((1 - ε) ^ 2)⁻¹ * ζ⁻¹) / Complex.sinh (isingDispRay ζ ε (α : ℂ))) ε := by
    intro ε hε
    have h1 : HasDerivAt (fun t : ℂ => (1 - t) * ζ) (-ζ) ε := by
      simpa using ((hasDerivAt_id ε).const_sub (1 : ℂ)).mul_const ζ
    have h2 : HasDerivAt (fun t : ℂ => ((1 - t) * ζ)⁻¹) (((1 - ε) ^ 2)⁻¹ * ζ⁻¹) ε := by
      refine (h1.inv (mul_ne_zero hε.1 hζ_ne)).congr_deriv ?_
      field_simp [hε.1, hζ_ne]
    have harg := (h1.add h2).sub_const (Complex.cos (α : ℂ))
    refine ((hasDerivAt_isingGamma hε.2).comp ε harg).congr_deriv ?_
    unfold isingDispRay isingDisp; ring
  -- (2) `∂_ε γ(0, α) = 2`
  have hd_ε0 : HasDerivAt (fun ε => isingDispRay ζ ε (α : ℂ)) 2 0 := by
    have h := hd_ε_nhd 0 (mem_of_mem_nhds hopen_ε)
    refine h.congr_deriv ?_
    rw [hsinh0]; simp only [sub_zero, one_pow, inv_one, one_mul, hζ_diff]
    field_simp [hu_ne]
  -- (3) `∂_w γ(0, α) = I`
  have hd_w0 : HasDerivAt (fun w => isingDispRay ζ 0 w) Complex.I (α : ℂ) := by
    have h := hd_w_nhd (α : ℂ) (mem_of_mem_nhds hopen_w)
    refine h.congr_deriv ?_
    rw [hsinh0, ← Complex.ofReal_sin]; dsimp only [u]
    field_simp [hu_ne]
    rw [Complex.I_sq]
  -- (4) `∂_w² γ(0, w)` explicitly on the neighborhood of `α`:
  have hdw_eq : (fun w => deriv (fun z => isingDispRay ζ 0 z) w) =ᶠ[𝓝 (α : ℂ)]
      fun w => Complex.sin w / Complex.sinh (isingDispRay ζ 0 w) := by
    filter_upwards [hopen_w] with w hw; exact (hd_w_nhd w hw).deriv
  have hd_ww_nhd : ∀ w ∈ {w : ℂ | ζ + ζ⁻¹ - Complex.cos w ∈ isingSlitDomain},
      HasDerivAt (fun z => Complex.sin z / Complex.sinh (isingDispRay ζ 0 z))
        ((Complex.cos w * Complex.sinh (isingDispRay ζ 0 w) ^ 2 -
            Complex.sin w ^ 2 * Complex.cosh (isingDispRay ζ 0 w)) /
          Complex.sinh (isingDispRay ζ 0 w) ^ 3) w := by
    intro w hw
    have hsh_ne : Complex.sinh (isingDispRay ζ 0 w) ≠ 0 := sinh_isingGamma_ne_zero (by simpa using hw)
    have hsh_d : HasDerivAt (fun z => Complex.sinh (isingDispRay ζ 0 z))
        (Complex.cosh (isingDispRay ζ 0 w) * (Complex.sin w / Complex.sinh (isingDispRay ζ 0 w))) w :=
      (Complex.hasDerivAt_sinh _).comp w (hd_w_nhd w hw)
    refine ((Complex.hasDerivAt_sin w).div hsh_d hsh_ne).congr_deriv ?_
    field_simp [hsh_ne]
  have hd_ww0 : HasDerivAt (fun w => deriv (fun z => isingDispRay ζ 0 z) w) (2 * D) (α : ℂ) := by
    have h := (hd_ww_nhd (α : ℂ) (mem_of_mem_nhds hopen_w)).congr_of_eventuallyEq hdw_eq
    refine h.congr_deriv ?_
    rw [hsinh0, hcosh0, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp only [c, u, D]
    have hI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    have hI3 : (-Complex.I) ^ 3 = Complex.I := by
      calc (-Complex.I) ^ 3 = (-Complex.I) ^ 2 * (-Complex.I) := by ring
        _ = (-1 : ℂ) * (-Complex.I) := by rw [hI2]
        _ = Complex.I := by ring
    rw [mul_pow, mul_pow, hI2, hI3]
    field_simp [hu_ne]
    ring_nf; simp [Complex.I_sq]
  -- (5) `∂_ε (∂_w γ(ε, α))|_{ε=0} = 2 c / u`
  have hd_wε_eq : (fun ε => deriv (fun z => isingDispRay ζ ε z) (α : ℂ)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => u / Complex.sinh (isingDispRay ζ ε (α : ℂ)) := by
    filter_upwards [hopen_ε] with ε hε
    have h1 : HasDerivAt (fun z : ℂ => (1 - ε) * ζ + ((1 - ε) * ζ)⁻¹ - Complex.cos z)
        (Complex.sin (α : ℂ)) (α : ℂ) := by
      simpa using (Complex.hasDerivAt_cos (α : ℂ)).const_sub _
    have h2 : HasDerivAt (fun z => isingDispRay ζ ε z)
        (u / Complex.sinh (isingDispRay ζ ε (α : ℂ))) (α : ℂ) := by
      refine ((hasDerivAt_isingGamma hε.2).comp (α : ℂ) h1).congr_deriv ?_
      rw [← Complex.ofReal_sin]; dsimp only [u, isingDispRay, isingDisp]; ring
    exact h2.deriv
  have hd_wε0 : HasDerivAt (fun ε => deriv (fun z => isingDispRay ζ ε z) (α : ℂ)) (2 * c / u) 0 := by
    have hsh_ne : Complex.sinh (isingDispRay ζ 0 (α : ℂ)) ≠ 0 := by
      rw [hsinh0]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu_ne
    have hsh_d : HasDerivAt (fun ε => Complex.sinh (isingDispRay ζ ε (α : ℂ))) (c * 2) 0 := by
      simpa [Function.comp_def, hcosh0] using (Complex.hasDerivAt_sinh _).comp 0 hd_ε0
    have hdiv := ((hasDerivAt_const (0 : ℂ) u).div hsh_d hsh_ne).congr_of_eventuallyEq hd_wε_eq
    refine hdiv.congr_deriv ?_
    rw [hsinh0, mul_pow, neg_sq, Complex.I_sq]
    field_simp [hu_ne]; ring
  -- (6) `∂_ε² γ(0, α) = 2 (1 - D)`
  have hd_ε_eq : (fun ε => deriv (fun t => isingDispRay ζ t (α : ℂ)) ε) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => (-ζ + ((1 - ε) ^ 2)⁻¹ * ζ⁻¹) / Complex.sinh (isingDispRay ζ ε (α : ℂ)) := by
    filter_upwards [hopen_ε] with ε hε; exact (hd_ε_nhd ε hε).deriv
  have hd_εε0 : HasDerivAt (fun ε => deriv (fun t => isingDispRay ζ t (α : ℂ)) ε) (2 * (1 - D)) 0 := by
    have hsh_ne : Complex.sinh (isingDispRay ζ 0 (α : ℂ)) ≠ 0 := by
      rw [hsinh0]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu_ne
    have hnum_d : HasDerivAt (fun ε : ℂ => -ζ + ((1 - ε) ^ 2)⁻¹ * ζ⁻¹) (2 * ζ⁻¹) 0 := by
      have h1 : HasDerivAt (fun ε : ℂ => (1 - ε) ^ 2) (-2 : ℂ) 0 :=
        (((hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)).pow 2).congr_deriv (by norm_num)
      have h2 := (h1.inv (by norm_num : (1 - (0 : ℂ)) ^ 2 ≠ 0)).mul_const ζ⁻¹
      refine (h2.const_add (-ζ)).congr_deriv ?_; norm_num
    have hsh_d : HasDerivAt (fun ε => Complex.sinh (isingDispRay ζ ε (α : ℂ))) (c * 2) 0 := by
      simpa [Function.comp_def, hcosh0] using (Complex.hasDerivAt_sinh _).comp 0 hd_ε0
    have hdiv := (hnum_d.div hsh_d hsh_ne).congr_of_eventuallyEq hd_ε_eq
    refine hdiv.congr_deriv ?_
    rw [hsinh0]; simp only [sub_zero, one_pow, inv_one, one_mul]
    rw [hζ_diff, hζ_inv]
    dsimp only [D]
    rw [mul_pow, neg_sq, Complex.I_sq]
    field_simp [hu_ne]; ring_nf; simp [Complex.I_sq]
  -- (7) `∂_w³ γ(0, α) = 6 i c^2 / u^2`
  have hopen_w_isOpen : IsOpen {w : ℂ | ζ + ζ⁻¹ - Complex.cos w ∈ isingSlitDomain} :=
    isingSlitDomain_isOpen.preimage (continuous_const.sub Complex.continuous_cos)
  have hd_ww_eq : (fun w => iteratedDeriv 2 (fun z => isingDispRay ζ 0 z) w) =ᶠ[𝓝 (α : ℂ)]
      fun w => (Complex.cos w * Complex.sinh (isingDispRay ζ 0 w) ^ 2 -
          Complex.sin w ^ 2 * Complex.cosh (isingDispRay ζ 0 w)) /
        Complex.sinh (isingDispRay ζ 0 w) ^ 3 := by
    filter_upwards [hopen_w] with w hw
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hloc : deriv (fun z => isingDispRay ζ 0 z) =ᶠ[𝓝 w]
        fun z => Complex.sin z / Complex.sinh (isingDispRay ζ 0 z) := by
      filter_upwards [hopen_w_isOpen.mem_nhds hw] with z hz
      exact (hd_w_nhd z hz).deriv
    rw [hloc.deriv_eq, (hd_ww_nhd w hw).deriv]
  have hd_www0 : HasDerivAt (fun w => iteratedDeriv 2 (fun z => isingDispRay ζ 0 z) w)
      (6 * Complex.I * c ^ 2 / u ^ 2) (α : ℂ) := by
    have hsh_ne : Complex.sinh (isingDispRay ζ 0 (α : ℂ)) ≠ 0 := by
      rw [hsinh0]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu_ne
    have hsh_d : HasDerivAt (fun w => Complex.sinh (isingDispRay ζ 0 w)) (c * Complex.I) (α : ℂ) := by
      simpa [Function.comp_def, hcosh0] using (Complex.hasDerivAt_sinh _).comp (α : ℂ) hd_w0
    have hch_d : HasDerivAt (fun w => Complex.cosh (isingDispRay ζ 0 w)) ((-Complex.I * u) * Complex.I) (α : ℂ) := by
      simpa [Function.comp_def, hsinh0] using (Complex.hasDerivAt_cosh _).comp (α : ℂ) hd_w0
    -- Derivative of the numerator `cos w * sinh^2 γ - sin^2 w * cosh γ` vanishes identically at `w = α`!
    have hnum_d : HasDerivAt
        (fun w => Complex.cos w * Complex.sinh (isingDispRay ζ 0 w) ^ 2 -
          Complex.sin w ^ 2 * Complex.cosh (isingDispRay ζ 0 w)) 0 (α : ℂ) := by
      have ha := (Complex.hasDerivAt_cos (α : ℂ)).mul (hsh_d.pow 2)
      have hb := ((Complex.hasDerivAt_sin (α : ℂ)).pow 2).mul hch_d
      refine (ha.sub hb).congr_deriv ?_
      simp only [Pi.pow_apply]
      rw [hsinh0, hcosh0, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      dsimp only [c, u]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -2 * c ^ 2 * u * hI2
    have hden_d : HasDerivAt (fun w => Complex.sinh (isingDispRay ζ 0 w) ^ 3)
        (3 * (-Complex.I * u) ^ 2 * (c * Complex.I)) (α : ℂ) :=
      (hsh_d.pow 3).congr_deriv (by rw [hsinh0]; ring)
    have hdiv := (hnum_d.div hden_d (pow_ne_zero 3 hsh_ne)).congr_of_eventuallyEq hd_ww_eq
    refine hdiv.congr_deriv ?_
    rw [hsinh0, hcosh0, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp only [c, u]
    field_simp [hu_ne]
    ring_nf; simp [Complex.I_sq]; ring
  exact ⟨hval, hd_ε0, hd_w0, hd_ww0, hd_wε0, hd_εε0, hd_www0⟩

/-! ### Section 3.2: Unconditional Proof of `mehta_hermite_sphere_integral_eq` -/

/-- Monic probabilists' Hermite polynomials `He_0 = 1`, `He_{n+1} = X * He_n - He_n'`. -/
@[expose] noncomputable def probHermite : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => Polynomial.X * probHermite n - Polynomial.derivative (probHermite n)

lemma probHermite_monic_and_natDegree :
    ∀ n : ℕ, (probHermite n).Monic ∧ (probHermite n).natDegree = n
  | 0 => ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
  | n + 1 => by
    obtain ⟨hm, hd⟩ := probHermite_monic_and_natDegree n
    have hX : (Polynomial.X * probHermite n).Monic := Polynomial.monic_X.mul hm
    have hXd : (Polynomial.X * probHermite n).natDegree = n + 1 := by
      rw [Polynomial.natDegree_X_mul hm.ne_zero, hd]
    have hder_lt : (Polynomial.derivative (probHermite n)).natDegree <
        (Polynomial.X * probHermite n).natDegree := by
      rw [hXd]
      exact lt_of_le_of_lt (Polynomial.natDegree_derivative_le _) (by omega)
    refine ⟨?_, ?_⟩
    · unfold probHermite
      rw [Polynomial.Monic, Polynomial.leadingCoeff_sub_of_degree_lt
        (Polynomial.degree_lt_degree hder_lt)]
      exact hX.leadingCoeff
    · unfold probHermite
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hder_lt, hXd]

lemma hasDerivAt_probHermite_mul_gauss (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (probHermite n).eval t * Real.exp (-t ^ 2 / 2))
      (-((probHermite (n + 1)).eval x * Real.exp (-x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun t : ℝ => (probHermite n).eval t)
      ((Polynomial.derivative (probHermite n)).eval x) x :=
    (probHermite n).hasDerivAt x
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
    have hpow : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      refine this.congr_deriv ?_; ring
    simpa [mul_comm] using hpow.exp
  refine (h1.mul h2).congr_deriv ?_
  simp only [probHermite, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
  ring

private lemma tendsto_abs_pow_mul_exp_neg_half_sq_zero (k : ℕ) :
    Tendsto (fun x : ℝ => |x| ^ k * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => |x| ^ k * Real.exp (-x ^ 2 / 2)) atBot (𝓝 0) := by
  have hpos : Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have hdom : ∀ᶠ x : ℝ in atTop, ‖x ^ k * Real.exp (-x ^ 2 / 2)‖ ≤ x ^ k * Real.exp (-x) := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    have hlim : Tendsto (fun x : ℝ => x ^ k * Real.exp (-x)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    exact squeeze_zero_norm' hdom hlim
  constructor
  · refine hpos.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [abs_of_nonneg hx]
  · have hneg : Tendsto (fun x : ℝ => (-x) ^ k * Real.exp (-(-x) ^ 2 / 2)) atBot (𝓝 0) :=
      hpos.comp tendsto_neg_atBot_atTop
    refine hneg.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    rw [abs_of_nonpos hx, neg_sq]

private lemma integrable_pow_mul_exp_neg_half_sq (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-x ^ 2 / 2)) volume := by
  have hdom : Integrable (fun x : ℝ => (Real.exp 1 * (k.factorial : ℝ)) *
      Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (-x ^ 2 / 2) =
      Real.exp (-(1 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hpow : |x| ^ k ≤ (k.factorial : ℝ) * Real.exp |x| := by
    have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact (div_le_iff₀ hfac).mp h |>.trans_eq (mul_comm _ _)
  have hquad : |x| + -(1 / 4 : ℝ) * x ^ 2 ≤ 1 := by
    have hsq : 0 ≤ (|x| / 2 - 1) ^ 2 := sq_nonneg _
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  calc |x| ^ k * Real.exp (-(1 / 4 : ℝ) * x ^ 2)
      ≤ ((k.factorial : ℝ) * Real.exp |x|) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * Real.exp (|x| + -(1 / 4 : ℝ) * x ^ 2) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ (k.factorial : ℝ) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (Nat.cast_nonneg _)
    _ = Real.exp 1 * (k.factorial : ℝ) := mul_comm _ _

private lemma integrable_poly_mul_gauss (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => P.eval x * Real.exp (-x ^ 2 / 2)) volume := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun x : ℝ => (p + q).eval x * Real.exp (-x ^ 2 / 2)) =
        fun x => p.eval x * Real.exp (-x ^ 2 / 2) + q.eval x * Real.exp (-x ^ 2 / 2) := by
      ext x; simp [add_mul]
    rw [heq]; exact hp.add hq
  | monomial k c =>
    have heq : (fun x : ℝ => (Polynomial.monomial k c).eval x * Real.exp (-x ^ 2 / 2)) =
        fun x => c * (x ^ k * Real.exp (-x ^ 2 / 2)) := by
      ext x; simp [Polynomial.eval_monomial]; ring
    rw [heq]; exact (integrable_pow_mul_exp_neg_half_sq k).const_mul c

private lemma tendsto_poly_mul_gauss_zero (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => P.eval x * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => P.eval x * Real.exp (-x ^ 2 / 2)) atBot (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun x : ℝ => (p + q).eval x * Real.exp (-x ^ 2 / 2)) =
        fun x => p.eval x * Real.exp (-x ^ 2 / 2) + q.eval x * Real.exp (-x ^ 2 / 2) := by
      ext x; simp [add_mul]
    rw [heq]
    exact ⟨by simpa using hp.1.add hq.1, by simpa using hp.2.add hq.2⟩
  | monomial k c =>
    have heq : (fun x : ℝ => (Polynomial.monomial k c).eval x * Real.exp (-x ^ 2 / 2)) =
        fun x => c * (x ^ k * Real.exp (-x ^ 2 / 2)) := by
      ext x; simp [Polynomial.eval_monomial]; ring
    rw [heq]
    have hlim := tendsto_abs_pow_mul_exp_neg_half_sq_zero k
    have h1 : Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]) hlim.1
    have h2 : Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2 / 2)) atBot (𝓝 0) :=
      squeeze_zero_norm (fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]) hlim.2
    exact ⟨by simpa using h1.const_mul c, by simpa using h2.const_mul c⟩

lemma integral_probHermite_mul_poly_gauss :
    ∀ (m : ℕ) (Q : Polynomial ℝ),
      ∫ x : ℝ, (probHermite m).eval x * Q.eval x * Real.exp (-x ^ 2 / 2) =
        ∫ x : ℝ, (Polynomial.derivative^[m] Q).eval x * Real.exp (-x ^ 2 / 2)
  | 0, Q => by simp [probHermite]
  | m + 1, Q => by
    -- 1D IBP on `ℝ`: `∫ d/dx [Q(x) * He_m(x) * exp(-x^2/2)] dx = 0`!
    have hd : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ => Q.eval t * ((probHermite m).eval t * Real.exp (-t ^ 2 / 2)))
          ((Polynomial.derivative Q).eval x * ((probHermite m).eval x * Real.exp (-x ^ 2 / 2)) -
            Q.eval x * ((probHermite (m + 1)).eval x * Real.exp (-x ^ 2 / 2))) x := fun x => by
      have h := (Q.hasDerivAt x).mul (hasDerivAt_probHermite_mul_gauss m x)
      refine h.congr_deriv ?_; ring
    have hint1 : Integrable (fun x : ℝ =>
        (Polynomial.derivative Q).eval x * ((probHermite m).eval x * Real.exp (-x ^ 2 / 2))) volume := by
      have heq : (fun x : ℝ => (Polynomial.derivative Q).eval x * ((probHermite m).eval x * Real.exp (-x ^ 2 / 2))) =
          fun x => (Polynomial.derivative Q * probHermite m).eval x * Real.exp (-x ^ 2 / 2) := by
        ext x; simp [mul_assoc]
      rw [heq]; exact integrable_poly_mul_gauss _
    have hint2 : Integrable (fun x : ℝ =>
        Q.eval x * ((probHermite (m + 1)).eval x * Real.exp (-x ^ 2 / 2))) volume := by
      have heq : (fun x : ℝ => Q.eval x * ((probHermite (m + 1)).eval x * Real.exp (-x ^ 2 / 2))) =
          fun x => (Q * probHermite (m + 1)).eval x * Real.exp (-x ^ 2 / 2) := by
        ext x; simp [mul_assoc]
      rw [heq]; exact integrable_poly_mul_gauss _
    have hlim := tendsto_poly_mul_gauss_zero (Q * probHermite m)
    have hlim_rew : (fun t : ℝ => Q.eval t * ((probHermite m).eval t * Real.exp (-t ^ 2 / 2))) =
        fun t => (Q * probHermite m).eval t * Real.exp (-t ^ 2 / 2) := by
      ext t; simp [mul_assoc]
    have hibp : ∫ x : ℝ,
        ((Polynomial.derivative Q).eval x * ((probHermite m).eval x * Real.exp (-x ^ 2 / 2)) -
          Q.eval x * ((probHermite (m + 1)).eval x * Real.exp (-x ^ 2 / 2))) = 0 := by
      have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hd (hint1.sub hint2)
        (hlim_rew ▸ hlim.2) (hlim_rew ▸ hlim.1)
      simpa using h
    rw [integral_sub hint1 hint2] at hibp
    have heq_ibp : (∫ x : ℝ, (probHermite (m + 1)).eval x * Q.eval x * Real.exp (-x ^ 2 / 2)) =
        ∫ x : ℝ, (probHermite m).eval x * (Polynomial.derivative Q).eval x * Real.exp (-x ^ 2 / 2) := by
      have h1 : (∫ x : ℝ, (probHermite (m + 1)).eval x * Q.eval x * Real.exp (-x ^ 2 / 2)) =
          ∫ x : ℝ, Q.eval x * ((probHermite (m + 1)).eval x * Real.exp (-x ^ 2 / 2)) :=
        integral_congr_ae (Eventually.of_forall fun x => by ring)
      have h2 : (∫ x : ℝ, (probHermite m).eval x * (Polynomial.derivative Q).eval x * Real.exp (-x ^ 2 / 2)) =
          ∫ x : ℝ, (Polynomial.derivative Q).eval x * ((probHermite m).eval x * Real.exp (-x ^ 2 / 2)) :=
        integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [h1, h2]; linarith
    rw [heq_ibp, integral_probHermite_mul_poly_gauss m (Polynomial.derivative Q),
      Function.iterate_succ_apply]

/-- **Exact Gaussian Orthogonality of Monic Probabilists' Hermite Polynomials:**
`∫ He_m(x) He_n(x) e^{-x^2/2} dx = √(2π) * m! * δ_{m, n}`. -/
public theorem probHermite_orthogonality (m n : ℕ) :
    ∫ x : ℝ, (probHermite m).eval x * (probHermite n).eval x * Real.exp (-x ^ 2 / 2) =
      if m = n then Real.sqrt (2 * Real.pi) * (m.factorial : ℝ) else 0 := by
  have hgauss : ∫ x : ℝ, Real.exp (-x ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
    have h := integral_gaussian (1 / 2 : ℝ)
    have h1 : (fun x : ℝ => Real.exp (-x ^ 2 / 2)) = fun x => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; congr 1; ring
    rw [h1, h]; congr 1; ring
  have hiter_deriv_monic : ∀ (k : ℕ) (P : Polynomial ℝ), P.Monic → P.natDegree = k →
      Polynomial.derivative^[k] P = Polynomial.C (k.factorial : ℝ) := by
    intro k P hPm hPd
    ext j
    rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C]
    by_cases hj : j = 0
    · subst hj
      simp only [zero_add, ↓reduceIte, ← hPd, hPm.coeff_natDegree, Nat.descFactorial_self,
        nsmul_eq_mul, mul_one]
    · simp only [hj, ↓reduceIte]
      have hgt : P.natDegree < j + k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, smul_zero]
  have hiter_deriv_lt : ∀ (k : ℕ) (P : Polynomial ℝ), P.natDegree < k →
      Polynomial.derivative^[k] P = 0 := by
    intro k P hlt
    ext j
    rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_zero]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · simp only [hmn.ne, ↓reduceIte]
    have hsymm : (∫ x : ℝ, (probHermite m).eval x * (probHermite n).eval x * Real.exp (-x ^ 2 / 2)) =
        ∫ x : ℝ, (probHermite n).eval x * (probHermite m).eval x * Real.exp (-x ^ 2 / 2) :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hsymm, integral_probHermite_mul_poly_gauss,
      hiter_deriv_lt n (probHermite m) (by rw [(probHermite_monic_and_natDegree m).2]; exact hmn)]
    simp
  · simp only [↓reduceIte]
    rw [integral_probHermite_mul_poly_gauss,
      hiter_deriv_monic m (probHermite m) (probHermite_monic_and_natDegree m).1
        (probHermite_monic_and_natDegree m).2]
    simp only [Polynomial.eval_C, integral_const_mul, hgauss]
    ring
  · simp only [hnm.ne', ↓reduceIte]
    rw [integral_probHermite_mul_poly_gauss,
      hiter_deriv_lt m (probHermite n) (by rw [(probHermite_monic_and_natDegree n).2]; exact hnm)]
    simp

/-- Upper-unitriangular polynomial basis reduction:
`det (He_j(x_i))_{i, j} = det (x_i^j)_{i, j} = det (vandermonde x)`. -/
lemma det_probHermite_eq_vandermonde (p : ℕ) (x : Fin p → ℝ) :
    Matrix.det (Matrix.of fun i j : Fin p => (probHermite j.val).eval (x i)) =
      Matrix.det (Matrix.vandermonde x) := by
  let U : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun k j => (probHermite j.val).coeff k.val
  have hmul : (Matrix.of fun i j : Fin p => (probHermite j.val).eval (x i)) =
      Matrix.vandermonde x * U := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, U]
    rw [Polynomial.eval_eq_sum_range' (n := p)
      (by rw [(probHermite_monic_and_natDegree j.val).2]; exact j.isLt)]
    rw [Fin.sum_univ_eq_sum_range (fun k => x i ^ k * (probHermite j.val).coeff k) p]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hU_tri : U.BlockTriangular id := by
    intro k j hkj
    simp only [id_eq] at hkj
    simp only [U, Matrix.of_apply]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [(probHermite_monic_and_natDegree j.val).2]
    exact hkj
  have hdet_U : Matrix.det U = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun j _ => ?_
    simp only [U, Matrix.of_apply]
    have hd := (probHermite_monic_and_natDegree j.val).2
    conv_lhs => arg 2; rw [← hd]
    exact (probHermite_monic_and_natDegree j.val).1.coeff_natDegree
  rw [hmul, Matrix.det_mul, hdet_U, mul_one]

/-- Squared Vandermonde determinant `Δ(x)^2 = (∏_{i < j} (x_j - x_i))^2` on `Fin p → ℝ`. -/
@[expose] def vandermondeSq (p : ℕ) (x : Fin p → ℝ) : ℝ :=
  (∏ q ∈ Finset.univ.filter (fun q : Fin p × Fin p => q.1 < q.2), (x q.2 - x q.1)) ^ 2

lemma vandermondeSq_eq_det_sq (p : ℕ) (x : Fin p → ℝ) :
    vandermondeSq p x = (Matrix.det (Matrix.vandermonde x)) ^ 2 := by
  unfold vandermondeSq
  congr 1
  rw [Matrix.det_vandermonde]
  have hsig : (∏ i : Fin p, ∏ j ∈ Finset.Ioi i, (x j - x i)) =
      ∏ s ∈ Finset.univ.sigma (fun i : Fin p => Finset.Ioi i), (x s.2 - x s.1) :=
    (Finset.prod_sigma Finset.univ (fun i : Fin p => Finset.Ioi i) (fun s => x s.2 - x s.1)).symm
  rw [hsig]
  refine Finset.prod_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_ ?_
  · intro q hq
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (Finset.mem_filter.mp hq).2⟩
  · intro q₁ _ q₂ _ h
    cases q₁; cases q₂; simp at h; exact Prod.ext h.1 h.2
  · rintro ⟨a, b⟩ hab
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mp (Finset.mem_sigma.mp hab).2⟩, rfl⟩
  · intro _ _; rfl

/-- **Andréief / Mehta GUE Gaussian Integral Identity:**
`∫_{ℝ^p} e^{-‖x‖²/2} Δ(x)^2 dx = (2π)^{p/2} ∏_{l=1}^p l!`. -/
public theorem mehta_gaussian_integral_eq (p : ℕ) :
    ∫ x : Fin p → ℝ, (∏ i : Fin p, Real.exp (-x i ^ 2 / 2)) * vandermondeSq p x =
      (Real.sqrt (2 * Real.pi)) ^ p * ∏ l ∈ Finset.Icc 1 p, (l.factorial : ℝ) := by
  -- Rewrite `vandermondeSq` via `det (He_j(x_i))^2` and expand over `Perm (Fin p) × Perm (Fin p)`!
  have hexp : ∀ x : Fin p → ℝ,
      (∏ i : Fin p, Real.exp (-x i ^ 2 / 2)) * vandermondeSq p x =
        ∑ σ : Equiv.Perm (Fin p), ∑ τ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ i : Fin p, ((probHermite (σ i).val).eval (x i) *
              (probHermite (τ i).val).eval (x i) * Real.exp (-x i ^ 2 / 2)) := by
    intro x
    rw [vandermondeSq_eq_det_sq, ← det_probHermite_eq_vandermonde, sq, det_eq_sum_row,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  have hint_pair : ∀ σ τ : Equiv.Perm (Fin p),
      Integrable (fun x : Fin p → ℝ =>
        ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
          ∏ i : Fin p, ((probHermite (σ i).val).eval (x i) *
            (probHermite (τ i).val).eval (x i) * Real.exp (-x i ^ 2 / 2))) volume := by
    intro σ τ
    refine (Integrable.fintype_prod (μ := fun _ : Fin p => (volume : Measure ℝ))
      (f := fun i (t : ℝ) => (probHermite (σ i).val).eval t *
        (probHermite (τ i).val).eval t * Real.exp (-t ^ 2 / 2)) fun i => ?_).const_mul _
    have heq : (fun t : ℝ => (probHermite (σ i).val).eval t *
        (probHermite (τ i).val).eval t * Real.exp (-t ^ 2 / 2)) =
        fun t => (probHermite (σ i).val * probHermite (τ i).val).eval t * Real.exp (-t ^ 2 / 2) := by
      ext t; simp
    rw [heq]; exact integrable_poly_mul_gauss _
  rw [integral_finsetSum _ fun σ _ =>
    integrable_finsetSum _ fun τ _ => hint_pair σ τ]
  have hinner : ∀ σ : Equiv.Perm (Fin p),
      (∫ x : Fin p → ℝ, ∑ τ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ i : Fin p, ((probHermite (σ i).val).eval (x i) *
              (probHermite (τ i).val).eval (x i) * Real.exp (-x i ^ 2 / 2))) =
        (Real.sqrt (2 * Real.pi)) ^ p * ∏ k : Fin p, (k.val.factorial : ℝ) := by
    intro σ
    rw [integral_finsetSum _ fun τ _ => hint_pair σ τ]
    rw [Finset.sum_eq_single σ]
    · rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_fintype_prod_volume_eq_prod
          (f := fun i (t : ℝ) => (probHermite (σ i).val).eval t *
            (probHermite (σ i).val).eval t * Real.exp (-t ^ 2 / 2))]
      have hsign : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul]
      simp only [probHermite_orthogonality, ↓reduceIte, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      congr 1
      exact Fintype.prod_equiv σ _ _ fun _ => rfl
    · intro τ _ hτσ
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_fintype_prod_volume_eq_prod
          (f := fun i (t : ℝ) => (probHermite (σ i).val).eval t *
            (probHermite (τ i).val).eval t * Real.exp (-t ^ 2 / 2))]
      have hne : ∃ i : Fin p, σ i ≠ τ i := by
        by_contra hall; push Not at hall; exact hτσ (Equiv.ext fun i => (hall i).symm)
      obtain ⟨i, hi⟩ := hne
      have hzero : (∏ k : Fin p, ∫ t : ℝ, (probHermite (σ k).val).eval t *
          (probHermite (τ k).val).eval t * Real.exp (-t ^ 2 / 2)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by
          have hne_val : (σ i).val ≠ (τ i).val := fun e => hi (Fin.ext e)
          simp [probHermite_orthogonality, hne_val])
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  -- Match `p! * ∏_{k : Fin p} k! = ∏_{l ∈ Icc 1 p} l!`!
  have hprod_fac : (p.factorial : ℝ) * ∏ k : Fin p, (k.val.factorial : ℝ) =
      ∏ l ∈ Finset.Icc 1 p, (l.factorial : ℝ) := by
    rw [Fin.prod_univ_eq_prod_range (fun k => (k.factorial : ℝ)) p]
    cases p with
    | zero => simp
    | succ m =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, hrange, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      simp
  calc (p.factorial : ℝ) * ((Real.sqrt (2 * Real.pi)) ^ p * ∏ k : Fin p, (k.val.factorial : ℝ))
      = (Real.sqrt (2 * Real.pi)) ^ p * ((p.factorial : ℝ) * ∏ k : Fin p, (k.val.factorial : ℝ)) := by ring
    _ = (Real.sqrt (2 * Real.pi)) ^ p * ∏ l ∈ Finset.Icc 1 p, (l.factorial : ℝ) := by rw [hprod_fac]

/-- All-ones vector `(1, ..., 1) ∈ EuclideanSpace ℝ (Fin p)`. -/
@[expose] noncomputable def onesVec (p : ℕ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun _ : Fin p => (1 : ℝ))

/-- Zero-sum hyperplane `V₀ = {v ∈ ℝ^p : ∑_k v_k = 0}` as an orthogonal complement in `EuclideanSpace ℝ (Fin p)`. -/
@[expose] noncomputable def zeroSumSubspace (p : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
  (Submodule.span ℝ ({onesVec p} : Set (EuclideanSpace ℝ (Fin p))))ᗮ

/-- Unit sphere `S_0^{p-2} = {ω ∈ V₀ : ‖ω‖₂ = 1}` in the zero-sum hyperplane `V₀`. -/
abbrev ZeroSumSphere (p : ℕ) : Type :=
  Metric.sphere (0 : zeroSumSubspace p) 1

/-- Canonical spherical surface measure on `S_0^{p-2} ⊂ V₀` from Mathlib's `Measure.toSphere`. -/
@[expose] noncomputable def zeroSumSphereMeasure (p : ℕ) : Measure (ZeroSumSphere p) :=
  (volume : Measure (zeroSumSubspace p)).toSphere

public instance instIsFiniteMeasureZeroSumSphere (p : ℕ) :
    IsFiniteMeasure (zeroSumSphereMeasure p) := by
  unfold zeroSumSphereMeasure; infer_instance

lemma mem_zeroSumSubspace_iff (p : ℕ) (v : EuclideanSpace ℝ (Fin p)) :
    v ∈ zeroSumSubspace p ↔ ∑ k : Fin p, v.ofLp k = 0 := by
  unfold zeroSumSubspace
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [onesVec, dotProduct]

lemma norm_sq_onesVec (p : ℕ) : ‖onesVec p‖ ^ 2 = (p : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [onesVec]

lemma finrank_zeroSumSubspace {p : ℕ} (hp : 1 ≤ p) :
    Module.finrank ℝ (zeroSumSubspace p) = p - 1 := by
  have hne : onesVec p ≠ 0 := by
    intro h0
    have hsq := norm_sq_onesVec p
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({onesVec p} : Set (EuclideanSpace ℝ (Fin p)))) = 1 :=
    finrank_span_singleton hne
  have hsum := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({onesVec p} : Set (EuclideanSpace ℝ (Fin p))))
  rw [h1, finrank_euclideanSpace_fin] at hsum
  change 1 + Module.finrank ℝ (zeroSumSubspace p) = p at hsum
  omega

/-- Exact orthogonal `LinearIsometryEquiv` splitting `EuclideanSpace ℝ (Fin p)` into
`WithLp 2 (ℝ × zeroSumSubspace p)` via `(t, v) ↦ (t / √p) • onesVec p + v.1`. -/
noncomputable def orthSplitZeroSum {p : ℕ} (hp : 1 ≤ p) :
    WithLp 2 (ℝ × zeroSumSubspace p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsp_sq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  let f : WithLp 2 (ℝ × zeroSumSubspace p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    { toFun := fun tv => (tv.ofLp.1 / Real.sqrt (p : ℝ)) • onesVec p + tv.ofLp.2.1
      map_add' := fun a b => by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_div, add_smul]
        abel
      map_smul' := fun r a => by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_eq_mul,
          RingHom.id_apply, smul_add, smul_smul, mul_div_assoc] }
  have hnorm : ∀ tv : WithLp 2 (ℝ × zeroSumSubspace p), ‖f tv‖ = ‖tv‖ := by
    intro tv
    have horth : inner ℝ ((tv.ofLp.1 / Real.sqrt (p : ℝ)) • onesVec p) tv.ofLp.2.1 = 0 := by
      rw [inner_smul_left]
      have h0 : inner ℝ (onesVec p) tv.ofLp.2.1 = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) tv.ofLp.2.2
      rw [h0, mul_zero]
    have hsq1 : ‖f tv‖ ^ 2 = tv.ofLp.1 ^ 2 + ‖tv.ofLp.2‖ ^ 2 := by
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, div_pow, hsp_sq, norm_sq_onesVec]
      field_simp [hp_pos.ne']
      rfl
    have hsq2 : ‖tv‖ ^ 2 = tv.ofLp.1 ^ 2 + ‖tv.ofLp.2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (f tv), norm_nonneg tv]
  let fi : WithLp 2 (ℝ × zeroSumSubspace p) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
    ⟨f, hnorm⟩
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × zeroSumSubspace p)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := by
    have h1 : Module.finrank ℝ (WithLp 2 (ℝ × zeroSumSubspace p)) =
        Module.finrank ℝ (ℝ × zeroSumSubspace p) :=
      (WithLp.linearEquiv 2 ℝ (ℝ × zeroSumSubspace p)).finrank_eq
    rw [h1, Module.finrank_prod, Module.finrank_self, finrank_zeroSumSubspace hp,
      finrank_euclideanSpace_fin]
    omega
  exact fi.toLinearIsometryEquiv hdim

private lemma orthSplitZeroSum_apply {p : ℕ} (hp : 1 ≤ p) (tv : WithLp 2 (ℝ × zeroSumSubspace p)) :
    orthSplitZeroSum hp tv = (tv.ofLp.1 / Real.sqrt (p : ℝ)) • onesVec p + tv.ofLp.2.1 := rfl

/-- Radial Gaussian-power integral `∫_{Ioi 0} r^(2h + 1) e^{-r^2/2} dr = 2^h * h!`,
proved unconditionally by 1D FTC induction on `h`! -/
lemma integral_Ioi_pow_odd_mul_exp_neg_half_sq :
    ∀ h : ℕ, ∫ r : ℝ in Ioi (0 : ℝ), r ^ (2 * h + 1) * Real.exp (-r ^ 2 / 2) =
      (2 : ℝ) ^ h * (h.factorial : ℝ)
  | 0 => by
    have hd : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun r : ℝ => -Real.exp (-r ^ 2 / 2)) (x ^ 1 * Real.exp (-x ^ 2 / 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun r : ℝ => -r ^ 2 / 2) (-x) x := by
        refine (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv ?_; ring
      refine (h1.exp.neg).congr_deriv ?_; ring
    have hlim : Tendsto (fun r : ℝ => -Real.exp (-r ^ 2 / 2)) atTop (𝓝 0) := by
      have h0 := (tendsto_abs_pow_mul_exp_neg_half_sq_zero 0).1
      simpa using h0.neg
    have hint : IntegrableOn (fun r : ℝ => r ^ 1 * Real.exp (-r ^ 2 / 2)) (Ioi 0) volume :=
      (integrable_pow_mul_exp_neg_half_sq 1).integrableOn
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
    simpa using h
  | h + 1 => by
    have h2 : 2 * (h + 1) + 1 = 2 * h + 3 := by omega
    have hd : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun r : ℝ => -(r ^ (2 * (h + 1)) * Real.exp (-r ^ 2 / 2)))
          (x ^ (2 * (h + 1) + 1) * Real.exp (-x ^ 2 / 2) -
            (2 * ((h + 1 : ℕ) : ℝ)) * (x ^ (2 * h + 1) * Real.exp (-x ^ 2 / 2))) x := by
      intro x _
      have h1 : HasDerivAt (fun r : ℝ => r ^ (2 * (h + 1)))
          (((2 * (h + 1) : ℕ) : ℝ) * x ^ (2 * (h + 1) - 1)) x := hasDerivAt_pow _ x
      have h2' : HasDerivAt (fun r : ℝ => Real.exp (-r ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
        have hp : HasDerivAt (fun r : ℝ => -r ^ 2 / 2) (-x) x := by
          refine (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv ?_; ring
        simpa [mul_comm] using hp.exp
      refine ((h1.mul h2').neg).congr_deriv ?_
      have hexp1 : 2 * (h + 1) - 1 = 2 * h + 1 := by omega
      have hexp2 : 2 * (h + 1) + 1 = 2 * (h + 1) + 1 := rfl
      rw [hexp1, pow_succ]
      push_cast; ring
    have hint_a : IntegrableOn (fun r : ℝ => r ^ (2 * (h + 1) + 1) * Real.exp (-r ^ 2 / 2)) (Ioi 0) volume :=
      (integrable_pow_mul_exp_neg_half_sq _).integrableOn
    have hint_b : IntegrableOn (fun r : ℝ => (2 * ((h + 1 : ℕ) : ℝ)) * (r ^ (2 * h + 1) * Real.exp (-r ^ 2 / 2)))
        (Ioi 0) volume := ((integrable_pow_mul_exp_neg_half_sq _).const_mul _).integrableOn
    have hlim : Tendsto (fun r : ℝ => -(r ^ (2 * (h + 1)) * Real.exp (-r ^ 2 / 2))) atTop (𝓝 0) := by
      have h0 := (tendsto_abs_pow_mul_exp_neg_half_sq_zero (2 * (h + 1))).1
      have h1 : Tendsto (fun r : ℝ => r ^ (2 * (h + 1)) * Real.exp (-r ^ 2 / 2)) atTop (𝓝 0) :=
        squeeze_zero_norm (fun r => by rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]) h0
      simpa using h1.neg
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd (hint_a.sub hint_b) hlim
    simp only [zero_pow (by omega : 2 * (h + 1) ≠ 0), zero_mul, neg_zero, sub_self] at hftc
    rw [MeasureTheory.integral_sub hint_a hint_b, MeasureTheory.integral_const_mul,
      integral_Ioi_pow_odd_mul_exp_neg_half_sq h] at hftc
    have heq : (∫ r : ℝ in Ioi (0 : ℝ), r ^ (2 * (h + 1) + 1) * Real.exp (-r ^ 2 / 2)) =
        (2 * ((h + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ h * (h.factorial : ℝ)) := by linarith
    rw [heq, pow_succ, Nat.factorial_succ]; push_cast; ring

/-- **Bridge 2 Flagship Unconditional Theorem — Exact Mehta–Hermite Spherical Integral:**
For every odd `p ≥ 3`,
`∫ ω : ZeroSumSphere p, (vandermondeSq p (fun k => ω.1.1 k) : ℂ) ∂zeroSumSphereMeasure p = mehtaHermiteSphereIntegral p`.
Proved 100% unconditionally via `probHermite_orthogonality`, `mehta_gaussian_integral_eq`,
`orthSplitZeroSum`, `Measure.measurePreserving_homeomorphUnitSphereProd`, and
`integral_Ioi_pow_odd_mul_exp_neg_half_sq`! -/
public theorem mehta_hermite_sphere_integral_eq {p : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) :
    ∫ ω : ZeroSumSphere p, (vandermondeSq p (fun k => ω.1.1 k) : ℂ) ∂zeroSumSphereMeasure p =
      mehtaHermiteSphereIntegral p := by
  have hp1 : 1 ≤ p := by omega
  obtain ⟨q, hq⟩ := hp_odd
  have hq1 : 1 ≤ q := by omega
  set h : ℕ := (p ^ 2 - 3) / 2
  have hh_eq : 2 * h + 1 = (p - 2) + p * (p - 1) := by
    have hsq : p ^ 2 = 4 * q * (q + 1) + 1 := by rw [hq]; ring
    have h2 : p - 2 + p * (p - 1) = p ^ 2 - 2 := by
      have : p * (p - 1) = p ^ 2 - p := by rw [Nat.mul_sub_left_distrib, mul_one, sq]
      have hpp : p ≤ p ^ 2 := by nlinarith
      omega
    set M := q * (q + 1)
    have hM1 : 1 ≤ M := by dsimp only [M]; nlinarith
    have hp2 : p ^ 2 = 4 * M + 1 := by rw [hsq]; dsimp only [M]; ring
    have hh_val : h = 2 * M - 1 := by
      have : h = (p ^ 2 - 3) / 2 := rfl
      rw [this, hp2]; omega
    rw [hh_val, h2, hp2]; omega
  -- Step 1: Real integral identity via `orthSplitZeroSum` + `mehta_gaussian_integral_eq`:
  -- `∫ v : zeroSumSubspace p, exp(-‖v‖²/2) * Δ(v)² = (√(2π))^(p-1) * ∏_{l=1}^p l!`
  have hgauss_V0 :
      ∫ v : zeroSumSubspace p, Real.exp (-‖v‖ ^ 2 / 2) * vandermondeSq p (fun k => v.1.ofLp k) =
        (Real.sqrt (2 * Real.pi)) ^ (p - 1) * ∏ l ∈ Finset.Icc 1 p, (l.factorial : ℝ) := by
    -- Pushforward measure `ℝ × zeroSumSubspace p → Fin p → ℝ` is measure-preserving!
    let eMP : ℝ × zeroSumSubspace p ≃ᵐ (Fin p → ℝ) :=
      (MeasurableEquiv.toLp 2 (ℝ × zeroSumSubspace p)).trans
        ((orthSplitZeroSum hp1).toMeasurableEquiv.trans
          (MeasurableEquiv.toLp 2 (Fin p → ℝ)).symm)
    have hMP : MeasurePreserving eMP (volume.prod volume) volume :=
      (WithLp.volume_preserving_toLp ℝ (zeroSumSubspace p)).trans
        (((orthSplitZeroSum hp1).measurePreserving).trans
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin p)))
    have hfull := mehta_gaussian_integral_eq p
    rw [← hMP.integral_comp eMP.measurableEmbedding] at hfull
    -- Evaluate integrand at `eMP (t, v) = (t / √p) • 1 + v`:
    have heval : ∀ tv : ℝ × zeroSumSubspace p,
        (∏ i : Fin p, Real.exp (-(eMP tv i) ^ 2 / 2)) * vandermondeSq p (eMP tv) =
          Real.exp (-tv.1 ^ 2 / 2) *
            (Real.exp (-‖tv.2‖ ^ 2 / 2) * vandermondeSq p (fun k => tv.2.1.ofLp k)) := by
      rintro ⟨t, v⟩
      have hcoord : ∀ i : Fin p, eMP (t, v) i = t / Real.sqrt (p : ℝ) + v.1.ofLp i := fun i => by
        change (orthSplitZeroSum hp1 (WithLp.toLp 2 (t, v))).ofLp i = _
        rw [orthSplitZeroSum_apply]
        simp [onesVec]
      have hnorm_sum : ∑ i : Fin p, (eMP (t, v) i) ^ 2 = t ^ 2 + ‖v‖ ^ 2 := by
        have hn1 : ‖orthSplitZeroSum hp1 (WithLp.toLp 2 (t, v))‖ ^ 2 = ∑ i : Fin p, (eMP (t, v) i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs]; rfl
        have hn2 : ‖orthSplitZeroSum hp1 (WithLp.toLp 2 (t, v))‖ ^ 2 = ‖WithLp.toLp 2 (t, v)‖ ^ 2 := by
          rw [LinearIsometryEquiv.norm_map]
        rw [← hn1, hn2, WithLp.prod_norm_sq_eq_of_L2]
        rw [Real.norm_eq_abs, sq_abs]; rfl
      have hexp_prod : (∏ i : Fin p, Real.exp (-(eMP (t, v) i) ^ 2 / 2)) =
          Real.exp (-t ^ 2 / 2) * Real.exp (-‖v‖ ^ 2 / 2) := by
        rw [← Real.exp_sum, ← Real.exp_add]
        congr 1
        calc ∑ i : Fin p, -(eMP (t, v) i) ^ 2 / 2
            = (∑ i : Fin p, -((eMP (t, v) i) ^ 2)) / 2 := (Finset.sum_div _ _ _).symm
          _ = -(∑ i : Fin p, (eMP (t, v) i) ^ 2) / 2 := by rw [Finset.sum_neg_distrib]
          _ = -(t ^ 2 + ‖v‖ ^ 2) / 2 := by rw [hnorm_sum]
          _ = -t ^ 2 / 2 + -‖v‖ ^ 2 / 2 := by ring
      have hvand_eq : vandermondeSq p (eMP (t, v)) = vandermondeSq p (fun k => v.1.ofLp k) := by
        unfold vandermondeSq; congr 1
        refine Finset.prod_congr rfl fun q' _ => by rw [hcoord q'.2, hcoord q'.1]; ring
      rw [hexp_prod, hvand_eq, mul_assoc]
    simp_rw [heval] at hfull
    rw [MeasureTheory.integral_prod_mul (f := fun t : ℝ => Real.exp (-t ^ 2 / 2))
      (g := fun v : zeroSumSubspace p => Real.exp (-‖v‖ ^ 2 / 2) * vandermondeSq p (fun k => v.1.ofLp k))] at hfull
    have hgauss1 : ∫ t : ℝ, Real.exp (-t ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
      have h1 := integral_gaussian (1 / 2 : ℝ)
      have h2 : (fun t : ℝ => Real.exp (-t ^ 2 / 2)) = fun t => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        ext t; congr 1; ring
      rw [h2, h1]; congr 1; ring
    rw [hgauss1] at hfull
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    apply mul_left_cancel₀ hsqrt_pos.ne'
    rw [hfull, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp1]
  -- Step 2: Polar coordinates on `E = zeroSumSubspace p` (`dim E = p - 1 ≥ 2`) via `HaarToSphere`!
  have hdim : Module.finrank ℝ (zeroSumSubspace p) = p - 1 := finrank_zeroSumSubspace hp1
  have hdim_pos : 0 < Module.finrank ℝ (zeroSumSubspace p) := by rw [hdim]; omega
  have : Nontrivial (zeroSumSubspace p) := Module.finrank_pos_iff.mp hdim_pos
  have hpolar :
      (∫ v : zeroSumSubspace p, Real.exp (-‖v‖ ^ 2 / 2) * vandermondeSq p (fun k => v.1.ofLp k)) =
        (∫ ω : ZeroSumSphere p, vandermondeSq p (fun k => ω.1.1.ofLp k) ∂zeroSumSphereMeasure p) *
          (∫ r : ℝ in Ioi (0 : ℝ), r ^ (2 * h + 1) * Real.exp (-r ^ 2 / 2)) := by
    have h1 : (∫ v : zeroSumSubspace p, Real.exp (-‖v‖ ^ 2 / 2) * vandermondeSq p (fun k => v.1.ofLp k)) =
        ∫ v : ({(0 : zeroSumSubspace p)}ᶜ : Set (zeroSumSubspace p)),
          Real.exp (-‖v.1‖ ^ 2 / 2) * vandermondeSq p (fun k => v.1.1.ofLp k)
            ∂((volume : Measure (zeroSumSubspace p)).comap Subtype.val) := by
      rw [MeasureTheory.integral_subtype_comap (measurableSet_singleton _).compl
        (f := fun v : zeroSumSubspace p => Real.exp (-‖v‖ ^ 2 / 2) * vandermondeSq p (fun k => v.1.ofLp k)),
        MeasureTheory.restrict_compl_singleton]
    rw [h1]
    have hmpS := (volume : Measure (zeroSumSubspace p)).measurePreserving_homeomorphUnitSphereProd
    let g_pol : ZeroSumSphere p × Ioi (0 : ℝ) → ℝ := fun p' =>
      vandermondeSq p (fun k => p'.1.1.1.ofLp k) * (p'.2.1 ^ (p * (p - 1)) * Real.exp (-p'.2.1 ^ 2 / 2))
    have hcomp_eq : ∀ v : ({(0 : zeroSumSubspace p)}ᶜ : Set (zeroSumSubspace p)),
        g_pol (homeomorphUnitSphereProd (zeroSumSubspace p) v) =
          Real.exp (-‖v.1‖ ^ 2 / 2) * vandermondeSq p (fun k => v.1.1.ofLp k) := by
      intro v
      dsimp only [g_pol]
      have hv_ne : v.1 ≠ 0 := v.2
      have hnv_pos : 0 < ‖v.1‖ := norm_pos_iff.mpr hv_ne
      have hcoord : ∀ k : Fin p,
          (homeomorphUnitSphereProd (zeroSumSubspace p) v).1.1.1.ofLp k = ‖v.1‖⁻¹ * v.1.1.ofLp k := by
        intro k
        simp [homeomorphUnitSphereProd]
      have hcard_pairs : (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2)).card * 2 = p * (p - 1) := by
        have hsum : (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2)).card +
            (Finset.univ.filter (fun q' : Fin p × Fin p => q'.2 < q'.1)).card +
            (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 = q'.2)).card = p * p := by
          have h12 : Disjoint (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2))
              (Finset.univ.filter (fun q' : Fin p × Fin p => q'.2 < q'.1)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
          have h123 : Disjoint
              (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2) ∪
                Finset.univ.filter (fun q' : Fin p × Fin p => q'.2 < q'.1))
              (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 = q'.2)) :=
            Finset.disjoint_left.mpr fun q' hq1 hq2 => by
              have heq := (Finset.mem_filter.mp hq2).2
              rcases Finset.mem_union.mp hq1 with ha | hb
              · exact (Finset.mem_filter.mp ha).2.ne heq
              · exact (Finset.mem_filter.mp hb).2.ne' heq
          have hunion : (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2) ∪
                Finset.univ.filter (fun q' : Fin p × Fin p => q'.2 < q'.1)) ∪
              Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 = q'.2) = Finset.univ := by
            ext q'; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rcases lt_trichotomy q'.1 q'.2 with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h123, hunion,
            Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        have hsymm_card : (Finset.univ.filter (fun q' : Fin p × Fin p => q'.2 < q'.1)).card =
            (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 < q'.2)).card :=
          Finset.card_bij (fun q' _ => (q'.2, q'.1))
            (fun q' hq' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq').2⟩)
            (fun q₁ _ q₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun q' hq' => ⟨(q'.2, q'.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq').2⟩, rfl⟩)
        have hdiag_card : (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 = q'.2)).card = p := by
          have : (Finset.univ.filter (fun q' : Fin p × Fin p => q'.1 = q'.2)).card = (Finset.univ : Finset (Fin p)).card :=
            Finset.card_bij (fun q' _ => q'.1) (fun _ _ => Finset.mem_univ _)
              (fun q₁ hq₁ q₂ hq₂ h => Prod.ext h (by rw [← (Finset.mem_filter.mp hq₁).2, ← (Finset.mem_filter.mp hq₂).2, h]))
              (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          simpa using this
        have hpp : p * (p - 1) = p * p - p := by rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      have hvand_hom : vandermondeSq p (fun k => (homeomorphUnitSphereProd (zeroSumSubspace p) v).1.1.1.ofLp k) =
          (‖v.1‖⁻¹) ^ (p * (p - 1)) * vandermondeSq p (fun k => v.1.1.ofLp k) := by
        unfold vandermondeSq
        have hsub : ∀ q' : Fin p × Fin p,
            (homeomorphUnitSphereProd (zeroSumSubspace p) v).1.1.1.ofLp q'.2 -
              (homeomorphUnitSphereProd (zeroSumSubspace p) v).1.1.1.ofLp q'.1 =
            ‖v.1‖⁻¹ * (v.1.1.ofLp q'.2 - v.1.1.ofLp q'.1) := fun q' => by
          rw [hcoord q'.2, hcoord q'.1]; ring
        simp_rw [hsub, Finset.prod_mul_distrib, Finset.prod_const, mul_pow, ← pow_mul, hcard_pairs]
      rw [hvand_hom]
      have hsnd : (homeomorphUnitSphereProd (zeroSumSubspace p) v).2.1 = ‖v.1‖ := by
        simp [homeomorphUnitSphereProd]
      rw [hsnd]
      have hcancel : (‖v.1‖⁻¹) ^ (p * (p - 1)) * ‖v.1‖ ^ (p * (p - 1)) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hnv_pos.ne', one_pow]
      calc (‖v.1‖⁻¹ ^ (p * (p - 1)) * vandermondeSq p (fun k => v.1.1.ofLp k)) *
            (‖v.1‖ ^ (p * (p - 1)) * Real.exp (-‖v.1‖ ^ 2 / 2))
          = (‖v.1‖⁻¹ ^ (p * (p - 1)) * ‖v.1‖ ^ (p * (p - 1))) *
              (Real.exp (-‖v.1‖ ^ 2 / 2) * vandermondeSq p (fun k => v.1.1.ofLp k)) := by ring
        _ = Real.exp (-‖v.1‖ ^ 2 / 2) * vandermondeSq p (fun k => v.1.1.ofLp k) := by rw [hcancel, one_mul]
    rw [show (fun v : ({(0 : zeroSumSubspace p)}ᶜ : Set (zeroSumSubspace p)) =>
          Real.exp (-‖v.1‖ ^ 2 / 2) * vandermondeSq p (fun k => v.1.1.ofLp k)) =
        fun v => g_pol (homeomorphUnitSphereProd (zeroSumSubspace p) v) from funext fun v => (hcomp_eq v).symm]
    rw [hmpS.integral_comp (Homeomorph.measurableEmbedding _)]
    dsimp only [g_pol]
    rw [MeasureTheory.integral_prod_mul (f := fun ω : ZeroSumSphere p => vandermondeSq p (fun k => ω.1.1.ofLp k))
      (g := fun r : Ioi (0 : ℝ) => r.1 ^ (p * (p - 1)) * Real.exp (-r.1 ^ 2 / 2))]
    congr 1
    -- Convert `∫ r : Ioi 0, r^(p(p-1)) exp(-r^2/2) ∂volumeIoiPow (dim E - 1)` to `∫ r in Ioi 0, r^(2h+1) exp(-r^2/2)`!
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul
      ((measurable_subtype_coe.pow_const _).real_toNNReal),
      MeasureTheory.integral_subtype_comap measurableSet_Ioi
        (f := fun r : ℝ => (r ^ (Module.finrank ℝ (zeroSumSubspace p) - 1)).toNNReal •
          (r ^ (p * (p - 1)) * Real.exp (-r ^ 2 / 2)))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 ≤ r := hr.out.le
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr0 _), smul_eq_mul, hdim,
      show p - 1 - 1 = p - 2 by omega, ← mul_assoc, ← pow_add, ← hh_eq]
  -- Step 3: Solve for `∫_S Δ(ω)² dσ`, cast to `ℂ`, and match `mehtaHermiteSphereIntegral p`!
  rw [hpolar, integral_Ioi_pow_odd_mul_exp_neg_half_sq h] at hgauss_V0
  have hden_ne : ((2 : ℝ) ^ h * (h.factorial : ℝ)) ≠ 0 := by positivity
  have hreal_val :
      (∫ ω : ZeroSumSphere p, vandermondeSq p (fun k => ω.1.1.ofLp k) ∂zeroSumSphereMeasure p) =
        ((Real.sqrt (2 * Real.pi)) ^ (p - 1) * ∏ l ∈ Finset.Icc 1 p, (l.factorial : ℝ)) /
          ((2 : ℝ) ^ h * (h.factorial : ℝ)) := by
    rw [eq_div_iff hden_ne]; exact hgauss_V0
  have hcast_int :
      (∫ ω : ZeroSumSphere p, (vandermondeSq p (fun k => ω.1.1 k) : ℂ) ∂zeroSumSphereMeasure p) =
        ((∫ ω : ZeroSumSphere p, vandermondeSq p (fun k => ω.1.1.ofLp k) ∂zeroSumSphereMeasure p : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast_int, hreal_val]
  unfold mehtaHermiteSphereIntegral
  dsimp only
  push_cast
  have hp1_eq : p - 1 = 2 * q := by omega
  have hpow_2pi : (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ^ (p - 1)) =
      (2 * (Real.pi : ℂ)) ^ (((p - 1 : ℕ) : ℂ) / 2) := by
    have hhalf : (((p - 1 : ℕ) : ℂ) / 2) = (q : ℂ) := by rw [hp1_eq]; push_cast; ring
    rw [hhalf, Complex.cpow_natCast, hp1_eq, pow_mul, ← Complex.ofReal_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    push_cast; rfl
  rw [hpow_2pi]

/-! ### Section 3.3: Explicit Morse Angular Prefactor, Exact Morse Denominator & Quadratic
    Remainder Bound, and Direct Wiring into `IsingEndToEnd.nonlinear_morse_saddle_blowup` -/

/-- Explicit angular prefactor `c₀(ω)` on `ZeroSumSphere p` (`S_0^{p-2} ⊂ V₀`):
satisfies `∫ ω, c₀ ω ∂zeroSumSphereMeasure p = isingSaddleAngConst p j` bit-for-bit! -/
@[expose] noncomputable def isingMorseAngularPrefactor (p : ℕ) (j : ℤ)
    (ω : ZeroSumSphere p) : ℂ :=
  let α : ℝ := 2 * Real.pi * j / p
  let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  let u : ℂ := (Real.sin α : ℂ)
  (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ζ / (p.factorial : ℂ)) *
    (((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) / (Real.sqrt p : ℂ)) *
    (((-Complex.I * u) ^ p)⁻¹ * ((-2 * Complex.I * u) ^ (p * (p - 1)))⁻¹) *
    (vandermondeSq p (fun k => ω.1.1 k) : ℂ)

lemma isingMorseAngularPrefactor_integrable (p : ℕ) (j : ℤ) :
    Integrable (isingMorseAngularPrefactor p j) (zeroSumSphereMeasure p) := by
  have hcont : Continuous (isingMorseAngularPrefactor p j) := by
    unfold isingMorseAngularPrefactor
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    unfold vandermondeSq
    refine (continuous_finsetProd _ fun q _ => ?_).pow 2
    have hc : ∀ k : Fin p, Continuous (fun ω : ZeroSumSphere p => ω.1.1.ofLp k) := fun k =>
      (PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) k).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact (hc q.2).sub (hc q.1)
  have : CompactSpace (ZeroSumSphere p) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Exact Angular Mehta–Hermite Integral Identity (`hMehta_ang` of `nonlinear_morse_saddle_blowup`):**
For every odd `p ≥ 3` and every `j : ℤ`,
`∫ ω : ZeroSumSphere p, isingMorseAngularPrefactor p j ω ∂zeroSumSphereMeasure p = isingSaddleAngConst p j`. -/
public theorem integral_isingMorseAngularPrefactor_eq {p : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) (j : ℤ) :
    (∫ ω : ZeroSumSphere p, isingMorseAngularPrefactor p j ω ∂zeroSumSphereMeasure p) =
      let α : ℝ := 2 * Real.pi * j / p
      let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
      let u : ℂ := (Real.sin α : ℂ)
      (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ζ / (p.factorial : ℂ)) *
        (((2 * Real.pi : ℂ) ^ (-(p - 1 : ℕ) : ℤ)) / (Real.sqrt p : ℂ)) *
        mehtaHermiteSphereIntegral p *
        (((-Complex.I * u) ^ p)⁻¹ * ((-2 * Complex.I * u) ^ (p * (p - 1)))⁻¹) := by
  unfold isingMorseAngularPrefactor
  dsimp only
  rw [MeasureTheory.integral_const_mul, mehta_hermite_sphere_integral_eq hp_odd hp3]
  ring

/-- Exact physical Morse denominator `L(ε, r, ω) = ∑_{k=1}^p γ((1 - ε) ζ, α + r ω_k) + i p α`
on the zero-sum unit sphere `ZeroSumSphere p`. -/
@[expose] noncomputable def isingMorseDenom (p : ℕ) (j : ℤ) (ε r : ℝ)
    (ω : ZeroSumSphere p) : ℂ :=
  let α : ℝ := 2 * Real.pi * j / p
  let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  (∑ k : Fin p, isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ))) +
    Complex.I * (p : ℂ) * (α : ℂ)

/-- Exact Morse nonlinear remainder `R(ε, r, ω) = L(ε, r, ω) - (2 p ε + D r²)`. -/
@[expose] noncomputable def isingMorseRem (p : ℕ) (j : ℤ) (ε r : ℝ)
    (ω : ZeroSumSphere p) : ℂ :=
  let α : ℝ := 2 * Real.pi * j / p
  let D : ℂ := Complex.I * (Real.cos α : ℂ) / (Real.sin α : ℂ)
  isingMorseDenom p j ε r ω - (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2)

lemma ftc_taylor_order2_bound {f : ℂ → ℂ} {ρ r₀ M : ℝ} (_hρ : 0 < ρ) (_hr0 : 0 < r₀)
    (hr0_lt : r₀ < ρ) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) ρ))
    (hM_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, ‖iteratedDeriv 2 f z‖ ≤ M)
    {x : ℝ} (hx : |x| ≤ r₀) :
    ‖f (x : ℂ) - f 0 - deriv f 0 * (x : ℂ)‖ ≤ M * |x| ^ 2 := by
  have han : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) ρ) := hf.analyticOnNhd Metric.isOpen_ball
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball (0 : ℂ) ρ) := fun z hz =>
    (han z hz).deriv.differentiableAt.differentiableWithinAt
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ((s * x : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r₀ := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg x) hs.2).trans hx
  have hmem_ball : ∀ s ∈ Icc (0 : ℝ) 1, ((s * x : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ρ := fun s hs =>
    Metric.closedBall_subset_ball hr0_lt (hmem s hs)
  -- Step 1: `f(x) - f(0) - f'(0) x = ∫₀¹ (f'(s x) - f'(0)) * x ds`
  have hftc1 : f (x : ℂ) - f 0 = ∫ s : ℝ in (0 : ℝ)..1, deriv f ((s * x : ℝ) : ℂ) * (x : ℂ) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => f ((t * x : ℝ) : ℂ)) (deriv f ((s * x : ℝ) : ℂ) * (x : ℂ)) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hlin : HasDerivAt (fun t : ℝ => ((t * x : ℝ) : ℂ)) (x : ℂ) s := by
        simpa using ((hasDerivAt_id s).mul_const x).ofReal_comp
      exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem_ball s hs))).hasDerivAt.scomp s hlin).congr_deriv
        (by simp [smul_eq_mul, mul_comm])
    have hint : IntervalIntegrable (fun s : ℝ => deriv f ((s * x : ℝ) : ℂ) * (x : ℂ)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      exact (hd1.continuousOn.comp (by fun_prop) fun s hs => hmem_ball s hs).mul continuousOn_const
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
  have hsub_eq : f (x : ℂ) - f 0 - deriv f 0 * (x : ℂ) =
      ∫ s : ℝ in (0 : ℝ)..1, (deriv f ((s * x : ℝ) : ℂ) - deriv f 0) * (x : ℂ) := by
    rw [hftc1]
    have hconst : deriv f 0 * (x : ℂ) = ∫ _s : ℝ in (0 : ℝ)..1, deriv f 0 * (x : ℂ) := by simp
    rw [hconst, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun s _ => by ring
    · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      exact (hd1.continuousOn.comp (by fun_prop) fun s hs => hmem_ball s hs).mul continuousOn_const
    · exact intervalIntegrable_const
  -- Step 2: `‖f'(s x) - f'(0)‖ ≤ M * |x|` via 1D FTC on `deriv f`!
  have hdiff1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv f ((s * x : ℝ) : ℂ) - deriv f 0‖ ≤ M * |x| := by
    intro s hs
    have hftc2 : deriv f ((s * x : ℝ) : ℂ) - deriv f 0 =
        ∫ u : ℝ in (0 : ℝ)..1, iteratedDeriv 2 f (((u * s) * x : ℝ) : ℂ) * ((s * x : ℝ) : ℂ) := by
      have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun v : ℝ => deriv f (((v * s) * x : ℝ) : ℂ))
            (iteratedDeriv 2 f (((u * s) * x : ℝ) : ℂ) * ((s * x : ℝ) : ℂ)) u := by
        intro u hu
        rw [uIcc_of_le zero_le_one] at hu
        have hus : u * s ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 hs.1, (mul_le_of_le_one_left hs.1 hu.2).trans hs.2⟩
        have hlin : HasDerivAt (fun v : ℝ => (((v * s) * x : ℝ) : ℂ)) ((s * x : ℝ) : ℂ) u := by
          have h1 : HasDerivAt (fun v : ℝ => (v * s) * x) (s * x) u := by
            simpa [mul_assoc] using ((hasDerivAt_id u).mul_const s).mul_const x
          exact h1.ofReal_comp
        have hfd := (hd1.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem_ball (u * s) hus))).hasDerivAt
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        refine (hfd.scomp u hlin).congr_deriv ?_
        simp [smul_eq_mul, mul_comm]
      have hint : IntervalIntegrable
          (fun u : ℝ => iteratedDeriv 2 f (((u * s) * x : ℝ) : ℂ) * ((s * x : ℝ) : ℂ)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
        have hd2 : ContinuousOn (iteratedDeriv 2 f) (Metric.ball (0 : ℂ) ρ) := fun z hz => by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (han z hz).deriv.deriv.continuousAt.continuousWithinAt
        refine (hd2.comp (f := fun u : ℝ => (((u * s) * x : ℝ) : ℂ)) (by fun_prop)
          fun u (hu : u ∈ Icc 0 1) => ?_).mul continuousOn_const
        exact hmem_ball (u * s) ⟨mul_nonneg hu.1 hs.1, (mul_le_of_le_one_left hs.1 hu.2).trans hs.2⟩
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
    rw [hftc2]
    calc ‖∫ u : ℝ in (0 : ℝ)..1, iteratedDeriv 2 f (((u * s) * x : ℝ) : ℂ) * ((s * x : ℝ) : ℂ)‖
        ≤ ∫ u : ℝ in (0 : ℝ)..1, ‖iteratedDeriv 2 f (((u * s) * x : ℝ) : ℂ) * ((s * x : ℝ) : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _u : ℝ in (0 : ℝ)..1, (M * |x|) := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun u hu => ?_
          · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
            have hd2 : ContinuousOn (iteratedDeriv 2 f) (Metric.ball (0 : ℂ) ρ) := fun z hz => by
              rw [iteratedDeriv_succ, iteratedDeriv_one]
              exact (han z hz).deriv.deriv.continuousAt.continuousWithinAt
            have hc2 : ContinuousOn
                (fun u : ℝ => iteratedDeriv 2 f (((u * s) * x : ℝ) : ℂ) * ((s * x : ℝ) : ℂ)) (Icc 0 1) :=
              (hd2.comp (f := fun u : ℝ => (((u * s) * x : ℝ) : ℂ)) (by fun_prop)
                fun u (hu : u ∈ Icc 0 1) =>
                  hmem_ball (u * s) ⟨mul_nonneg hu.1 hs.1, (mul_le_of_le_one_left hs.1 hu.2).trans hs.2⟩).mul
                continuousOn_const
            exact hc2.norm
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
            have h1 := hM_bd _ (hmem (u * s) ⟨mul_nonneg hu.1 hs.1, (mul_le_of_le_one_left hs.1 hu.2).trans hs.2⟩)
            have h2 : s * |x| ≤ |x| := mul_le_of_le_one_left (abs_nonneg x) hs.2
            exact mul_le_mul h1 h2 (mul_nonneg hs.1 (abs_nonneg x)) hM
      _ = M * |x| := by simp
  rw [hsub_eq]
  calc ‖∫ s : ℝ in (0 : ℝ)..1, (deriv f ((s * x : ℝ) : ℂ) - deriv f 0) * (x : ℂ)‖
      ≤ ∫ s : ℝ in (0 : ℝ)..1, ‖(deriv f ((s * x : ℝ) : ℂ) - deriv f 0) * (x : ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _s : ℝ in (0 : ℝ)..1, (M * |x| ^ 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun s hs => ?_
        · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
          exact (((hd1.continuousOn.comp (by fun_prop) fun s hs => hmem_ball s hs).sub
            continuousOn_const).mul continuousOn_const).norm
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hdiff1 s hs) (abs_nonneg x)
    _ = M * |x| ^ 2 := by simp

lemma ftc_taylor_order3_bound {f : ℂ → ℂ} {ρ r₀ M : ℝ} (hρ : 0 < ρ) (hr0 : 0 < r₀)
    (hr0_lt : r₀ < ρ) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) ρ))
    (hM_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, ‖iteratedDeriv 3 f z‖ ≤ M)
    {x : ℝ} (hx : |x| ≤ r₀) :
    ‖f (x : ℂ) - f 0 - deriv f 0 * (x : ℂ) - iteratedDeriv 2 f 0 / 2 * (x : ℂ) ^ 2‖ ≤ M * |x| ^ 3 := by
  have han : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) ρ) := hf.analyticOnNhd Metric.isOpen_ball
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball (0 : ℂ) ρ) := fun z hz =>
    (han z hz).deriv.differentiableAt.differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (iteratedDeriv 2 f) (Metric.ball (0 : ℂ) ρ) := fun z hz => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (han z hz).deriv.deriv.differentiableAt.differentiableWithinAt
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ((s * x : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r₀ := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg x) hs.2).trans hx
  have hmem_ball : ∀ s ∈ Icc (0 : ℝ) 1, ((s * x : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ρ := fun s hs =>
    Metric.closedBall_subset_ball hr0_lt (hmem s hs)
  -- Apply `ftc_taylor_order2_bound` to `deriv f` at `s * x`!
  have hbd2 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖deriv f ((s * x : ℝ) : ℂ) - deriv f 0 - iteratedDeriv 2 f 0 * ((s * x : ℝ) : ℂ)‖ ≤ M * |x| ^ 2 := by
    intro s hs
    have hsx : |s * x| ≤ r₀ := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg x) hs.2).trans hx
    have h2 := ftc_taylor_order2_bound hρ hr0 hr0_lt hM hd1
      (fun z hz => by
        have heq : iteratedDeriv 2 (deriv f) z = iteratedDeriv 3 f z :=
          (congrFun (iteratedDeriv_succ' (n := 2) (f := f)) z).symm
        rw [heq]; exact hM_bd z hz) hsx
    have hd2_eq : deriv (deriv f) 0 = iteratedDeriv 2 f 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hd2_eq] at h2
    refine h2.trans ?_
    rw [abs_mul, abs_of_nonneg hs.1, mul_pow]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg |x|]) hM
  have hftc1 : f (x : ℂ) - f 0 = ∫ s : ℝ in (0 : ℝ)..1, deriv f ((s * x : ℝ) : ℂ) * (x : ℂ) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => f ((t * x : ℝ) : ℂ)) (deriv f ((s * x : ℝ) : ℂ) * (x : ℂ)) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hlin : HasDerivAt (fun t : ℝ => ((t * x : ℝ) : ℂ)) (x : ℂ) s := by
        simpa using ((hasDerivAt_id s).mul_const x).ofReal_comp
      exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem_ball s hs))).hasDerivAt.scomp s hlin).congr_deriv
        (by simp [smul_eq_mul, mul_comm])
    have hint : IntervalIntegrable (fun s : ℝ => deriv f ((s * x : ℝ) : ℂ) * (x : ℂ)) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        ((hd1.continuousOn.comp (by fun_prop) fun s hs => hmem_ball s hs).mul continuousOn_const)
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
  have hint_s : (∫ s : ℝ in (0 : ℝ)..1, (s : ℂ)) = 1 / 2 := by
    have h := intervalIntegral.integral_ofReal (a := (0 : ℝ)) (b := 1) (μ := volume) (f := id)
    simp only [id_eq] at h
    rw [h, integral_id]; norm_num
  have hsub_eq : f (x : ℂ) - f 0 - deriv f 0 * (x : ℂ) - iteratedDeriv 2 f 0 / 2 * (x : ℂ) ^ 2 =
      ∫ s : ℝ in (0 : ℝ)..1,
        (deriv f ((s * x : ℝ) : ℂ) - deriv f 0 - iteratedDeriv 2 f 0 * ((s * x : ℝ) : ℂ)) * (x : ℂ) := by
    have h1 : IntervalIntegrable (fun s : ℝ => deriv f ((s * x : ℝ) : ℂ) * (x : ℂ)) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        ((hd1.continuousOn.comp (by fun_prop) fun s hs => hmem_ball s hs).mul continuousOn_const)
    have h2 : IntervalIntegrable (fun _s : ℝ => deriv f 0 * (x : ℂ)) volume 0 1 := intervalIntegrable_const
    have h3 : IntervalIntegrable (fun s : ℝ => (iteratedDeriv 2 f 0 * (x : ℂ) ^ 2) * (s : ℂ)) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hsplit : (fun s : ℝ => (deriv f ((s * x : ℝ) : ℂ) - deriv f 0 -
          iteratedDeriv 2 f 0 * ((s * x : ℝ) : ℂ)) * (x : ℂ)) =
        fun s => deriv f ((s * x : ℝ) : ℂ) * (x : ℂ) - deriv f 0 * (x : ℂ) -
          (iteratedDeriv 2 f 0 * (x : ℂ) ^ 2) * (s : ℂ) := by
      ext s; push_cast; ring
    rw [hsplit, intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul (iteratedDeriv 2 f 0 * (x : ℂ) ^ 2), hint_s, ← hftc1]
    simp; ring
  rw [hsub_eq]
  calc ‖∫ s : ℝ in (0 : ℝ)..1,
          (deriv f ((s * x : ℝ) : ℂ) - deriv f 0 - iteratedDeriv 2 f 0 * ((s * x : ℝ) : ℂ)) * (x : ℂ)‖
      ≤ ∫ s : ℝ in (0 : ℝ)..1,
          ‖(deriv f ((s * x : ℝ) : ℂ) - deriv f 0 - iteratedDeriv 2 f 0 * ((s * x : ℝ) : ℂ)) * (x : ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _s : ℝ in (0 : ℝ)..1, (M * |x| ^ 3) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun s hs => ?_
        · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
          exact ((((hd1.continuousOn.comp (by fun_prop) fun s hs => hmem_ball s hs).sub
            continuousOn_const).sub (continuousOn_const.mul (by fun_prop))).mul continuousOn_const).norm
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_succ, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hbd2 s hs) (abs_nonneg x)
    _ = M * |x| ^ 3 := by simp

/-- **Bridge 2 Exact Morse Denominator Decomposition, Quadratic Remainder Bound `C_R`,
Non-Vanishing, Outer Annulus Lower Bound & Model Integrability (100% Unconditional):**
For every odd prime `p ≥ 5` and primitive root `α = 2π j / p ∈ (0, π/2)`, constructs explicit
radii `ε₀, r₁ > 0` and remainder constant `C_R ≥ 0` on `ZeroSumSphere p` such that
`L = isingMorseDenom p j`, `R = isingMorseRem p j`, and `c₀ = isingMorseAngularPrefactor p j`
satisfy ALL 7 angular/denominator hypotheses of `IsingEndToEnd.nonlinear_morse_saddle_blowup`! -/
public theorem isingMorse_denom_and_angular_data
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (_hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2)) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (p : ℝ)
    let D : ℂ := Complex.I * (Real.cos α : ℂ) / (Real.sin α : ℂ)
    ∃ (ε₀ r₁ C_R : ℝ), 0 < ε₀ ∧ 0 < r₁ ∧ 0 ≤ C_R ∧
      Integrable (isingMorseAngularPrefactor p j) (zeroSumSphereMeasure p) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        isingMorseDenom p j ε r ω =
          2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 + isingMorseRem p j ε r ω) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        ‖isingMorseRem p j ε r ω‖ ≤ C_R * (ε ^ 2 + ε * r + r ^ 3)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        isingMorseDenom p j ε r ω ≠ 0) ∧
      (∀ r_star ∈ Ioo (0 : ℝ) r₁, ∃ c_away > 0,
        ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc r_star r₁, ∀ ω : ZeroSumSphere p,
          c_away ≤ ‖isingMorseDenom p j ε r ω‖) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀,
        Integrable (Function.uncurry fun (ω : ZeroSumSphere p) (r : ℝ) =>
          ((-2 * (p : ℂ)) ^ ((p ^ 2 - 3) / 2 + 1) * (((p ^ 2 - 3) / 2 + 1).factorial : ℂ)) *
            (isingMorseAngularPrefactor p j ω * (r : ℂ) ^ (2 * ((p ^ 2 - 3) / 2) + 1) /
              (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ ((p ^ 2 - 3) / 2 + 2)))
          ((zeroSumSphereMeasure p).prod ((volume : Measure ℝ).restrict (Ioc 0 r₁)))) := by
  intro α D
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp3 : 3 ≤ p := by omega
  set ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hc_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hu_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hc_lt1 : Real.cos α < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩ hα.1
    simpa [Real.cos_zero] using h
  -- Step 1: Choose explicit Cauchy-polydisk radii `ρ_ε, ρ_w > 0` satisfying `isingPolydisk_mem_slitDomain`!
  set ρ_ε : ℝ := min (1 / 2) ((1 - Real.cos α) / 16)
  set ρ_w : ℝ := min 1 ((1 - Real.cos α) / 16)
  have hρε_pos : 0 < ρ_ε := lt_min (by norm_num) (by linarith)
  have hρw_pos : 0 < ρ_w := lt_min one_pos (by linarith)
  have hρε_half : ρ_ε ≤ 1 / 2 := min_le_left _ _
  have hpolydisk : 3 * ρ_ε + Real.exp ρ_w * ρ_w < (1 - Real.cos α) / 2 := by
    have he1 : Real.exp ρ_w < 3 :=
      (Real.exp_le_exp.mpr (min_le_left 1 _)).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have h1 : ρ_ε ≤ (1 - Real.cos α) / 16 := min_le_right _ _
    have h2 : ρ_w ≤ (1 - Real.cos α) / 16 := min_le_right _ _
    nlinarith
  have hslit_poly : ∀ {ε z : ℂ}, ‖ε‖ ≤ ρ_ε → ‖z‖ ≤ ρ_w →
      (1 - ε) * ζ ≠ 0 ∧
      (((1 - ε) * ζ) + ((1 - ε) * ζ)⁻¹ - Complex.cos ((α : ℂ) + z)) ∈ isingSlitDomain := by
    intro ε z hε hz
    have h := isingPolydisk_mem_slitDomain hα hρε_pos.le hρε_half hρw_pos.le hpolydisk hε hz
    exact ⟨h.1, h.2.2⟩
  -- Step 2: Explicit compact bounds `M_εε`, `M_3`, and `M_εw` on the half-polydisk `r_e = ρ_ε/2, r_w = ρ_w/2`!
  set r_e : ℝ := ρ_ε / 2
  set r_w : ℝ := ρ_w / 2
  have hre_pos : 0 < r_e := half_pos hρε_pos
  have hrw_pos : 0 < r_w := half_pos hρw_pos
  have hre_lt : r_e < ρ_ε := half_lt_self hρε_pos
  have hrw_lt : r_w < ρ_w := half_lt_self hρw_pos
  have hcl_norm : ∀ {x : ℂ} {r : ℝ}, x ∈ Metric.closedBall (0 : ℂ) r → ‖x‖ ≤ r := fun h => by
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  have hf_ε_diff : DifferentiableOn ℂ (fun ε => isingDispRay ζ ε (α : ℂ)) (Metric.ball (0 : ℂ) ρ_ε) := by
    intro ε hε
    have hε' : ‖ε‖ ≤ ρ_ε := by rw [Metric.mem_ball, dist_zero_right] at hε; exact hε.le
    have hs := hslit_poly hε' (by rw [norm_zero]; exact hρw_pos.le)
    have h1 : DifferentiableAt ℂ (fun t : ℂ => (1 - t) * ζ) ε := by fun_prop
    have h2 : DifferentiableAt ℂ (fun t : ℂ => ((1 - t) * ζ)⁻¹) ε := h1.inv hs.1
    have harg : DifferentiableAt ℂ (fun t : ℂ => (1 - t) * ζ + ((1 - t) * ζ)⁻¹ - Complex.cos (α : ℂ)) ε :=
      (h1.add h2).sub_const _
    exact ((differentiableOn_isingGamma.differentiableAt
      (isingSlitDomain_isOpen.mem_nhds (by simpa using hs.2))).comp ε harg).differentiableWithinAt
  have hf_w_diff : DifferentiableOn ℂ (fun z => isingDispRay ζ 0 ((α : ℂ) + z)) (Metric.ball (0 : ℂ) ρ_w) := by
    intro z hz
    have hz' : ‖z‖ ≤ ρ_w := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
    have hs := hslit_poly (by rw [norm_zero]; exact hρε_pos.le) hz'
    have harg : DifferentiableAt ℂ (fun w : ℂ => (1 - (0 : ℂ)) * ζ + ((1 - (0 : ℂ)) * ζ)⁻¹ - Complex.cos ((α : ℂ) + w)) z := by
      fun_prop
    exact ((differentiableOn_isingGamma.differentiableAt
      (isingSlitDomain_isOpen.mem_nhds hs.2)).comp z harg).differentiableWithinAt
  have han_ε := hf_ε_diff.analyticOnNhd Metric.isOpen_ball
  have han_w := hf_w_diff.analyticOnNhd Metric.isOpen_ball
  have hd2_ε_cont : ContinuousOn (iteratedDeriv 2 (fun ε => isingDispRay ζ ε (α : ℂ)))
      (Metric.closedBall (0 : ℂ) r_e) := fun z hz => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (han_ε z (Metric.closedBall_subset_ball hre_lt hz)).deriv.deriv.continuousAt.continuousWithinAt
  have hd3_w_cont : ContinuousOn (iteratedDeriv 3 (fun z => isingDispRay ζ 0 ((α : ℂ) + z)))
      (Metric.closedBall (0 : ℂ) r_w) := fun z hz => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact (han_w z (Metric.closedBall_subset_ball hrw_lt hz)).deriv.deriv.deriv.continuousAt.continuousWithinAt
  obtain ⟨M_ee, hMee⟩ := (isCompact_closedBall (0 : ℂ) r_e).exists_bound_of_continuousOn hd2_ε_cont
  obtain ⟨M_3, hM3⟩ := (isCompact_closedBall (0 : ℂ) r_w).exists_bound_of_continuousOn hd3_w_cont
  -- Explicit continuous bound `M_ew` on `∂_w ∂_ε g(ε, α + z) = -(-ζ + ((1-ε)^2)⁻¹ ζ⁻¹) cosh(γ) sin(α+z) / sinh(γ)³`!
  let G_ew : ℂ × ℂ → ℂ := fun p =>
    -(-ζ + ((1 - p.1) ^ 2)⁻¹ * ζ⁻¹) * Complex.cosh (isingDispRay ζ p.1 ((α : ℂ) + p.2)) *
      Complex.sin ((α : ℂ) + p.2) / Complex.sinh (isingDispRay ζ p.1 ((α : ℂ) + p.2)) ^ 3
  have hGew_cont : ContinuousOn G_ew (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by
    have hdisp_c : ContinuousOn (fun p : ℂ × ℂ => isingDispRay ζ p.1 ((α : ℂ) + p.2))
        (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by
      refine differentiableOn_isingGamma.continuousOn.comp ?_ fun p hp =>
        (hslit_poly ((hcl_norm hp.1).trans hre_lt.le) ((hcl_norm hp.2).trans hrw_lt.le)).2
      have h1 : ContinuousOn (fun p : ℂ × ℂ => (1 - p.1) * ζ)
          (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by fun_prop
      have h2 : ContinuousOn (fun p : ℂ × ℂ => ((1 - p.1) * ζ)⁻¹)
          (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) :=
        h1.inv₀ fun p hp =>
          (hslit_poly ((hcl_norm hp.1).trans hre_lt.le) ((hcl_norm hp.2).trans hrw_lt.le)).1
      exact (h1.add h2).sub (Complex.continuous_cos.comp (continuous_const.add continuous_snd)).continuousOn
    have h1m_ne : ∀ p ∈ Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w, 1 - p.1 ≠ 0 := by
      intro p hp
      have hne := (hslit_poly ((hcl_norm hp.1).trans hre_lt.le) ((hcl_norm hp.2).trans hrw_lt.le)).1
      exact left_ne_zero_of_mul hne
    have hnum_c : ContinuousOn (fun p : ℂ × ℂ =>
        -(-ζ + ((1 - p.1) ^ 2)⁻¹ * ζ⁻¹) * Complex.cosh (isingDispRay ζ p.1 ((α : ℂ) + p.2)) *
          Complex.sin ((α : ℂ) + p.2))
        (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) := by
      have ha : ContinuousOn (fun p : ℂ × ℂ => -(-ζ + ((1 - p.1) ^ 2)⁻¹ * ζ⁻¹))
          (Metric.closedBall (0 : ℂ) r_e ×ˢ Metric.closedBall (0 : ℂ) r_w) :=
        (continuousOn_const.add (((((continuousOn_const.sub continuous_fst.continuousOn).pow 2).inv₀
          fun p hp => pow_ne_zero 2 (h1m_ne p hp)).mul continuousOn_const))).neg
      exact (ha.mul (Complex.continuous_cosh.comp_continuousOn hdisp_c)).mul
        (Complex.continuous_sin.comp (continuous_const.add continuous_snd)).continuousOn
    exact hnum_c.div ((Complex.continuous_sinh.comp_continuousOn hdisp_c).pow 3) fun p hp =>
      pow_ne_zero 3 (sinh_isingGamma_ne_zero
        (hslit_poly ((hcl_norm hp.1).trans hre_lt.le) ((hcl_norm hp.2).trans hrw_lt.le)).2)
  obtain ⟨M_ew, hMew⟩ :=
    ((isCompact_closedBall (0 : ℂ) r_e).prod (isCompact_closedBall (0 : ℂ) r_w)).exists_bound_of_continuousOn hGew_cont
  -- Step 3: Nonnegative constants and exact remainder bound `‖R ε r ω‖ ≤ C_R * (ε² + ε r + r³)`!
  set M1 : ℝ := max M_ee 0
  set M2 : ℝ := max M_ew 0
  set M3 : ℝ := max M_3 0
  set C_R : ℝ := (p : ℝ) * max M1 (max M2 M3)
  have hCR_nn : 0 ≤ C_R := by dsimp only [C_R, M1, M2, M3]; positivity
  -- Choose `ε₀, r₁` small enough that BOTH half-polydisk AND `C_R (ε₀ + r₁) ≤ c_L / 4` hold!
  set d_im : ℝ := Real.cos α / Real.sin α
  have hd_im_pos : 0 < d_im := div_pos hc_pos hu_pos
  set c_L : ℝ := min (2 * (p : ℝ)) |d_im| / 2
  have hcL_pos : 0 < c_L := div_pos (lt_min (by positivity) (abs_pos.mpr hd_im_pos.ne')) two_pos
  set ε₀ : ℝ := min r_e (c_L / (8 * (C_R + 1)))
  set r₁ : ℝ := min r_w (c_L / (8 * (C_R + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min hre_pos (by positivity)
  have hr₁_pos : 0 < r₁ := lt_min hrw_pos (by positivity)
  -- Exact saddle derivatives at `(0, α)` from `isingDisp_saddle_six_derivatives`!
  have hsix := isingDisp_saddle_six_derivatives hα
  have hval0 : isingDispRay ζ 0 (α : ℂ) = -Complex.I * (α : ℂ) := hsix.1
  have hd_ε0 : deriv (fun ε => isingDispRay ζ ε (α : ℂ)) 0 = 2 := hsix.2.1.deriv
  have hd_w0 : deriv (fun z => isingDispRay ζ 0 ((α : ℂ) + z)) 0 = Complex.I := by
    have h1 : HasDerivAt (fun z : ℂ => isingDispRay ζ 0 ((α : ℂ) + z)) Complex.I 0 := by
      have hlin : HasDerivAt (fun z : ℂ => (α : ℂ) + z) 1 (0 : ℂ) := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_add (α : ℂ)
      have hw0 : HasDerivAt (fun w => isingDispRay ζ 0 w) Complex.I ((α : ℂ) + (0 : ℂ)) := by
        rw [add_zero]; exact hsix.2.2.1
      simpa [Function.comp_def] using hw0.comp (0 : ℂ) hlin
    exact h1.deriv
  have hd_ww0 : iteratedDeriv 2 (fun z => isingDispRay ζ 0 ((α : ℂ) + z)) 0 = 2 * D := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun z => isingDispRay ζ 0 ((α : ℂ) + z)) =ᶠ[𝓝 (0 : ℂ)]
        fun z => deriv (fun w => isingDispRay ζ 0 w) ((α : ℂ) + z) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρw_pos] with z hz
      have hlin : HasDerivAt (fun u : ℂ => (α : ℂ) + u) 1 z := by
        simpa using (hasDerivAt_id z).const_add (α : ℂ)
      have hz' : ‖z‖ ≤ ρ_w := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
      have hdiff_az : DifferentiableAt ℂ (fun w => isingDispRay ζ 0 w) ((α : ℂ) + z) := by
        have hs := hslit_poly (by rw [norm_zero]; exact hρε_pos.le) hz'
        have harg : DifferentiableAt ℂ (fun w : ℂ => (1 - (0 : ℂ)) * ζ + ((1 - (0 : ℂ)) * ζ)⁻¹ - Complex.cos w)
            ((α : ℂ) + z) := (differentiableAt_const _).sub Complex.differentiableAt_cos
        change DifferentiableAt ℂ
          (isingGamma ∘ fun w : ℂ => (1 - (0 : ℂ)) * ζ + ((1 - (0 : ℂ)) * ζ)⁻¹ - Complex.cos w)
          ((α : ℂ) + z)
        exact (differentiableOn_isingGamma.differentiableAt (isingSlitDomain_isOpen.mem_nhds hs.2)).comp
          ((α : ℂ) + z) harg
      simpa [Function.comp_def] using (hdiff_az.hasDerivAt.comp z hlin).deriv
    rw [hev.deriv_eq]
    have hlin : HasDerivAt (fun z : ℂ => (α : ℂ) + z) 1 (0 : ℂ) := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add (α : ℂ)
    have hww0 : HasDerivAt (fun w => deriv (fun z => isingDispRay ζ 0 z) w) (2 * D) ((α : ℂ) + (0 : ℂ)) := by
      rw [add_zero]; exact hsix.2.2.2.1
    simpa [Function.comp_def] using (hww0.comp (0 : ℂ) hlin).deriv
  -- Prove the 1-variable remainder bound on `g(ε, α + t) - g(0, α) - 2 ε - i t - D t²`!
  have h1d_rem : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t : ℝ, |t| ≤ r₁ →
      ‖isingDispRay ζ (ε : ℂ) ((α : ℂ) + (t : ℂ)) -
        (-Complex.I * (α : ℂ) + 2 * (ε : ℂ) + Complex.I * (t : ℂ) + D * (t : ℂ) ^ 2)‖ ≤
      max M1 (max M2 M3) * (ε ^ 2 + ε * |t| + |t| ^ 3) := by
    intro ε hε t ht
    have hε_le_re : |ε| ≤ r_e := by rw [abs_of_pos hε.1]; exact hε.2.le.trans (min_le_left _ _)
    have ht_le_rw : |t| ≤ r_w := ht.trans (min_le_left _ _)
    -- Piece 1: `‖g(ε, α) - g(0, α) - 2 ε‖ ≤ M1 * ε²`
    have hp1 : ‖isingDispRay ζ (ε : ℂ) (α : ℂ) - (-Complex.I * (α : ℂ)) - 2 * (ε : ℂ)‖ ≤ M1 * ε ^ 2 := by
      have h := ftc_taylor_order2_bound hρε_pos hre_pos hre_lt (le_max_right M_ee 0) hf_ε_diff
        (fun z hz => (hMee z hz).trans (le_max_left _ _)) hε_le_re
      rw [hval0, hd_ε0, sq_abs] at h; exact h
    -- Piece 2: `‖g(0, α + t) - g(0, α) - i t - D t²‖ ≤ M3 * |t|³`
    have hp2 : ‖isingDispRay ζ 0 ((α : ℂ) + (t : ℂ)) - (-Complex.I * (α : ℂ)) -
        Complex.I * (t : ℂ) - D * (t : ℂ) ^ 2‖ ≤ M3 * |t| ^ 3 := by
      have h := ftc_taylor_order3_bound hρw_pos hrw_pos hrw_lt (le_max_right M_3 0) hf_w_diff
        (fun z hz => (hM3 z hz).trans (le_max_left _ _)) ht_le_rw
      rw [show (α : ℂ) + (0 : ℂ) = (α : ℂ) by ring, hval0, hd_w0, hd_ww0] at h
      simpa [mul_div_cancel_left₀ D (two_ne_zero : (2 : ℂ) ≠ 0)] using h
    -- Piece 3: `‖(g(ε, α + t) - g(0, α + t)) - (g(ε, α) - g(0, α))‖ ≤ M2 * ε * |t|` via double 1D FTC!
    have hp3 : ‖(isingDispRay ζ (ε : ℂ) ((α : ℂ) + (t : ℂ)) - isingDispRay ζ 0 ((α : ℂ) + (t : ℂ))) -
        (isingDispRay ζ (ε : ℂ) (α : ℂ) - isingDispRay ζ 0 (α : ℂ))‖ ≤ M2 * (ε * |t|) := by
      let dEpsG : ℂ → ℂ → ℂ := fun e z =>
        (-ζ + ((1 - e) ^ 2)⁻¹ * ζ⁻¹) / Complex.sinh (isingDispRay ζ e ((α : ℂ) + z))
      have hftc_e : ∀ z : ℂ, ‖z‖ ≤ r_w →
          isingDispRay ζ (ε : ℂ) ((α : ℂ) + z) - isingDispRay ζ 0 ((α : ℂ) + z) =
            ∫ s : ℝ in (0 : ℝ)..1, dEpsG ((s * ε : ℝ) : ℂ) z * (ε : ℂ) := by
        intro z hz
        have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun v : ℝ => isingDispRay ζ ((v * ε : ℝ) : ℂ) ((α : ℂ) + z))
              (dEpsG ((s * ε : ℝ) : ℂ) z * (ε : ℂ)) s := by
          intro s hs
          rw [uIcc_of_le zero_le_one] at hs
          have hse_le : ‖((s * ε : ℝ) : ℂ)‖ ≤ ρ_ε := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1, abs_of_pos hε.1]
            exact ((mul_le_of_le_one_left hε.1.le hs.2).trans (by simpa [abs_of_pos hε.1] using hε_le_re)).trans hre_lt.le
          have hs_poly := hslit_poly hse_le (hz.trans hrw_lt.le)
          have h1m_ne : 1 - ((s * ε : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul hs_poly.1
          have hζ_ne : ζ ≠ 0 := right_ne_zero_of_mul hs_poly.1
          have h1 : HasDerivAt (fun v : ℝ => (1 - ((v * ε : ℝ) : ℂ)) * ζ) (-(ε : ℂ) * ζ) s := by
            have hl : HasDerivAt (fun v : ℝ => ((v * ε : ℝ) : ℂ)) (ε : ℂ) s := by
              simpa using ((hasDerivAt_id s).mul_const ε).ofReal_comp
            exact ((hl.const_sub (1 : ℂ)).mul_const ζ).congr_deriv (by ring)
          have h2 : HasDerivAt (fun v : ℝ => ((1 - ((v * ε : ℝ) : ℂ)) * ζ)⁻¹)
              ((((1 - ((s * ε : ℝ) : ℂ)) ^ 2)⁻¹ * ζ⁻¹) * (ε : ℂ)) s := by
            refine (h1.inv hs_poly.1).congr_deriv ?_
            field_simp [h1m_ne, hζ_ne]
          have harg := (h1.add h2).sub_const (Complex.cos ((α : ℂ) + z))
          refine ((hasDerivAt_isingGamma hs_poly.2).comp s harg).congr_deriv ?_
          dsimp only [dEpsG, isingDispRay, isingDisp]; ring
        have hint : IntervalIntegrable (fun s : ℝ => dEpsG ((s * ε : ℝ) : ℂ) z * (ε : ℂ)) volume 0 1 := by
          refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
          have hcont_s : ContinuousOn (fun s : ℝ => dEpsG ((s * ε : ℝ) : ℂ) z) (Icc 0 1) := by
            have hse_mem : ∀ s ∈ Icc (0 : ℝ) 1, ((s * ε : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r_e := by
              intro s hs
              rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg hs.1, abs_of_pos hε.1]
              exact (mul_le_of_le_one_left hε.1.le hs.2).trans (by simpa [abs_of_pos hε.1] using hε_le_re)
            have h1m : ∀ s ∈ Icc (0 : ℝ) 1, 1 - ((s * ε : ℝ) : ℂ) ≠ 0 := fun s hs =>
              left_ne_zero_of_mul (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).1
            have hnum : ContinuousOn (fun s : ℝ => -ζ + ((1 - ((s * ε : ℝ) : ℂ)) ^ 2)⁻¹ * ζ⁻¹) (Icc 0 1) :=
              continuousOn_const.add (((((continuousOn_const.sub (by fun_prop)).pow 2).inv₀
                fun s hs => pow_ne_zero 2 (h1m s hs)).mul continuousOn_const))
            have hdisp : ContinuousOn (fun s : ℝ => isingDispRay ζ ((s * ε : ℝ) : ℂ) ((α : ℂ) + z)) (Icc 0 1) := by
              refine differentiableOn_isingGamma.continuousOn.comp ?_ fun s hs =>
                (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).2
              have ha : ContinuousOn (fun s : ℝ => (1 - ((s * ε : ℝ) : ℂ)) * ζ) (Icc 0 1) := by fun_prop
              exact (ha.add (ha.inv₀ fun s hs =>
                (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).1)).sub
                continuousOn_const
            exact hnum.div (Complex.continuous_sinh.comp_continuousOn hdisp) fun s hs =>
              sinh_isingGamma_ne_zero
                (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).2
          exact hcont_s.mul continuousOn_const
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
      have hdiff_dEps : ∀ s ∈ Icc (0 : ℝ) 1,
          ‖dEpsG ((s * ε : ℝ) : ℂ) (t : ℂ) - dEpsG ((s * ε : ℝ) : ℂ) 0‖ ≤ M2 * |t| := by
        intro s hs
        set e : ℂ := ((s * ε : ℝ) : ℂ)
        have he_cl : e ∈ Metric.closedBall (0 : ℂ) r_e := by
          rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hs.1, abs_of_pos hε.1]
          exact (mul_le_of_le_one_left hε.1.le hs.2).trans (by simpa [abs_of_pos hε.1] using hε_le_re)
        have hftc_w : dEpsG e (t : ℂ) - dEpsG e 0 =
            ∫ u : ℝ in (0 : ℝ)..1, G_ew (e, ((u * t : ℝ) : ℂ)) * (t : ℂ) := by
          have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun v : ℝ => dEpsG e ((v * t : ℝ) : ℂ))
                (G_ew (e, ((u * t : ℝ) : ℂ)) * (t : ℂ)) u := by
            intro u hu
            rw [uIcc_of_le zero_le_one] at hu
            have hut_cl : ((u * t : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r_w := by
              rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg hu.1]
              exact (mul_le_of_le_one_left (abs_nonneg t) hu.2).trans ht_le_rw
            have hsl := (hslit_poly ((hcl_norm he_cl).trans hre_lt.le)
              ((hcl_norm hut_cl).trans hrw_lt.le)).2
            have hsh_ne := sinh_isingGamma_ne_zero hsl
            have hlin : HasDerivAt (fun v : ℝ => (α : ℂ) + ((v * t : ℝ) : ℂ)) (t : ℂ) u := by
              simpa using (((hasDerivAt_id u).mul_const t).ofReal_comp).const_add (α : ℂ)
            have hcos : HasDerivAt (fun v : ℝ => (1 - e) * ζ + ((1 - e) * ζ)⁻¹ -
                Complex.cos ((α : ℂ) + ((v * t : ℝ) : ℂ)))
                (Complex.sin ((α : ℂ) + ((u * t : ℝ) : ℂ)) * (t : ℂ)) u := by
              have hc := ((Complex.hasDerivAt_cos _).scomp u hlin).const_sub ((1 - e) * ζ + ((1 - e) * ζ)⁻¹)
              exact hc.congr_deriv (by simp [smul_eq_mul]; ring)
            have hgam : HasDerivAt (fun v : ℝ => isingDispRay ζ e ((α : ℂ) + ((v * t : ℝ) : ℂ)))
                ((Complex.sin ((α : ℂ) + ((u * t : ℝ) : ℂ)) * (t : ℂ)) /
                  Complex.sinh (isingDispRay ζ e ((α : ℂ) + ((u * t : ℝ) : ℂ)))) u := by
              have hg := (hasDerivAt_isingGamma hsl).scomp u hcos
              exact hg.congr_deriv (by simp [smul_eq_mul, isingDispRay, isingDisp, div_eq_mul_inv])
            have hsh : HasDerivAt (fun v : ℝ => Complex.sinh (isingDispRay ζ e ((α : ℂ) + ((v * t : ℝ) : ℂ))))
                (((Complex.sin ((α : ℂ) + ((u * t : ℝ) : ℂ)) * (t : ℂ)) /
                  Complex.sinh (isingDispRay ζ e ((α : ℂ) + ((u * t : ℝ) : ℂ)))) *
                  Complex.cosh (isingDispRay ζ e ((α : ℂ) + ((u * t : ℝ) : ℂ)))) u := by
              have hs' := (Complex.hasDerivAt_sinh _).scomp u hgam
              simpa [Function.comp_def, smul_eq_mul] using hs'
            refine ((hasDerivAt_const u _).div hsh hsh_ne).congr_deriv ?_
            dsimp only [G_ew, isingDispRay, isingDisp]
            field_simp [hsh_ne]; ring
          have hint : IntervalIntegrable (fun u : ℝ => G_ew (e, ((u * t : ℝ) : ℂ)) * (t : ℂ)) volume 0 1 := by
            refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
            refine (hGew_cont.comp (continuousOn_const.prodMk (by fun_prop)) fun u hu => ?_).mul continuousOn_const
            refine ⟨he_cl, ?_⟩
            rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg hu.1]
            exact (mul_le_of_le_one_left (abs_nonneg t) hu.2).trans ht_le_rw
          simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
        rw [hftc_w]
        calc ‖∫ u : ℝ in (0 : ℝ)..1, G_ew (e, ((u * t : ℝ) : ℂ)) * (t : ℂ)‖
            ≤ ∫ u : ℝ in (0 : ℝ)..1, ‖G_ew (e, ((u * t : ℝ) : ℂ)) * (t : ℂ)‖ :=
              intervalIntegral.norm_integral_le_integral_norm zero_le_one
          _ ≤ ∫ _u : ℝ in (0 : ℝ)..1, (M2 * |t|) := by
              refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun u hu => ?_
              · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
                refine ((hGew_cont.comp (continuousOn_const.prodMk (by fun_prop)) fun u hu => ⟨he_cl, ?_⟩).mul
                  continuousOn_const).norm
                rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg hu.1]
                exact (mul_le_of_le_one_left (abs_nonneg t) hu.2).trans ht_le_rw
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have hut_cl : ((u * t : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r_w := by
                  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg hu.1]
                  exact (mul_le_of_le_one_left (abs_nonneg t) hu.2).trans ht_le_rw
                exact mul_le_mul_of_nonneg_right ((hMew (e, _) ⟨he_cl, hut_cl⟩).trans (le_max_left _ _))
                  (abs_nonneg t)
          _ = M2 * |t| := by simp
      have ht_cl : ‖(t : ℂ)‖ ≤ r_w := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht_le_rw
      have h0_cl : ‖(0 : ℂ)‖ ≤ r_w := by simp [hrw_pos.le]
      rw [hftc_e (t : ℂ) ht_cl, show (α : ℂ) = (α : ℂ) + 0 by ring, hftc_e 0 h0_cl]
      have hsub_int :
          (∫ s : ℝ in (0 : ℝ)..1, dEpsG ((s * ε : ℝ) : ℂ) (t : ℂ) * (ε : ℂ)) -
          (∫ s : ℝ in (0 : ℝ)..1, dEpsG ((s * ε : ℝ) : ℂ) 0 * (ε : ℂ)) =
          ∫ s : ℝ in (0 : ℝ)..1, (dEpsG ((s * ε : ℝ) : ℂ) (t : ℂ) - dEpsG ((s * ε : ℝ) : ℂ) 0) * (ε : ℂ) := by
        have hint_z : ∀ z : ℂ, ‖z‖ ≤ r_w →
            IntervalIntegrable (fun s : ℝ => dEpsG ((s * ε : ℝ) : ℂ) z * (ε : ℂ)) volume 0 1 := by
          intro z hz
          refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
          have hse_mem : ∀ s ∈ Icc (0 : ℝ) 1, ((s * ε : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r_e := by
            intro s hs
            rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg hs.1, abs_of_pos hε.1]
            exact (mul_le_of_le_one_left hε.1.le hs.2).trans (by simpa [abs_of_pos hε.1] using hε_le_re)
          have h1m : ∀ s ∈ Icc (0 : ℝ) 1, 1 - ((s * ε : ℝ) : ℂ) ≠ 0 := fun s hs =>
            left_ne_zero_of_mul (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).1
          have hnum : ContinuousOn (fun s : ℝ => -ζ + ((1 - ((s * ε : ℝ) : ℂ)) ^ 2)⁻¹ * ζ⁻¹) (Icc 0 1) :=
            continuousOn_const.add (((((continuousOn_const.sub (by fun_prop)).pow 2).inv₀
              fun s hs => pow_ne_zero 2 (h1m s hs)).mul continuousOn_const))
          have hdisp : ContinuousOn (fun s : ℝ => isingDispRay ζ ((s * ε : ℝ) : ℂ) ((α : ℂ) + z)) (Icc 0 1) := by
            refine differentiableOn_isingGamma.continuousOn.comp ?_ fun s hs =>
              (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).2
            have ha : ContinuousOn (fun s : ℝ => (1 - ((s * ε : ℝ) : ℂ)) * ζ) (Icc 0 1) := by fun_prop
            exact (ha.add (ha.inv₀ fun s hs =>
              (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).1)).sub
              continuousOn_const
          exact (hnum.div (Complex.continuous_sinh.comp_continuousOn hdisp) fun s hs =>
            sinh_isingGamma_ne_zero
              (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).2).mul
              continuousOn_const
        rw [← intervalIntegral.integral_sub (hint_z (t : ℂ) ht_cl) (hint_z 0 h0_cl)]
        refine intervalIntegral.integral_congr fun s _ => by ring
      rw [hsub_int]
      calc ‖∫ s : ℝ in (0 : ℝ)..1, (dEpsG ((s * ε : ℝ) : ℂ) (t : ℂ) - dEpsG ((s * ε : ℝ) : ℂ) 0) * (ε : ℂ)‖
          ≤ ∫ s : ℝ in (0 : ℝ)..1, ‖(dEpsG ((s * ε : ℝ) : ℂ) (t : ℂ) - dEpsG ((s * ε : ℝ) : ℂ) 0) * (ε : ℂ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ _s : ℝ in (0 : ℝ)..1, (M2 * (ε * |t|)) := by
            refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun s hs => ?_
            · have hint_z : ∀ z : ℂ, ‖z‖ ≤ r_w →
                  IntervalIntegrable (fun s : ℝ => dEpsG ((s * ε : ℝ) : ℂ) z * (ε : ℂ)) volume 0 1 := by
                intro z hz
                refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
                have hse_mem : ∀ s ∈ Icc (0 : ℝ) 1, ((s * ε : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r_e := by
                  intro s hs
                  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg hs.1, abs_of_pos hε.1]
                  exact (mul_le_of_le_one_left hε.1.le hs.2).trans (by simpa [abs_of_pos hε.1] using hε_le_re)
                have h1m : ∀ s ∈ Icc (0 : ℝ) 1, 1 - ((s * ε : ℝ) : ℂ) ≠ 0 := fun s hs =>
                  left_ne_zero_of_mul (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).1
                have hnum : ContinuousOn (fun s : ℝ => -ζ + ((1 - ((s * ε : ℝ) : ℂ)) ^ 2)⁻¹ * ζ⁻¹) (Icc 0 1) :=
                  continuousOn_const.add (((((continuousOn_const.sub (by fun_prop)).pow 2).inv₀
                    fun s hs => pow_ne_zero 2 (h1m s hs)).mul continuousOn_const))
                have hdisp : ContinuousOn (fun s : ℝ => isingDispRay ζ ((s * ε : ℝ) : ℂ) ((α : ℂ) + z)) (Icc 0 1) := by
                  refine differentiableOn_isingGamma.continuousOn.comp ?_ fun s hs =>
                    (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).2
                  have ha : ContinuousOn (fun s : ℝ => (1 - ((s * ε : ℝ) : ℂ)) * ζ) (Icc 0 1) := by fun_prop
                  exact (ha.add (ha.inv₀ fun s hs =>
                    (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).1)).sub
                    continuousOn_const
                exact (hnum.div (Complex.continuous_sinh.comp_continuousOn hdisp) fun s hs =>
                  sinh_isingGamma_ne_zero
                    (hslit_poly ((hcl_norm (hse_mem s hs)).trans hre_lt.le) (hz.trans hrw_lt.le)).2).mul
                    continuousOn_const
              have hsub_i := (hint_z (t : ℂ) ht_cl).sub (hint_z 0 h0_cl)
              exact (hsub_i.congr (fun s _ => by ring)).norm
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
              calc ‖dEpsG ((s * ε : ℝ) : ℂ) (t : ℂ) - dEpsG ((s * ε : ℝ) : ℂ) 0‖ * ε
                  ≤ (M2 * |t|) * ε := mul_le_mul_of_nonneg_right (hdiff_dEps s hs) hε.1.le
                _ = M2 * (ε * |t|) := by ring
        _ = M2 * (ε * |t|) := by simp
    -- Combine Pieces 1 + 2 + 3!
    have hsplit : isingDispRay ζ (ε : ℂ) ((α : ℂ) + (t : ℂ)) -
        (-Complex.I * (α : ℂ) + 2 * (ε : ℂ) + Complex.I * (t : ℂ) + D * (t : ℂ) ^ 2) =
        (isingDispRay ζ (ε : ℂ) (α : ℂ) - (-Complex.I * (α : ℂ)) - 2 * (ε : ℂ)) +
        ((isingDispRay ζ (ε : ℂ) ((α : ℂ) + (t : ℂ)) - isingDispRay ζ 0 ((α : ℂ) + (t : ℂ))) -
          (isingDispRay ζ (ε : ℂ) (α : ℂ) - isingDispRay ζ 0 (α : ℂ))) +
        (isingDispRay ζ 0 ((α : ℂ) + (t : ℂ)) - (-Complex.I * (α : ℂ)) -
          Complex.I * (t : ℂ) - D * (t : ℂ) ^ 2) := by rw [hval0]; ring
    rw [hsplit]
    have hM1 : M1 ≤ max M1 (max M2 M3) := le_max_left _ _
    have hM2 : M2 ≤ max M1 (max M2 M3) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hM3 : M3 ≤ max M1 (max M2 M3) := le_trans (le_max_right _ _) (le_max_right _ _)
    calc ‖_ + _ + _‖
        ≤ ‖isingDispRay ζ (ε : ℂ) (α : ℂ) - (-Complex.I * (α : ℂ)) - 2 * (ε : ℂ)‖ +
          ‖(isingDispRay ζ (ε : ℂ) ((α : ℂ) + (t : ℂ)) - isingDispRay ζ 0 ((α : ℂ) + (t : ℂ))) -
            (isingDispRay ζ (ε : ℂ) (α : ℂ) - isingDispRay ζ 0 (α : ℂ))‖ +
          ‖isingDispRay ζ 0 ((α : ℂ) + (t : ℂ)) - (-Complex.I * (α : ℂ)) -
            Complex.I * (t : ℂ) - D * (t : ℂ) ^ 2‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ M1 * ε ^ 2 + M2 * (ε * |t|) + M3 * |t| ^ 3 := add_le_add (add_le_add hp1 hp3) hp2
      _ ≤ max M1 (max M2 M3) * (ε ^ 2 + ε * |t| + |t| ^ 3) := by
          nlinarith [sq_nonneg ε, mul_nonneg hε.1.le (abs_nonneg t), pow_nonneg (abs_nonneg t) 3]
  -- Step 4: Sum over `k : Fin p` on `ZeroSumSphere p`!
  have hR_bound : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
      ‖isingMorseRem p j ε r ω‖ ≤ C_R * (ε ^ 2 + ε * r + r ^ 3) := by
    intro ε hε r hr ω
    have hsum0 : ∑ k : Fin p, (ω.1.1.ofLp k : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, (mem_zeroSumSubspace_iff p ω.1.1).mp ω.1.2, Complex.ofReal_zero]
    have hnorm1 : ‖ω.1.1‖ = 1 := by
      have h := Metric.mem_sphere.mp ω.2
      rw [dist_zero_right] at h
      exact h
    have hsum2 : ∑ k : Fin p, (ω.1.1.ofLp k : ℂ) ^ 2 = 1 := by
      have hsq : ∑ k : Fin p, (ω.1.1.ofLp k) ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq ω.1.1
        simp only [Real.norm_eq_abs, sq_abs, hnorm1, one_pow] at this
        exact this.symm
      calc ∑ k : Fin p, (ω.1.1.ofLp k : ℂ) ^ 2
          = ((∑ k : Fin p, (ω.1.1.ofLp k) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = 1 := by rw [hsq]; push_cast; rfl
    have hω_le1 : ∀ k : Fin p, |ω.1.1.ofLp k| ≤ 1 := by
      intro k
      calc |ω.1.1.ofLp k| = ‖ω.1.1.ofLp k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ω.1.1‖ := PiLp.norm_apply_le ω.1.1 k
        _ = 1 := hnorm1
    have hrem_sum : isingMorseRem p j ε r ω =
        ∑ k : Fin p, (isingDispRay ζ (ε : ℂ) ((α : ℂ) + (r : ℂ) * (ω.1.1 k : ℂ)) -
          (-Complex.I * (α : ℂ) + 2 * (ε : ℂ) + Complex.I * ((r * ω.1.1.ofLp k : ℝ) : ℂ) +
            D * ((r * ω.1.1.ofLp k : ℝ) : ℂ) ^ 2)) := by
      unfold isingMorseRem isingMorseDenom
      dsimp only
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_mul, ← mul_assoc, ← Finset.mul_sum,
        mul_pow, ← Finset.mul_sum, hsum0, hsum2]
      dsimp only [ζ, α, D]; ring
    rw [hrem_sum]
    calc ‖∑ k : Fin p, _‖
        ≤ ∑ k : Fin p, ‖isingDispRay ζ (ε : ℂ) ((α : ℂ) + ((r * ω.1.1.ofLp k : ℝ) : ℂ)) -
            (-Complex.I * (α : ℂ) + 2 * (ε : ℂ) + Complex.I * ((r * ω.1.1.ofLp k : ℝ) : ℂ) +
              D * ((r * ω.1.1.ofLp k : ℝ) : ℂ) ^ 2)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          simp only [Complex.ofReal_mul]; rfl
      _ ≤ ∑ _k : Fin p, (max M1 (max M2 M3) * (ε ^ 2 + ε * r + r ^ 3)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have htk : |r * ω.1.1.ofLp k| ≤ r := by
            rw [abs_mul, abs_of_nonneg hr.1]
            exact mul_le_of_le_one_right hr.1 (hω_le1 k)
          have h1 := h1d_rem ε hε (r * ω.1.1.ofLp k) (htk.trans hr.2)
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (le_trans (le_max_right M_ee 0) (le_max_left _ _)))
          have hpow3 : |r * ω.1.1.ofLp k| ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (abs_nonneg _) htk 3
          nlinarith [hε.1]
      _ = C_R * (ε ^ 2 + ε * r + r ^ 3) := by
          simp [Finset.sum_const, nsmul_eq_mul, C_R, mul_assoc]
  -- Step 5: Lower bound `‖L ε r ω‖ ≥ (c_L / 2) * (ε + r²)` → `hL_ne`, `hL_away`, and `hL0_int`!
  have hL_lb : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
      (c_L / 2) * (ε + r ^ 2) ≤ ‖isingMorseDenom p j ε r ω‖ := by
    intro ε hε r hr ω
    have hL_eq : isingMorseDenom p j ε r ω =
        2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 + isingMorseRem p j ε r ω := by
      unfold isingMorseRem; ring
    rw [hL_eq]
    have hL0_lb : c_L * (ε + r ^ 2) ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
      have hre : (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2).re = 2 * (p : ℝ) * ε := by
        have hD_eq : D = Complex.I * (d_im : ℂ) := by dsimp only [D, d_im]; push_cast; ring
        rw [hD_eq]; simp [Complex.mul_re, Complex.mul_im, sq]
      have him : (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2).im = d_im * r ^ 2 := by
        have hD_eq : D = Complex.I * (d_im : ℂ) := by dsimp only [D, d_im]; push_cast; ring
        rw [hD_eq]; simp [Complex.mul_re, Complex.mul_im, sq]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : 2 * (p : ℝ) * ε ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
        rw [← abs_of_pos (mul_pos (mul_pos two_pos hp_pos) hε.1), ← hre]; exact Complex.abs_re_le_norm _
      have h2 : |d_im| * r ^ 2 ≤ ‖2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
        rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul, ← him]; exact Complex.abs_im_le_norm _
      have hm : min (2 * (p : ℝ)) |d_im| * (ε + r ^ 2) ≤ 2 * (p : ℝ) * ε + |d_im| * r ^ 2 := by
        have hm1 : min (2 * (p : ℝ)) |d_im| ≤ 2 * (p : ℝ) := min_le_left _ _
        have hm2 : min (2 * (p : ℝ)) |d_im| ≤ |d_im| := min_le_right _ _
        nlinarith [hε.1, sq_nonneg r]
      dsimp only [c_L]; linarith
    have hε_le : ε ≤ c_L / (8 * (C_R + 1)) := hε.2.le.trans (min_le_right _ _)
    have hr_le : r ≤ c_L / (8 * (C_R + 1)) := hr.2.trans (min_le_right _ _)
    have hCR_ε : C_R * ε ≤ c_L / 8 := by
      have h1 : (C_R + 1) * ε ≤ c_L / 8 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C_R + 1))).mp hε_le; linarith
      nlinarith [hε.1]
    have hCR_r : C_R * r ≤ c_L / 8 := by
      have h1 : (C_R + 1) * r ≤ c_L / 8 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C_R + 1))).mp hr_le; linarith
      nlinarith [hr.1]
    have hR_small : ‖isingMorseRem p j ε r ω‖ ≤ (c_L / 2) * (ε + r ^ 2) := by
      refine (hR_bound ε hε r hr ω).trans ?_
      have h_e2 : C_R * ε ^ 2 ≤ (c_L / 8) * ε := by nlinarith [hε.1]
      have h_er : C_R * (ε * r) ≤ (c_L / 8) * ε := by nlinarith [hε.1]
      have h_r3 : C_R * r ^ 3 ≤ (c_L / 8) * r ^ 2 := by nlinarith [sq_nonneg r]
      nlinarith [hε.1, sq_nonneg r]
    have htri := norm_sub_le (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 + isingMorseRem p j ε r ω)
      (isingMorseRem p j ε r ω)
    rw [add_sub_cancel_right] at htri
    linarith
  refine ⟨ε₀, r₁, C_R, hε₀_pos, hr₁_pos, hCR_nn, isingMorseAngularPrefactor_integrable p j,
    fun _ _ _ _ _ => by unfold isingMorseRem; ring,
    hR_bound,
    fun ε hε r hr ω => norm_pos_iff.mp
      (lt_of_lt_of_le (mul_pos (half_pos hcL_pos) (add_pos_of_pos_of_nonneg hε.1 (sq_nonneg r)))
        (hL_lb ε hε r hr ω)),
    fun r_star hr_star => ⟨(c_L / 2) * r_star ^ 2, mul_pos (half_pos hcL_pos) (sq_pos_of_pos hr_star.1),
      fun ε hε r hr ω =>
        le_trans (mul_le_mul_of_nonneg_left (by nlinarith [hε.1, hr.1, hr_star.1]) (half_pos hcL_pos).le)
          (hL_lb ε hε r ⟨hr_star.1.le.trans hr.1, hr.2⟩ ω)⟩,
    fun ε hε => ?_⟩
  -- Product integrability `hL0_int` of the quadratic model on `ZeroSumSphere p × (0, r₁]`!
  have hL0_ne : ∀ r ∈ Icc (0 : ℝ) r₁, 2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2 ≠ 0 := by
    intro r _
    have hre : (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2).re = 2 * (p : ℝ) * ε := by
      have hD_eq : D = Complex.I * (d_im : ℂ) := by dsimp only [D, d_im]; push_cast; ring
      rw [hD_eq]; simp [Complex.mul_re, Complex.mul_im, sq]
    intro h0; rw [h0, Complex.zero_re] at hre; linarith [mul_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ)) hε.1]
  have hr_int : Integrable (fun r : ℝ =>
      (r : ℂ) ^ (2 * ((p ^ 2 - 3) / 2) + 1) /
        (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ ((p ^ 2 - 3) / 2 + 2))
      ((volume : Measure ℝ).restrict (Ioc 0 r₁)) := by
    have hcont : ContinuousOn (fun r : ℝ =>
        (r : ℂ) ^ (2 * ((p ^ 2 - 3) / 2) + 1) /
          (2 * (p : ℂ) * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ ((p ^ 2 - 3) / 2 + 2)) (Icc 0 r₁) :=
      (Complex.continuous_ofReal.continuousOn.pow _).div
        ((continuousOn_const.add (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2))).pow _)
        fun r hr => pow_ne_zero _ (hL0_ne r hr)
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hprod := ((isingMorseAngularPrefactor_integrable p j).const_mul
    ((-2 * (p : ℂ)) ^ ((p ^ 2 - 3) / 2 + 1) * (((p ^ 2 - 3) / 2 + 1).factorial : ℂ))).mul_prod hr_int
  exact hprod.congr (Eventually.of_forall fun pr => by simp only [Function.uncurry]; ring)

/-- **Bridge 2 Capstone Wiring (`bridge2_morse_chart_data`):**
Instantiates `IsingEndToEnd.nonlinear_morse_saddle_blowup` directly on the physical zero-sum unit
sphere `(ZeroSumSphere p, zeroSumSphereMeasure p)` using our unconditionally proved
`isingMorseAngularPrefactor`, `mehta_hermite_sphere_integral_eq`, `isingMorseDenom`,
`isingMorseRem`, and `isingMorse_denom_and_angular_data`, leaving ONLY the local `(h + 1)`-th
radial derivative chart-representation remainder `(N_rem, G_low, G_out, hN_bd, hGlow_bd, hGout_bd,
hslice_int, hXp_rep)` as explicit hypotheses! -/
public theorem bridge2_morse_chart_data
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j))
    (hα : 2 * Real.pi * (j : ℝ) / (p : ℝ) ∈ Ioo 0 (Real.pi / 2))
    {U : Set ℂ} (hU : IsOpen U) {X_p : ℂ → ℂ} (hXp_diff : DifferentiableOn ℂ X_p U) :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (p : ℂ)))
    let h : ℕ := (p ^ 2 - 3) / 2
    let r_sing : ℕ := (p ^ 2 - 1) / 2
    ∃ (ε₀ r₁ C_R : ℝ), 0 < ε₀ ∧ 0 < r₁ ∧ 0 ≤ C_R ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        ‖isingMorseRem p j ε r ω‖ ≤ C_R * (ε ^ 2 + ε * r + r ^ 3)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
        isingMorseDenom p j ε r ω ≠ 0) ∧
      (∀ (_hray_U : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
          (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * j / p : ℝ) : ℂ))) ∈ U)
        (N_rem G_low : ℝ → ℝ → ZeroSumSphere p → ℂ) (G_out : ℝ → ℂ)
        (C_N C_low M_out : ℝ) (_hCN : 0 ≤ C_N) (_hClow : 0 ≤ C_low) (_hMout : 0 ≤ M_out)
        (_hN_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
          ‖N_rem ε r ω‖ ≤ C_N * (ε + r) * r ^ (2 * h + 1))
        (_hGlow_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere p,
          ‖G_low ε r ω‖ ≤ C_low * ∑ k ∈ Finset.range (h + 1), r ^ (2 * h + 1) / (ε + r ^ 2) ^ (k + 1))
        (_hGout_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ‖G_out ε‖ ≤ M_out)
        (_hslice_int : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
          Integrable (Function.uncurry fun (ω : ZeroSumSphere p) (r : ℝ) =>
            ((-2 * (p : ℂ)) ^ (h + 1) * ((h + 1).factorial : ℂ)) *
              ((isingMorseAngularPrefactor p j ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) /
                isingMorseDenom p j ε r ω ^ (h + 2)) + G_low ε r ω)
            ((zeroSumSphereMeasure p).prod ((volume : Measure ℝ).restrict (Ioc 0 r₁))))
        (_hXp_rep : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
          iteratedDeriv r_sing
            (fun t : ℝ => X_p (((1 - t : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((2 * Real.pi * j / p : ℝ) : ℂ)))) ε =
            (∫ ω : ZeroSumSphere p, (∫ r : ℝ in (0 : ℝ)..r₁,
              (((-2 * (p : ℂ)) ^ (h + 1) * ((h + 1).factorial : ℂ)) *
                ((isingMorseAngularPrefactor p j ω * (r : ℂ) ^ (2 * h + 1) + N_rem ε r ω) /
                  isingMorseDenom p j ε r ω ^ (h + 2)) + G_low ε r ω)) ∂zeroSumSphereMeasure p) +
              G_out ε),
        0 < ‖((h.factorial : ℂ) * isingSaddleAmplitude p j) / (-ζ) ^ r_sing‖ ∧
        Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv r_sing X_p (((1 - ε : ℝ) : ℂ) * ζ))
          (𝓝[>] (0 : ℝ))
          (𝓝 (((h.factorial : ℂ) * isingSaddleAmplitude p j) / (-ζ) ^ r_sing))) := by
  intro ζ h r_sing
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp3 : 3 ≤ p := by omega
  obtain ⟨ε₀, r₁, C_R, hε₀, hr₁, hCR, hc₀_int, hL_decomp, hR_bd, hL_ne, hL_away, hL0_int⟩ :=
    isingMorse_denom_and_angular_data hp hp5 j hj hα
  refine ⟨ε₀, r₁, C_R, hε₀, hr₁, hCR, hR_bd, hL_ne, fun hray_U N_rem G_low G_out C_N C_low M_out
    hCN hClow hMout hN_bd hGlow_bd hGout_bd hslice_int hXp_rep => ?_⟩
  exact nonlinear_morse_saddle_blowup (Ω := ZeroSumSphere p) (μ_Ω := zeroSumSphereMeasure p)
    hp hp5 j hj hU hXp_diff hε₀ hr₁ hray_U
    (L := isingMorseDenom p j) (R := isingMorseRem p j) (N_rem := N_rem) (G_low := G_low)
    (c₀ := isingMorseAngularPrefactor p j) (G_out := G_out)
    hCR hCN hClow hMout hc₀_int hL_decomp hR_bd hN_bd hGlow_bd hGout_bd hL_ne hL_away
    hslice_int hL0_int (integral_isingMorseAngularPrefactor_eq hp_odd hp3 j) hXp_rep

end Bridge2DerivativesAndMehtaHermite

/-! ## Section 4: Concrete Non-Degenerate In-File Witnesses -/

section ConcreteWitnesses

/-- Concrete witness for `det_constrained_ising_hessian_eq` at `p = 3` and `p = 5`, plus
`det_isingConstrainedGram_eq` at `p = 5`. -/
private theorem witness_hessian_and_gram_p3_p5 :
    (∀ D : ℂ, Matrix.det (Matrix.of fun i j : Fin 2 =>
      D * ((if i = j then (1 : ℂ) else 0) + 1)) = 3 * D ^ 2) ∧
    (∀ D : ℂ, Matrix.det (Matrix.of fun i j : Fin 4 =>
      D * ((if i = j then (1 : ℂ) else 0) + 1)) = 5 * D ^ 4) ∧
    (Matrix.det (Matrix.of fun i j : Fin 4 =>
      ((if i = j then (1 : ℝ) else 0) + 1)) = 5) :=
  ⟨fun D => by simpa [isingConstrainedHessian] using det_constrained_ising_hessian_eq (p := 3) (by decide) D,
   fun D => by simpa [isingConstrainedHessian] using det_constrained_ising_hessian_eq (p := 5) (by decide) D,
   by simpa [isingConstrainedGram] using det_isingConstrainedGram_eq (p := 5) (by decide)⟩

/-- Concrete witness for the closed-form symmetric torus homotopy Jacobian determinant at `n = 3`. -/
private theorem witness_jacobian_n3 (q t δ : ℝ) (w : Fin 2 → ℝ) :
    Matrix.det (isingTorusHomotopyJac 3 q t δ w) =
      ((3 : ℂ)⁻¹) * ∑ j : Fin 3,
        ∏ k ∈ Finset.univ.erase j,
          (1 - Complex.I * ((t * δ : ℝ) : ℂ) * (isingAuxGDeriv q (liftTorus 3 w k) : ℂ)) := by
  simpa using det_isingTorusHomotopy_eq (n := 3) (by decide) q t δ w

/-- Concrete witness for the unconditional Mehta–Hermite spherical integral and Morse angular
prefactor integral at `p = 3, j = 1`. -/
private theorem witness_mehta_hermite_p3 :
    (∫ ω : ZeroSumSphere 3, (vandermondeSq 3 (fun k => ω.1.1 k) : ℂ) ∂zeroSumSphereMeasure 3 =
      mehtaHermiteSphereIntegral 3) ∧
    (∫ ω : ZeroSumSphere 3, isingMorseAngularPrefactor 3 1 ω ∂zeroSumSphereMeasure 3 =
      let α : ℝ := 2 * Real.pi * ((1 : ℤ) : ℝ) / (3 : ℝ)
      let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
      let u : ℂ := (Real.sin α : ℂ)
      (2 : ℂ) * (2 : ℂ) * (isingPrefactorAt ζ / ((3 : ℕ).factorial : ℂ)) *
        (((2 * Real.pi : ℂ) ^ (-(3 - 1 : ℕ) : ℤ)) / (Real.sqrt 3 : ℂ)) *
        mehtaHermiteSphereIntegral 3 *
        (((-Complex.I * u) ^ 3)⁻¹ * ((-2 * Complex.I * u) ^ (3 * (3 - 1)))⁻¹)) :=
  ⟨mehta_hermite_sphere_integral_eq (p := 3) (by decide) (by decide),
   integral_isingMorseAngularPrefactor_eq (p := 3) (by decide) (by decide) (j := 1)⟩

/-- **Concrete Unconditional Bridge 3 Witness at `p = 5, j = 1`:**
Directly instantiates `bridge3_lower_sectors_holomorphic_unconditional` for the physical
constrained lower-sector sum `X_1 + X_3 = isingConstrainedSectorIntegral 1 + isingConstrainedSectorIntegral 3`
on the physical disk-side collar `U = isingCollarOpen (cos (2π / 5)) (3 / 2) (1 / 2)` with ZERO
parameterized analytic assumptions! -/
private theorem witness_bridge3_p5_unconditional :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ((1 : ℤ) : ℂ) / (5 : ℂ)))
    let C_min : ℝ := Real.cos (2 * Real.pi / 5)
    let U : Set ℂ := isingCollarOpen C_min (3 / 2) (1 / 2)
    let U_bar : Set ℂ := isingCollarBar C_min (3 / 2) (1 / 2)
    let L_low : ℂ → ℂ := fun s =>
      isingConstrainedSectorIntegral 1 s + isingConstrainedSectorIntegral 3 s
    DifferentiableOn ℂ L_low U ∧
    ∃ V : Set ℂ, IsOpen V ∧ ζ ∈ V ∧
      ∃ L_ext : ℂ → ℂ, DifferentiableOn ℂ L_ext V ∧
        (∀ s ∈ U ∩ V, L_low s = L_ext s) ∧
        ∃ T_low : ℂ → ℂ,
          (∀ s ∈ U, iteratedDeriv 12 L_low s = T_low s) ∧
          ContinuousWithinAt T_low U_bar ζ := by
  intro ζ C_min U U_bar L_low
  have hα : 2 * Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∈ Ioo 0 (Real.pi / 2) := by
    constructor <;> norm_num <;> linarith [Real.pi_pos]
  have hC_min : 0 < C_min :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hS : (Finset.Ico (1 : ℕ) 5).filter Odd = {1, 3} := by decide
  have hL_eq : (fun s => ∑ n ∈ (Finset.Ico (1 : ℕ) 5).filter Odd,
      isingConstrainedSectorIntegral n s) = L_low := by
    ext s; rw [hS]; simp [L_low]
  have hbr := bridge3_lower_sectors_holomorphic_unconditional (p := 5) (by decide) (j := 1)
    (by decide) hα (C_min := C_min) (C_max := 3 / 2) (E₀ := 1 / 2) hC_min
  dsimp only at hbr
  rw [hL_eq] at hbr
  obtain ⟨_, hdiff, V, hVo, hζV, L_ext, hLext_d, hLeq, hT⟩ := hbr
  refine ⟨hdiff, V, hVo, hζV, L_ext, hLext_d, fun s hs => ?_, hT 12⟩
  rw [← congrFun hL_eq s]; exact hLeq s hs

/-- **Concrete Non-Vacuity Witness for Bridge 2 (`bridge2_morse_chart_data`) at `p = 5, j = 1`:**
Constructs an explicit holomorphic function `X_5` on the open half-plane `U = {s | 0 < (1 - s / ζ).re}`
(containing `Metric.ball 0 1`) whose radial derivative chart on `(ZeroSumSphere 5, zeroSumSphereMeasure 5)`
simultaneously satisfies EVERY hypothesis of `bridge2_morse_chart_data`, certifying the exact
non-zero order-12 blowup at `ζ = exp(2π i / 5)`! -/
private theorem witness_bridge2_nonvacuous_p5 :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ((1 : ℤ) : ℂ) / (5 : ℂ)))
    ∃ X_5 : ℂ → ℂ, DifferentiableOn ℂ X_5 (Metric.ball (0 : ℂ) 1) ∧
      0 < ‖((Nat.factorial 11 : ℂ) * isingSaddleAmplitude 5 1) / (-ζ) ^ 12‖ ∧
      Tendsto (fun ε : ℝ => (ε : ℂ) * iteratedDeriv 12 X_5 (((1 - ε : ℝ) : ℂ) * ζ))
        (𝓝[>] (0 : ℝ))
        (𝓝 (((Nat.factorial 11 : ℂ) * isingSaddleAmplitude 5 1) / (-ζ) ^ 12)) := by
  intro ζ
  have hp5 : Nat.Prime 5 := by decide
  have h5_ge : 5 ≤ 5 := le_rfl
  have hj5 : ¬ ((5 : ℤ) ∣ (1 : ℤ)) := by decide
  have hα : 2 * Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∈ Ioo 0 (Real.pi / 2) := by
    constructor <;> norm_num <;> linarith [Real.pi_pos]
  set α : ℝ := 2 * Real.pi * ((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)
  set D : ℂ := Complex.I * (Real.cos α : ℂ) / (Real.sin α : ℂ)
  set d_im : ℝ := Real.cos α / Real.sin α
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hdim_pos : 0 < d_im := div_pos hcos_pos hsin_pos
  have hD_eq : D = Complex.I * (d_im : ℂ) := by dsimp [D, d_im]; push_cast; ring
  have hζ_norm : ‖ζ‖ = 1 := by
    have : ζ = Complex.exp ((α : ℂ) * Complex.I) := by dsimp [ζ, α]; congr 1; push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I α
  have hζ_ne0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  let U : Set ℂ := {s : ℂ | 0 < (1 - s / ζ).re}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.sub (continuous_id.div_const ζ)))
  have hball_sub_U : Metric.ball (0 : ℂ) 1 ⊆ U := by
    intro s hs
    have hnorm : ‖s / ζ‖ < 1 := by
      rw [norm_div, hζ_norm, div_one]; simpa [Metric.mem_ball, dist_zero_right] using hs
    change 0 < (1 - s / ζ).re
    rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (s / ζ)]
  set C_ang : ℂ := ∫ ω : ZeroSumSphere 5, isingMorseAngularPrefactor 5 1 ω ∂zeroSumSphereMeasure 5
  let X_5 : ℂ → ℂ := fun s =>
    C_ang * ∫ r : ℝ in Icc (0 : ℝ) 1, (r : ℂ) ^ 23 / (10 * (1 - s / ζ) + D * (r : ℂ) ^ 2)
  have hden_re_pos : ∀ s ∈ U, ∀ r : ℝ, 0 < (10 * (1 - s / ζ) + D * (r : ℂ) ^ 2).re := by
    intro s hs r
    have hD_re : (D * (r : ℂ) ^ 2).re = 0 := by rw [hD_eq]; simp [Complex.mul_re, sq]
    rw [Complex.add_re, hD_re, add_zero, show (10 : ℂ) * (1 - s / ζ) = ((10 : ℝ) : ℂ) * (1 - s / ζ) by
      norm_num, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith [show (0 : ℝ) < (1 - s / ζ).re from hs]
  have hX5_diff_U : DifferentiableOn ℂ X_5 U := by
    refine (differentiableOn_const C_ang).mul ?_
    refine differentiableOn_setIntegral_of_compact_holomorphic isCompact_Icc measurableSet_Icc
      isCompact_Icc.measure_lt_top.ne hU_open ?_ ?_
    · refine ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.pow 23).div ?_
        fun p (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ U) => by
          intro h0; have := hden_re_pos p.2 hp.2 p.1; rw [h0, Complex.zero_re] at this; linarith
      exact (continuousOn_const.mul (continuousOn_const.sub (continuous_snd.continuousOn.div_const ζ))).add
        (continuousOn_const.mul ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.pow 2))
    · intro r _
      refine (differentiableOn_const _).div ?_ fun s hs => by
        intro h0; have := hden_re_pos s hs r; rw [h0, Complex.zero_re] at this; linarith
      exact ((differentiableOn_const _).mul ((differentiableOn_const _).sub
        (differentiableOn_id.div_const ζ))).add (differentiableOn_const _)
  -- Step 1: Exact `k`-th derivative of `F k t = ∫_{0..1} (-10)^k k! r^23 / (10 t + D r^2)^{k+1}`!
  let F : ℕ → ℝ → ℂ := fun k t =>
    ∫ r : ℝ in Icc (0 : ℝ) 1,
      ((-10 : ℂ) ^ k * (k.factorial : ℂ)) * (r : ℂ) ^ 23 /
        (10 * (t : ℂ) + D * (r : ℂ) ^ 2) ^ (k + 1)
  have hF_deriv : ∀ k : ℕ, ∀ t : ℝ, 0 < t → HasDerivAt (F k) (F (k + 1) t) t := by
    intro k t ht
    have hden_lb : ∀ s ∈ Metric.ball t (t / 2), ∀ r : ℝ,
        5 * t ≤ ‖10 * (s : ℂ) + D * (r : ℂ) ^ 2‖ := by
      intro s hs r
      have hs_gt : t / 2 < s := by
        have := (abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).1; linarith
      have hre : (10 * (s : ℂ) + D * (r : ℂ) ^ 2).re = 10 * s := by
        rw [hD_eq]; simp [Complex.mul_re, sq]
      calc 5 * t ≤ 10 * s := by linarith
        _ = (10 * (s : ℂ) + D * (r : ℂ) ^ 2).re := hre.symm
        _ ≤ ‖10 * (s : ℂ) + D * (r : ℂ) ^ 2‖ := Complex.re_le_norm _
    have hden_ne : ∀ s ∈ Metric.ball t (t / 2), ∀ r : ℝ,
        10 * (s : ℂ) + D * (r : ℂ) ^ 2 ≠ 0 := fun s hs r h0 => by
      have := hden_lb s hs r; rw [h0, norm_zero] at this; linarith
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    set M : ℝ := 10 ^ (k + 1) * ((k + 1).factorial : ℝ) / (5 * t) ^ (k + 2)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
      (F := fun (s : ℝ) (r : ℝ) => ((-10 : ℂ) ^ k * (k.factorial : ℂ)) * (r : ℂ) ^ 23 /
        (10 * (s : ℂ) + D * (r : ℂ) ^ 2) ^ (k + 1))
      (F' := fun (s : ℝ) (r : ℝ) => ((-10 : ℂ) ^ (k + 1) * ((k + 1).factorial : ℂ)) * (r : ℂ) ^ 23 /
        (10 * (s : ℂ) + D * (r : ℂ) ^ 2) ^ (k + 2))
      (x₀ := (t : ℝ)) (s := Metric.ball t (t / 2)) (bound := fun _ => M)
      (Metric.ball_mem_nhds t (half_pos ht)) ?_ ?_ ?_ ?_ (integrable_const M) ?_).2
    · filter_upwards [Metric.ball_mem_nhds t (half_pos ht)] with s hs
      have hc : ContinuousOn (fun r : ℝ => ((-10 : ℂ) ^ k * (k.factorial : ℂ)) * (r : ℂ) ^ 23 /
          (10 * (s : ℂ) + D * (r : ℂ) ^ 2) ^ (k + 1)) (Icc 0 1) :=
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 23)).div
          ((continuousOn_const.add (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2))).pow _)
          fun r _ => pow_ne_zero _ (hden_ne s hs r)
      exact hc.aestronglyMeasurable measurableSet_Icc
    · have hc : ContinuousOn (fun r : ℝ => ((-10 : ℂ) ^ k * (k.factorial : ℂ)) * (r : ℂ) ^ 23 /
          (10 * (t : ℂ) + D * (r : ℂ) ^ 2) ^ (k + 1)) (Icc 0 1) :=
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 23)).div
          ((continuousOn_const.add (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2))).pow _)
          fun r _ => pow_ne_zero _ (hden_ne t (Metric.mem_ball_self (half_pos ht)) r)
      exact hc.integrableOn_Icc
    · have hc : ContinuousOn (fun r : ℝ => ((-10 : ℂ) ^ (k + 1) * ((k + 1).factorial : ℂ)) * (r : ℂ) ^ 23 /
          (10 * (t : ℂ) + D * (r : ℂ) ^ 2) ^ (k + 2)) (Icc 0 1) :=
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 23)).div
          ((continuousOn_const.add (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2))).pow _)
          fun r _ => pow_ne_zero _ (hden_ne t (Metric.mem_ball_self (half_pos ht)) r)
      exact hc.aestronglyMeasurable measurableSet_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr s hs
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
      have hnum_le : ‖(-10 : ℂ)‖ ^ (k + 1) * ‖((k + 1).factorial : ℂ)‖ * ‖(r : ℂ)‖ ^ 23 ≤
          10 ^ (k + 1) * ((k + 1).factorial : ℝ) := by
        rw [norm_neg, show ‖(10 : ℂ)‖ = 10 by norm_num, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg hr.1]
        have hr23 : r ^ 23 ≤ 1 := pow_le_one₀ hr.1 hr.2
        exact mul_le_of_le_one_right (by positivity) hr23
      have hden_ge : (5 * t) ^ (k + 2) ≤ ‖10 * (s : ℂ) + D * (r : ℂ) ^ 2‖ ^ (k + 2) :=
        pow_le_pow_left₀ (by positivity) (hden_lb s hs r) (k + 2)
      exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r _ s hs
      have hlin : HasDerivAt (fun u : ℝ => 10 * (u : ℂ) + D * (r : ℂ) ^ 2) (10 : ℂ) s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (10 : ℂ)).add_const (D * (r : ℂ) ^ 2)
      have hpow : HasDerivAt (fun u : ℝ => (10 * (u : ℂ) + D * (r : ℂ) ^ 2) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (10 * (s : ℂ) + D * (r : ℂ) ^ 2) ^ k * 10) s := hlin.pow (k + 1)
      have hdiv := (hasDerivAt_const s (((-10 : ℂ) ^ k * (k.factorial : ℂ)) * (r : ℂ) ^ 23)).div
        hpow (pow_ne_zero _ (hden_ne s hs r))
      refine hdiv.congr_deriv ?_
      have hne := hden_ne s hs r
      rw [Nat.factorial_succ]; push_cast
      field_simp [hne]; ring
  have hF_iter : ∀ k : ℕ, ∀ t : ℝ, 0 < t → iteratedDeriv k (F 0) t = F k t := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ m ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv m (F 0) =ᶠ[𝓝 t] F m := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
        exact ih u hu
      rw [hev.deriv_eq, (hF_deriv m t ht).deriv]
  -- Step 2: Invoke `bridge2_morse_chart_data` directly on `(U, X_5)` and discharge ALL hypotheses!
  obtain ⟨ε₀, r₁, C_R, hε₀, hr₁, hCR, hR_bd, hL_ne, hmain⟩ :=
    bridge2_morse_chart_data hp5 h5_ge 1 hj5 hα hU_open hX5_diff_U
  have hray_U : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (1 : ℤ) / (5 : ℕ) : ℝ) : ℂ))) ∈ U := by
    intro ε hε
    have hζ_c : Complex.exp (Complex.I * ((2 * Real.pi * (1 : ℤ) / (5 : ℕ) : ℝ) : ℂ)) = ζ := by
      dsimp [ζ]; congr 1; push_cast; ring
    rw [hζ_c]
    change 0 < (1 - (((1 - ε : ℝ) : ℂ) * ζ) / ζ).re
    rw [mul_div_cancel_right₀ _ hζ_ne0]; simp [hε.1]
  -- Quadratic model denominator lower bound `c_L * (ε + r^2) ≤ ‖10 ε + D r^2‖`
  set c_L : ℝ := min 10 d_im / 2
  have hcL_pos : 0 < c_L := half_pos (lt_min (by norm_num) hdim_pos)
  have hL0_lb : ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, c_L * (ε + r ^ 2) ≤ ‖10 * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
    intro ε hε r
    have hre : (10 * (ε : ℂ) + D * (r : ℂ) ^ 2).re = 10 * ε := by
      rw [hD_eq]; simp [Complex.mul_re, sq]
    have him : (10 * (ε : ℂ) + D * (r : ℂ) ^ 2).im = d_im * r ^ 2 := by
      rw [hD_eq]; simp [Complex.mul_im, sq]
    have h1 : 10 * ε ≤ ‖10 * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
      rw [← hre]; exact Complex.re_le_norm _
    have h2 : d_im * r ^ 2 ≤ ‖10 * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
      rw [← him]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have hm1 : min 10 d_im ≤ 10 := min_le_left _ _
    have hm2 : min 10 d_im ≤ d_im := min_le_right _ _
    dsimp only [c_L]; nlinarith [sq_nonneg r]
  have hL0_ne : ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 10 * (ε : ℂ) + D * (r : ℂ) ^ 2 ≠ 0 := fun ε hε r h0 => by
    have := hL0_lb ε hε r; rw [h0, norm_zero] at this
    nlinarith [sq_nonneg r]
  -- Uniform bound on `isingMorseAngularPrefactor 5 1 ω` over `ZeroSumSphere 5`
  have hc0_bd : ∃ M_c0 ≥ 0, ∀ ω : ZeroSumSphere 5, ‖isingMorseAngularPrefactor 5 1 ω‖ ≤ M_c0 := by
    have hcont : Continuous (isingMorseAngularPrefactor 5 1) := by
      unfold isingMorseAngularPrefactor
      refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
      unfold vandermondeSq
      exact (continuous_finsetProd _ fun (q' : Fin 5 × Fin 5) _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) q'.2).comp
          (continuous_subtype_val.comp continuous_subtype_val)).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) q'.1).comp
          (continuous_subtype_val.comp continuous_subtype_val))).pow 2
    obtain ⟨M_c0, hMc0⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max M_c0 0, le_max_right _ _, fun ω => (hMc0 ω (Set.mem_univ _)).trans (le_max_left _ _)⟩
  obtain ⟨M_c0, hMc0_nn, hMc0⟩ := hc0_bd
  -- Explicit `N_rem`, `G_low = 0`, and `G_out`!
  let N_rem : ℝ → ℝ → ZeroSumSphere 5 → ℂ := fun ε r ω =>
    isingMorseAngularPrefactor 5 1 ω * (r : ℂ) ^ 23 *
      ((isingMorseDenom 5 1 ε r ω / (10 * (ε : ℂ) + D * (r : ℂ) ^ 2)) ^ 13 - 1)
  let G_low : ℝ → ℝ → ZeroSumSphere 5 → ℂ := fun _ _ _ => 0
  let G_out : ℝ → ℂ := fun ε =>
    C_ang * ∫ r : ℝ in r₁..1,
      ((-10 : ℂ) ^ 12 * (Nat.factorial 12 : ℂ)) * (r : ℂ) ^ 23 /
        (10 * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13
  set B_w : ℝ := (C_R / c_L) * (ε₀ + r₁)
  have hBw_nn : 0 ≤ B_w := mul_nonneg (div_nonneg hCR hcL_pos.le) (by linarith)
  set C_N : ℝ := M_c0 * 13 * (1 + B_w) ^ 12 * (C_R / c_L)
  have hCN_nn : 0 ≤ C_N := by positivity
  set r_min : ℝ := min r₁ 1
  have hr_min_pos : 0 < r_min := lt_min hr₁ one_pos
  set r_max : ℝ := max r₁ 1
  have hr_max_pos : 0 < r_max := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M_out : ℝ := ‖C_ang‖ * |1 - r₁| *
    (10 ^ 12 * (Nat.factorial 12 : ℝ) * r_max ^ 23 / (d_im * r_min ^ 2) ^ 13)
  have hMout_nn : 0 ≤ M_out := by positivity
  have hN_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere 5,
      ‖N_rem ε r ω‖ ≤ C_N * (ε + r) * r ^ (2 * ((5 ^ 2 - 3) / 2) + 1) := by
    intro ε hε r hr ω
    set L0 : ℂ := 10 * (ε : ℂ) + D * (r : ℂ) ^ 2
    set w : ℂ := isingMorseRem 5 1 ε r ω / L0
    have hL0_ne' : L0 ≠ 0 := hL0_ne ε hε.1 r
    have hrat : isingMorseDenom 5 1 ε r ω / L0 = 1 + w := by
      have hdec : isingMorseDenom 5 1 ε r ω = L0 + isingMorseRem 5 1 ε r ω := by
        unfold isingMorseRem; dsimp only [L0, D, α]; push_cast; ring
      rw [hdec, add_div, div_self hL0_ne']
    have hw_bd : ‖w‖ ≤ (C_R / c_L) * (ε + r) := by
      dsimp only [w]
      rw [norm_div]
      have hnum : ‖isingMorseRem 5 1 ε r ω‖ ≤ C_R * (ε + r) * (ε + r ^ 2) := by
        refine (hR_bd ε hε r hr ω).trans ?_
        have h1 : ε ^ 2 + ε * r + r ^ 3 ≤ (ε + r) * (ε + r ^ 2) := by
          nlinarith [hε.1, hr.1, sq_nonneg r]
        have h2 : C_R * (ε ^ 2 + ε * r + r ^ 3) ≤ C_R * ((ε + r) * (ε + r ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hCR
        linarith
      have hden : c_L * (ε + r ^ 2) ≤ ‖L0‖ := hL0_lb ε hε.1 r
      have hpos : 0 < c_L * (ε + r ^ 2) := mul_pos hcL_pos (by nlinarith [hε.1, sq_nonneg r])
      have hnum_nn : 0 ≤ C_R * (ε + r) * (ε + r ^ 2) :=
        mul_nonneg (mul_nonneg hCR (by linarith [hε.1, hr.1])) (by nlinarith [hε.1, sq_nonneg r])
      calc ‖isingMorseRem 5 1 ε r ω‖ / ‖L0‖
          ≤ (C_R * (ε + r) * (ε + r ^ 2)) / (c_L * (ε + r ^ 2)) :=
            div_le_div₀ hnum_nn hnum hpos hden
        _ = (C_R / c_L) * (ε + r) := by
            have hne : ε + r ^ 2 ≠ 0 := by nlinarith [hε.1, sq_nonneg r]
            field_simp [hcL_pos.ne', hne]
    have hw_le_B : ‖w‖ ≤ B_w :=
      hw_bd.trans (mul_le_mul_of_nonneg_left (by linarith [hε.2, hr.2]) (by positivity))
    have hpow_sub : ‖(1 + w) ^ 13 - 1‖ ≤ 13 * (1 + B_w) ^ 12 * ‖w‖ := by
      have hid : (1 + w) ^ 13 - 1 = w * ∑ i ∈ Finset.range 13, (1 + w) ^ i := by
        have h := geom_sum_mul (1 + w) 13
        linear_combination -h
      rw [hid, norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
      calc ‖∑ i ∈ Finset.range 13, (1 + w) ^ i‖
          ≤ ∑ i ∈ Finset.range 13, ‖(1 + w) ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range 13, (1 + B_w) ^ 12 := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [norm_pow]
            have h1w : ‖1 + w‖ ≤ 1 + B_w := (norm_add_le 1 w).trans (by rw [norm_one]; linarith)
            have hi12 : i ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            calc ‖1 + w‖ ^ i ≤ (1 + B_w) ^ i := pow_le_pow_left₀ (norm_nonneg _) h1w i
              _ ≤ (1 + B_w) ^ 12 := pow_le_pow_right₀ (by linarith) hi12
        _ = 13 * (1 + B_w) ^ 12 := by simp
    dsimp only [N_rem]
    rw [hrat, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1]
    have hr23_nn : 0 ≤ r ^ 23 := pow_nonneg hr.1 23
    have h1 := mul_le_mul (hMc0 ω) (le_refl (r ^ 23)) hr23_nn hMc0_nn
    have h2 : ‖(1 + w) ^ 13 - 1‖ ≤ 13 * (1 + B_w) ^ 12 * ((C_R / c_L) * (ε + r)) :=
      hpow_sub.trans (mul_le_mul_of_nonneg_left hw_bd (by positivity))
    have h3 := mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hMc0_nn hr23_nn)
    have hr_pow : 2 * ((5 ^ 2 - 3) / 2) + 1 = 23 := by decide
    rw [hr_pow]
    calc ‖isingMorseAngularPrefactor 5 1 ω‖ * r ^ 23 * ‖(1 + w) ^ 13 - 1‖
        ≤ M_c0 * r ^ 23 * (13 * (1 + B_w) ^ 12 * (C_R / c_L * (ε + r))) := h3
      _ = C_N * (ε + r) * r ^ 23 := by dsimp [C_N]; ring
  have hGout_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ‖G_out ε‖ ≤ M_out := by
    intro ε hε
    dsimp only [G_out]
    rw [norm_mul]
    have hint_bd : ‖∫ r : ℝ in r₁..1,
        ((-10 : ℂ) ^ 12 * (Nat.factorial 12 : ℂ)) * (r : ℂ) ^ 23 /
          (10 * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13‖ ≤
        (10 ^ 12 * (Nat.factorial 12 : ℝ) * r_max ^ 23 / (d_im * r_min ^ 2) ^ 13) * |1 - r₁| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      have hr_lo : r_min ≤ r := by
        rw [Set.mem_uIoc] at hr
        rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (min_le_left r₁ 1).trans h1.le
        · exact (min_le_right r₁ 1).trans h1.le
      have hr_hi : r ≤ r_max := by
        rw [Set.mem_uIoc] at hr
        rcases hr with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.trans (le_max_right r₁ 1)
        · exact h2.trans (le_max_left r₁ 1)
      have hr_nn : 0 ≤ r := le_trans hr_min_pos.le hr_lo
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
      have hnum : ‖(-10 : ℂ)‖ ^ 12 * ‖(Nat.factorial 12 : ℂ)‖ * ‖(r : ℂ)‖ ^ 23 ≤
          10 ^ 12 * (Nat.factorial 12 : ℝ) * r_max ^ 23 := by
        rw [norm_neg, show ‖(10 : ℂ)‖ = 10 by norm_num, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg hr_nn]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn hr_hi 23) (by positivity)
      have hden1 : d_im * r_min ^ 2 ≤ ‖10 * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := by
        have him : (10 * (ε : ℂ) + D * (r : ℂ) ^ 2).im = d_im * r ^ 2 := by
          rw [hD_eq]; simp [Complex.mul_im, sq]
        calc d_im * r_min ^ 2 ≤ d_im * r ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_min_pos.le hr_lo 2) hdim_pos.le
          _ = (10 * (ε : ℂ) + D * (r : ℂ) ^ 2).im := him.symm
          _ ≤ ‖10 * (ε : ℂ) + D * (r : ℂ) ^ 2‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
      exact div_le_div₀ (by positivity) hnum (by positivity)
        (pow_le_pow_left₀ (by positivity) hden1 13)
    calc ‖C_ang‖ * ‖∫ r : ℝ in r₁..1,
            ((-10 : ℂ) ^ 12 * (Nat.factorial 12 : ℂ)) * (r : ℂ) ^ 23 /
              (10 * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13‖
        ≤ ‖C_ang‖ * ((10 ^ 12 * (Nat.factorial 12 : ℝ) * r_max ^ 23 / (d_im * r_min ^ 2) ^ 13) * |1 - r₁|) :=
          mul_le_mul_of_nonneg_left hint_bd (norm_nonneg _)
      _ = M_out := by dsimp [M_out]; ring
  have hcancel : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ r ∈ Icc (0 : ℝ) r₁, ∀ ω : ZeroSumSphere 5,
      ((-2 * ((5 : ℕ) : ℂ)) ^ (((5 ^ 2 - 3) / 2 : ℕ) + 1) * ((((5 ^ 2 - 3) / 2 : ℕ) + 1).factorial : ℂ)) *
        ((isingMorseAngularPrefactor 5 1 ω * (r : ℂ) ^ (2 * ((5 ^ 2 - 3) / 2) + 1) + N_rem ε r ω) /
          isingMorseDenom 5 1 ε r ω ^ (((5 ^ 2 - 3) / 2 : ℕ) + 2)) + G_low ε r ω =
      isingMorseAngularPrefactor 5 1 ω *
        (((-10 : ℂ) ^ 12 * (Nat.factorial 12 : ℂ)) * (r : ℂ) ^ 23 /
          (10 * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) := by
    intro ε hε r hr ω
    have hLne : isingMorseDenom 5 1 ε r ω ≠ 0 := hL_ne ε hε r hr ω
    have hL0ne : 10 * (ε : ℂ) + D * (r : ℂ) ^ 2 ≠ 0 := hL0_ne ε hε.1 r
    have h11 : (5 ^ 2 - 3) / 2 = 11 := by decide
    dsimp only [N_rem, G_low]
    rw [h11, add_zero]
    push_cast
    field_simp [hLne, hL0ne]
    ring
  have hslice_int : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      Integrable (Function.uncurry fun (ω : ZeroSumSphere 5) (r : ℝ) =>
        ((-2 * ((5 : ℕ) : ℂ)) ^ (((5 ^ 2 - 3) / 2 : ℕ) + 1) * ((((5 ^ 2 - 3) / 2 : ℕ) + 1).factorial : ℂ)) *
          ((isingMorseAngularPrefactor 5 1 ω * (r : ℂ) ^ (2 * ((5 ^ 2 - 3) / 2) + 1) + N_rem ε r ω) /
            isingMorseDenom 5 1 ε r ω ^ (((5 ^ 2 - 3) / 2 : ℕ) + 2)) + G_low ε r ω)
        ((zeroSumSphereMeasure 5).prod ((volume : Measure ℝ).restrict (Ioc 0 r₁))) := by
    intro ε hε
    have hr_int : Integrable (fun r : ℝ =>
        ((-10 : ℂ) ^ 12 * (Nat.factorial 12 : ℂ)) * (r : ℂ) ^ 23 /
          (10 * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) ((volume : Measure ℝ).restrict (Ioc 0 r₁)) := by
      have hc : ContinuousOn (fun r : ℝ =>
          ((-10 : ℂ) ^ 12 * (Nat.factorial 12 : ℂ)) * (r : ℂ) ^ 23 /
            (10 * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) (Icc 0 r₁) :=
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 23)).div
          ((continuousOn_const.add (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2))).pow 13)
          fun r _ => pow_ne_zero 13 (hL0_ne ε hε.1 r)
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hprod := (isingMorseAngularPrefactor_integrable 5 1).mul_prod hr_int
    refine hprod.congr ?_
    rw [← Measure.restrict_univ (μ := zeroSumSphereMeasure 5), Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with pr hpr
    exact (hcancel ε hε pr.2 ⟨hpr.2.1.le, hpr.2.2⟩ pr.1).symm
  have hXp_rep : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      iteratedDeriv ((5 ^ 2 - 1) / 2)
        (fun t : ℝ => X_5 (((1 - t : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * (1 : ℤ) / (5 : ℕ) : ℝ) : ℂ)))) ε =
        (∫ ω : ZeroSumSphere 5, (∫ r : ℝ in (0 : ℝ)..r₁,
          (((-2 * ((5 : ℕ) : ℂ)) ^ (((5 ^ 2 - 3) / 2 : ℕ) + 1) * ((((5 ^ 2 - 3) / 2 : ℕ) + 1).factorial : ℂ)) *
            ((isingMorseAngularPrefactor 5 1 ω * (r : ℂ) ^ (2 * ((5 ^ 2 - 3) / 2) + 1) + N_rem ε r ω) /
              isingMorseDenom 5 1 ε r ω ^ (((5 ^ 2 - 3) / 2 : ℕ) + 2)) + G_low ε r ω)) ∂zeroSumSphereMeasure 5) +
          G_out ε := by
    intro ε hε
    have hfun : (fun t : ℝ => X_5 (((1 - t : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * (1 : ℤ) / (5 : ℕ) : ℝ) : ℂ)))) =
        fun t => C_ang * F 0 t := by
      ext t; dsimp only [X_5, F]
      have hζ_c : Complex.exp (Complex.I * ((2 * Real.pi * (1 : ℤ) / (5 : ℕ) : ℝ) : ℂ)) = ζ := by
        dsimp [ζ]; congr 1; push_cast; ring
      rw [hζ_c, mul_div_cancel_right₀ _ hζ_ne0]
      simp [pow_zero, Nat.factorial_zero, sub_sub_cancel]
    have h12 : (5 ^ 2 - 1) / 2 = 12 := by decide
    rw [h12, hfun, iteratedDeriv_const_mul_field, hF_iter 12 ε hε.1]
    have hinner : ∀ ω : ZeroSumSphere 5,
        (∫ r : ℝ in (0 : ℝ)..r₁,
          (((-2 * ((5 : ℕ) : ℂ)) ^ (((5 ^ 2 - 3) / 2 : ℕ) + 1) * ((((5 ^ 2 - 3) / 2 : ℕ) + 1).factorial : ℂ)) *
            ((isingMorseAngularPrefactor 5 1 ω * (r : ℂ) ^ (2 * ((5 ^ 2 - 3) / 2) + 1) + N_rem ε r ω) /
              isingMorseDenom 5 1 ε r ω ^ (((5 ^ 2 - 3) / 2 : ℕ) + 2)) + G_low ε r ω)) =
        isingMorseAngularPrefactor 5 1 ω *
          ∫ r : ℝ in (0 : ℝ)..r₁,
            ((-10 : ℂ) ^ 12 * (Nat.factorial 12 : ℂ)) * (r : ℂ) ^ 23 /
              (10 * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13 := by
      intro ω
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hr₁.le] at hr
      exact hcancel ε hε r hr ω
    simp_rw [hinner, integral_mul_const]
    have hsplit : F 12 ε =
        (∫ r : ℝ in (0 : ℝ)..r₁,
          ((-10 : ℂ) ^ 12 * (Nat.factorial 12 : ℂ)) * (r : ℂ) ^ 23 /
            (10 * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) +
        (∫ r : ℝ in r₁..1,
          ((-10 : ℂ) ^ 12 * (Nat.factorial 12 : ℂ)) * (r : ℂ) ^ 23 /
            (10 * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) := by
      have hc : Continuous (fun r : ℝ =>
          ((-10 : ℂ) ^ 12 * (Nat.factorial 12 : ℂ)) * (r : ℂ) ^ 23 /
            (10 * (ε : ℂ) + D * (r : ℂ) ^ 2) ^ 13) :=
        (continuous_const.mul (Complex.continuous_ofReal.pow 23)).div
          ((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.pow 2))).pow 13)
          fun r => pow_ne_zero 13 (hL0_ne ε hε.1 r)
      dsimp only [F]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 r₁) (hc.intervalIntegrable r₁ 1)).symm
    rw [hsplit, mul_add]
  have hres := hmain hray_U N_rem G_low G_out C_N 0 M_out hCN_nn le_rfl hMout_nn
    hN_bd (fun _ _ _ _ _ => by simp [G_low]) hGout_bd hslice_int hXp_rep
  exact ⟨X_5, hX5_diff_U.mono hball_sub_U, hres.1, hres.2⟩

end ConcreteWitnesses

end IsingEndToEnd.Bridges
