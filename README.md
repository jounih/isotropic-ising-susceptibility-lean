# Isotropic 2D Square-Lattice Ising Susceptibility — Zero-Hypothesis Lean 4 / Mathlib Proof

Standalone, zero-`sorry`, zero-hypothesis Lean `4.36.0` / Mathlib formalization accompanying the manuscript:

> **Boundary singularities and differential transcendence of the high-temperature square-lattice Ising susceptibility**  
> Jouni Helminen (`isotropic_ising_susceptibility.pdf`, attached to `v1.0.0`)

## Headline Zero-Hypothesis Theorem

```lean
IsingEndToEnd.SiteSumBridge.isingSusceptibilityX_zero_hypothesis_natural_boundary_and_fda_dtrans
```

Taking **zero function parameters and zero analytic hypotheses**, this theorem constructs the concrete odd-particle susceptibility series `isingSusceptibilityX : ℂ → ℂ` on the open unit disk `|s| < 1` directly from the Wu–McCoy–Tracy–Barouch form-factor integrals and proves:

1. **Global open-disk holomorphicity & real symmetry:** `isingSusceptibilityX` is holomorphic on `Metric.ball 0 1`, satisfies `isingSusceptibilityX 0 = 1`, and obeys Schwarz reflection `X (star s) = star (X s)`.
2. **Full unit-circle natural boundary (`|s| = 1`):** No point on the unit circle (across all four open quadrants plus `±1, ±i`) admits a holomorphic continuation of `isingSusceptibilityX`.
3. **Exact order-`(p² - 1)/2` prime-sector blowup:** Non-collision of lower odd sectors and exact nonzero logarithmic radial blowup at every primitive odd-prime root of unity (`p ≥ 5`) in quadrants 1 and 2.
4. **Universal differential transcendence over all `F_DA(D)`:** On every nonempty open preconnected `D ⊆ Metric.ball 0 1`, `isingSusceptibilityX` is differentially transcendental over `ℂ[s]`, `ℂ(s)`, and the entire differential field `F_DA(D)` of differentially algebraic meromorphic germs.
5. **Physical inverse-temperature susceptibility `χ_+(β)`:** For every coupling `J > 0` (`β_c = log(1 + √2) / (2 J)`), `χ_+(β) = β · X(sinh(2 J β))` is real-analytic on `(0, β_c)` and differentially transcendental over `ℂ[β]`, `ℂ(β)`, and `F_DA(0, β_c)`.

## Scope Boundary (Honest Separation)

- **Machine-checked in Lean 4.36.0 / Mathlib (zero hypotheses):** The entire analytic and differential-algebraic chain from the explicit Wu–McCoy–Tracy–Barouch odd-particle integral definition `isingSusceptibilityX` through `90°` lattice symmetry, octant unfolding, 2D Fourier/Abel–Poisson lattice-site summation, all three analytic bridges across Q1 & Q2, Schwarz reflection across Q3 & Q4, axial closure, full unit-circle natural boundary, and differential transcendence of `X(s)` and `χ_+(β)` over `F_DA`.
- **Classical paper-level components outside Lean:** Deriving the Wu–McCoy–Tracy–Barouch form-factor series from the finite-volume Kaufman–Onsager Gibbs spin-correlation thermodynamic limit, multi-susceptibility joint independence `(X_+, X_AF, X_-, χ_{d,+}, χ_{d,-})`, the multi-coupling no-exact-RG-ODE theorem, and Appendix A's contour-free Tracy–Widom proof.

## Module Architecture (`11` Self-Contained Modules, `54,379` Lines, `973` Lemmas & Theorems)

| Module | Lines | Lemmas/Thms | Role |
|---|---:|---:|---|
| `PakPrimes/IsingTorsion.lean` | 392 | 16 | Characteristic-2 cyclotomic non-collision & two-saddle isolation |
| `PakPrimes/IsingProp21.lean` | 5,670 | 98 | General-odd bordered Pfaffian–Hadamard & fixed-site `C^k` tail bounds |
| `PakPrimes/IsingEndToEnd.lean` | 7,653 | 111 | Bridge 1 (physical-tail collar continuation), graded-`C^r` ADE obstruction |
| `PakPrimes/IsingMorseAndHomotopyBridges.lean` | 6,982 | 95 | Bridge 3 (lower-sector Piola torus homotopy) & Mehta–Hermite sphere integrals |
| `PakPrimes/IsingFullUnconditional.lean` | 6,073 | 70 | Bridge 2 (4-region torus homotopy, `±α` involution, order-`(p²-1)/2` blowup) |
| `PakPrimes/IsingFullCircleAndFDA.lean` | 9,687 | 109 | Q2 bridges, Schwarz Q3/Q4, axial closure, `F_DA(D)` & `χ_+(β)` D-trans |
| `PakPrimes/IsingDiskDefinition.lean` | 1,596 | 39 | Concrete branch-cut-free `isingSusceptibilityX` on `Metric.ball 0 1` |
| `PakPrimes/IsingSiteSumBridge.lean` | 4,640 | 69 | `90°` lattice symmetry, 2D Fourier/Abel–Poisson sum, zero-hypothesis capstone |
| `PakPrimes/BorelStokesVandermonde.lean` | 4,615 | 134 | Differential-algebraic & Vandermonde helper foundations |
| `PakPrimes/AutonomousTransfer.lean` | 1,327 | 71 | Differential-tower & autonomous change-of-variables transfer |
| `PakPrimes/StokesSpectralAlgebra.lean` | 5,744 | 161 | `dAlgField D ⊆ MeroField D` (`F_DA(D)`) differential field infrastructure |

## Independent Verification

- **Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero `@[extern]`, zero custom axioms, compiled under `warningAsError = true`).
- **Kernel Replay:** `lake env leanchecker --fresh PakPrimes.IsingSiteSumBridge` independently replayed all `7,615` transitive modules from `Init` (exit `0`).
- **Spec-Vacuity Audit:** `lean-forge` audit `[CLEAN]` (`0` issues).

To reproduce from scratch:
```bash
lake exe cache get
./verify.sh
```
