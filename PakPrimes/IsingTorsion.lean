module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Root-of-unity solutions of the Nickel equation in every odd Ising particle sector.
The reduction map is constructed on the algebraic integers in ℂ. -/

public section

namespace IsingTorsion

private theorem oddRoots_injective {A F : Type*} [CommRing A] [IsDomain A]
    [CommRing F] [IsDomain F] (ρ : A →+* F) (two_zero : (2 : F) = 0)
    {n : ℕ} (hn : Odd n) {a b : A} (ha : a ^ n = 1) (hb : b ^ n = 1)
    (same : ρ a = ρ b) : a = b := by
  by_contra hne
  have hsum : ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) = 0 := by
    apply (mul_eq_zero.mp (show _ * (a-b) = 0 by rw [geom_sum₂_mul, ha, hb, sub_self])).resolve_right
    exact sub_ne_zero.mpr hne
  have hmap := congrArg ρ hsum
  simp only [map_sum, map_mul, map_pow, map_zero, same, ← pow_add] at hmap
  have hp : ∀ i ∈ Finset.range n, ρ b ^ (i + (n - 1 - i)) = ρ b ^ (n - 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    omega
  rw [Finset.sum_congr rfl hp, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hmap
  have hnF : (n : F) = 1 := by
    obtain ⟨k, hk⟩ := hn
    rw [hk]
    push_cast
    rw [two_zero]
    ring
  have hbn : (ρ b) ^ n = 1 := by rw [← map_pow, hb, map_one]
  have hb0 : ρ b ≠ 0 := by
    intro hz
    have hn0 : n ≠ 0 := by obtain ⟨k, hk⟩ := hn; omega
    rw [hz, zero_pow hn0] at hbn
    exact zero_ne_one hbn
  exact (mul_ne_zero (hnF ▸ one_ne_zero) (pow_ne_zero _ hb0)) hmap

private abbrev AInt := ↥(integralClosure ℤ ℂ)

/-- Odd roots cannot give two different cosines whose sum is twice an algebraic-integer trace. -/
theorem odd_nickel_integral_trace {n : ℕ} (hn : Odd n) {x y c : ℂ}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (hc : IsIntegral ℤ c)
    (eqn : 2*c = x + x⁻¹ + y + y⁻¹) : x = y ∨ x*y = 1 := by
  have hn0 : 0 < n := by obtain ⟨k, hk⟩ := hn; omega
  let a : AInt := ⟨x, IsIntegral.of_pow hn0 (hx ▸ isIntegral_one)⟩
  let b : AInt := ⟨y, IsIntegral.of_pow hn0 (hy ▸ isIntegral_one)⟩
  let t : AInt := ⟨c, hc⟩
  have ha : a ^ n = 1 := Subtype.ext hx
  have hb : b ^ n = 1 := Subtype.ext hy
  have hx0 : x ≠ 0 := by intro h; rw [h, zero_pow hn0.ne'] at hx; exact zero_ne_one hx
  have hy0 : y ≠ 0 := by intro h; rw [h, zero_pow hn0.ne'] at hy; exact zero_ne_one hy
  have equation : 2*t*(a*b) = (a+b)*(a*b+1) := by
    apply Subtype.ext
    change 2*c*(x*y) = (x+y)*(x*y+1)
    rw [eqn]
    field_simp
    ring
  let p : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  obtain ⟨P, hP, hpP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := AInt) p
  let : P.IsMaximal := hP
  let : P.LiesOver p := hpP
  let ρ := Ideal.Quotient.mk P
  have htwo : (2 : AInt ⧸ P) = 0 := by
    have hm := (Ideal.mem_of_liesOver P p (2 : ℤ)).mp (Ideal.subset_span (by simp))
    have h2 : (2 : AInt) ∈ P := by simpa using hm
    calc
      (2 : AInt ⧸ P) = ρ (2 : AInt) := (map_ofNat ρ 2).symm
      _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
  have he := congrArg ρ equation
  simp only [map_mul, map_add, map_ofNat, map_one, htwo, zero_mul] at he
  rcases mul_eq_zero.mp he.symm with h | h
  · have red : ρ a = ρ b := by
      linear_combination h - (ρ b) * htwo
    have hEq := oddRoots_injective ρ htwo hn ha hb red
    exact Or.inl (congrArg Subtype.val hEq)
  · have red : ρ (a*b) = ρ 1 := by
      rw [map_one, map_mul]
      linear_combination h - htwo
    have hEq := oddRoots_injective ρ htwo hn (a := a*b) (b := 1)
      (by simp [mul_pow, ha, hb]) (one_pow n) red
    exact Or.inr (congrArg Subtype.val hEq)

/-- At a torsion temperature the angular traces in an odd sector must both coincide
with the trace of that temperature. All variables here are ordinary complex numbers. -/
theorem odd_nickel_torsion {n m : ℕ} (hn : Odd n) (hm : 0 < m) {x y z : ℂ}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (hz : z ^ m = 1)
    (eqn : 2*(z+z⁻¹) = x+x⁻¹+y+y⁻¹) :
    (x = y ∨ x*y = 1) ∧ (z = x ∨ z*x = 1) := by
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hm (hz ▸ isIntegral_one)
  have hj : IsIntegral ℤ z⁻¹ := IsIntegral.of_pow hm (by rw [inv_pow, hz, inv_one]; exact isIntegral_one)
  have h := odd_nickel_integral_trace hn hx hy (hi.add hj) eqn
  refine ⟨h, ?_⟩
  have hn0 : 0 < n := by obtain ⟨k, hk⟩ := hn; omega
  have hx0 : x ≠ 0 := by intro h; rw [h, zero_pow hn0.ne'] at hx; exact zero_ne_one hx
  have hz0 : z ≠ 0 := by intro h; rw [h, zero_pow hm.ne'] at hz; exact zero_ne_one hz
  have htrace : z+z⁻¹ = x+x⁻¹ := by
    rcases h with rfl | hxy
    · linear_combination eqn / 2
    · have hyinv : y = x⁻¹ := by field_simp; exact mul_comm y x ▸ hxy
      rw [hyinv, inv_inv] at eqn
      linear_combination eqn / 2
  have product : (z-x)*(z*x-1)=0 := by
    field_simp at htrace
    linear_combination htrace
  rcases mul_eq_zero.mp product with hh | hh
  · exact Or.inl (sub_eq_zero.mp hh)
  · exact Or.inr (sub_eq_zero.mp hh)

/-- Exactly the odd sectors divisible by the temperature's multiplicative order resonate. -/
theorem nickel_iff_order_dvd {n m : ℕ} (hn : Odd n) (hm : 0 < m)
    {z : ℂ} (hz : z ^ m = 1) :
    (∃ x y : ℂ, x ^ n = 1 ∧ y ^ n = 1 ∧ 2*(z+z⁻¹) = x+x⁻¹+y+y⁻¹) ↔
    orderOf z ∣ n := by
  rw [orderOf_dvd_iff_pow_eq_one]
  constructor
  · rintro ⟨x, y, hx, hy, eqn⟩
    rcases (odd_nickel_torsion hn hm hx hy hz eqn).2 with h | h
    · rwa [h]
    · have hp := congrArg (fun w : ℂ => w ^ n) h
      simpa [mul_pow, hx] using hp
  · intro h
    exact ⟨z, z, h, h, by ring⟩

/-- The Q2 band endpoint `y = -1` cannot resonate at an odd-sector torsion temperature
unless `x = 1` and `z + z⁻¹ = 0` (`z = ±i`). -/
theorem odd_nickel_band_edge_minus_one {n m : ℕ} (hn : Odd n) (hm : 0 < m) {x z : ℂ}
    (hx : x ^ n = 1) (hz : z ^ m = 1) (eqn : 2 * (z + z⁻¹) = x + x⁻¹ - 2) :
    x = 1 ∧ z + z⁻¹ = 0 := by
  have hn0 : 0 < n := by obtain ⟨k, hk⟩ := hn; omega
  have hx0 : x ≠ 0 := by intro h; rw [h, zero_pow hn0.ne'] at hx; exact zero_ne_one hx
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hm (hz ▸ isIntegral_one)
  have hj : IsIntegral ℤ z⁻¹ :=
    IsIntegral.of_pow hm (by rw [inv_pow, hz, inv_one]; exact isIntegral_one)
  let a : AInt := ⟨x, IsIntegral.of_pow hn0 (hx ▸ isIntegral_one)⟩
  let t : AInt := ⟨z + z⁻¹, hi.add hj⟩
  have ha : a ^ n = 1 := Subtype.ext hx
  have equation : 2 * t * a = (a - 1) ^ 2 := by
    apply Subtype.ext
    change 2 * (z + z⁻¹) * x = (x - 1) ^ 2
    rw [eqn]
    field_simp
    ring
  let p : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  obtain ⟨P, hP, hpP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := AInt) p
  let : P.IsMaximal := hP
  let : P.LiesOver p := hpP
  let ρ := Ideal.Quotient.mk P
  have htwo : (2 : AInt ⧸ P) = 0 := by
    have hm2 := (Ideal.mem_of_liesOver P p (2 : ℤ)).mp (Ideal.subset_span (by simp))
    have h2 : (2 : AInt) ∈ P := by simpa using hm2
    calc
      (2 : AInt ⧸ P) = ρ (2 : AInt) := (map_ofNat ρ 2).symm
      _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
  have he := congrArg ρ equation
  simp only [map_mul, map_sub, map_pow, map_ofNat, map_one, htwo, zero_mul] at he
  have hsq : (ρ a - 1) ^ 2 = 0 := he.symm
  have hsub : ρ a - 1 = 0 := sq_eq_zero_iff.mp hsq
  have hred : ρ a = ρ 1 := by rw [map_one]; exact sub_eq_zero.mp hsub
  have hx1 : x = 1 := congrArg Subtype.val (oddRoots_injective ρ htwo hn ha (one_pow n) hred)
  refine ⟨hx1, ?_⟩
  rw [hx1, inv_one] at eqn
  linear_combination eqn / 2

/-- For any prime `p`, no lower odd sector `1 ≤ n < p` has a Nickel cosine collision
`cos(2π k / n) + cos(2π m / n) = 2 cos(2π j / p)` at a primitive `p`-th root (`p ∤ j`). -/
theorem no_odd_nickel_cosine_collision_lt_prime {p n : ℕ} (hp : Nat.Prime p)
    (hn : Odd n) (hnp : n < p) (j k m : ℤ) (hj : ¬ ((p : ℤ) ∣ j)) :
    Real.cos (2 * Real.pi * k / n) + Real.cos (2 * Real.pi * m / n) ≠
      2 * Real.cos (2 * Real.pi * j / p) := by
  intro hcos
  have hp0 : 0 < p := hp.pos
  have hn0 : 0 < n := by obtain ⟨t, ht⟩ := hn; omega
  let x : ℂ := Complex.exp (Complex.I * (2 * Real.pi * k / n))
  let y : ℂ := Complex.exp (Complex.I * (2 * Real.pi * m / n))
  let z : ℂ := Complex.exp (Complex.I * (2 * Real.pi * j / p))
  have hexp_pow : ∀ (a : ℤ) (N : ℕ), N ≠ 0 →
      (Complex.exp (Complex.I * (2 * Real.pi * a / N))) ^ N = 1 := by
    intro a N hN
    rw [← Complex.exp_nat_mul]
    have hmul : (N : ℂ) * (Complex.I * (2 * Real.pi * a / N)) = a * (2 * Real.pi * Complex.I) := by
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      field_simp [hNc]
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  have hx : x ^ n = 1 := hexp_pow k n hn0.ne'
  have hy : y ^ n = 1 := hexp_pow m n hn0.ne'
  have hz : z ^ p = 1 := hexp_pow j p hp0.ne'
  have htrace : ∀ θ : ℝ, Complex.exp (Complex.I * θ) + (Complex.exp (Complex.I * θ))⁻¹ =
      2 * (Real.cos θ : ℂ) := by
    intro θ
    rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos, mul_comm Complex.I (θ : ℂ)]
    have hneg : -(Complex.I * (θ : ℂ)) = -(θ : ℂ) * Complex.I := by ring
    rw [← mul_comm Complex.I (θ : ℂ), hneg, mul_comm Complex.I (θ : ℂ)]
    ring
  have heqn : 2 * (z + z⁻¹) = x + x⁻¹ + y + y⁻¹ := by
    have hzx := htrace (2 * Real.pi * j / p)
    have hxx := htrace (2 * Real.pi * k / n)
    have hyx := htrace (2 * Real.pi * m / n)
    have hcosC : ((Real.cos (2 * Real.pi * k / n) : ℂ) + Real.cos (2 * Real.pi * m / n)) =
        2 * Real.cos (2 * Real.pi * j / p) := by exact_mod_cast hcos
    have h1 : z + z⁻¹ = 2 * (Real.cos (2 * Real.pi * j / p) : ℂ) := by simpa [z] using hzx
    have h2 : x + x⁻¹ = 2 * (Real.cos (2 * Real.pi * k / n) : ℂ) := by simpa [x] using hxx
    have h3 : y + y⁻¹ = 2 * (Real.cos (2 * Real.pi * m / n) : ℂ) := by simpa [y] using hyx
    linear_combination 2 * h1 - h2 - h3 - 2 * hcosC
  have hdvd : orderOf z ∣ n := (nickel_iff_order_dvd hn hp0 hz).mp ⟨x, y, hx, hy, heqn⟩
  have hord_dvd_p : orderOf z ∣ p := orderOf_dvd_of_pow_eq_one hz
  rcases hp.eq_one_or_self_of_dvd (orderOf z) hord_dvd_p with h1 | hp_eq
  · have hz1 : z = 1 := orderOf_eq_one_iff.mp h1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨t, ht⟩ := hz1
    have hreal : (2 * Real.pi * j / p : ℂ) = t * (2 * Real.pi) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      calc Complex.I * (2 * Real.pi * j / p : ℂ) = t * (2 * Real.pi * Complex.I) := ht
        _ = Complex.I * (t * (2 * Real.pi)) := by ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
    have hj_eq : (j : ℂ) = (p : ℂ) * (t : ℂ) := by
      field_simp [hpc, hpi] at hreal
      exact hreal
    have hj_int : j = (p : ℤ) * t := by exact_mod_cast hj_eq
    exact hj ⟨t, hj_int⟩
  · rw [hp_eq] at hdvd
    exact Nat.not_lt.mpr (Nat.le_of_dvd hn0 hdvd) hnp

/-- At `n = p` (odd), the physical-sheet condition `y.im > 0` with `z.im > 0` selects strictly
`y = z` and the two equal-angle saddles `x = z` or `x = z⁻¹`. -/
theorem prime_sector_physical_sheet_two_saddles {p : ℕ} (hp : Odd p) {x y z : ℂ}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hz : z ^ p = 1)
    (hzim : 0 < z.im) (hyim : 0 < y.im)
    (eqn : 2 * (z + z⁻¹) = x + x⁻¹ + y + y⁻¹) :
    y = z ∧ (x = z ∨ x = z⁻¹) := by
  have hp0 : 0 < p := by obtain ⟨k, hk⟩ := hp; omega
  have hz0 : z ≠ 0 := by intro h; rw [h, zero_pow hp0.ne'] at hz; exact zero_ne_one hz
  have hx0 : x ≠ 0 := by intro h; rw [h, zero_pow hp0.ne'] at hx; exact zero_ne_one hx
  have hnorm : ‖z‖ = 1 := by
    have hnpow : ‖z‖ ^ p = 1 := by rw [← norm_pow, hz, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_one₀ (norm_nonneg z) hlt hp0.ne') hnpow
    · exact ne_of_gt (one_lt_pow₀ hgt hp0.ne') hnpow
  have hzin : (z⁻¹).im < 0 := by
    rw [Complex.inv_im, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
    linarith
  have ht := odd_nickel_torsion hp hp0 hx hy hz eqn
  have hxz : x = z ∨ x = z⁻¹ := by
    rcases ht.2 with h | h
    · exact Or.inl h.symm
    · right
      field_simp [hz0]
      exact mul_comm x z ▸ h
  have hyx : y = x ∨ y = x⁻¹ := by
    rcases ht.1 with h | h
    · exact Or.inl h.symm
    · right
      field_simp [hx0]
      exact mul_comm y x ▸ h
  have hyz : y = z ∨ y = z⁻¹ := by
    rcases hyx with rfl | rfl <;> rcases hxz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (inv_inv z)
  rcases hyz with rfl | rfl
  · exact ⟨rfl, hxz⟩
  · linarith

/-! ## Concrete Non-Degenerate Witnesses -/

section ConcreteWitnesses

/-- Concrete non-degenerate prime `p = 5`, lower odd sector `n = 3` witness of
`no_odd_nickel_cosine_collision_lt_prime`. -/
private theorem witness_no_odd_nickel_cosine_collision_p5_n3 :
    Real.cos (2 * Real.pi * (1 : ℤ) / (3 : ℕ)) +
      Real.cos (2 * Real.pi * (2 : ℤ) / (3 : ℕ)) ≠
      2 * Real.cos (2 * Real.pi * (1 : ℤ) / (5 : ℕ)) :=
  no_odd_nickel_cosine_collision_lt_prime
    (by decide : Nat.Prime 5) (⟨1, rfl⟩ : Odd 3) (by decide : 3 < 5) 1 1 2 (by decide)

/-- Concrete `p = 2, n = 1` witness confirming the strengthened theorem without `2 < p`. -/
private theorem witness_no_odd_nickel_cosine_collision_p2_n1 :
    Real.cos (2 * Real.pi * (0 : ℤ) / (1 : ℕ)) +
      Real.cos (2 * Real.pi * (0 : ℤ) / (1 : ℕ)) ≠
      2 * Real.cos (2 * Real.pi * (1 : ℤ) / (2 : ℕ)) :=
  no_odd_nickel_cosine_collision_lt_prime
    (by decide : Nat.Prime 2) (⟨0, rfl⟩ : Odd 1) (by decide : 1 < 2) 1 0 0 (by decide)

private lemma exp_two_pi_div_five_pow :
    (Complex.exp (Complex.I * (2 * Real.pi / 5))) ^ 5 = 1 := by
  rw [← Complex.exp_nat_mul]
  have hmul : ((5 : ℕ) : ℂ) * (Complex.I * (2 * Real.pi / 5)) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_two_pi_mul_I]

private lemma exp_two_pi_div_five_im_pos :
    0 < (Complex.exp (Complex.I * (2 * Real.pi / 5))).im := by
  have harg : Complex.I * (2 * Real.pi / 5 : ℂ) = (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- Concrete non-degenerate primitive 5th root `ζ = exp(2πi/5)` with distinct saddle
`x = ζ⁻¹ ≠ ζ` witnessing `prime_sector_physical_sheet_two_saddles`. -/
private theorem witness_prime_sector_two_saddles_p5 :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi / 5))
    ζ⁻¹ ≠ ζ ∧ (ζ = ζ ∧ (ζ⁻¹ = ζ ∨ ζ⁻¹ = ζ⁻¹)) := by
  intro ζ
  have hζ5 : ζ ^ 5 = 1 := exp_two_pi_div_five_pow
  have hζinv5 : (ζ⁻¹) ^ 5 = 1 := by rw [inv_pow, hζ5, inv_one]
  have hζim : 0 < ζ.im := exp_two_pi_div_five_im_pos
  have hne : ζ⁻¹ ≠ ζ := by
    intro heq
    have hnorm : ‖ζ‖ = 1 := by
      have harg : Complex.I * (2 * Real.pi / 5 : ℂ) = (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      dsimp only [ζ]
      rw [harg]
      exact Complex.norm_exp_ofReal_mul_I _
    have him_inv : (ζ⁻¹).im = -ζ.im := by
      rw [Complex.inv_im, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have him_eq := congrArg Complex.im heq
    linarith
  exact ⟨hne, prime_sector_physical_sheet_two_saddles (⟨2, rfl⟩ : Odd 5)
    hζinv5 hζ5 hζ5 hζim hζim (by rw [inv_inv]; ring)⟩

/-- Concrete non-degenerate `p = 5` resonance witness of `nickel_iff_order_dvd`. -/
private theorem witness_nickel_iff_order_dvd_p5 :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi / 5))
    orderOf ζ ∣ 5 := by
  intro ζ
  have hζ5 : ζ ^ 5 = 1 := exp_two_pi_div_five_pow
  exact (nickel_iff_order_dvd (⟨2, rfl⟩ : Odd 5) (by decide : 0 < 5) hζ5).mp
    ⟨ζ, ζ, hζ5, hζ5, by ring⟩

/-- Concrete non-degenerate `p = 5` witness of `odd_nickel_torsion` with `x = ζ⁻¹ ≠ ζ = y`. -/
private theorem witness_odd_nickel_torsion_p5 :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi / 5))
    (ζ⁻¹ = ζ ∨ ζ⁻¹ * ζ = 1) ∧ (ζ = ζ⁻¹ ∨ ζ * ζ⁻¹ = 1) := by
  intro ζ
  have hζ5 : ζ ^ 5 = 1 := exp_two_pi_div_five_pow
  have hζinv5 : (ζ⁻¹) ^ 5 = 1 := by rw [inv_pow, hζ5, inv_one]
  exact odd_nickel_torsion (⟨2, rfl⟩ : Odd 5) (by decide : 0 < 5) hζinv5 hζ5 hζ5
    (by rw [inv_inv]; ring)

/-- Concrete non-degenerate `p = 5` witness of `odd_nickel_integral_trace` with `c = ζ + ζ⁻¹`. -/
private theorem witness_odd_nickel_integral_trace_p5 :
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi / 5))
    ζ = ζ⁻¹ ∨ ζ * ζ⁻¹ = 1 := by
  intro ζ
  have hζ5 : ζ ^ 5 = 1 := exp_two_pi_div_five_pow
  have hζinv5 : (ζ⁻¹) ^ 5 = 1 := by rw [inv_pow, hζ5, inv_one]
  have hint : IsIntegral ℤ (ζ + ζ⁻¹) :=
    (IsIntegral.of_pow (by decide : 0 < 5) (hζ5 ▸ isIntegral_one)).add
      (IsIntegral.of_pow (by decide : 0 < 5) (hζinv5 ▸ isIntegral_one))
  exact odd_nickel_integral_trace (⟨2, rfl⟩ : Odd 5) hζ5 hζinv5 hint (by rw [inv_inv]; ring)

/-- Concrete non-degenerate `n = 3, z = i` witness of `odd_nickel_band_edge_minus_one`. -/
private theorem witness_odd_nickel_band_edge_minus_one_n3 :
    (1 : ℂ) = 1 ∧ Complex.I + Complex.I⁻¹ = 0 := by
  have hi4 : Complex.I ^ 4 = 1 := by norm_num
  have heq : 2 * (Complex.I + Complex.I⁻¹) = (1 : ℂ) + (1 : ℂ)⁻¹ - 2 := by
    rw [Complex.inv_I]; ring
  exact odd_nickel_band_edge_minus_one (⟨1, rfl⟩ : Odd 3) (by decide : 0 < 4)
    (one_pow 3) hi4 heq

end ConcreteWitnesses

#print axioms odd_nickel_torsion
#print axioms nickel_iff_order_dvd
#print axioms odd_nickel_band_edge_minus_one
#print axioms no_odd_nickel_cosine_collision_lt_prime
#print axioms prime_sector_physical_sheet_two_saddles
#print axioms witness_no_odd_nickel_cosine_collision_p5_n3
#print axioms witness_prime_sector_two_saddles_p5

end IsingTorsion
