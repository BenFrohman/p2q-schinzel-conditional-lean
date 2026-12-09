/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import SchinzelP2q.Hypotheses

/-!
# SchinzelP2q.Dirichlet

**Bunyakovsky's conjecture in degree one is a theorem**: it is Dirichlet's theorem on primes in
arithmetic progressions, which Mathlib proves (`Nat.forall_exists_prime_gt_and_zmodEq`). So every
use of Bunyakovsky/Hypothesis H for a *single linear* polynomial is discharged unconditionally.
Two or more linear polynomials at once (for example `n` and `n + 2`) are **not** covered: that is
Dickson's conjecture, which contains the twin-prime conjecture and is open.
-/

open Polynomial

namespace SchinzelP2q

/-- Dirichlet: `a n + b` is prime for infinitely many `n` when `a > 0` and `gcd(a, b) = 1`. -/
theorem linear_prime_values_infinite {a b : ℤ} (ha : 0 < a) (hab : IsCoprime b a) :
    {n : ℕ | 0 < a * n + b ∧ Prime (a * n + b)}.Infinite := by
  rw [infinite_iff_unbounded]
  intro N
  have hq : a.toNat ≠ 0 := by omega
  have hcop : IsCoprime b (a.toNat : ℤ) := by rwa [Int.toNat_of_nonneg ha.le]
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq (a * N + |b|).toNat hq hcop
  rw [Int.toNat_of_nonneg ha.le] at hmod
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp hmod.symm)
  have hp' : (((a * N + |b|).toNat : ℕ) : ℤ) < p := by exact_mod_cast hpN
  have h1 : a * N + |b| ≤ (((a * N + |b|).toNat : ℕ) : ℤ) := Int.self_le_toNat _
  have hb : b ≤ |b| := le_abs_self b
  have hk' : (N : ℤ) < k := by
    have hlt : a * (N : ℤ) < a * k := by linarith
    exact lt_of_mul_lt_mul_left hlt ha.le
  have hk0 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
  refine ⟨k.toNat, by omega, ?_⟩
  show 0 < a * ((k.toNat : ℕ) : ℤ) + b ∧ Prime (a * ((k.toNat : ℕ) : ℤ) + b)
  have hval : a * ((k.toNat : ℕ) : ℤ) + b = p := by rw [hk0]; linarith
  rw [hval]
  exact ⟨by exact_mod_cast hp.pos, Nat.prime_iff_prime_int.mp hp⟩

/-- **Unconditional: Bunyakovsky's conjecture for polynomials of degree one.** An integer polynomial
of degree one with positive leading coefficient and no fixed prime divisor takes infinitely many
prime values at natural numbers. (Irreducibility is not even needed.) -/
theorem bunyakovsky_degree_one (f : ℤ[X]) (hdeg : f.natDegree = 1) (hlc : 0 < f.leadingCoeff)
    (hfree : ∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℤ, ¬ (ℓ : ℤ) ∣ f.eval n) :
    {n : ℕ | 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}.Infinite := by
  have hf := eq_X_add_C_of_natDegree_le_one hdeg.le
  have heval : ∀ x : ℤ, f.eval x = f.coeff 1 * x + f.coeff 0 := by
    intro x
    conv_lhs => rw [hf]
    simp
  have ha : 0 < f.coeff 1 := by
    have hl : f.leadingCoeff = f.coeff 1 := by rw [Polynomial.leadingCoeff, hdeg]
    rw [← hl]
    exact hlc
  have hcop : IsCoprime (f.coeff 0) (f.coeff 1) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd hg
    have hdvd : (ℓ : ℤ) ∣ (Int.gcd (f.coeff 0) (f.coeff 1) : ℤ) := Int.natCast_dvd_natCast.mpr hℓd
    have h0 : (ℓ : ℤ) ∣ f.coeff 0 := hdvd.trans (Int.gcd_dvd_left ..)
    have h1 : (ℓ : ℤ) ∣ f.coeff 1 := hdvd.trans (Int.gcd_dvd_right ..)
    obtain ⟨n, hn⟩ := hfree ℓ hℓ
    apply hn
    rw [heval]
    exact dvd_add (dvd_mul_of_dvd_left h1 n) h0
  have h := linear_prime_values_infinite ha hcop
  simpa only [heval] using h

end SchinzelP2q
