/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib

/-!
# SchinzelP2q.Hypotheses

The two open hypotheses of the paper, stated as named propositions. Neither is proved anywhere in
this repository; every result that uses one takes it as an explicit argument.

* `SchinzelH`: **Schinzel's Hypothesis H** (Schinzel–Sierpiński 1958). If `f₁, …, f_m ∈ ℤ[X]` are
  irreducible, have positive leading coefficients, and the product `f₁ ⋯ f_m` has no fixed prime
  divisor, then there are infinitely many natural numbers `n` at which every `fᵢ(n)` is a (positive)
  prime. Open in general: it contains the twin prime conjecture (`X`, `X + 2`), and no polynomial
  of degree `≥ 2` is known to take infinitely many prime values.
* `Bunyakovsky`: **Bunyakovsky's conjecture** (1857), the case `m = 1` of Hypothesis H. Open for every
  degree `≥ 2`; the degree-one case is Dirichlet's theorem and is proved in `SchinzelP2q.Dirichlet`.

A family has a *fixed prime divisor* if one prime `ℓ` divides `∏ fᵢ(n)` for every integer `n`.
-/

open Polynomial

namespace SchinzelP2q

/-- A family `f : Fin m → ℤ[X]` has a fixed prime divisor: some prime `ℓ` divides `∏ᵢ fᵢ(n)` for
every integer `n`. -/
def HasFixedPrimeDivisor {m : ℕ} (f : Fin m → ℤ[X]) : Prop :=
  ∃ ℓ : ℕ, ℓ.Prime ∧ ∀ n : ℤ, (ℓ : ℤ) ∣ ∏ i, (f i).eval n

/-- The natural numbers `n` at which every `fᵢ(n)` is a positive prime. -/
def primeRealizations {m : ℕ} (f : Fin m → ℤ[X]) : Set ℕ :=
  {n | ∀ i, 0 < (f i).eval (n : ℤ) ∧ Prime ((f i).eval (n : ℤ))}

/-- **Schinzel's Hypothesis H** (open). -/
def SchinzelH : Prop :=
  ∀ (m : ℕ) (f : Fin m → ℤ[X]), (∀ i, Irreducible (f i)) → (∀ i, 0 < (f i).leadingCoeff) →
    ¬ HasFixedPrimeDivisor f → (primeRealizations f).Infinite

/-- **Bunyakovsky's conjecture** (open in every degree `≥ 2`). -/
def Bunyakovsky : Prop :=
  ∀ f : ℤ[X], Irreducible f → 0 < f.leadingCoeff →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℤ, ¬ (ℓ : ℤ) ∣ f.eval n) →
    {n : ℕ | 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}.Infinite

theorem mem_primeRealizations {m : ℕ} (f : Fin m → ℤ[X]) (n : ℕ) :
    n ∈ primeRealizations f ↔ ∀ i, 0 < (f i).eval (n : ℤ) ∧ Prime ((f i).eval (n : ℤ)) :=
  Iff.rfl

/-- A positive prime of `ℤ` is the image of a prime of `ℕ`. -/
theorem pos_prime_iff (x : ℤ) : (0 < x ∧ Prime x) ↔ ∃ p : ℕ, p.Prime ∧ x = p := by
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨x.natAbs, Int.prime_iff_natAbs_prime.mp hp, (Int.natAbs_of_nonneg hx.le).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨by exact_mod_cast hp.pos, Nat.prime_iff_prime_int.mp hp⟩

/-- `Set.Infinite` for a set of naturals, as "above every bound there is an element". -/
theorem infinite_iff_unbounded (S : Set ℕ) : S.Infinite ↔ ∀ N : ℕ, ∃ n : ℕ, N < n ∧ n ∈ S := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨n, hn, hNn⟩ := h N
    exact ⟨n, hNn, hn⟩
  · intro h N
    obtain ⟨n, hNn, hn⟩ := h N
    exact ⟨n, hn, hNn⟩

/-- `Set.Finite` for a set of naturals, as "bounded above". -/
theorem finite_iff_bounded (S : Set ℕ) : S.Finite ↔ ∃ B : ℕ, ∀ n ∈ S, n ≤ B := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := h.bddAbove
    exact ⟨B, fun n hn => hB hn⟩
  · rintro ⟨B, hB⟩
    exact (Set.finite_Iic B).subset fun n hn => Set.mem_Iic.mpr (hB n hn)

theorem not_hasFixedPrimeDivisor_iff {m : ℕ} (f : Fin m → ℤ[X]) :
    ¬ HasFixedPrimeDivisor f ↔
      ∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℤ, ¬ (ℓ : ℤ) ∣ ∏ i, (f i).eval n := by
  simp only [HasFixedPrimeDivisor, not_exists, not_and, not_forall]

/-- The prime realizations, with "positive prime of `ℤ`" read as "a prime of `ℕ`". -/
theorem primeRealizations_infinite_iff {m : ℕ} (f : Fin m → ℤ[X]) :
    (primeRealizations f).Infinite ↔
      ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i, ∃ p : ℕ, p.Prime ∧ (f i).eval (n : ℤ) = p := by
  rw [infinite_iff_unbounded]
  simp only [mem_primeRealizations, pos_prime_iff]

end SchinzelP2q
