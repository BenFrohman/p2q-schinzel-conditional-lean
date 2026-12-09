/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import SchinzelP2q.Hypotheses

/-!
# SchinzelP2q.Obstruction

The **local-obstruction direction is unconditional.** If a family of non-constant integer
polynomials has a fixed prime divisor `ℓ`, then only finitely many `n` make every `fᵢ(n)` prime:
at such an `n` the prime `ℓ` divides some prime value `fᵢ(n)`, so `fᵢ(n) = ℓ`, and the non-zero
polynomial `fᵢ - ℓ` has finitely many roots. No hypothesis (in particular not Hypothesis H) is used.
-/

open Polynomial

namespace SchinzelP2q

/-- **Unconditional.** A family of non-constant integer polynomials with a fixed prime divisor has
only finitely many simultaneous prime values. -/
theorem fixedDivisor_finite {m : ℕ} (f : Fin m → ℤ[X]) (hdeg : ∀ i, 0 < (f i).natDegree)
    (hfix : HasFixedPrimeDivisor f) : (primeRealizations f).Finite := by
  obtain ⟨ℓ, hℓ, hdiv⟩ := hfix
  have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hℓpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
  have hne : ∀ i, f i - C (ℓ : ℤ) ≠ 0 := by
    intro i h
    have h' : f i = C (ℓ : ℤ) := sub_eq_zero.mp h
    have hd := hdeg i
    rw [h', natDegree_C] at hd
    exact lt_irrefl 0 hd
  have hfin : (⋃ i, (Nat.cast : ℕ → ℤ) ⁻¹' {x : ℤ | IsRoot (f i - C (ℓ : ℤ)) x}).Finite :=
    Set.finite_iUnion fun i =>
      (finite_setOfPred_isRoot (hne i)).preimage Nat.cast_injective.injOn
  refine hfin.subset ?_
  intro n hn
  rw [mem_primeRealizations] at hn
  obtain ⟨i, -, hi⟩ := (hℓZ.dvd_finsetProd_iff _).mp (hdiv n)
  obtain ⟨hpos, hprime⟩ := hn i
  have hassoc := hℓZ.associated_of_dvd hprime hi
  have heq : (f i).eval (n : ℤ) = ℓ := by
    rcases Int.associated_iff.mp hassoc with h | h
    · exact h.symm
    · linarith
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  show IsRoot (f i - C (ℓ : ℤ)) (n : ℤ)
  rw [IsRoot.def, eval_sub, eval_C, heq, sub_self]

end SchinzelP2q
