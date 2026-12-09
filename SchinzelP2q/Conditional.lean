/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import SchinzelP2q.Obstruction

/-!
# SchinzelP2q.Conditional

Results that **assume** Schinzel's Hypothesis H, which is open. It is always an explicit argument
`hH : SchinzelH`; it is never an axiom.

* `schinzel_dichotomy`: under H, a family of irreducible non-constant integer polynomials with
  positive leading coefficients has infinitely many simultaneous prime values **iff** it has no
  fixed prime divisor. The direction "infinitely many ⇒ no fixed prime divisor" is
  `fixedDivisor_finite` and does not use H.
* `bunyakovsky_of_schinzelH`: Hypothesis H implies Bunyakovsky's conjecture (the case `m = 1`).
-/

open Polynomial

namespace SchinzelP2q

/-- **Conditional on Hypothesis H.** Local–global dichotomy for simultaneous prime values. -/
theorem schinzel_dichotomy (hH : SchinzelH) {m : ℕ} (f : Fin m → ℤ[X])
    (hirr : ∀ i, Irreducible (f i)) (hlc : ∀ i, 0 < (f i).leadingCoeff)
    (hdeg : ∀ i, 0 < (f i).natDegree) :
    (primeRealizations f).Infinite ↔ ¬ HasFixedPrimeDivisor f := by
  constructor
  · intro hinf hfix
    exact hinf (fixedDivisor_finite f hdeg hfix)
  · exact hH m f hirr hlc

/-- Hypothesis H implies Bunyakovsky's conjecture (take `m = 1`). Both remain open. -/
theorem bunyakovsky_of_schinzelH (hH : SchinzelH) : Bunyakovsky := by
  intro f hirr hlc hfree
  have hnf : ¬ HasFixedPrimeDivisor (fun _ : Fin 1 => f) := by
    rintro ⟨ℓ, hℓ, hdiv⟩
    obtain ⟨n, hn⟩ := hfree ℓ hℓ
    apply hn
    simpa using hdiv n
  have h := hH 1 (fun _ => f) (fun _ => hirr) (fun _ => hlc) hnf
  have hset : primeRealizations (fun _ : Fin 1 => f) =
      {n : ℕ | 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} := by
    ext n
    simp only [mem_primeRealizations, Set.mem_ofPred_eq, forall_const]
  rw [hset] at h
  exact h

end SchinzelP2q
