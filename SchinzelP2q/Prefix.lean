/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib

/-!
# SchinzelP2q.Prefix

The unconditional algebra behind part (1) of the 30 November 2026 draft ("Finite Box Reduction").

For a prefix `L = [r₁, …, r_{k-2}]` put `R = ∏ rᵢ`, `P = ∏ (rᵢ - 1)`, `S = ∏ (rᵢ + 1)`, and let
`u = r_{k-1} r_k`, `v = r_{k-1} + r_k`. For square-free `N = R · r_{k-1} · r_k` the three jump
equations `N = p²q + 12`, `φ(N) = φ(p²q) + 12`, `σ(N) = σ(p²q) + 12` read

* `R u - p² q = 12`,
* `P (u - v + 1) - p (p - 1) (q - 1) = 12`,
* `S (u + v + 1) - (p² + p + 1) (q + 1) = 12`.

* `prefix_system_q_identity`: eliminating `u, v` gives `Δ · q = (explicit polynomial in p, R, P, S)`
  where `Δ = R (p(p-1) S + (p²+p+1) P) - 2 p² P S`.
* `prefix_system_unique`: if `Δ ≠ 0`, `R ≠ 0` and `P ≠ 0`, the system has at most one solution
  `(q, u, v)`.
* `prefixSysDet_not_always_pos`: the draft's claim that `Δ > 0` for every prime `p ≥ 5` and every
  prefix with `rᵢ ≥ p + 2` is **false**; `p = 5`, `L = [23, 29, 31, 37, 41, 43]` gives `Δ < 0`.
  So uniqueness needs `Δ ≠ 0` as a hypothesis, checked prefix by prefix.
-/

namespace SchinzelP2q

/-- The determinant `Δ = R (p(p-1) S + (p²+p+1) P) - 2 p² P S` of the prefix system. -/
def prefixSysDet (p : ℤ) (L : List ℤ) : ℤ :=
  L.prod * (p * (p - 1) * (L.map (fun r => r + 1)).prod +
      (p ^ 2 + p + 1) * (L.map (fun r => r - 1)).prod) -
    2 * p ^ 2 * (L.map (fun r => r - 1)).prod * (L.map (fun r => r + 1)).prod

/-- **Unconditional.** Elimination identity for `q` in the prefix system. -/
theorem prefix_system_q_identity {p q u v : ℤ} {L : List ℤ}
    (hN : L.prod * u - p ^ 2 * q = 12)
    (hphi : (L.map (fun r => r - 1)).prod * (u - v + 1) - p * (p - 1) * (q - 1) = 12)
    (hsig : (L.map (fun r => r + 1)).prod * (u + v + 1) - (p ^ 2 + p + 1) * (q + 1) = 12) :
    prefixSysDet p L * q =
      L.prod * ((L.map (fun r => r - 1)).prod *
          (2 * (L.map (fun r => r + 1)).prod - p ^ 2 - p - 13) +
        (L.map (fun r => r + 1)).prod * (p ^ 2 - p - 12)) +
      24 * (L.map (fun r => r - 1)).prod * (L.map (fun r => r + 1)).prod := by
  unfold prefixSysDet
  linear_combination
    (2 * (L.map (fun r => r - 1)).prod * (L.map (fun r => r + 1)).prod) * hN -
    (L.prod * (L.map (fun r => r + 1)).prod) * hphi -
    (L.prod * (L.map (fun r => r - 1)).prod) * hsig

/-- **Unconditional.** If `Δ ≠ 0`, `R ≠ 0` and `P ≠ 0`, the prefix system has at most one solution. -/
theorem prefix_system_unique {p : ℤ} {L : List ℤ} (hdet : prefixSysDet p L ≠ 0)
    (hR : L.prod ≠ 0) (hP : (L.map (fun r => r - 1)).prod ≠ 0) {q u v q' u' v' : ℤ}
    (hN : L.prod * u - p ^ 2 * q = 12)
    (hphi : (L.map (fun r => r - 1)).prod * (u - v + 1) - p * (p - 1) * (q - 1) = 12)
    (hsig : (L.map (fun r => r + 1)).prod * (u + v + 1) - (p ^ 2 + p + 1) * (q + 1) = 12)
    (hN' : L.prod * u' - p ^ 2 * q' = 12)
    (hphi' : (L.map (fun r => r - 1)).prod * (u' - v' + 1) - p * (p - 1) * (q' - 1) = 12)
    (hsig' : (L.map (fun r => r + 1)).prod * (u' + v' + 1) - (p ^ 2 + p + 1) * (q' + 1) = 12) :
    q = q' ∧ u = u' ∧ v = v' := by
  have e := prefix_system_q_identity hN hphi hsig
  have e' := prefix_system_q_identity hN' hphi' hsig'
  have hq : q = q' := mul_left_cancel₀ hdet (e.trans e'.symm)
  subst hq
  have hu : u = u' := mul_left_cancel₀ hR (by linear_combination hN - hN')
  subst hu
  have hv : u - v + 1 = u - v' + 1 := mul_left_cancel₀ hP (by linear_combination hphi - hphi')
  exact ⟨rfl, rfl, by linarith⟩

/-- The draft's positivity claim for `Δ` is **false**: an explicit prime counterexample. -/
theorem prefixSysDet_not_always_pos :
    ¬ ∀ (p : ℤ) (L : List ℤ), 5 ≤ p → 2 ≤ L.length → (∀ r ∈ L, p + 2 ≤ r) →
      0 < prefixSysDet p L := by
  intro h
  have hc := h 5 [23, 29, 31, 37, 41, 43] (by norm_num) (by norm_num) (by norm_num)
  norm_num [prefixSysDet] at hc

end SchinzelP2q
