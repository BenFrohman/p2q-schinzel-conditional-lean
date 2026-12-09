/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import SchinzelP2q

/-!
# SchinzelP2q.AxiomCheck

Run `lake env lean SchinzelP2q/AxiomCheck.lean` in CI. Every result must depend only on `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms SchinzelP2q.fixedDivisor_finite
#print axioms SchinzelP2q.schinzel_dichotomy
#print axioms SchinzelP2q.bunyakovsky_of_schinzelH
#print axioms SchinzelP2q.linear_prime_values_infinite
#print axioms SchinzelP2q.bunyakovsky_degree_one
#print axioms SchinzelP2q.prefix_system_q_identity
#print axioms SchinzelP2q.prefix_system_unique
#print axioms SchinzelP2q.prefixSysDet_not_always_pos
