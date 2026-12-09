/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import SchinzelP2q.Semantics

/-!
# Truth Gate axiom audit

Run by `scripts/verify-lock.sh` with `lake env lean scripts/TruthGateAudit.lean`. Every locked
public theorem and every intended correspondence must depend only on `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms SchinzelP2q.Semantics.fixedDivisor_finite_locked
#print axioms SchinzelP2q.Semantics.schinzel_dichotomy_locked
#print axioms SchinzelP2q.Semantics.bunyakovsky_of_schinzelH_locked
#print axioms SchinzelP2q.Semantics.bunyakovsky_degree_one_locked
#print axioms SchinzelP2q.Semantics.prefix_system_q_identity_locked
#print axioms SchinzelP2q.Semantics.prefix_system_unique_locked
#print axioms SchinzelP2q.Semantics.intended_correspondence_obstruction
#print axioms SchinzelP2q.Semantics.intended_correspondence_dichotomy
#print axioms SchinzelP2q.Semantics.intended_correspondence_hbuny
#print axioms SchinzelP2q.Semantics.intended_correspondence_deg1
#print axioms SchinzelP2q.Semantics.intended_correspondence_elim
#print axioms SchinzelP2q.Semantics.intended_correspondence_unique
