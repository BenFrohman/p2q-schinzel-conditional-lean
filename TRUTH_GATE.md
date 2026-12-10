# TRUTH GATE: read this first

Author: Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718). This file is the root instruction for every
person and every automated agent that touches this repository. **Nothing from this repository is published,
released, deposited on Zenodo, cited or claimed unless the `Truth Gate` check is green on the exact commit
being cited.**

## Open hypotheses

Schinzel's Hypothesis H (`SchinzelP2q.SchinzelH`) and Bunyakovsky's conjecture (`SchinzelP2q.Bunyakovsky`) are
**open problems**. They are definitions of type `Prop`, used only as explicit premises. There is no `axiom`
declaration in this repository. Never describe a conditional theorem as unconditional, and never claim either
hypothesis is proved. The one case proved here is Bunyakovsky's conjecture in degree one
(`SchinzelP2q.bunyakovsky_degree_one`, from Dirichlet's theorem in Mathlib).

## The vacuity trap

A paper states its claim in mathematical English. Lean can check `formal_claim ↔ paper_claim` only once
`paper_claim` is itself written in Lean. If `paper_claim` were defined to be `formal_claim`, or unfolded to
it, or aliased it, `intended_correspondence` would be `Iff.rfl`: it would prove nothing, and the gate would
pass anything. That is forbidden.

## The lock

`SchinzelP2q/Semantics.lean` holds, **for every numbered theorem, corollary, proposition or lemma of
`paper/p2q-schinzel-conditional.tex` whose header names a Lean declaration** (6 entries):

| id | Lean theorem | what the paper says it is |
| :--- | :--- | :--- |
| `obstruction` | `SchinzelP2q.fixedDivisor_finite` | a fixed prime divisor forces finitely many simultaneous prime values; **unconditional** |
| `deg1` | `SchinzelP2q.bunyakovsky_degree_one` | Bunyakovsky's conjecture in degree one (Dirichlet); **unconditional** |
| `dichotomy` | `SchinzelP2q.schinzel_dichotomy` | **conditional on Hypothesis H**: infinitely many prime values ⇔ no fixed prime divisor |
| `hbuny` | `SchinzelP2q.bunyakovsky_of_schinzelH` | **conditional**: Hypothesis H ⇒ Bunyakovsky's conjecture |
| `elim` | `SchinzelP2q.prefix_system_q_identity` | elimination identity of the prefix system; **unconditional** |
| `unique` | `SchinzelP2q.prefix_system_unique` | uniqueness of the solution when Δ ≠ 0, R ≠ 0, P ≠ 0; **unconditional** |

Each entry consists of

* `paper_claim_<id>`: an independent transcription of what the paper says. Its doc comment carries the
  quote(s) verbatim from the paper, the paper path and its sha256. It is written in Mathlib vocabulary only
  inside the `PAPER TRANSCRIPTION` region and never mentions a constant of the development
  (`SchinzelH`, `Bunyakovsky`, `HasFixedPrimeDivisor`, `primeRealizations`, `prefixSysDet`, …) or
  `formal_claim`. Hypothesis H and Bunyakovsky's conjecture are written out in full as premises;
* `formal_claim_<id>`: the statement of the Lean theorem;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions
  (`Set.Infinite` ↔ unbounded, `Set.Finite` ↔ bounded, positive prime of ℤ ↔ prime of ℕ, the hypotheses in
  either vocabulary; never `Iff.rfl`, `rfl` or `id`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as `(intended_correspondence_<id>).mp`
  of the Lean theorem.

`truth-gate.lock.json` records the paper sha256, the sha256 of every statement and proof block, the
transcription region and the quotes. Changing a locked statement needs the author's explicit approval and a
new lock (`python3 scripts/make-lock.py`). Never edit `Semantics.lean` or the lock to make the gate pass.

## What `scripts/verify-lock.sh` rejects

* a missing lock or semantics file; a `paper_claim` that mentions the development's constants or
  `formal_claim`, or whose text equals the formal statement's text;
* a correspondence proved by `rfl`/`Iff.rfl`/`Iff.refl`/`id`, or not proved in both directions; a public
  theorem not obtained via `.mp` of the Lean theorem; a Lean theorem that is not in the source;
* a quote that is not verbatim in the paper and in `Semantics.lean`; a paper sha256 mismatch;
* a Lean-named theorem/corollary/proposition/lemma of the paper with no lock entry, or a lock entry that the
  paper does not state;
* `sorry`, `admit`, `native_decide` or a custom `axiom` in any tracked `.lean` file; a failed `lake build`;
* any locked theorem or correspondence whose `#print axioms` is not a subset of `propext`,
  `Classical.choice`, `Quot.sound`, or that has `sorryAx`.

There are no skip lists and no swallowed failures (`scripts/check_no_skips.py` guards this).

## Approval status

Every `paper_claim` transcription is **APPROVED** by Benjamin Stanley Frohman, who signed off in chat on
2026-12-09 at 21:20 CT with the words "approve both" (`truth-gate.lock.json`, field `approval`; scope: all 6
lock entries). The kernel certifies only that the Lean development proves the
locked, independently transcribed statements; it cannot check that a transcription says what the author meant.
A change to a locked statement needs the author's explicit approval again and a new lock.

## Rule for new theorems

A theorem added to the package and stated in the paper with its Lean name gets its lock entry in the same pull
request (the gate fails otherwise).
