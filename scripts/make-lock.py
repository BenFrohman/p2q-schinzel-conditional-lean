#!/usr/bin/env python3
# Author: Benjamin Stanley Frohman
# SPDX-License-Identifier: Apache-2.0
"""Regenerate truth-gate.lock.json from SchinzelP2q/Semantics.lean and the paper.

Run only when the author has approved a change to a locked statement (TRUTH_GATE.md). Never run it
to make a red gate green: a hash mismatch means a statement or the paper changed.
"""
import hashlib, json, re, subprocess, sys

SEM_PATH = "SchinzelP2q/Semantics.lean"
PAPER = "paper/p2q-schinzel-conditional.tex"
# id, Lean theorem (fully qualified), public locked theorem, paper label
ENTRIES = [
    ("obstruction", "SchinzelP2q.fixedDivisor_finite", "fixedDivisor_finite_locked", "thm:obstruction"),
    ("deg1", "SchinzelP2q.bunyakovsky_degree_one", "bunyakovsky_degree_one_locked", "thm:deg1"),
    ("dichotomy", "SchinzelP2q.schinzel_dichotomy", "schinzel_dichotomy_locked", "thm:dichotomy"),
    ("hbuny", "SchinzelP2q.bunyakovsky_of_schinzelH", "bunyakovsky_of_schinzelH_locked", "prop:hbuny"),
    ("elim", "SchinzelP2q.prefix_system_q_identity", "prefix_system_q_identity_locked", "thm:elim"),
    ("unique", "SchinzelP2q.prefix_system_unique", "prefix_system_unique_locked", "cor:unique"),
]
NOTES = {
    "obstruction": "Proved outright, no hypotheses. A fixed prime divisor forces finitely many simultaneous "
                   "prime values (finiteness, not emptiness).",
    "deg1": "Proved outright from Dirichlet's theorem (Mathlib Nat.forall_exists_prime_gt_and_zmodEq): "
            "Bunyakovsky's conjecture holds in degree one. Discharges H/Bunyakovsky for any single linear polynomial.",
    "dichotomy": "CONDITIONAL on Schinzel's Hypothesis H (open), an explicit premise on both sides. The "
                 "'only if' direction is the unconditional obstruction theorem.",
    "hbuny": "CONDITIONAL: Hypothesis H implies Bunyakovsky's conjecture. Both are open; neither is proved.",
    "elim": "Proved outright: elimination identity of the prefix system (linear_combination).",
    "unique": "Proved outright, with the determinant Delta != 0, R != 0, P != 0 as explicit hypotheses. The draft's "
              "claim Delta > 0 is false (prefixSysDet_not_always_pos).",
}
sha = lambda b: hashlib.sha256(b).hexdigest()
sem = open(SEM_PATH, encoding="utf-8").read()


def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m:
        sys.exit("missing %s %s" % (kind, name))
    return m.group(1).rstrip() + "\n"


def quotes(i):
    m = re.search(r"/--((?:(?!-/).)*?)-/\s*\ndef paper_claim_%s\b" % i, sem, re.S)
    return re.findall(r'@quote: "(.*)"', m.group(1))


region = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S).group(1)
try:
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"]).decode().strip()
except Exception:
    commit = "unknown"
lock = {
    "schema": 2,
    "repo": "BenFrohman/p2q-schinzel-conditional-lean",
    "toolchain": open("lean-toolchain").read().strip(),
    "semantics": SEM_PATH,
    "generatedAtCommit": commit,
    "approval": {
        "status": "APPROVED",
        "approver": "Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718)",
        "approvedBy": "Benjamin Stanley Frohman",
        "approvedAt": "2026-12-09 21:20 CT",
        "quote": "approve both",
        "scope": "All 6 lock entries (obstruction, deg1, dichotomy, hbuny, elim, unique): the paper_claim transcriptions in SchinzelP2q/Semantics.lean",
        "note": "Approved by Benjamin Stanley Frohman in chat on 2026-12-09 at 21:20 CT (\"approve both\"). "
                "The approval covers the transcriptions only: the kernel certifies that the Lean development inhabits the "
                "locked, independently transcribed statements; it cannot check that a transcription says what the author meant. "
                "No statement, quote, paper_claim or hash changed when this approval was recorded.",
    },
    "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "paper": {"path": PAPER, "sha256": sha(open(PAPER, "rb").read())},
    "openHypotheses": {
        "SchinzelP2q.SchinzelH": "Schinzel's Hypothesis H (open). Named Prop, explicit premise, never an axiom.",
        "SchinzelP2q.Bunyakovsky": "Bunyakovsky's conjecture (open in degree >= 2; degree 1 proved: bunyakovsky_degree_one).",
    },
    "transcriptionRegionSha256": sha(region.encode()),
    "entries": [],
}
for i, full, pub, label in ENTRIES:
    lock["entries"].append({
        "id": i, "leanTheorem": full, "publicTheorem": "SchinzelP2q.Semantics." + pub,
        "paperLabel": label, "status": NOTES[i], "quotes": quotes(i),
        "paperClaimSha256": sha(block("def", "paper_claim_" + i).encode()),
        "formalClaimSha256": sha(block("def", "formal_claim_" + i).encode()),
        "correspondenceSha256": sha(block("theorem", "intended_correspondence_" + i).encode()),
        "publicTheoremSha256": sha(block("theorem", pub).encode()),
    })
with open("truth-gate.lock.json", "w", encoding="utf-8") as f:
    json.dump(lock, f, indent=2, ensure_ascii=False)
    f.write("\n")
print("wrote truth-gate.lock.json with %d entries" % len(lock["entries"]))
