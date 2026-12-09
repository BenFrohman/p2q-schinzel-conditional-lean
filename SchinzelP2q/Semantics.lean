/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import SchinzelP2q.Conditional
import SchinzelP2q.Dirichlet
import SchinzelP2q.Prefix

/-!
# SchinzelP2q.Semantics

Truth Gate: the semantics lock for `paper/p2q-schinzel-conditional.tex`.

For every theorem, proposition or corollary that the paper states with a Lean name there is one
lock entry `<id>`, consisting of

* `paper_claim_<id>`: an independent transcription of what the paper says, written inside the
  `PAPER TRANSCRIPTION` region below in Mathlib vocabulary only. It never mentions a constant of the
  development (`SchinzelP2q.*`), and it is never an alias of `formal_claim_<id>`. Open hypotheses are
  written out in full as premises, never referred to by their Lean names;
* `formal_claim_<id>`: the statement of the Lean theorem, verbatim;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions
  (never `Iff.rfl`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as
  `(intended_correspondence_<id>).mp` applied to the Lean theorem.

Conditional results keep Hypothesis H as an explicit premise on both sides.
-/

open Polynomial

namespace SchinzelP2q.Semantics

-- BEGIN PAPER TRANSCRIPTION
/-- Theorem `thm:obstruction` (unconditional). "Finitely many" is read as "bounded above", and
"`fᵢ(n)` is a prime" as "`fᵢ(n)` equals a prime natural number".
@paper: paper/p2q-schinzel-conditional.tex
@sha256: deb5d95746d01dadea18dd0bc998dcb1e9908fe83004e7af2d867b410f842dbb
@quote: "Let $f_1,\dots,f_m\in\Z[X]$ each have degree at least $1$. If the family has a fixed prime divisor, then only finitely many natural numbers $n$ make every $f_i(n)$ a prime."
@quote: "has a \emph{fixed prime divisor} if there is a prime $\ell$ with $\ell\mid f_1(n)\cdots f_m(n)$ for every integer $n$" -/
def paper_claim_obstruction : Prop :=
  ∀ (m : ℕ) (f : Fin m → Polynomial ℤ), (∀ i, 1 ≤ (f i).natDegree) →
    (∃ ℓ : ℕ, Nat.Prime ℓ ∧ ∀ n : ℤ, (ℓ : ℤ) ∣ ∏ i, (f i).eval n) →
    ∃ B : ℕ, ∀ n : ℕ, (∀ i, ∃ p : ℕ, Nat.Prime p ∧ (f i).eval (n : ℤ) = p) → n ≤ B

/-- Theorem `thm:dichotomy` (conditional). Hypothesis H, written out in full, is the first premise.
"Infinitely many" is read as "above every bound".
@paper: paper/p2q-schinzel-conditional.tex
@sha256: deb5d95746d01dadea18dd0bc998dcb1e9908fe83004e7af2d867b410f842dbb
@quote: "Assume Schinzel's Hypothesis~H. Let $f_1,\dots,f_m\in\Z[X]$ be irreducible, of degree at least $1$, with positive leading coefficients. Then infinitely many natural numbers $n$ make every $f_i(n)$ prime if and only if the family has no fixed prime divisor."
@quote: "If $f_1,\dots,f_m\in\Z[X]$ are irreducible, have positive leading coefficients, and have no fixed prime divisor, then there are infinitely many natural numbers $n$ such that every $f_i(n)$ is prime."
@quote: "has a \emph{fixed prime divisor} if there is a prime $\ell$ with $\ell\mid f_1(n)\cdots f_m(n)$ for every integer $n$" -/
def paper_claim_dichotomy : Prop :=
  (∀ (m : ℕ) (f : Fin m → Polynomial ℤ),
      (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
      (∀ ℓ : ℕ, Nat.Prime ℓ → ∃ n : ℤ, ¬ (ℓ : ℤ) ∣ ∏ i, (f i).eval n) →
      ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i, ∃ p : ℕ, Nat.Prime p ∧ (f i).eval (n : ℤ) = p) →
  ∀ (m : ℕ) (f : Fin m → Polynomial ℤ),
    (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff ∧ 1 ≤ (f i).natDegree) →
    ((∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i, ∃ p : ℕ, Nat.Prime p ∧ (f i).eval (n : ℤ) = p) ↔
      ∀ ℓ : ℕ, Nat.Prime ℓ → ∃ n : ℤ, ¬ (ℓ : ℤ) ∣ ∏ i, (f i).eval n)

/-- Proposition `prop:hbuny` (conditional). Both Hypothesis H and Bunyakovsky's conjecture are
written out in full.
@paper: paper/p2q-schinzel-conditional.tex
@sha256: deb5d95746d01dadea18dd0bc998dcb1e9908fe83004e7af2d867b410f842dbb
@quote: "If Schinzel's Hypothesis~H holds, then Bunyakovsky's conjecture holds."
@quote: "If $f_1,\dots,f_m\in\Z[X]$ are irreducible, have positive leading coefficients, and have no fixed prime divisor, then there are infinitely many natural numbers $n$ such that every $f_i(n)$ is prime."
@quote: "If $f\in\Z[X]$ is irreducible, has positive leading coefficient, and no prime divides $f(n)$ for every integer $n$, then $f(n)$ is prime for infinitely many natural numbers $n$." -/
def paper_claim_hbuny : Prop :=
  (∀ (m : ℕ) (f : Fin m → Polynomial ℤ),
      (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
      (∀ ℓ : ℕ, Nat.Prime ℓ → ∃ n : ℤ, ¬ (ℓ : ℤ) ∣ ∏ i, (f i).eval n) →
      ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i, ∃ p : ℕ, Nat.Prime p ∧ (f i).eval (n : ℤ) = p) →
  ∀ f : Polynomial ℤ, Irreducible f → 0 < f.leadingCoeff →
    (∀ ℓ : ℕ, Nat.Prime ℓ → ∃ n : ℤ, ¬ (ℓ : ℤ) ∣ f.eval n) →
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ p : ℕ, Nat.Prime p ∧ f.eval (n : ℤ) = p

/-- Theorem `thm:deg1` (unconditional).
@paper: paper/p2q-schinzel-conditional.tex
@sha256: deb5d95746d01dadea18dd0bc998dcb1e9908fe83004e7af2d867b410f842dbb
@quote: "Let $f\in\Z[X]$ have degree $1$ and positive leading coefficient, and suppose that for every prime $\ell$ there is an integer $n$ with $\ell\nmid f(n)$. Then $f(n)$ is prime for infinitely many natural numbers $n$." -/
def paper_claim_deg1 : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = 1 → 0 < f.leadingCoeff →
    (∀ ℓ : ℕ, Nat.Prime ℓ → ∃ n : ℤ, ¬ (ℓ : ℤ) ∣ f.eval n) →
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ p : ℕ, Nat.Prime p ∧ f.eval (n : ℤ) = p

/-- Theorem `thm:elim` (unconditional), with `R`, `P`, `S` and `Δ` written out.
@paper: paper/p2q-schinzel-conditional.tex
@sha256: deb5d95746d01dadea18dd0bc998dcb1e9908fe83004e7af2d867b410f842dbb
@quote: "For all integers $p,q,u,v$ and every finite list $L$ of integers satisfying \eqref{eq:system},"
@quote: "Ru-p^2q=12,\qquad P(u-v+1)-p(p-1)(q-1)=12,\qquad S(u+v+1)-(p^2+p+1)(q+1)=12 ."
@quote: "Let $\Delta=R\bigl(p(p-1)S+(p^2+p+1)P\bigr)-2p^2PS$."
@quote: "\Delta\, q = R\bigl(P(2S-p^2-p-13)+S(p^2-p-12)\bigr)+24PS ." -/
def paper_claim_elim : Prop :=
  ∀ (p q u v : ℤ) (L : List ℤ),
    L.prod * u - p ^ 2 * q = 12 →
    (L.map (fun r => r - 1)).prod * (u - v + 1) - p * (p - 1) * (q - 1) = 12 →
    (L.map (fun r => r + 1)).prod * (u + v + 1) - (p ^ 2 + p + 1) * (q + 1) = 12 →
    (L.prod * (p * (p - 1) * (L.map (fun r => r + 1)).prod +
        (p ^ 2 + p + 1) * (L.map (fun r => r - 1)).prod) -
      2 * p ^ 2 * (L.map (fun r => r - 1)).prod * (L.map (fun r => r + 1)).prod) * q =
    L.prod * ((L.map (fun r => r - 1)).prod * (2 * (L.map (fun r => r + 1)).prod - p ^ 2 - p - 13) +
        (L.map (fun r => r + 1)).prod * (p ^ 2 - p - 12)) +
      24 * (L.map (fun r => r - 1)).prod * (L.map (fun r => r + 1)).prod

/-- Corollary `cor:unique` (unconditional): two integer solutions of the system coincide.
@paper: paper/p2q-schinzel-conditional.tex
@sha256: deb5d95746d01dadea18dd0bc998dcb1e9908fe83004e7af2d867b410f842dbb
@quote: "If $\Delta\ne0$, $R\ne0$ and $P\ne0$, then \eqref{eq:system} has at most one integer solution $(q,u,v)$."
@quote: "Ru-p^2q=12,\qquad P(u-v+1)-p(p-1)(q-1)=12,\qquad S(u+v+1)-(p^2+p+1)(q+1)=12 ."
@quote: "Let $\Delta=R\bigl(p(p-1)S+(p^2+p+1)P\bigr)-2p^2PS$." -/
def paper_claim_unique : Prop :=
  ∀ (p : ℤ) (L : List ℤ),
    L.prod * (p * (p - 1) * (L.map (fun r => r + 1)).prod +
        (p ^ 2 + p + 1) * (L.map (fun r => r - 1)).prod) -
      2 * p ^ 2 * (L.map (fun r => r - 1)).prod * (L.map (fun r => r + 1)).prod ≠ 0 →
    L.prod ≠ 0 → (L.map (fun r => r - 1)).prod ≠ 0 →
    ∀ (q u v q' u' v' : ℤ),
      (L.prod * u - p ^ 2 * q = 12 ∧
        (L.map (fun r => r - 1)).prod * (u - v + 1) - p * (p - 1) * (q - 1) = 12 ∧
        (L.map (fun r => r + 1)).prod * (u + v + 1) - (p ^ 2 + p + 1) * (q + 1) = 12) →
      (L.prod * u' - p ^ 2 * q' = 12 ∧
        (L.map (fun r => r - 1)).prod * (u' - v' + 1) - p * (p - 1) * (q' - 1) = 12 ∧
        (L.map (fun r => r + 1)).prod * (u' + v' + 1) - (p ^ 2 + p + 1) * (q' + 1) = 12) →
      (q, u, v) = (q', u', v')
-- END PAPER TRANSCRIPTION

/-! ## Formal claims: the Lean theorems' statements, verbatim -/

def formal_claim_obstruction : Prop :=
  ∀ {m : ℕ} (f : Fin m → ℤ[X]), (∀ i, 0 < (f i).natDegree) → HasFixedPrimeDivisor f →
    (primeRealizations f).Finite

def formal_claim_dichotomy : Prop :=
  SchinzelH → ∀ {m : ℕ} (f : Fin m → ℤ[X]), (∀ i, Irreducible (f i)) →
    (∀ i, 0 < (f i).leadingCoeff) → (∀ i, 0 < (f i).natDegree) →
    ((primeRealizations f).Infinite ↔ ¬ HasFixedPrimeDivisor f)

def formal_claim_hbuny : Prop :=
  SchinzelH → Bunyakovsky

def formal_claim_deg1 : Prop :=
  ∀ (f : ℤ[X]), f.natDegree = 1 → 0 < f.leadingCoeff →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℤ, ¬ (ℓ : ℤ) ∣ f.eval n) →
    {n : ℕ | 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}.Infinite

def formal_claim_elim : Prop :=
  ∀ {p q u v : ℤ} {L : List ℤ}, L.prod * u - p ^ 2 * q = 12 →
    (L.map (fun r => r - 1)).prod * (u - v + 1) - p * (p - 1) * (q - 1) = 12 →
    (L.map (fun r => r + 1)).prod * (u + v + 1) - (p ^ 2 + p + 1) * (q + 1) = 12 →
    prefixSysDet p L * q =
      L.prod * ((L.map (fun r => r - 1)).prod *
          (2 * (L.map (fun r => r + 1)).prod - p ^ 2 - p - 13) +
        (L.map (fun r => r + 1)).prod * (p ^ 2 - p - 12)) +
      24 * (L.map (fun r => r - 1)).prod * (L.map (fun r => r + 1)).prod

def formal_claim_unique : Prop :=
  ∀ {p : ℤ} {L : List ℤ}, prefixSysDet p L ≠ 0 → L.prod ≠ 0 →
    (L.map (fun r => r - 1)).prod ≠ 0 → ∀ {q u v q' u' v' : ℤ},
    L.prod * u - p ^ 2 * q = 12 →
    (L.map (fun r => r - 1)).prod * (u - v + 1) - p * (p - 1) * (q - 1) = 12 →
    (L.map (fun r => r + 1)).prod * (u + v + 1) - (p ^ 2 + p + 1) * (q + 1) = 12 →
    L.prod * u' - p ^ 2 * q' = 12 →
    (L.map (fun r => r - 1)).prod * (u' - v' + 1) - p * (p - 1) * (q' - 1) = 12 →
    (L.map (fun r => r + 1)).prod * (u' + v' + 1) - (p ^ 2 + p + 1) * (q' + 1) = 12 →
    q = q' ∧ u = u' ∧ v = v'

/-! ## Bridges between the development's vocabulary and the paper's -/

/-- Hypothesis H in the development's vocabulary is Hypothesis H as the paper writes it. -/
theorem schinzelH_iff_written : SchinzelH ↔ (∀ (m : ℕ) (f : Fin m → Polynomial ℤ),
      (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
      (∀ ℓ : ℕ, Nat.Prime ℓ → ∃ n : ℤ, ¬ (ℓ : ℤ) ∣ ∏ i, (f i).eval n) →
      ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i, ∃ p : ℕ, Nat.Prime p ∧ (f i).eval (n : ℤ) = p) := by
  constructor
  · intro hH m f hf hfree
    exact (primeRealizations_infinite_iff f).mp
      (hH m f (fun i => (hf i).1) (fun i => (hf i).2) ((not_hasFixedPrimeDivisor_iff f).mpr hfree))
  · intro hP m f hirr hlc hnf
    exact (primeRealizations_infinite_iff f).mpr
      (hP m f (fun i => ⟨hirr i, hlc i⟩) ((not_hasFixedPrimeDivisor_iff f).mp hnf))

/-- A set of natural numbers of positive-prime values is unbounded iff it is unbounded with the
values read as primes of `ℕ`. -/
theorem unbounded_values_iff (g : ℕ → ℤ) :
    {n : ℕ | 0 < g n ∧ Prime (g n)}.Infinite ↔
      ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ p : ℕ, Nat.Prime p ∧ g n = p := by
  rw [infinite_iff_unbounded]
  constructor
  · intro h N
    obtain ⟨n, hn, hmem⟩ := h N
    have hmem' : 0 < g n ∧ Prime (g n) := hmem
    exact ⟨n, hn, (pos_prime_iff _).mp hmem'⟩
  · intro h N
    obtain ⟨n, hn, hp⟩ := h N
    exact ⟨n, hn, (pos_prime_iff _).mpr hp⟩

/-- Bunyakovsky's conjecture in the development's vocabulary is the paper's statement. -/
theorem bunyakovsky_iff_written : Bunyakovsky ↔ (∀ f : Polynomial ℤ, Irreducible f →
    0 < f.leadingCoeff → (∀ ℓ : ℕ, Nat.Prime ℓ → ∃ n : ℤ, ¬ (ℓ : ℤ) ∣ f.eval n) →
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ p : ℕ, Nat.Prime p ∧ f.eval (n : ℤ) = p) := by
  constructor
  · intro hB f hirr hlc hfree
    exact (unbounded_values_iff (fun n => f.eval (n : ℤ))).mp (hB f hirr hlc hfree)
  · intro hP f hirr hlc hfree
    exact (unbounded_values_iff (fun n => f.eval (n : ℤ))).mpr (hP f hirr hlc hfree)

/-! ## Intended correspondences -/

theorem intended_correspondence_obstruction :
    formal_claim_obstruction ↔ paper_claim_obstruction := by
  constructor
  · intro h m f hdeg hfix
    obtain ⟨B, hB⟩ := (finite_iff_bounded _).mp (h f hdeg hfix)
    refine ⟨B, fun n hn => hB n ?_⟩
    rw [mem_primeRealizations]
    exact fun i => (pos_prime_iff _).mpr (hn i)
  · intro h m f hdeg hfix
    obtain ⟨B, hB⟩ := h m f hdeg hfix
    refine (finite_iff_bounded _).mpr ⟨B, fun n hn => hB n fun i => ?_⟩
    rw [mem_primeRealizations] at hn
    exact (pos_prime_iff _).mp (hn i)

theorem intended_correspondence_dichotomy :
    formal_claim_dichotomy ↔ paper_claim_dichotomy := by
  constructor
  · intro h hP m f hf
    exact (primeRealizations_infinite_iff f).symm.trans
      ((h (schinzelH_iff_written.mpr hP) f (fun i => (hf i).1) (fun i => (hf i).2.1)
        (fun i => (hf i).2.2)).trans (not_hasFixedPrimeDivisor_iff f))
  · intro h hH m f hirr hlc hdeg
    exact (primeRealizations_infinite_iff f).trans
      ((h (schinzelH_iff_written.mp hH) m f (fun i => ⟨hirr i, hlc i, hdeg i⟩)).trans
        (not_hasFixedPrimeDivisor_iff f).symm)

theorem intended_correspondence_hbuny :
    formal_claim_hbuny ↔ paper_claim_hbuny := by
  constructor
  · intro h hP
    exact bunyakovsky_iff_written.mp (h (schinzelH_iff_written.mpr hP))
  · intro h hH
    exact bunyakovsky_iff_written.mpr (h (schinzelH_iff_written.mp hH))

theorem intended_correspondence_deg1 :
    formal_claim_deg1 ↔ paper_claim_deg1 := by
  constructor
  · intro h f hdeg hlc hfree
    exact (unbounded_values_iff (fun n => f.eval (n : ℤ))).mp (h f hdeg hlc hfree)
  · intro h f hdeg hlc hfree
    exact (unbounded_values_iff (fun n => f.eval (n : ℤ))).mpr (h f hdeg hlc hfree)

theorem intended_correspondence_elim :
    formal_claim_elim ↔ paper_claim_elim := by
  constructor
  · intro h p q u v L hN hphi hsig
    have e := h hN hphi hsig
    unfold prefixSysDet at e
    exact e
  · intro h p q u v L hN hphi hsig
    unfold prefixSysDet
    exact h p q u v L hN hphi hsig

theorem intended_correspondence_unique :
    formal_claim_unique ↔ paper_claim_unique := by
  constructor
  · intro h p L hdet hR hP q u v q' u' v' hs hs'
    have hdet' : prefixSysDet p L ≠ 0 := by unfold prefixSysDet; exact hdet
    obtain ⟨h1, h2, h3⟩ := h hdet' hR hP hs.1 hs.2.1 hs.2.2 hs'.1 hs'.2.1 hs'.2.2
    rw [h1, h2, h3]
  · intro h p L hdet hR hP q u v q' u' v' hN hphi hsig hN' hphi' hsig'
    have hdet' := hdet
    unfold prefixSysDet at hdet'
    have he := h p L hdet' hR hP q u v q' u' v' ⟨hN, hphi, hsig⟩ ⟨hN', hphi', hsig'⟩
    simp only [Prod.mk.injEq] at he
    exact he

/-! ## Public locked theorems -/

theorem fixedDivisor_finite_locked : paper_claim_obstruction :=
  (intended_correspondence_obstruction).mp @SchinzelP2q.fixedDivisor_finite

theorem schinzel_dichotomy_locked : paper_claim_dichotomy :=
  (intended_correspondence_dichotomy).mp @SchinzelP2q.schinzel_dichotomy

theorem bunyakovsky_of_schinzelH_locked : paper_claim_hbuny :=
  (intended_correspondence_hbuny).mp @SchinzelP2q.bunyakovsky_of_schinzelH

theorem bunyakovsky_degree_one_locked : paper_claim_deg1 :=
  (intended_correspondence_deg1).mp @SchinzelP2q.bunyakovsky_degree_one

theorem prefix_system_q_identity_locked : paper_claim_elim :=
  (intended_correspondence_elim).mp @SchinzelP2q.prefix_system_q_identity

theorem prefix_system_unique_locked : paper_claim_unique :=
  (intended_correspondence_unique).mp @SchinzelP2q.prefix_system_unique

end SchinzelP2q.Semantics
