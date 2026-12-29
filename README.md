# Erdős Problem 1189: Simpson's bound for irreducible covering sets

A Lean 4 / Mathlib proof of `erdos_1189.variants.simpson` from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/81b9ece3370fcb843744d41c74fa69ae8a125ac4/FormalConjectures/ErdosProblems/1189.lean):

> If `M` is an irreducible covering set, then every modulus `n ∈ M` satisfies `n ≤ 2 ^ (|M| - 1)`.

`M` is a **covering set** when every element of `M` is greater than `1` and one can choose a
residue `a m` for each `m ∈ M` so that every integer is congruent to `a m` modulo some `m ∈ M`.
The moduli are distinct because `M` is a finite set. `M` is **irreducible** when no proper
subset of `M` is a covering set, for any choice of residues. Example: `{2, 3, 4, 6, 12}` with
residues `0, 0, 1, 5, 7`. Its largest modulus is `12 ≤ 2^4`.

## Status and provenance

- **This is a known result.** formal-conjectures attributes it to R. J. Simpson, *Regular
  coverings of the integers by arithmetic progressions*, Acta Arith. 45 (1985), 145–152.
  **No novelty is claimed.**
- The proof here was found independently, working only from the formal-conjectures statement
  and definitions. Simpson's paper and existing proofs or formalizations were not consulted.
- The key lemma is the theorem of R. B. Crittenden and C. L. Vanden Eynden, *Any n arithmetic
  progressions covering the first 2^n integers cover all integers*, Proc. Amer. Math. Soc. 24
  (1970), 475–481, [doi:10.1090/S0002-9939-1970-0258719-2](https://doi.org/10.1090/S0002-9939-1970-0258719-2).
  Its statement was known in advance; the paper was not consulted. The proof given here, by roots
  of unity and a vanishing lemma for exponential sums, was written independently. A Lean proof of
  this theorem already exists (Erdős Problem 275 in formal-conjectures, by Alexeev using Aristotle);
  it was not consulted either.
- The definitions and the statement are copied verbatim from formal-conjectures (Apache-2.0).
- **Other formalization.** A separate Lean proof of this variant exists on the Left to Solve
  platform (`lefttosolve2/open-math-agents`, file `proofs/Erdos1189.erdos_1189.variants.simpson.lean`,
  solution recorded on 2026-11-27 by an AI agent). It was not consulted. This repository is an
  independent proof. On 2026-12-29 formal-conjectures had no `formal_proof` link for this variant,
  and Palomar had no entry for it.

## Proof outline

1. **Lemma A** (`Erdos1189.expSum_eq_zero`). If `u(t) = ∑_{i ∈ s} cᵢ μᵢ^t` vanishes for
   `t = 0, …, |s| - 1`, then `u(t) = 0` for all `t ∈ ℕ`. Induction on `s`: the difference
   `u(t + 1) - μⱼ u(t)` is a sum over one term fewer.
2. **Lemma B** (`Erdos1189.cover_of_cover_block`). If the congruences `x ≡ aₘ (mod m)`,
   `m ∈ s`, cover `w, w + 1, …, w + 2^|s| - 1`, they cover every `w + t` with `t ≥ 0`. This is a
   forward form of the Crittenden–Vanden Eynden theorem.
   - Let `ζₘ = e^{2πi/m}`. Then `F(t) = ∏ₘ (1 - ζₘ^(w + t - aₘ))` vanishes exactly when `w + t`
     is covered.
   - Expanding the product writes `F` as a sum of `2^|s|` exponentials, one for each subset of `s`.
   - Lemma A then gives `F(t) = 0` for every `t ≥ 0`.
3. **The theorem** (`Erdos1189.erdos_1189.variants.simpson`). Suppose `n ∈ M` and
   `n > 2^(|M| - 1)`, and let `k = |M| - 1`.
   - By irreducibility, the congruences of `M \ {n}`, with the same residues, miss some `z₀`.
     So `z₀ ≡ aₙ (mod n)`.
   - The `2^k` integers `z₀ - 2^k, …, z₀ - 1` differ from `z₀` by less than `n`, so `n` does not
     cover them. So `M \ {n}` covers them.
   - Lemma B, with `w = z₀ - 2^k` and `t = 2^k`, shows that `M \ {n}` covers `z₀` as well, a
     contradiction.

Only the weak form of irreducibility is used, in which the residues are fixed.

## Files

| File | Content |
|---|---|
| `Challenge.lean` | definitions and statement only (`sorry`), Mathlib imports only |
| `Solution.lean` | the same definitions and statement, with the proof |
| `comparator.json` | [Comparator](https://github.com/leanprover/comparator) configuration |
| `formalization.yaml` | metadata ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4) |

Lean `v4.37.1`, Mathlib `v4.37.1`. Build with `lake exe cache get && lake build`. The proof uses
only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Use of AI

This project was produced with AI assistance, directed by the human author:

- **Claude Opus 5.5** (`claude-opus-5-5`, Anthropic), running in Claude Code, found the informal
  proof and wrote all of the Lean code in this repository. The human author had instructed it
  not to read any existing proof of the result.
- **Claude Sonnet 5.5** (`claude-sonnet-5-5`, Anthropic) performed an adversarial review of the
  informal proof and the Lean code. It found no errors.
- The human author, zocal, chose the problem, set the constraints and is responsible for the
  repository.

## License

Apache-2.0 (see `LICENSE`). The copied definitions and statement come from formal-conjectures,
also Apache-2.0.
