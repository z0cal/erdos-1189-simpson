/-
The definitions `IsCoveringSet` and `IsIrreducibleCoveringSet` and the statement of
`erdos_1189.variants.simpson` are copied verbatim from google-deepmind/formal-conjectures,
`FormalConjectures/ErdosProblems/1189.lean` (commit 81b9ece3370fcb843744d41c74fa69ae8a125ac4),
Copyright 2026 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.ModEq

/-!
# Erdős Problem 1189: Simpson's bound for irreducible covering sets

A finite set `M` of integers greater than `1` is a *covering set* if one can choose a residue
`a m` for each modulus `m ∈ M` so that every integer `z` satisfies `z ≡ a m (mod m)` for some
`m ∈ M`. It is *irreducible* if, in addition, no proper subset of `M` is a covering set (with any
choice of residues). The moduli in `M` are distinct because `M` is a `Finset`.

**Theorem** (attributed to R. J. Simpson, Acta Arith. 45 (1985), 145–152). Every modulus of an
irreducible covering set `M` is at most `2 ^ (|M| - 1)`.

This is the statement `erdos_1189.variants.simpson` of formal-conjectures, unchanged.
-/

@[expose] public section

namespace Erdos1189

/-- `M` is a covering set: every element of `M` is greater than `1`, and there are residues
`a m` (one for each `m ∈ M`) such that every integer `z` is congruent to `a m` modulo some `m ∈ M`. -/
def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

/-- `M` is an irreducible covering set: it is a covering set and no proper subset of `M` is a
covering set, for any choice of residues. -/
def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N

/-- **Simpson's bound.** In an irreducible covering set `M`, every modulus `n ∈ M` satisfies
`n ≤ 2 ^ (|M| - 1)`. (The subtraction is in `ℕ`; it is harmless because `n ∈ M` forces
`|M| ≥ 1`.) -/
theorem erdos_1189.variants.simpson (M : Finset ℕ) (hM : IsIrreducibleCoveringSet M) :
    ∀ n ∈ M, n ≤ 2 ^ (M.card - 1) := by
  sorry

end Erdos1189
