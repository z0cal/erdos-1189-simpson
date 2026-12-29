/-
The definitions `IsCoveringSet` and `IsIrreducibleCoveringSet` and the statement of
`erdos_1189.variants.simpson` are copied verbatim from google-deepmind/formal-conjectures,
`FormalConjectures/ErdosProblems/1189.lean` (commit 81b9ece3370fcb843744d41c74fa69ae8a125ac4),
Copyright 2026 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
The proofs in this file are new code written for this repository.
-/
module

public import Mathlib

/-!
# Proof of Simpson's bound (Erdős Problem 1189, variant `simpson`)

* `Erdos1189.expSum_eq_zero` (Lemma A): a sum of `N` complex exponentials `∑ cᵢ μᵢ ^ t` that
  vanishes for `t = 0, …, N - 1` vanishes for every `t : ℕ`. Induction on the index set: the
  difference `u (t + 1) - μⱼ * u t` has one term fewer.
* `Erdos1189.cover_of_cover_block` (Lemma B, a forward form of the Crittenden–Vanden Eynden
  theorem): if the congruences `x ≡ a m (mod m)`, `m ∈ s`, cover `w, …, w + 2 ^ |s| - 1`, they cover
  every `w + t` with `t ≥ 0`. The product `∏ (1 - ζₘ ^ (w + t - a m))`, with `ζₘ` a primitive
  `m`-th root of unity, vanishes exactly at the covered `t` and is a sum of `2 ^ |s|` exponentials.
* `Erdos1189.erdos_1189.variants.simpson`: if `n ∈ M` had `n > 2 ^ (|M| - 1)`, take `z₀` covered
  only by the congruence of `n` (it exists by irreducibility). The other `k = |M| - 1` congruences
  cover the `2 ^ k` integers `z₀ - 2 ^ k, …, z₀ - 1`, so by Lemma B they also cover `z₀`.
-/

@[expose] public section

open Finset Complex

namespace Erdos1189

/-- `M` is a covering set: every element of `M` is greater than `1`, and there are residues
`a m` (one for each `m ∈ M`) such that every integer `z` is congruent to `a m` modulo some `m ∈ M`. -/
def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

/-- `M` is an irreducible covering set: it is a covering set and no proper subset of `M` is a
covering set, for any choice of residues. -/
def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N

/-- **Lemma A.** A sum of `|s|` exponentials that vanishes at `t = 0, …, |s| - 1` vanishes for all `t`. -/
theorem expSum_eq_zero {ι : Type*} [DecidableEq ι] (μ : ι → ℂ) :
    ∀ (s : Finset ι) (c : ι → ℂ), (∀ t < s.card, ∑ i ∈ s, c i * μ i ^ t = 0) →
      ∀ t, ∑ i ∈ s, c i * μ i ^ t = 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro c _ t; simp
  | insert j s hj ih =>
    intro c hc
    have hc' : ∀ t, t < s.card + 1 → c j * μ j ^ t + ∑ i ∈ s, c i * μ i ^ t = 0 := by
      intro t ht
      have := hc t (by rw [card_insert_of_notMem hj]; exact ht)
      rwa [sum_insert hj] at this
    -- the "differenced" sum has one term fewer
    have e : ∀ t, ∑ i ∈ s, (c i * (μ i - μ j)) * μ i ^ t
        = ∑ i ∈ s, c i * μ i ^ (t + 1) - μ j * ∑ i ∈ s, c i * μ i ^ t := by
      intro t
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    have hv : ∀ t, ∑ i ∈ s, (c i * (μ i - μ j)) * μ i ^ t = 0 := by
      apply ih
      intro t ht
      have h1 := hc' (t + 1) (by omega)
      have h0 := hc' t (by omega)
      linear_combination e t + h1 - μ j * h0
    intro t
    rw [sum_insert hj]
    induction t with
    | zero => exact hc' 0 (by omega)
    | succ t iht =>
      have key : c j * μ j ^ (t + 1) + ∑ i ∈ s, c i * μ i ^ (t + 1)
          = μ j * (c j * μ j ^ t + ∑ i ∈ s, c i * μ i ^ t) := by
        linear_combination hv t - e t
      rw [key, iht, mul_zero]

/-- **Lemma B.** If the congruences `x ≡ a m (mod m)`, `m ∈ s`, cover the `2 ^ |s|` consecutive
integers `w, …, w + 2 ^ |s| - 1`, then they cover `w + t` for every `t ≥ 0`. -/
theorem cover_of_cover_block (s : Finset ℕ) (hs : ∀ m ∈ s, 0 < m) (a : ℕ → ℤ) (w : ℤ)
    (h : ∀ t : ℕ, t < 2 ^ s.card → ∃ m ∈ s, w + t ≡ a m [ZMOD m]) :
    ∀ t : ℕ, ∃ m ∈ s, w + t ≡ a m [ZMOD m] := by
  classical
  -- `ζ m` is a primitive `m`-th root of unity
  set ζ : ℕ → ℂ := fun m => exp (2 * (Real.pi : ℂ) * I / m)
  have hprim : ∀ m ∈ s, IsPrimitiveRoot (ζ m) m :=
    fun m hm => isPrimitiveRoot_exp m (hs m hm).ne'
  -- `w + t` is covered by `m` exactly when `ζ m ^ (w + t - a m) = 1`
  have hcov : ∀ m ∈ s, ∀ t : ℕ, (w + t ≡ a m [ZMOD m] ↔ ζ m ^ (w + t - a m) = 1) := by
    intro m hm t
    rw [(hprim m hm).zpow_eq_one_iff_dvd]
    exact Int.modEq_comm.trans Int.modEq_iff_dvd
  -- the product over `s` is a sum of `2 ^ |s|` exponentials in `t`
  have hF : ∀ t : ℕ, ∏ m ∈ s, (1 - ζ m ^ (w + t - a m)) =
      ∑ T ∈ s.powerset, (∏ m ∈ T, -(ζ m ^ (w - a m))) * (∏ m ∈ T, ζ m) ^ t := by
    intro t
    have hp := Finset.prod_add (fun m => -(ζ m ^ (w + t - a m))) (fun _ => (1 : ℂ)) s
    simp only [prod_const_one, mul_one] at hp
    rw [show (∏ m ∈ s, (1 - ζ m ^ (w + t - a m))) = ∏ m ∈ s, (-(ζ m ^ (w + t - a m)) + 1) from
      prod_congr rfl (fun m _ => by ring), hp]
    refine sum_congr rfl (fun T hT => ?_)
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl (fun m hm => ?_)
    have hms : m ∈ s := mem_powerset.1 hT hm
    rw [show w + (t : ℤ) - a m = (w - a m) + (t : ℕ) by ring,
      zpow_add₀ ((hprim m hms).ne_zero (hs m hms).ne'), zpow_natCast]
    ring
  intro t
  have hzero : ∏ m ∈ s, (1 - ζ m ^ (w + t - a m)) = 0 := by
    rw [hF]
    refine expSum_eq_zero (fun T => ∏ m ∈ T, ζ m) s.powerset
      (fun T => ∏ m ∈ T, -(ζ m ^ (w - a m))) ?_ t
    intro t' ht'
    rw [card_powerset] at ht'
    rw [← hF t']
    obtain ⟨m, hm, hmod⟩ := h t' ht'
    exact prod_eq_zero hm (by rw [(hcov m hm t').1 hmod, sub_self])
  obtain ⟨m, hm, h0⟩ := prod_eq_zero_iff.1 hzero
  exact ⟨m, hm, (hcov m hm t).2 (sub_eq_zero.1 h0).symm⟩

/-- **Simpson's bound.** In an irreducible covering set `M`, every modulus `n ∈ M` satisfies
`n ≤ 2 ^ (|M| - 1)`. Same statement as in `Challenge.lean` and in formal-conjectures. -/
theorem erdos_1189.variants.simpson (M : Finset ℕ) (hM : IsIrreducibleCoveringSet M) :
    ∀ n ∈ M, n ≤ 2 ^ (M.card - 1) := by
  classical
  intro n hn
  obtain ⟨⟨hpos, a, ha⟩, hirr⟩ := hM
  -- some `z₀` is covered by no congruence of `M.erase n`, hence by the congruence of `n`
  have hnot : ¬ ∀ z : ℤ, ∃ m ∈ M.erase n, z ≡ a m [ZMOD m] := fun hall =>
    hirr _ (erase_ssubset hn) ⟨fun m hm => hpos m (mem_of_mem_erase hm), a, hall⟩
  push Not at hnot
  obtain ⟨z₀, hz₀⟩ := hnot
  have hz₀n : z₀ ≡ a n [ZMOD n] := by
    obtain ⟨m, hm, hmod⟩ := ha z₀
    by_cases hmn : m = n
    · rwa [hmn] at hmod
    · exact absurd hmod (hz₀ m (mem_erase.2 ⟨hmn, hm⟩))
  by_contra hlt
  push Not at hlt
  rw [← card_erase_of_mem hn] at hlt
  set k := (M.erase n).card
  -- the `2 ^ k` integers `z₀ - 2 ^ k, …, z₀ - 1` are covered by `M.erase n`
  have hblock : ∀ t : ℕ, t < 2 ^ k → ∃ m ∈ M.erase n, (z₀ - 2 ^ k) + t ≡ a m [ZMOD m] := by
    intro t ht
    obtain ⟨m, hm, hmod⟩ := ha (z₀ - 2 ^ k + t)
    by_cases hmn : m = n
    · -- otherwise `n ∣ 2 ^ k - t` with `0 < 2 ^ k - t < n`
      rw [hmn] at hmod
      have hd : (n : ℤ) ∣ ((2 ^ k - t : ℕ) : ℤ) := by
        have := Int.modEq_iff_dvd.1 (hmod.trans hz₀n.symm)
        rwa [show z₀ - (z₀ - 2 ^ k + t) = ((2 ^ k - t : ℕ) : ℤ) by
          rw [Nat.cast_sub ht.le]; push_cast; ring] at this
      have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 hd)
      omega
    · exact ⟨m, mem_erase.2 ⟨hmn, hm⟩, hmod⟩
  -- by Lemma B, `M.erase n` also covers `(z₀ - 2 ^ k) + 2 ^ k = z₀`
  obtain ⟨m, hm, hmod⟩ := cover_of_cover_block (M.erase n)
    (fun m hm => lt_trans zero_lt_one (hpos m (mem_of_mem_erase hm))) a (z₀ - 2 ^ k) hblock (2 ^ k)
  exact hz₀ m hm (by simpa using hmod)

end Erdos1189
