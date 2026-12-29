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
  vanishes for `t = 0, …, N - 1` vanishes for every `t : ℕ`. Proved by induction on the index set,
  using the difference `u (t + 1) - μⱼ * u t`, which has one term fewer.
* `Erdos1189.cover_all_of_cover_block` (Lemma B, the Crittenden–Vanden Eynden theorem): if the
  congruences `x ≡ a m (mod m)`, `m ∈ s`, cover `2 ^ |s|` consecutive integers, they cover `ℤ`.
  With a primitive `m`-th root of unity `ζₘ`, the product `∏ (1 - ζₘ ^ (bₘ + t))` vanishes exactly
  at the covered `t`; it expands into `2 ^ |s|` exponentials, so Lemma A applies; periodicity
  modulo `∏ m` handles negative integers.
* `Erdos1189.erdos_1189.variants.simpson`: if `n ∈ M` had `n > 2 ^ (|M| - 1)`, take `z₀` covered
  only by the congruence of `n` (it exists by irreducibility); the other `|M| - 1` congruences
  cover `z₀ + 1, …, z₀ + 2 ^ (|M| - 1)`, hence all of `ℤ` by Lemma B, including `z₀`.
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

/-- **Lemma B** (Crittenden–Vanden Eynden). If the congruences `x ≡ a m (mod m)`, `m ∈ s`, cover
`2 ^ |s|` consecutive integers, then they cover every integer. -/
theorem cover_all_of_cover_block (s : Finset ℕ) (hs : ∀ m ∈ s, 0 < m) (a : ℕ → ℤ) (z : ℤ)
    (h : ∀ t : ℕ, t < 2 ^ s.card → ∃ m ∈ s, z + t ≡ a m [ZMOD m]) :
    ∀ x : ℤ, ∃ m ∈ s, x ≡ a m [ZMOD m] := by
  classical
  set ζ : ℕ → ℂ := fun m => exp (2 * (Real.pi : ℂ) * I / m) with hζ
  have hprim : ∀ m ∈ s, IsPrimitiveRoot (ζ m) m :=
    fun m hm => isPrimitiveRoot_exp m (hs m hm).ne'
  set b : ℕ → ℕ := fun m => ((z - a m) % (m : ℤ)).toNat with hb
  -- `z + t` is covered by `m` exactly when `ζ m ^ (b m + t) = 1`
  have hcov : ∀ m ∈ s, ∀ t : ℕ, (z + t ≡ a m [ZMOD m] ↔ ζ m ^ (b m + t) = 1) := by
    intro m hm t
    rw [(hprim m hm).pow_eq_one_iff_dvd]
    have hm0 : (0 : ℤ) < m := by exact_mod_cast hs m hm
    have hbm : ((b m : ℕ) : ℤ) = (z - a m) % m :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hm0.ne')
    rw [← Int.natCast_dvd_natCast, Nat.cast_add, hbm]
    have e1 : (z - a m) % m + t ≡ z + t - a m [ZMOD m] := by
      have := (Int.mod_modEq (z - a m) m).add_right (t : ℤ)
      rwa [show z - a m + (t : ℤ) = z + t - a m by ring] at this
    rw [Int.modEq_comm, Int.modEq_iff_dvd, ← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
    exact ⟨fun h => e1.trans h, fun h => e1.symm.trans h⟩
  -- expansion of the product into `2 ^ |s|` exponentials
  have hF : ∀ t : ℕ, ∏ m ∈ s, (1 - ζ m ^ (b m + t)) =
      ∑ T ∈ s.powerset, (∏ m ∈ T, -(ζ m ^ b m)) * (∏ m ∈ T, ζ m) ^ t := by
    intro t
    have hp := Finset.prod_add (fun m => -(ζ m ^ (b m + t))) (fun _ => (1 : ℂ)) s
    simp only [prod_const_one, mul_one] at hp
    rw [show (∏ m ∈ s, (1 - ζ m ^ (b m + t))) = ∏ m ∈ s, (-(ζ m ^ (b m + t)) + 1) from
      prod_congr rfl (fun m _ => by ring), hp]
    refine sum_congr rfl (fun T _ => ?_)
    rw [← prod_pow, ← prod_mul_distrib]
    exact prod_congr rfl (fun m _ => by ring)
  have hzero : ∀ t : ℕ, ∏ m ∈ s, (1 - ζ m ^ (b m + t)) = 0 := by
    intro t
    rw [hF]
    refine expSum_eq_zero (fun T => ∏ m ∈ T, ζ m) s.powerset
      (fun T => ∏ m ∈ T, -(ζ m ^ b m)) ?_ t
    intro t' ht'
    rw [card_powerset] at ht'
    rw [← hF t']
    obtain ⟨m, hm, hmod⟩ := h t' ht'
    exact prod_eq_zero hm (by rw [(hcov m hm t').1 hmod, sub_self])
  have hnat : ∀ t : ℕ, ∃ m ∈ s, z + t ≡ a m [ZMOD m] := by
    intro t
    obtain ⟨m, hm, h0⟩ := prod_eq_zero_iff.1 (hzero t)
    exact ⟨m, hm, (hcov m hm t).2 (sub_eq_zero.1 h0).symm⟩
  -- periodicity: it suffices to cover the `z + t` with `t ≥ 0`
  intro x
  set L : ℤ := ∏ m ∈ s, (m : ℤ) with hL
  have hLpos : 0 < L := prod_pos (fun m hm => by exact_mod_cast hs m hm)
  obtain ⟨m, hm, hmod⟩ := hnat ((x - z) % L).toNat
  refine ⟨m, hm, ?_⟩
  have ht : (((x - z) % L).toNat : ℤ) = (x - z) % L :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hLpos.ne')
  rw [ht] at hmod
  have hmL : (m : ℤ) ∣ L := dvd_prod_of_mem _ hm
  have hx : x ≡ z + (x - z) % L [ZMOD m] := by
    have h2 := ((Int.mod_modEq (x - z) L).of_dvd hmL).add_left z
    rw [show z + (x - z) = x by ring] at h2
    exact h2.symm
  exact hx.trans hmod

/-- **Simpson's bound.** In an irreducible covering set `M`, every modulus `n ∈ M` satisfies
`n ≤ 2 ^ (|M| - 1)`. Same statement as in `Challenge.lean` and in formal-conjectures. -/
theorem erdos_1189.variants.simpson (M : Finset ℕ) (hM : IsIrreducibleCoveringSet M) :
    ∀ n ∈ M, n ≤ 2 ^ (M.card - 1) := by
  classical
  intro n hn
  obtain ⟨⟨hpos, a, ha⟩, hirr⟩ := hM
  have hsub : M.erase n ⊂ M := erase_ssubset hn
  have hcard : (M.erase n).card = M.card - 1 := card_erase_of_mem hn
  -- `M.erase n` is not a covering set: some `z₀` is covered only by the congruence of `n`
  have hnot : ¬ ∀ z : ℤ, ∃ m ∈ M.erase n, z ≡ a m [ZMOD m] := by
    intro hall
    exact hirr _ hsub ⟨fun m hm => hpos m (mem_of_mem_erase hm), a, hall⟩
  push Not at hnot
  obtain ⟨z₀, hz₀⟩ := hnot
  have hz₀n : z₀ ≡ a n [ZMOD n] := by
    obtain ⟨m, hm, hmod⟩ := ha z₀
    by_cases hmn : m = n
    · rw [hmn] at hmod; exact hmod
    · exact absurd hmod (hz₀ m (mem_erase.2 ⟨hmn, hm⟩))
  by_contra hlt
  push Not at hlt
  -- the `2 ^ (|M| - 1)` integers after `z₀` are covered by `M.erase n`
  have hblock : ∀ t : ℕ, t < 2 ^ (M.erase n).card →
      ∃ m ∈ M.erase n, (z₀ + 1) + t ≡ a m [ZMOD m] := by
    intro t ht
    obtain ⟨m, hm, hmod⟩ := ha (z₀ + 1 + t)
    by_cases hmn : m = n
    · exfalso
      rw [hmn] at hmod
      have h1 : z₀ + 1 + t ≡ z₀ [ZMOD n] := hmod.trans hz₀n.symm
      have h2 : (n : ℤ) ∣ ((t + 1 : ℕ) : ℤ) := by
        have := Int.modEq_iff_dvd.1 h1.symm
        rwa [show z₀ + 1 + (t : ℤ) - z₀ = ((t + 1 : ℕ) : ℤ) by push_cast; ring] at this
      have h4 : n ≤ t + 1 := Nat.le_of_dvd (Nat.succ_pos t) (Int.natCast_dvd_natCast.1 h2)
      rw [hcard] at ht
      exact absurd hlt (not_lt.2 (h4.trans (Nat.succ_le_of_lt ht)))
    · exact ⟨m, mem_erase.2 ⟨hmn, hm⟩, hmod⟩
  obtain ⟨m, hm, hmod⟩ := cover_all_of_cover_block (M.erase n)
    (fun m hm => lt_trans zero_lt_one (hpos m (mem_of_mem_erase hm))) a (z₀ + 1) hblock z₀
  exact hz₀ m hm hmod

end Erdos1189
