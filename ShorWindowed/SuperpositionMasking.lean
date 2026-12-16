/-
Copyright 2026 Saurabh Kumar.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import ShorWindowed.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Exact Finite-Field Elliptic Curve Superposition Masking

Machine-checked proofs of Theorems 8 and 9:
- Theorem 8 (`short_weierstrass_and_sextic_twist_masking_proof`): formalizes the algebraic core of
  general short Weierstrass quadratic-residue masking (`arXiv:2612.13694` Theorem 2) and `j = 0`
  inversion-free sextic-twist masking (`arXiv:2612.13694` Theorem 3) with exact finite-field counts
  over arbitrary finite fields `K`, plus concrete `secp256k1` arithmetic checks.
- Theorem 9 (`quartic_twist_jacobi_masking_j1728_proof`): inversion-free quartic-twist
  superposition masking for `j = 1728` curves `v² = u³ + a u` via the classical Jacobi-quartic
  birational bijection onto `Y² = X⁴ - a/4` (Washington §2.5.3; cf. Billet–Joye 2003), omitting
  only `𝒪` and `(0, 0)` with exact acceptance count
  `gcd(4, |K| - 1) · |acc| = (|K| - 1) · |E_aff \ {(0, 0)}|`.
-/

namespace ShorWindowed

section PowerImageCard

/-- In any finite field `K`, for every `d ≥ 1`, the set of `d`-th powers in `Kˣ` satisfies
`gcd(d, |K| - 1) · |(Kˣ)^d| = |K| - 1`. -/
private lemma card_pow_image_units
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] {d : ℕ} (hd : 0 < d) :
    Nat.gcd d (Fintype.card K - 1) *
      (Finset.univ.image (fun u : Kˣ => ((u : K) ^ d))).card = Fintype.card K - 1 := by
  classical
  let f : Kˣ →* Kˣ := powMonoidHom d
  have hm_eq : Fintype.card Kˣ = Fintype.card K - 1 := by
    simpa using Fintype.card_units (α := K)
  set m := Fintype.card Kˣ
  have hm_pos : 0 < m := Fintype.card_pos
  have himg_eq : (Finset.univ.image (fun u : Kˣ => ((u : K) ^ d))).card =
      Fintype.card f.range := by
    have h1 : (Finset.univ.image (fun u : Kˣ => ((u : K) ^ d))).card =
        (Finset.univ.image f).card := by
      have : Finset.univ.image (fun u : Kˣ => ((u : K) ^ d)) =
          (Finset.univ.image f).image (fun u : Kˣ => (u : K)) := by
        ext x; simp [f, powMonoidHom]
      rw [this, Finset.card_image_of_injective _ Units.val_injective]
    rw [h1]
    have h2 : Fintype.card f.range = (Finset.univ.image f).card := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x _
        rcases x.2 with ⟨u, hu⟩
        exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
        exact ⟨⟨f u, ⟨u, rfl⟩⟩, Finset.mem_univ _, rfl⟩
    exact h2.symm
  rw [← hm_eq, himg_eq]
  have hlag : Fintype.card f.range * Fintype.card f.ker = Fintype.card Kˣ := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    have hqcard : Fintype.card (Kˣ ⧸ f.ker) = Fintype.card f.range :=
      Fintype.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
    rw [hqcard] at h
    exact h.symm
  -- Compute `Fintype.card f.ker = Nat.gcd d m` using cyclicity of `Kˣ`.
  have hker : Fintype.card f.ker = Nat.gcd d m := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hord : orderOf g = m := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
    set g0 := Nat.gcd d m
    have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_left m hd
    set q := m / g0
    have hqg0 : q * g0 = m := Nat.div_mul_cancel (Nat.gcd_dvd_right d m)
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | hp
      · rw [h0, zero_mul] at hqg0; omega
      · exact hp
    have hd_cop : Nat.Coprime (d / g0) q := by
      simpa [g0, q] using Nat.coprime_div_gcd_div_gcd hg0_pos
    have hdiv_iff : ∀ i : ℕ, m ∣ i * d ↔ q ∣ i := by
      intro i
      have hd_eq : d = (d / g0) * g0 := (Nat.div_mul_cancel (Nat.gcd_dvd_left d m)).symm
      rw [← hqg0, hd_eq, ← mul_assoc, mul_dvd_mul_iff_right (ne_of_gt hg0_pos)]
      constructor
      · intro h
        rw [mul_comm] at h
        exact hd_cop.symm.dvd_of_dvd_mul_left h
      · intro h; exact dvd_mul_of_dvd_left h _
    -- Explicit bijection `Fin g0 ≃ f.ker` sending `j ↦ g ^ (j * q)`.
    let e : Fin g0 ≃ f.ker :=
      { toFun := fun j =>
          ⟨g ^ (j.val * q), by
            change (g ^ (j.val * q)) ^ d = 1
            rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord, hdiv_iff]
            exact dvd_mul_left q j.val⟩
        invFun := fun x =>
          have hmem : x.1 ∈ Subgroup.zpowers g := hg x.1
          have hex : ∃ i : ℕ, i < m ∧ g ^ i = x.1 := by
            obtain ⟨k, hk⟩ := hmem
            refine ⟨(k % (m : ℤ)).toNat, ?_, ?_⟩
            · have hpos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
              have hnn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (ne_of_gt hpos)
              have hlt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hpos
              omega
            · have hpos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
              have hnn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (ne_of_gt hpos)
              have hmod : (g : Kˣ) ^ (k % (m : ℤ)) = g ^ k := by
                rw [← hord]; exact zpow_mod_orderOf g k
              dsimp only at hk
              rw [← hk, ← hmod, ← zpow_natCast, Int.toNat_of_nonneg hnn]
          let i := Classical.choose hex
          have hi : i < m ∧ g ^ i = x.1 := Classical.choose_spec hex
          ⟨i / q, Nat.div_lt_of_lt_mul (hqg0.symm ▸ hi.1)⟩
        left_inv := fun j => by
          apply Fin.ext
          dsimp only
          generalize_proofs hex
          have hi := Classical.choose_spec hex
          set i := Classical.choose hex
          have hpow : g ^ i = g ^ (j.val * q) := hi.2
          have hjq_lt : j.val * q < m := by
            rw [← hqg0, mul_comm q g0]
            exact Nat.mul_lt_mul_of_pos_right j.isLt hq_pos
          have heq : i = j.val * q := by
            have hmod : i ≡ j.val * q [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hpow
            rw [hord] at hmod
            change i % m = (j.val * q) % m at hmod
            rwa [Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt hjq_lt] at hmod
          rw [heq, Nat.mul_div_cancel _ hq_pos]
        right_inv := fun x => by
          apply Subtype.ext
          dsimp only
          generalize_proofs hex
          have hi := Classical.choose_spec hex
          set i := Classical.choose hex
          have hxker : (g ^ i) ^ d = 1 := by
            rw [hi.2]; exact x.2
          have hqi : q ∣ i := by
            rw [← hdiv_iff, ← hord, orderOf_dvd_iff_pow_eq_one, pow_mul]
            exact hxker
          rw [Nat.div_mul_cancel hqi, hi.2] }
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin g0)
  rw [← hker, mul_comm]
  exact hlag

private lemma gcd_two_card_sub_one
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] (h2 : (2 : K) ≠ 0) :
    Nat.gcd 2 (Fintype.card K - 1) = 2 := by
  have hneg : (-1 : Kˣ) ≠ 1 := by
    intro h
    have hv : (-1 : K) = 1 := congrArg Units.val h
    have : (2 : K) = 0 := by
      calc (2 : K) = 1 + 1 := by ring
        _ = 1 + (-1) := by rw [hv]
        _ = 0 := by ring
    exact h2 this
  have hsq : (-1 : Kˣ) ^ 2 = 1 := by ext; simp
  have hord : orderOf (-1 : Kˣ) = 2 := orderOf_eq_prime hsq hneg
  have hdvd : 2 ∣ Fintype.card K - 1 := by
    have hcu : Fintype.card Kˣ = Fintype.card K - 1 := by
      simpa using Fintype.card_units (α := K)
    rw [← hcu, ← hord]
    exact orderOf_dvd_card
  exact Nat.gcd_eq_left hdvd

end PowerImageCard

section MaskingTheorems

/-- Generic fiberwise counting lemma for finite superposition masking protocols. -/
private lemma card_filter_fiberwise_const
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (m : α → β) (T : Finset β) (E : Finset α)
    (hfib : ∀ t ∈ T, (Finset.univ.filter (fun p => m p = t)).card = E.card) :
    (Finset.univ.filter (fun p => m p ∈ T)).card = T.card * E.card := by
  have hpart :
      (Finset.univ.filter (fun p => m p ∈ T)).card =
      ∑ t ∈ T, (Finset.univ.filter (fun p => m p ∈ T ∧ m p = t)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := m) (t := T)]
    · apply Finset.sum_congr rfl
      intro t _
      congr 1
      ext p
      simp [and_comm]
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
  rw [hpart]
  have hsum :
      ∑ t ∈ T, (Finset.univ.filter (fun p => m p ∈ T ∧ m p = t)).card =
      ∑ t ∈ T, E.card := by
    apply Finset.sum_congr rfl
    intro t ht
    have hfilt :
        Finset.univ.filter (fun p => m p ∈ T ∧ m p = t) =
        Finset.univ.filter (fun p => m p = t) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ ht, h⟩⟩
    rw [hfilt, hfib t ht]
  rw [hsum, Finset.sum_const, smul_eq_mul]

private lemma card_bij_of_bijOn {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (A B : Finset α) (h : Set.BijOn f (A : Set α) (B : Set α)) :
    A.card = B.card := by
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx; exact h.mapsTo hx
  · intro x₁ hx₁ x₂ hx₂ heq; exact h.injOn hx₁ hx₂ heq
  · intro y hy
    rcases h.surjOn hy with ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

public theorem short_weierstrass_and_sextic_twist_masking_proof :
    (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], (2 : K) ≠ 0 → ∀ a b : K,
      let E_nz := (weierstrassAff a b).filter (fun p : K × K => p.2 ≠ 0)
      let acc := Finset.univ.filter (fun p : K × K =>
        p.2 ≠ 0 ∧ ∃ α : K, α ≠ 0 ∧ α ^ 2 = (p.1 ^ 3 + a * p.1 + b) * (p.2 ^ 2)⁻¹)
      (∀ α : K, α ≠ 0 →
        Set.BijOn (fun p : K × K => (p.1, α * p.2))
          {p : K × K | p.2 ≠ 0 ∧ (p.1 ^ 3 + a * p.1 + b) * (p.2 ^ 2)⁻¹ = α ^ 2} (E_nz : Set (K × K))) ∧
      2 * acc.card = (Fintype.card K - 1) * E_nz.card) ∧
    (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : K), b ≠ 0 →
      let acc := Finset.univ.filter (fun p : K × K =>
        ∃ s : K, s ≠ 0 ∧ s ^ 6 * (p.2 ^ 2 - p.1 ^ 3) = b)
      (∀ s : K, s ≠ 0 →
        Set.BijOn (fun p : K × K => (s ^ 2 * p.1, s ^ 3 * p.2))
          {p : K × K | s ^ 6 * (p.2 ^ 2 - p.1 ^ 3) = b} (weierstrassAff 0 b : Set (K × K))) ∧
      Nat.gcd 6 (Fintype.card K - 1) * acc.card =
        (Fintype.card K - 1) * (weierstrassAff 0 b).card) ∧
    secp256k1_p % 6 = 1 ∧ 7 % secp256k1_p ≠ 0 ∧
    secp256k1_Gy ^ 2 % secp256k1_p = (secp256k1_Gx ^ 3 + 7) % secp256k1_p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: General Short Weierstrass quadratic-residue masking (Theorem 2)
    intro K _ _ _ h2 a b
    dsimp only
    set E_nz := (weierstrassAff a b).filter (fun p : K × K => p.2 ≠ 0)
    set acc := Finset.univ.filter (fun p : K × K =>
      p.2 ≠ 0 ∧ ∃ α : K, α ≠ 0 ∧ α ^ 2 = (p.1 ^ 3 + a * p.1 + b) * (p.2 ^ 2)⁻¹)
    have hbij : ∀ α : K, α ≠ 0 →
        Set.BijOn (fun p : K × K => (p.1, α * p.2))
          {p : K × K | p.2 ≠ 0 ∧ (p.1 ^ 3 + a * p.1 + b) * (p.2 ^ 2)⁻¹ = α ^ 2}
          (E_nz : Set (K × K)) := by
      intro α hα
      refine ⟨?_, ?_, ?_⟩
      · intro p ⟨hy, heq⟩
        simp only [Finset.mem_coe, E_nz, weierstrassAff, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, mul_ne_zero hα hy⟩
        have hy2 : p.2 ^ 2 ≠ 0 := pow_ne_zero 2 hy
        have hmul : (p.1 ^ 3 + a * p.1 + b) * (p.2 ^ 2)⁻¹ * p.2 ^ 2 = α ^ 2 * p.2 ^ 2 :=
          congrArg (· * p.2 ^ 2) heq
        rw [inv_mul_cancel_right₀ hy2] at hmul
        calc (α * p.2) ^ 2 = α ^ 2 * p.2 ^ 2 := by ring
          _ = p.1 ^ 3 + a * p.1 + b := hmul.symm
      · intro p₁ _ p₂ _ heq
        have ⟨hx, hy⟩ := Prod.mk.inj heq
        exact Prod.ext hx (mul_left_cancel₀ hα hy)
      · intro q hq
        simp only [Finset.mem_coe, E_nz, weierstrassAff, Finset.mem_filter, Finset.mem_univ,
          true_and] at hq
        refine ⟨(q.1, α⁻¹ * q.2), ?_, ?_⟩
        · refine ⟨mul_ne_zero (inv_ne_zero hα) hq.2, ?_⟩
          have hq2 : q.2 ^ 2 ≠ 0 := pow_ne_zero 2 hq.2
          rw [← hq.1]
          field_simp [hα, hq.2]
        · ext
          · rfl
          · dsimp; rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    refine ⟨hbij, ?_⟩
    set T := Finset.univ.image (fun u : Kˣ => (u : K) ^ 2)
    let m : K × K → K := fun p => if p.2 = 0 then 0 else (p.1 ^ 3 + a * p.1 + b) * (p.2 ^ 2)⁻¹
    have hacc_eq : acc = Finset.univ.filter (fun p : K × K => m p ∈ T) := by
      ext p
      simp only [acc, m, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hy, α, hα, hαeq⟩
        simp only [hy, ↓reduceIte]
        exact ⟨Units.mk0 α hα, hαeq⟩
      · rintro ⟨u, hu⟩
        by_cases hy : p.2 = 0
        · simp only [hy, ↓reduceIte] at hu
          exact absurd hu (pow_ne_zero 2 u.ne_zero)
        · simp only [hy, ↓reduceIte] at hu
          exact ⟨hy, (u : K), u.ne_zero, hu⟩
    have hfib : ∀ t ∈ T, (Finset.univ.filter (fun p : K × K => m p = t)).card = E_nz.card := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨u, _, rfl⟩
      have hset :
          ((Finset.univ.filter (fun p : K × K => m p = (u : K) ^ 2) : Finset (K × K)) : Set (K × K)) =
          {p : K × K | p.2 ≠ 0 ∧ (p.1 ^ 3 + a * p.1 + b) * (p.2 ^ 2)⁻¹ = (u : K) ^ 2} := by
        ext p
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, m]
        constructor
        · intro hm
          by_cases hy : p.2 = 0
          · simp only [hy, ↓reduceIte] at hm
            exact absurd hm.symm (pow_ne_zero 2 u.ne_zero)
          · simp only [hy, ↓reduceIte] at hm; exact ⟨hy, hm⟩
        · rintro ⟨hy, hm⟩; simp only [hy, ↓reduceIte]; exact hm
      have hb := hbij (u : K) u.ne_zero
      rw [← hset] at hb
      exact card_bij_of_bijOn _ _ _ hb
    rw [hacc_eq, card_filter_fiberwise_const m T E_nz hfib, ← mul_assoc]
    have hT := card_pow_image_units K (d := 2) (by omega)
    rw [gcd_two_card_sub_one K h2] at hT
    rw [hT]
  · -- Part 2: j = 0 inversion-free sextic-twist masking (Theorem 3, all finite fields)
    intro K _ _ _ b hb
    dsimp only
    set acc := Finset.univ.filter (fun p : K × K =>
      ∃ s : K, s ≠ 0 ∧ s ^ 6 * (p.2 ^ 2 - p.1 ^ 3) = b)
    have hbij : ∀ s : K, s ≠ 0 →
        Set.BijOn (fun p : K × K => (s ^ 2 * p.1, s ^ 3 * p.2))
          {p : K × K | s ^ 6 * (p.2 ^ 2 - p.1 ^ 3) = b} (weierstrassAff 0 b : Set (K × K)) := by
      intro s hs
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [Set.mem_ofPred_eq] at hp
        simp only [Finset.mem_coe, weierstrassAff, Finset.mem_filter, Finset.mem_univ, true_and,
          zero_mul, add_zero]
        have : (s ^ 3 * p.2) ^ 2 - (s ^ 2 * p.1) ^ 3 = b := by
          calc (s ^ 3 * p.2) ^ 2 - (s ^ 2 * p.1) ^ 3 = s ^ 6 * (p.2 ^ 2 - p.1 ^ 3) := by ring
            _ = b := hp
        exact eq_add_of_sub_eq' this
      · intro p₁ _ p₂ _ heq
        have hx : s ^ 2 * p₁.1 = s ^ 2 * p₂.1 := congrArg Prod.fst heq
        have hy : s ^ 3 * p₁.2 = s ^ 3 * p₂.2 := congrArg Prod.snd heq
        exact Prod.ext (mul_left_cancel₀ (pow_ne_zero 2 hs) hx)
          (mul_left_cancel₀ (pow_ne_zero 3 hs) hy)
      · intro q hq
        simp only [Finset.mem_coe, weierstrassAff, Finset.mem_filter, Finset.mem_univ, true_and,
          zero_mul, add_zero] at hq
        refine ⟨((s ^ 2)⁻¹ * q.1, (s ^ 3)⁻¹ * q.2), ?_, ?_⟩
        · change s ^ 6 * (((s ^ 3)⁻¹ * q.2) ^ 2 - ((s ^ 2)⁻¹ * q.1) ^ 3) = b
          have hsub : q.2 ^ 2 - q.1 ^ 3 = b := sub_eq_of_eq_add' hq
          rw [← hsub]
          field_simp [hs]
        · ext
          · dsimp; rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs), one_mul]
          · dsimp; rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hs), one_mul]
    refine ⟨hbij, ?_⟩
    set S6 := Finset.univ.image (fun u : Kˣ => (u : K) ^ 6)
    set T := S6.image (fun z : K => b * z⁻¹)
    have hT_card : T.card = S6.card := by
      apply Finset.card_image_of_injective
      intro x y hxy
      have := mul_left_cancel₀ hb hxy
      exact inv_injective this
    let m : K × K → K := fun p => p.2 ^ 2 - p.1 ^ 3
    have hacc_eq : acc = Finset.univ.filter (fun p : K × K => m p ∈ T) := by
      ext p
      simp only [acc, m, T, S6, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨s, hs, hseq⟩
        refine ⟨s ^ 6, ⟨Units.mk0 s hs, rfl⟩, ?_⟩
        rw [← hseq]
        field_simp [hs]
      · rintro ⟨z, ⟨u, rfl⟩, hz⟩
        refine ⟨(u : K), u.ne_zero, ?_⟩
        rw [← hz]
        field_simp [u.ne_zero]
    have hfib : ∀ t ∈ T, (Finset.univ.filter (fun p : K × K => m p = t)).card =
        (weierstrassAff 0 b).card := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
      have hset :
          ((Finset.univ.filter (fun p : K × K => m p = b * ((u : K) ^ 6)⁻¹) :
            Finset (K × K)) : Set (K × K)) =
          {p : K × K | (u : K) ^ 6 * (p.2 ^ 2 - p.1 ^ 3) = b} := by
        ext p
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, m]
        have hu6 : (u : K) ^ 6 ≠ 0 := pow_ne_zero 6 u.ne_zero
        constructor
        · intro h; rw [h]; field_simp [hu6]
        · intro h; rw [← h]; field_simp [hu6]
      have hb' := hbij (u : K) u.ne_zero
      rw [← hset] at hb'
      exact card_bij_of_bijOn _ _ _ hb'
    rw [hacc_eq, card_filter_fiberwise_const m T (weierstrassAff 0 b) hfib, hT_card, ← mul_assoc,
      card_pow_image_units K (d := 6) (by omega)]
  · unfold secp256k1_p; norm_num
  · unfold secp256k1_p; norm_num
  · unfold secp256k1_p secp256k1_Gx secp256k1_Gy; norm_num

public theorem quartic_twist_jacobi_masking_j1728_proof
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (h2 : (2 : K) ≠ 0) (a : K) (ha : a ≠ 0) :
    let c : K := -a / 4; let E_nz : Finset (K × K) := (weierstrassAff a 0).erase (0, 0)
    let acc := Finset.univ.filter (fun p : K × K =>
      ∃ s : K, s ≠ 0 ∧ s ^ 4 * (p.2 ^ 2 - p.1 ^ 4) = c)
    Set.BijOn (fun p : K × K => (2 * (p.2 + p.1 ^ 2), 4 * p.1 * (p.2 + p.1 ^ 2)))
      (jacobiQuarticAff c : Set (K × K)) (E_nz : Set (K × K)) ∧
    (∀ s : K, s ≠ 0 →
      Set.BijOn
        (fun p : K × K => (2 * s ^ 2 * (p.2 + p.1 ^ 2), 4 * s ^ 3 * p.1 * (p.2 + p.1 ^ 2)))
        {p : K × K | s ^ 4 * (p.2 ^ 2 - p.1 ^ 4) = c} (E_nz : Set (K × K))) ∧
    Nat.gcd 4 (Fintype.card K - 1) * acc.card = (Fintype.card K - 1) * E_nz.card := by
  dsimp only
  set c : K := -a / 4
  set E_nz : Finset (K × K) := (weierstrassAff a 0).erase (0, 0)
  set acc := Finset.univ.filter (fun p : K × K =>
    ∃ s : K, s ≠ 0 ∧ s ^ 4 * (p.2 ^ 2 - p.1 ^ 4) = c)
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) h4
  have h4c : 4 * c = -a := by
    simp only [c]; field_simp [h4]
  -- Part 1: Inversion-free birational bijection `jacobiQuarticAff c ≃ E_nz`
  have hbirat :
      Set.BijOn (fun p : K × K => (2 * (p.2 + p.1 ^ 2), 4 * p.1 * (p.2 + p.1 ^ 2)))
        (jacobiQuarticAff c : Set (K × K)) (E_nz : Set (K × K)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_coe, jacobiQuarticAff, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hsum_ne : p.2 + p.1 ^ 2 ≠ 0 := by
        intro hzero
        have hy : p.2 = -p.1 ^ 2 := eq_neg_of_add_eq_zero_left hzero
        have : c = 0 := by
          calc c = p.2 ^ 2 - p.1 ^ 4 := by linear_combination -hp
            _ = (-p.1 ^ 2) ^ 2 - p.1 ^ 4 := by rw [hy]
            _ = 0 := by ring
        exact hc this
      simp only [Finset.mem_coe, E_nz, Finset.mem_erase, weierstrassAff, Finset.mem_filter,
        Finset.mem_univ, true_and, add_zero]
      refine ⟨?_, ?_⟩
      · intro h0
        have hu0 : 2 * (p.2 + p.1 ^ 2) = 0 := congrArg Prod.fst h0
        exact mul_ne_zero h2 hsum_ne hu0
      · linear_combination -8 * (p.2 + p.1 ^ 2) * hp - 2 * (p.2 + p.1 ^ 2) * h4c
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, jacobiQuarticAff, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hu : 2 * (p₁.2 + p₁.1 ^ 2) = 2 * (p₂.2 + p₂.1 ^ 2) := congrArg Prod.fst heq
      have hv : 4 * p₁.1 * (p₁.2 + p₁.1 ^ 2) = 4 * p₂.1 * (p₂.2 + p₂.1 ^ 2) := congrArg Prod.snd heq
      have hsum : p₁.2 + p₁.1 ^ 2 = p₂.2 + p₂.1 ^ 2 := mul_left_cancel₀ h2 hu
      have hsum_ne : p₁.2 + p₁.1 ^ 2 ≠ 0 := by
        intro hzero
        exact hc (by linear_combination -hp₁ + (p₁.2 - p₁.1 ^ 2) * hzero)
      have hx : p₁.1 = p₂.1 := by
        rw [← hsum] at hv
        have h1 : (4 * (p₁.2 + p₁.1 ^ 2)) * p₁.1 = (4 * (p₁.2 + p₁.1 ^ 2)) * p₂.1 := by
          linear_combination hv
        exact mul_left_cancel₀ (mul_ne_zero h4 hsum_ne) h1
      have hy : p₁.2 = p₂.2 := by rw [hx] at hsum; exact add_right_cancel hsum
      exact Prod.ext hx hy
    · intro q hq
      simp only [Finset.mem_coe, E_nz, Finset.mem_erase, weierstrassAff, Finset.mem_filter,
        Finset.mem_univ, true_and, add_zero] at hq
      rcases hq with ⟨hq_ne, hq_eq⟩
      have hu_ne : q.1 ≠ 0 := by
        intro hu0
        have hv0 : q.2 = 0 := by
          have : q.2 ^ 2 = 0 := by rw [hq_eq, hu0]; ring
          exact sq_eq_zero_iff.mp this
        exact hq_ne (Prod.ext hu0 hv0)
      let X : K := q.2 / (2 * q.1)
      let Y : K := q.1 / 2 - X ^ 2
      refine ⟨(X, Y), ?_, ?_⟩
      · simp only [Finset.mem_coe, jacobiQuarticAff, Finset.mem_filter, Finset.mem_univ, true_and]
        have hYX : Y + X ^ 2 = q.1 / 2 := sub_add_cancel _ _
        have hdiff : Y ^ 2 - X ^ 4 = c := by
          calc Y ^ 2 - X ^ 4 = (q.1 / 2 - X ^ 2) ^ 2 - X ^ 4 := rfl
            _ = q.1 ^ 2 / 4 - q.1 * X ^ 2 := by field_simp [h2, h4]; ring
            _ = q.1 ^ 2 / 4 - q.1 * (q.2 / (2 * q.1)) ^ 2 := rfl
            _ = (q.1 ^ 3 - q.2 ^ 2) / (4 * q.1) := by field_simp [h2, h4, hu_ne]; ring
            _ = (q.1 ^ 3 - (q.1 ^ 3 + a * q.1)) / (4 * q.1) := by rw [hq_eq]
            _ = -a / 4 := by field_simp [h4, hu_ne]; ring
            _ = c := rfl
        exact eq_add_of_sub_eq' hdiff
      · ext
        · dsimp [X, Y]; field_simp [h2]; ring
        · dsimp [X, Y]; field_simp [h2, h4, hu_ne]; ring
  -- Part 2: Quartic-twist scaling composed with `hbirat`
  have htwist : ∀ s : K, s ≠ 0 →
      Set.BijOn
        (fun p : K × K => (2 * s ^ 2 * (p.2 + p.1 ^ 2), 4 * s ^ 3 * p.1 * (p.2 + p.1 ^ 2)))
        {p : K × K | s ^ 4 * (p.2 ^ 2 - p.1 ^ 4) = c} (E_nz : Set (K × K)) := by
    intro s hs
    have hscale :
        Set.BijOn (fun p : K × K => (s * p.1, s ^ 2 * p.2))
          {p : K × K | s ^ 4 * (p.2 ^ 2 - p.1 ^ 4) = c} (jacobiQuarticAff c : Set (K × K)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [Set.mem_ofPred_eq] at hp
        simp only [Finset.mem_coe, jacobiQuarticAff, Finset.mem_filter, Finset.mem_univ, true_and]
        linear_combination hp
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (mul_left_cancel₀ hs (congrArg Prod.fst heq))
          (mul_left_cancel₀ (pow_ne_zero 2 hs) (congrArg Prod.snd heq))
      · intro q hq
        simp only [Finset.mem_coe, jacobiQuarticAff, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(s⁻¹ * q.1, (s ^ 2)⁻¹ * q.2), ?_, ?_⟩
        · change s ^ 4 * (((s ^ 2)⁻¹ * q.2) ^ 2 - (s⁻¹ * q.1) ^ 4) = c
          have hsub : q.2 ^ 2 - q.1 ^ 4 = c := sub_eq_of_eq_add' hq
          rw [← hsub]; field_simp [hs]
        · ext
          · dsimp; rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
          · dsimp; rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs), one_mul]
    have hcomp := hbirat.comp hscale
    convert hcomp using 1
    funext p
    ext <;> dsimp <;> ring
  refine ⟨hbirat, htwist, ?_⟩
  -- Part 3: Exact acceptance count via `card_pow_image_units` with `d = 4`
  set S4 := Finset.univ.image (fun u : Kˣ => (u : K) ^ 4)
  set T := S4.image (fun z : K => c * z⁻¹)
  have hT_card : T.card = S4.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact inv_injective (mul_left_cancel₀ hc hxy)
  let m : K × K → K := fun p => p.2 ^ 2 - p.1 ^ 4
  have hacc_eq : acc = Finset.univ.filter (fun p : K × K => m p ∈ T) := by
    ext p
    simp only [acc, m, T, S4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, hseq⟩
      refine ⟨s ^ 4, ⟨Units.mk0 s hs, rfl⟩, ?_⟩
      rw [← hseq]; field_simp [hs]
    · rintro ⟨z, ⟨u, rfl⟩, hz⟩
      refine ⟨(u : K), u.ne_zero, ?_⟩
      rw [← hz]; field_simp [u.ne_zero]
  have hfib : ∀ t ∈ T, (Finset.univ.filter (fun p : K × K => m p = t)).card = E_nz.card := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
    have hset :
        ((Finset.univ.filter (fun p : K × K => m p = c * ((u : K) ^ 4)⁻¹) :
          Finset (K × K)) : Set (K × K)) =
        {p : K × K | (u : K) ^ 4 * (p.2 ^ 2 - p.1 ^ 4) = c} := by
      ext p
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, m]
      have hu4 : (u : K) ^ 4 ≠ 0 := pow_ne_zero 4 u.ne_zero
      constructor
      · intro h; rw [h]; field_simp [hu4]
      · intro h; rw [← h]; field_simp [hu4]
    have hb' := htwist (u : K) u.ne_zero
    rw [← hset] at hb'
    exact card_bij_of_bijOn _ _ _ hb'
  rw [hacc_eq, card_filter_fiberwise_const m T E_nz hfib, hT_card, ← mul_assoc,
    card_pow_image_units K (d := 4) (by omega)]

end MaskingTheorems

end ShorWindowed
