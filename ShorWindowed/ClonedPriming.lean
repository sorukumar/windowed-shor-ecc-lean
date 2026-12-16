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
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Cloned Priming Equivalence and Exact Pure-State Trace-Distance Propagation

Machine-checked proofs of Theorems 7 and 10:
- Theorem 7 (`cloned_priming_abelian_equivalence_proof`): top-down tree cloning maps
  `|0⟩_0 ⊗ |Φ_G⟩^{⊗(n-1)}` to the zero-sum hyperplane state `|ℋ_n⟩` for any finite abelian
  group `G` and any top-down spanning tree, and induces the exact identical reduced density
  matrix on any control register under arbitrary distributed controlled group additions.
- Theorem 10 (`subset_state_trace_distance_propagation_proof`): exact single-copy and
  multi-copy pure-state trace distance under permutation unitaries, Bernoulli `√(n-1)`
  and linear `n-1` bounds, and the `< 2⁻¹²⁶` state-preparation bound for 13-machine
  `secp256k1` (assuming `|E(F_p)| = secp256k1_r`; incomplete subtraction edge cases are not modeled).
-/

namespace ShorWindowed

section ClonedPriming

private lemma treeCloneAux_initPrimingState
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n : ℕ} (hn : 0 < n) (parent : Fin (n - 1) → Fin n)
    (htree : ∀ k : Fin (n - 1), (parent k).val ≤ k.val) :
    ∀ k : ℕ, k ≤ n - 1 → ∀ z : Fin n → G,
      treeCloneAux parent k (initPrimingState G n hn) z =
        if ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k), z i = 0 then
          (((1 / Real.sqrt (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ)
        else 0 := by
  intro k
  induction k with
  | zero =>
    intro _ z
    have hfilt : Finset.univ.filter (fun i : Fin n => i.val ≤ 0) = {⟨0, hn⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton]
    rfl
  | succ k ih =>
    intro hk z
    have hk' : k < n - 1 := by omega
    have hk_le : k ≤ n - 1 := by omega
    simp only [treeCloneAux, hk', ↓reduceDIte, applySubStep]
    rw [ih hk_le]
    set p : Fin n := parent ⟨k, hk'⟩
    set c : Fin n := ⟨k + 1, by omega⟩
    have hp_le : p.val ≤ k := htree ⟨k, hk'⟩
    have hp_mem : p ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k) := by
      simp [hp_le]
    have hc_not_mem : c ∉ Finset.univ.filter (fun i : Fin n => i.val ≤ k) := by
      simp [c]
    have hfilt_succ :
        Finset.univ.filter (fun i : Fin n => i.val ≤ k + 1) =
          insert c (Finset.univ.filter (fun i : Fin n => i.val ≤ k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c]
      omega
    have hsum_eq :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k),
          Function.update z p (z p + z c) i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k + 1), z i := by
      rw [hfilt_succ, Finset.sum_insert hc_not_mem]
      rw [← Finset.add_sum_erase _ _ hp_mem, ← Finset.add_sum_erase _ z hp_mem]
      rw [Function.update_self]
      have hrest :
          ∑ x ∈ (Finset.univ.filter (fun i : Fin n => i.val ≤ k)).erase p,
            Function.update z p (z p + z c) x =
          ∑ x ∈ (Finset.univ.filter (fun i : Fin n => i.val ≤ k)).erase p, z x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
        rw [Function.update_of_ne hxp]
      rw [hrest]
      abel
    rw [hsum_eq]

private lemma treeClone_initPrimingState
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n : ℕ} (hn : 0 < n) (parent : Fin (n - 1) → Fin n)
    (htree : ∀ k : Fin (n - 1), (parent k).val ≤ k.val) :
    treeClone parent (initPrimingState G n hn) = hyperplaneState G n := by
  funext z
  unfold treeClone hyperplaneState
  rw [treeCloneAux_initPrimingState hn parent htree (n - 1) le_rfl z]
  have hfilt : Finset.univ.filter (fun i : Fin n => i.val ≤ n - 1) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [hfilt]

private lemma card_sum_eq_hyperplane
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n : ℕ} (hn : 0 < n) (s : G) :
    (Finset.univ.filter (fun z : Fin n → G => ∑ i : Fin n, z i = s)).card =
      Fintype.card G ^ (n - 1) := by
  let e : (Fin (n - 1) → G) ≃ {z : Fin n → G // ∑ i : Fin n, z i = s} :=
    { toFun := fun y =>
        ⟨fun i => if h : i.val = 0 then s - ∑ j : Fin (n - 1), y j else y ⟨i.val - 1, by omega⟩,
         by
           have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
           rw [← Finset.add_sum_erase _ _ h0]
           simp only [↓reduceDIte]
           have htail :
               ∑ x ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩,
                 (if h : x.val = 0 then s - ∑ j : Fin (n - 1), y j else y ⟨x.val - 1, by omega⟩) =
               ∑ j : Fin (n - 1), y j := by
             symm
             refine Finset.sum_nbij (fun j : Fin (n - 1) => (⟨j.val + 1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
             · intro j _; simp [Fin.ext_iff]
             · intro j₁ _ j₂ _ h
               have hv : j₁.val + 1 = j₂.val + 1 := congrArg Fin.val h
               exact Fin.ext (by omega)
             · intro x hx
               have hx0 : x.val ≠ 0 := by
                 intro hz; exact (Finset.mem_erase.mp hx).1 (Fin.ext hz)
               refine ⟨⟨x.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
               ext; dsimp; omega
             · intro j _; simp
           rw [htail, sub_add_cancel]⟩
      invFun := fun z j => z.1 ⟨j.val + 1, by omega⟩
      left_inv := fun y => by
        funext j
        simp
      right_inv := fun z => by
        ext i
        by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
          subst hi0
          simp only [↓reduceDIte]
          have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
          have hsum := z.2
          rw [← Finset.add_sum_erase _ _ h0] at hsum
          have htail :
              ∑ j : Fin (n - 1), z.1 ⟨j.val + 1, by omega⟩ =
              ∑ x ∈ Finset.univ.erase ⟨0, hn⟩, z.1 x := by
            refine Finset.sum_nbij (fun j => ⟨j.val + 1, by omega⟩) ?_ ?_ ?_ ?_
            · intro j _; simp [Fin.ext_iff]
            · intro j₁ _ j₂ _ h
              have hv : j₁.val + 1 = j₂.val + 1 := congrArg Fin.val h
              exact Fin.ext (by omega)
            · intro x hx
              have hx0 : x.val ≠ 0 := by
                intro hz; exact (Finset.mem_erase.mp hx).1 (Fin.ext hz)
              refine ⟨⟨x.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              ext; dsimp; omega
            · intro j _; rfl
          rw [htail]
          exact sub_eq_of_eq_add hsum.symm
        · simp only [hi, ↓reduceDIte]
          exact congrArg z.1 (Fin.ext (by dsimp; omega)) }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype] at hcard
  exact hcard.symm

public theorem cloned_priming_abelian_equivalence_proof
    {G C : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype C] [DecidableEq C]
    {n K : ℕ} (hn : 0 < n) (parent : Fin (n - 1) → Fin n)
    (htree : ∀ k : Fin (n - 1), (parent k).val ≤ k.val)
    (α : C → ℂ) (f : Fin K → C → G) (reg : Fin K → Fin n) :
    treeClone parent (initPrimingState G n hn) = hyperplaneState G n ∧
    reducedDensity
      (applyCtrlAdds f reg (fun c z => α c * treeClone parent (initPrimingState G n hn) z)) =
    reducedDensity (seqCtrlAdds f α) := by
  have hclone := treeClone_initPrimingState (G := G) hn parent htree
  refine ⟨hclone, ?_⟩
  rw [hclone]
  funext c₁ c₂
  unfold reducedDensity applyCtrlAdds hyperplaneState seqCtrlAdds
  have hsum_reg : ∀ c : C,
      ∑ i : Fin n, (∑ t : Fin K, if reg t = i then f t c else 0) = ∑ t : Fin K, f t c := by
    intro c
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp
  have hcond : ∀ (c : C) (z : Fin n → G),
      (∑ i : Fin n, (z i - ∑ t : Fin K, if reg t = i then f t c else 0) = 0) ↔
      ∑ i : Fin n, z i = ∑ t : Fin K, f t c := by
    intro c z
    rw [Finset.sum_sub_distrib, hsum_reg c, sub_eq_zero]
  have hcardG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hnorm_sq :
      ((((1 / Real.sqrt (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ) *
        starRingEnd ℂ (((1 / Real.sqrt (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ)) =
      (((1 / (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [← mul_pow, one_div, ← mul_inv, Real.mul_self_sqrt (le_of_lt hcardG_pos), one_div]
  have hrhs :
      ∑ g : G, (if g = ∑ t : Fin K, f t c₁ then α c₁ else 0) *
        starRingEnd ℂ (if g = ∑ t : Fin K, f t c₂ then α c₂ else 0) =
      if ∑ t : Fin K, f t c₁ = ∑ t : Fin K, f t c₂ then
        α c₁ * starRingEnd ℂ (α c₂)
      else 0 := by
    have hrew : ∀ g : G,
        (if g = ∑ t : Fin K, f t c₁ then α c₁ else 0) *
          starRingEnd ℂ (if g = ∑ t : Fin K, f t c₂ then α c₂ else 0) =
        if g = ∑ t : Fin K, f t c₁ then
          α c₁ * starRingEnd ℂ (if g = ∑ t : Fin K, f t c₂ then α c₂ else 0)
        else 0 := by
      intro g; split_ifs <;> simp
    simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> simp
  rw [hrhs]
  by_cases heq : ∑ t : Fin K, f t c₁ = ∑ t : Fin K, f t c₂
  · simp only [heq, ↓reduceIte]
    have hterm : ∀ z : Fin n → G,
        (α c₁ * if ∑ i : Fin n, (z i - ∑ t : Fin K, if reg t = i then f t c₁ else 0) = 0 then
          (((1 / Real.sqrt (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ) else 0) *
        starRingEnd ℂ (α c₂ *
          if ∑ i : Fin n, (z i - ∑ t : Fin K, if reg t = i then f t c₂ else 0) = 0 then
            (((1 / Real.sqrt (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ) else 0) =
        if ∑ i : Fin n, z i = ∑ t : Fin K, f t c₁ then
          α c₁ * starRingEnd ℂ (α c₂) * (((1 / (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ)
        else 0 := by
      intro z
      simp_rw [hcond, ← heq]
      split_ifs with hz
      · rw [map_mul]
        calc
          α c₁ * (((1 / Real.sqrt (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ) *
              (starRingEnd ℂ (α c₂) *
                starRingEnd ℂ (((1 / Real.sqrt (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ)) =
            (α c₁ * starRingEnd ℂ (α c₂)) *
              ((((1 / Real.sqrt (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ) *
                starRingEnd ℂ (((1 / Real.sqrt (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ)) := by ring
          _ = α c₁ * starRingEnd ℂ (α c₂) * (((1 / (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ) := by
            rw [hnorm_sq]
      · simp
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [card_sum_eq_hyperplane hn (∑ t : Fin K, f t c₁)]
    have hcancel :
        ((Fintype.card G ^ (n - 1) : ℕ) : ℂ) *
          (((1 / (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      norm_cast
      push_cast
      rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hcardG_pos))]
    calc
      ((Fintype.card G ^ (n - 1) : ℕ) : ℂ) *
          (α c₁ * starRingEnd ℂ (α c₂) * (((1 / (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ)) =
        (α c₁ * starRingEnd ℂ (α c₂)) *
          (((Fintype.card G ^ (n - 1) : ℕ) : ℂ) *
            (((1 / (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ)) := by ring
      _ = α c₁ * starRingEnd ℂ (α c₂) := by rw [hcancel, mul_one]
  · simp only [heq, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro z _
    simp_rw [hcond]
    by_cases hz : ∑ i : Fin n, z i = ∑ t : Fin K, f t c₁
    · simp [hz, heq]
    · simp [hz]

end ClonedPriming

section TraceDistance

private lemma inner_subsetUniformState
    {G : Type*} [Fintype G] [DecidableEq G] (S : Finset G) (hS : S.Nonempty) :
    ∑ g : G, starRingEnd ℂ (subsetUniformState S g) * subsetUniformState Finset.univ g =
      ((Real.sqrt ((S.card : ℝ) / (Fintype.card G : ℝ)) : ℝ) : ℂ) := by
  have hSc : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hGc : (0 : ℝ) < (Fintype.card G : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hS.card_pos (Finset.card_le_univ S))
  have hterm : ∀ g : G,
      starRingEnd ℂ (subsetUniformState S g) * subsetUniformState Finset.univ g =
      if g ∈ S then
        (((1 / Real.sqrt (S.card : ℝ)) * (1 / Real.sqrt (Fintype.card G : ℝ)) : ℝ) : ℂ)
      else 0 := by
    intro g
    unfold subsetUniformState
    by_cases hg : g ∈ S
    · simp [hg, Finset.card_univ]
    · simp [hg]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_div (le_of_lt hSc)]
  have hsqrtS : Real.sqrt (S.card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hSc)
  have hsqrtG : Real.sqrt (Fintype.card G : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hGc)
  field_simp [hsqrtS, hsqrtG]
  exact (Real.sq_sqrt (le_of_lt hSc)).symm

private lemma pureTraceDist_subsetUniformState
    {G : Type*} [Fintype G] [DecidableEq G] (S : Finset G) (hS : S.Nonempty) :
    pureTraceDist (subsetUniformState S) (subsetUniformState Finset.univ) =
      Real.sqrt (((Fintype.card G - S.card : ℕ) : ℝ) / (Fintype.card G : ℝ)) := by
  unfold pureTraceDist
  rw [inner_subsetUniformState S hS]
  have hSc : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hGc : (0 : ℝ) < (Fintype.card G : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hS.card_pos (Finset.card_le_univ S))
  have hle : S.card ≤ Fintype.card G := Finset.card_le_univ S
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg hSc (le_of_lt hGc))]
  congr 1
  rw [Nat.cast_sub hle, sub_div, div_self (ne_of_gt hGc)]

private lemma pureTraceDist_perm_eq
    {X : Type*} [Fintype X] (U : Equiv.Perm X) (ψ φ : X → ℂ) :
    pureTraceDist (fun z => ψ (U.symm z)) (fun z => φ (U.symm z)) = pureTraceDist ψ φ := by
  unfold pureTraceDist
  congr 4
  exact Equiv.sum_comp U.symm (fun x => starRingEnd ℂ (ψ x) * φ x)

private lemma inner_prod_initStates
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : S.Nonempty) {n : ℕ} (hn : 0 < n) :
    let initS : (Fin n → G) → ℂ := fun z =>
      if z ⟨0, hn⟩ = 0 then ∏ i : Fin (n - 1), subsetUniformState S (z ⟨i.val + 1, by omega⟩) else 0
    let initU : (Fin n → G) → ℂ := fun z =>
      if z ⟨0, hn⟩ = 0 then
        ∏ i : Fin (n - 1), subsetUniformState Finset.univ (z ⟨i.val + 1, by omega⟩) else 0
    ∑ z : Fin n → G, starRingEnd ℂ (initS z) * initU z =
      (((Real.sqrt ((S.card : ℝ) / (Fintype.card G : ℝ))) ^ (n - 1) : ℝ) : ℂ) := by
  intro initS initU
  let e : (Fin (n - 1) → G) ≃ {z : Fin n → G // z ⟨0, hn⟩ = 0} :=
    { toFun := fun y =>
        ⟨fun i => if h : i.val = 0 then 0 else y ⟨i.val - 1, by omega⟩, by simp⟩
      invFun := fun z j => z.1 ⟨j.val + 1, by omega⟩
      left_inv := fun y => by funext j; simp
      right_inv := fun z => by
        ext i
        by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
          subst hi0; simpa using z.2.symm
        · simp only [hi, ↓reduceDIte]
          exact congrArg z.1 (Fin.ext (by dsimp; omega)) }
  have h1 :
      ∑ z : Fin n → G, starRingEnd ℂ (initS z) * initU z =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → G => z ⟨0, hn⟩ = 0),
        (∏ i : Fin (n - 1),
          starRingEnd ℂ (subsetUniformState S (z ⟨i.val + 1, by omega⟩)) *
            subsetUniformState Finset.univ (z ⟨i.val + 1, by omega⟩)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    simp only [initS, initU]
    split_ifs with hz
    · rw [map_prod, ← Finset.prod_mul_distrib]
    · simp
  rw [h1]
  have h2 :
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → G => z ⟨0, hn⟩ = 0),
        (∏ i : Fin (n - 1),
          starRingEnd ℂ (subsetUniformState S (z ⟨i.val + 1, by omega⟩)) *
            subsetUniformState Finset.univ (z ⟨i.val + 1, by omega⟩)) =
      ∑ y : Fin (n - 1) → G,
        (∏ i : Fin (n - 1),
          starRingEnd ℂ (subsetUniformState S (y i)) * subsetUniformState Finset.univ (y i)) := by
    refine Finset.sum_nbij (fun z j => z ⟨j.val + 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro z₁ hz₁ z₂ hz₂ h
      have h10 : z₁ ⟨0, hn⟩ = 0 := (Finset.mem_filter.mp hz₁).2
      have h20 : z₂ ⟨0, hn⟩ = 0 := (Finset.mem_filter.mp hz₂).2
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        subst hi0; rw [h10, h20]
      · have := congrFun h ⟨i.val - 1, by omega⟩
        dsimp at this
        have hi' : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := by ext; dsimp; omega
        rwa [hi'] at this
    · intro y _
      refine ⟨(e y).1, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e y).2⟩
      · exact e.left_inv y
    · intro z _; rfl
  rw [h2]
  have hps := (Fintype.prod_sum (fun (_ : Fin (n - 1)) (g : G) =>
    starRingEnd ℂ (subsetUniformState S g) * subsetUniformState Finset.univ g)).symm
  rw [hps]
  simp_rw [inner_subsetUniformState S hS, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_cast

public theorem subset_state_trace_distance_propagation_proof :
    (∀ {G : Type} [Fintype G] [DecidableEq G] (S : Finset G), S.Nonempty →
      pureTraceDist (subsetUniformState S) (subsetUniformState Finset.univ) =
        Real.sqrt (((Fintype.card G - S.card : ℕ) : ℝ) / (Fintype.card G : ℝ))) ∧
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G), S.Nonempty →
      ∀ {n : ℕ} (hn : 0 < n) (U : Equiv.Perm (Fin n → G)),
        let initS : (Fin n → G) → ℂ := fun z =>
          if z ⟨0, hn⟩ = 0 then ∏ i : Fin (n - 1), subsetUniformState S (z ⟨i.val + 1, by omega⟩) else 0
        let initU : (Fin n → G) → ℂ := fun z =>
          if z ⟨0, hn⟩ = 0 then ∏ i : Fin (n - 1), subsetUniformState Finset.univ (z ⟨i.val + 1, by omega⟩) else 0
        let k : ℝ := ((Fintype.card G - S.card : ℕ) : ℝ); let N : ℝ := (Fintype.card G : ℝ)
        pureTraceDist (fun z => initS (U.symm z)) (fun z => initU (U.symm z)) =
          Real.sqrt (1 - (1 - k / N) ^ (n - 1)) ∧
        pureTraceDist (fun z => initS (U.symm z)) (fun z => initU (U.symm z)) ≤
          Real.sqrt (((n - 1 : ℕ) : ℝ) * k / N) ∧
        pureTraceDist (fun z => initS (U.symm z)) (fun z => initU (U.symm z)) ≤
          ((n - 1 : ℕ) : ℝ) * Real.sqrt (k / N)) ∧
    Real.sqrt (1 - (1 - 1 / (secp256k1_r : ℝ)) ^ 12) < (2 : ℝ) ^ (-126 : ℤ) := by
  refine ⟨fun S hS => pureTraceDist_subsetUniformState S hS, ?_, ?_⟩
  · intro G _ _ _ S hS n hn U
    dsimp only
    set initS : (Fin n → G) → ℂ := fun z =>
      if z ⟨0, hn⟩ = 0 then ∏ i : Fin (n - 1), subsetUniformState S (z ⟨i.val + 1, by omega⟩) else 0
    set initU : (Fin n → G) → ℂ := fun z =>
      if z ⟨0, hn⟩ = 0 then ∏ i : Fin (n - 1), subsetUniformState Finset.univ (z ⟨i.val + 1, by omega⟩) else 0
    set k : ℝ := ((Fintype.card G - S.card : ℕ) : ℝ)
    set N : ℝ := (Fintype.card G : ℝ)
    have hle : S.card ≤ Fintype.card G := Finset.card_le_univ S
    have hNpos : 0 < N := Nat.cast_pos.mpr (lt_of_lt_of_le hS.card_pos hle)
    have hk_nonneg : 0 ≤ k := Nat.cast_nonneg _
    have hSN : (S.card : ℝ) / N = 1 - k / N := by
      simp only [k, N]
      rw [Nat.cast_sub hle, sub_div, div_self (ne_of_gt hNpos)]
      ring
    have hexact :
        pureTraceDist (fun z => initS (U.symm z)) (fun z => initU (U.symm z)) =
          Real.sqrt (1 - (1 - k / N) ^ (n - 1)) := by
      rw [pureTraceDist_perm_eq U]
      unfold pureTraceDist
      rw [inner_prod_initStates S hS hn]
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _),
          ← pow_mul, mul_comm (n - 1) 2, pow_mul,
          Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)), hSN]
    have hkN_le1 : k / N ≤ 1 := by
      rw [div_le_one hNpos]
      exact Nat.cast_le.mpr (Nat.sub_le _ _)
    have hbern : 1 - ((n - 1 : ℕ) : ℝ) * (k / N) ≤ (1 - k / N) ^ (n - 1) := by
      have h := one_add_mul_le_pow (a := -(k / N)) (by linarith) (n - 1)
      simpa [sub_eq_add_neg, mul_neg] using h
    have hsqrt_bd :
        Real.sqrt (1 - (1 - k / N) ^ (n - 1)) ≤ Real.sqrt (((n - 1 : ℕ) : ℝ) * k / N) := by
      apply Real.sqrt_le_sqrt
      rw [mul_div_assoc]
      linarith
    have hlin_bd :
        Real.sqrt (((n - 1 : ℕ) : ℝ) * k / N) ≤ ((n - 1 : ℕ) : ℝ) * Real.sqrt (k / N) := by
      rw [mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      rcases Nat.eq_zero_or_pos (n - 1) with h0 | hpos
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hpos
        exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact ⟨hexact, hexact ▸ hsqrt_bd, hexact ▸ hsqrt_bd.trans hlin_bd⟩
  · have hr_pos : (0 : ℝ) < (secp256k1_r : ℝ) := by unfold secp256k1_r; norm_num
    have hr_gt1 : (1 : ℝ) / (secp256k1_r : ℝ) ≤ 1 := by
      rw [div_le_one hr_pos]; unfold secp256k1_r; norm_num
    have hbern : 1 - 12 * (1 / (secp256k1_r : ℝ)) ≤ (1 - 1 / (secp256k1_r : ℝ)) ^ 12 := by
      have h := one_add_mul_le_pow (a := -(1 / (secp256k1_r : ℝ))) (by linarith) 12
      simpa [sub_eq_add_neg, mul_neg] using h
    have hlt_sq : 1 - (1 - 1 / (secp256k1_r : ℝ)) ^ 12 < ((2 : ℝ) ^ (-126 : ℤ)) ^ 2 := by
      have hnum : 12 * (1 / (secp256k1_r : ℝ)) < ((2 : ℝ) ^ (-126 : ℤ)) ^ 2 := by
        unfold secp256k1_r
        norm_num
      linarith
    exact (Real.sqrt_lt' (by positivity)).mpr hlt_sq

end TraceDistance

end ShorWindowed
