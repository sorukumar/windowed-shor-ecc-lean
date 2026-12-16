/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ShorWindowed.Defs
import ShorWindowed.SineKernel
import ShorWindowed.MomentsAndTopSine
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Theorems 5 & 6: Multi-Run Ekerå–Shor Concentration and `secp256k1` Volume-Quotient Bounds

Proves:
- **Theorem 5** (`ekera_multirun_concentration_proof`): Finite-sample Cantelli and Bennett
  concentration lower bounds for `n` independent sine-windowed Ekerå–Shor runs with top-`w`-bit
  sine priming on register 1 (`M₁ = 2^(m+ς)`) and full midpoint sine priming on register 2
  (`M₂ = 2^ℓ`), analyzing the sine-window idea of Guang et al. (`arXiv:2611.31585`).
- **Theorem 6** (`secp256k1_fleet_reduction_certified_proof`): Explicit `secp256k1` lower bounds on
  `Pr[v_d < 2]` (`ν = 0`, `η_i = 0`) of `≥ 0.995` for `(n = 20, ς = 4)` (Cantelli) and `≥ 0.99`
  for `(n = 19, ς = 5)` (Bennett), proving a volume-quotient version of the `n = 19` estimate
  stated in `arXiv:2612.13694` §II.3 (`v_d < 2` is a Gaussian-heuristic proxy for, not a proof of,
  recovering `d`).
-/

namespace ShorWindowed

/-! ## Section 1: Finite-Sample Product Probability, Cantelli, and Bennett Inequalities -/

section FiniteProbability

private lemma prod_prob_sum_one {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : Fin n → Ω → ℝ) (hp_sum : ∀ i, ∑ x : Ω, p i x = 1) :
    ∑ ω : Fin n → Ω, ∏ i : Fin n, p i (ω i) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hp_sum]

private lemma prod_prob_coord_expect {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : Fin n → Ω → ℝ) (hp_sum : ∀ i, ∑ x : Ω, p i x = 1)
    (i : Fin n) (g : Ω → ℝ) :
    ∑ ω : Fin n → Ω, (∏ k : Fin n, p k (ω k)) * g (ω i) = ∑ x : Ω, p i x * g x := by
  let f : Fin n → Ω → ℝ := fun k x => if k = i then p k x * g x else p k x
  have hterm : ∀ ω : Fin n → Ω, (∏ k : Fin n, p k (ω k)) * g (ω i) = ∏ k : Fin n, f k (ω k) := by
    intro ω
    rw [← Finset.mul_prod_erase Finset.univ (fun k => p k (ω k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k => f k (ω k)) (Finset.mem_univ i)]
    have hrest : ∏ k ∈ Finset.univ.erase i, f k (ω k) = ∏ k ∈ Finset.univ.erase i, p k (ω k) := by
      apply Finset.prod_congr rfl; intro k hk
      simp [f, (Finset.mem_erase.mp hk).1]
    simp only [f, ↓reduceIte, hrest]; ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ k ∈ Finset.univ.erase i, ∑ x : Ω, f k x = 1 := by
    apply Finset.prod_eq_one; intro k hk
    have hne : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [f, hne, hp_sum k]
  rw [hrest, mul_one]
  simp [f]

private lemma prod_prob_pair_expect {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : Fin n → Ω → ℝ) (hp_sum : ∀ i, ∑ x : Ω, p i x = 1)
    {i j : Fin n} (hij : i ≠ j) (g₁ g₂ : Ω → ℝ) :
    ∑ ω : Fin n → Ω, (∏ k : Fin n, p k (ω k)) * (g₁ (ω i) * g₂ (ω j)) =
      (∑ x : Ω, p i x * g₁ x) * (∑ x : Ω, p j x * g₂ x) := by
  let f : Fin n → Ω → ℝ := fun k x =>
    if k = i then p k x * g₁ x else if k = j then p k x * g₂ x else p k x
  have hterm : ∀ ω : Fin n → Ω,
      (∏ k : Fin n, p k (ω k)) * (g₁ (ω i) * g₂ (ω j)) = ∏ k : Fin n, f k (ω k) := by
    intro ω
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun k => p k (ω k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => p k (ω k)) hj_mem,
      ← Finset.mul_prod_erase Finset.univ (fun k => f k (ω k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => f k (ω k)) hj_mem]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k (ω k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, p k (ω k) := by
      apply Finset.prod_congr rfl; intro k hk
      have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [f, hk1, hk2]
    simp only [f, ↓reduceIte, hij.symm, hrest]; ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∑ x : Ω, f k x = 1 := by
    apply Finset.prod_eq_one; intro k hk
    have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
    have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [f, hk1, hk2, hp_sum k]
  rw [hrest, mul_one]
  simp [f, hij.symm]

/-- Finite-sample Cantelli one-sided inequality for independent bounded-moment coordinates. -/
private lemma finite_cantelli {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : Fin n → Ω → ℝ) (hp_nn : ∀ i x, 0 ≤ p i x) (hp_sum : ∀ i, ∑ x : Ω, p i x = 1)
    (X : Fin n → Ω → ℝ) {μ v C : ℝ}
    (hv_nn : 0 ≤ v)
    (hmean : ∀ i, ∑ x : Ω, p i x * X i x ≤ μ)
    (hsq : ∀ i, ∑ x : Ω, p i x * X i x ^ 2 ≤ v)
    (hC : (n : ℝ) * μ < C) :
    ∑ ω : Fin n → Ω, (if C ≤ ∑ i : Fin n, X i (ω i) then ∏ i : Fin n, p i (ω i) else 0) ≤
      (n : ℝ) * v / ((n : ℝ) * v + (C - (n : ℝ) * μ) ^ 2) := by
  let P : (Fin n → Ω) → ℝ := fun ω => ∏ i : Fin n, p i (ω i)
  have hP_nn : ∀ ω, 0 ≤ P ω := fun ω => Finset.prod_nonneg (fun i _ => hp_nn i (ω i))
  have hP_sum : ∑ ω : Fin n → Ω, P ω = 1 := prod_prob_sum_one p hp_sum
  let m : Fin n → ℝ := fun i => ∑ x : Ω, p i x * X i x
  let E : ℝ := ∑ i : Fin n, m i
  have hE_le : E ≤ (n : ℝ) * μ := by
    calc E = ∑ i : Fin n, m i := rfl
      _ ≤ ∑ _i : Fin n, μ := Finset.sum_le_sum (fun i _ => hmean i)
      _ = (n : ℝ) * μ := by simp
  let t : ℝ := C - (n : ℝ) * μ
  have ht_pos : 0 < t := by dsimp [t]; linarith
  let V : ℝ := (n : ℝ) * v
  have hV_nn : 0 ≤ V := by dsimp [V]; positivity
  let c : ℝ := V / t
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have htc_pos : 0 < t + c := by linarith
  let Z : (Fin n → Ω) → ℝ := fun ω => ∑ i : Fin n, (X i (ω i) - m i)
  have hZ_mean : ∑ ω : Fin n → Ω, P ω * Z ω = 0 := by
    calc ∑ ω : Fin n → Ω, P ω * Z ω
        = ∑ ω : Fin n → Ω, ∑ i : Fin n, P ω * (X i (ω i) - m i) := by
            apply Finset.sum_congr rfl; intro ω _; rw [Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ ω : Fin n → Ω, P ω * (X i (ω i) - m i) := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ x : Ω, p i x * (X i x - m i) := by
            apply Finset.sum_congr rfl; intro i _
            exact prod_prob_coord_expect p hp_sum i (fun x => X i x - m i)
      _ = ∑ i : Fin n, (0 : ℝ) := by
            apply Finset.sum_congr rfl; intro i _
            have : ∑ x : Ω, p i x * (X i x - m i) =
                (∑ x : Ω, p i x * X i x) - (∑ x : Ω, p i x) * m i := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            rw [this, hp_sum i]; simp [m]
      _ = 0 := by simp
  have hZ_var : ∑ ω : Fin n → Ω, P ω * Z ω ^ 2 ≤ V := by
    have hsq_exp : ∀ ω : Fin n → Ω,
        P ω * Z ω ^ 2 = ∑ i : Fin n, ∑ j : Fin n, P ω * ((X i (ω i) - m i) * (X j (ω j) - m j)) := by
      intro ω
      simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hsq_exp]
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin n,
        ∑ ω : Fin n → Ω, ∑ j : Fin n, P ω * ((X i (ω i) - m i) * (X j (ω j) - m j)) =
        ∑ j : Fin n, ∑ ω : Fin n → Ω, P ω * ((X i (ω i) - m i) * (X j (ω j) - m j)) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    have hinner : ∀ i : Fin n,
        ∑ j : Fin n, ∑ ω : Fin n → Ω, P ω * ((X i (ω i) - m i) * (X j (ω j) - m j)) =
        ∑ x : Ω, p i x * (X i x - m i) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp_rw [← sq]
        exact prod_prob_coord_expect p hp_sum i (fun x => (X i x - m i) ^ 2)
      · intro j _ hji
        rw [prod_prob_pair_expect p hp_sum hji.symm (fun x => X i x - m i) (fun x => X j x - m j)]
        have hzero : ∑ x : Ω, p i x * (X i x - m i) = 0 := by
          have : ∑ x : Ω, p i x * (X i x - m i) =
              (∑ x : Ω, p i x * X i x) - (∑ x : Ω, p i x) * m i := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [this, hp_sum i]; simp [m]
        rw [hzero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    calc ∑ i : Fin n, ∑ x : Ω, p i x * (X i x - m i) ^ 2
        ≤ ∑ _i : Fin n, v := by
          apply Finset.sum_le_sum; intro i _
          have hexp : ∑ x : Ω, p i x * (X i x - m i) ^ 2 =
              (∑ x : Ω, p i x * X i x ^ 2) - 2 * m i * (∑ x : Ω, p i x * X i x) +
              m i ^ 2 * (∑ x : Ω, p i x) := by
            have : ∀ x : Ω, p i x * (X i x - m i) ^ 2 =
                p i x * X i x ^ 2 - (2 * m i) * (p i x * X i x) + m i ^ 2 * p i x := by
              intro x; ring
            simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hexp, hp_sum i]
          have hsqi := hsq i
          have hmi : ∑ x : Ω, p i x * X i x = m i := rfl
          nlinarith [sq_nonneg (m i)]
      _ = V := by simp [V]
  have hpoint : ∀ ω : Fin n → Ω,
      (if C ≤ ∑ i : Fin n, X i (ω i) then P ω else 0) ≤
      (1 / (t + c) ^ 2) * (P ω * (Z ω + c) ^ 2) := by
    intro ω
    split_ifs with hge
    · have hZc : t + c ≤ Z ω + c := by
        have hZeq : Z ω = (∑ i : Fin n, X i (ω i)) - E := by
          simp only [Z, E, Finset.sum_sub_distrib]
        linarith
      have hsq_le : (t + c) ^ 2 ≤ (Z ω + c) ^ 2 := by nlinarith
      have h1 : 1 ≤ (1 / (t + c) ^ 2) * (Z ω + c) ^ 2 := by
        rw [one_div_mul_eq_div, le_div_iff₀ (pow_pos htc_pos 2), one_mul]; exact hsq_le
      have hmul := mul_le_mul_of_nonneg_left h1 (hP_nn ω)
      linarith
    · have := hP_nn ω; positivity
  have hsum_le :
      ∑ ω : Fin n → Ω, (if C ≤ ∑ i : Fin n, X i (ω i) then P ω else 0) ≤
      (V + c ^ 2) / (t + c) ^ 2 := by
    calc ∑ ω : Fin n → Ω, (if C ≤ ∑ i : Fin n, X i (ω i) then P ω else 0)
        ≤ ∑ ω : Fin n → Ω, (1 / (t + c) ^ 2) * (P ω * (Z ω + c) ^ 2) :=
          Finset.sum_le_sum (fun ω _ => hpoint ω)
      _ = (1 / (t + c) ^ 2) * ∑ ω : Fin n → Ω, P ω * (Z ω + c) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (1 / (t + c) ^ 2) *
            ((∑ ω : Fin n → Ω, P ω * Z ω ^ 2) + 2 * c * (∑ ω : Fin n → Ω, P ω * Z ω) +
              c ^ 2 * (∑ ω : Fin n → Ω, P ω)) := by
            congr 1
            have : ∀ ω : Fin n → Ω, P ω * (Z ω + c) ^ 2 =
                P ω * Z ω ^ 2 + (2 * c) * (P ω * Z ω) + c ^ 2 * P ω := fun ω => by ring
            simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 / (t + c) ^ 2) * (V + 2 * c * 0 + c ^ 2 * 1) := by
            rw [hZ_mean, hP_sum]
            exact mul_le_mul_of_nonneg_left (by linarith [hZ_var]) (by positivity)
      _ = (V + c ^ 2) / (t + c) ^ 2 := by ring
  have halg : (V + c ^ 2) / (t + c) ^ 2 = V / (V + t ^ 2) := by
    have ht0 : t ≠ 0 := ne_of_gt ht_pos
    have hden0 : V + t ^ 2 ≠ 0 := by positivity
    dsimp [c]
    field_simp [ht0, hden0]
    ring
  rw [← halg]
  exact hsum_le

/-- Elementary Bennett quadratic MGF bound: `e^t ≤ 1 + t + ((e^z - 1 - z)/z²) t²` for `0 ≤ t ≤ z`. -/
private lemma exp_le_quadratic_on_Icc {z t : ℝ} (hz : 0 < z) (ht0 : 0 ≤ t) (htz : t ≤ z) :
    Real.exp t ≤ 1 + t + (Real.exp z - 1 - z) / z ^ 2 * t ^ 2 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · -- Show `h(s) = (s - 2) e^s + s + 2 ≥ 0` on `[0, ∞)`
    let h' : ℝ → ℝ := fun s => (s - 1) * Real.exp s + 1
    let h : ℝ → ℝ := fun s => (s - 2) * Real.exp s + s + 2
    have hh'_deriv : ∀ s : ℝ, HasDerivAt h' (s * Real.exp s) s := by
      intro s
      have h1 : HasDerivAt (fun u : ℝ => u - 1) 1 s := (hasDerivAt_id s).sub_const 1
      have h2 := h1.mul (Real.hasDerivAt_exp s)
      have h3 := h2.add_const 1
      convert h3 using 1; ring
    have hh'_mono : MonotoneOn h' (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (fun s _ => (hh'_deriv s).continuousAt.continuousWithinAt)
      · exact (fun s _ => (hh'_deriv s).differentiableAt.differentiableWithinAt)
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hh'_deriv s).deriv]
        have hs0 : 0 ≤ s := le_of_lt (Set.mem_Ioi.mp hs)
        positivity
    have hh'_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ h' s := by
      intro s hs
      have h0 : h' 0 = 0 := by simp [h']
      rw [← h0]; exact hh'_mono (Set.mem_Ici.mpr le_rfl) hs hs
    have hh_deriv : ∀ s : ℝ, HasDerivAt h (h' s) s := by
      intro s
      have h1 : HasDerivAt (fun u : ℝ => u - 2) 1 s := (hasDerivAt_id s).sub_const 2
      have h2 := (h1.mul (Real.hasDerivAt_exp s)).add (hasDerivAt_id s)
      have h3 := h2.add_const 2
      convert h3 using 1
      · ext u; dsimp [h]
      · dsimp [h']; ring
    have hh_mono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (fun s _ => (hh_deriv s).continuousAt.continuousWithinAt)
      · exact (fun s _ => (hh_deriv s).differentiableAt.differentiableWithinAt)
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hh_deriv s).deriv]
        exact hh'_nn s (le_of_lt (Set.mem_Ioi.mp hs))
    have hh_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ h s := by
      intro s hs
      have h0 : h 0 = 0 := by simp [h]
      rw [← h0]; exact hh_mono (Set.mem_Ici.mpr le_rfl) hs hs
    -- Show `g(s) = (e^s - 1 - s) / s²` is monotone on `(0, ∞)`
    let g : ℝ → ℝ := fun s => (Real.exp s - 1 - s) / s ^ 2
    have hg_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt g (h s / s ^ 3) s := by
      intro s hs
      have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hs)
      have hnum : HasDerivAt (fun u : ℝ => Real.exp u - 1 - u) (Real.exp s - 1) s :=
        ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)
      have hden : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
        convert hasDerivAt_pow 2 s using 1; ring
      have hq := hnum.div hden (pow_ne_zero 2 hs0)
      convert hq using 1
      dsimp only [h]
      field_simp [hs0]
      ring
    have hg_mono : MonotoneOn g (Set.Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
      · exact fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ioi] at hs
        rw [(hg_deriv s hs).deriv]
        have hs0 : 0 < s := Set.mem_Ioi.mp hs
        exact div_nonneg (hh_nn s (le_of_lt hs0)) (by positivity)
    have hgt_le : g t ≤ g z := hg_mono ht_pos hz htz
    dsimp [g] at hgt_le
    rw [div_le_iff₀ (pow_pos ht_pos 2)] at hgt_le
    linarith

/-- Finite-sample Bennett exponential concentration inequality for independent coordinates. -/
private lemma finite_bennett {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : Fin n → Ω → ℝ) (hp_nn : ∀ i x, 0 ≤ p i x) (hp_sum : ∀ i, ∑ x : Ω, p i x = 1)
    (X : Fin n → Ω → ℝ) {μ v M_B C lam : ℝ}
    (hMB : 0 < M_B) (hlam : 0 < lam)
    (hX_nn : ∀ i x, 0 ≤ X i x) (hX_le : ∀ i x, X i x ≤ M_B)
    (hmean : ∀ i, ∑ x : Ω, p i x * X i x ≤ μ)
    (hsq : ∀ i, ∑ x : Ω, p i x * X i x ^ 2 ≤ v) :
    ∑ ω : Fin n → Ω, (if C ≤ ∑ i : Fin n, X i (ω i) then ∏ i : Fin n, p i (ω i) else 0) ≤
      Real.exp ((n : ℝ) * (lam * μ +
        (Real.exp (lam * M_B) - 1 - lam * M_B) / M_B ^ 2 * v) - lam * C) := by
  let P : (Fin n → Ω) → ℝ := fun ω => ∏ i : Fin n, p i (ω i)
  have hP_nn : ∀ ω, 0 ≤ P ω := fun ω => Finset.prod_nonneg (fun i _ => hp_nn i (ω i))
  let A : ℝ := lam * μ + (Real.exp (lam * M_B) - 1 - lam * M_B) / M_B ^ 2 * v
  have hphi_nn : 0 ≤ (Real.exp (lam * M_B) - 1 - lam * M_B) / M_B ^ 2 := by
    have h1 : lam * M_B + 1 ≤ Real.exp (lam * M_B) := Real.add_one_le_exp (lam * M_B)
    exact div_nonneg (by linarith) (sq_nonneg M_B)
  have hmgf_coord : ∀ i : Fin n, ∑ x : Ω, p i x * Real.exp (lam * X i x) ≤ Real.exp A := by
    intro i
    have hpw : ∀ x : Ω, Real.exp (lam * X i x) ≤
        1 + lam * X i x + (Real.exp (lam * M_B) - 1 - lam * M_B) / M_B ^ 2 * X i x ^ 2 := by
      intro x
      have h1 := exp_le_quadratic_on_Icc (z := lam * M_B) (t := lam * X i x)
        (mul_pos hlam hMB) (mul_nonneg (le_of_lt hlam) (hX_nn i x))
        (mul_le_mul_of_nonneg_left (hX_le i x) (le_of_lt hlam))
      have hrew : (Real.exp (lam * M_B) - 1 - lam * M_B) / (lam * M_B) ^ 2 * (lam * X i x) ^ 2 =
          (Real.exp (lam * M_B) - 1 - lam * M_B) / M_B ^ 2 * X i x ^ 2 := by
        have hlam0 : lam ≠ 0 := ne_of_gt hlam
        have hMB0 : M_B ≠ 0 := ne_of_gt hMB
        field_simp [hlam0, hMB0]
      linarith
    calc ∑ x : Ω, p i x * Real.exp (lam * X i x)
        ≤ ∑ x : Ω, p i x * (1 + lam * X i x +
            (Real.exp (lam * M_B) - 1 - lam * M_B) / M_B ^ 2 * X i x ^ 2) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpw x) (hp_nn i x))
      _ = (∑ x : Ω, p i x) + lam * (∑ x : Ω, p i x * X i x) +
            ((Real.exp (lam * M_B) - 1 - lam * M_B) / M_B ^ 2) * (∑ x : Ω, p i x * X i x ^ 2) := by
          have : ∀ x : Ω,
              p i x * (1 + lam * X i x + (Real.exp (lam * M_B) - 1 - lam * M_B) / M_B ^ 2 * X i x ^ 2) =
              p i x + lam * (p i x * X i x) +
              ((Real.exp (lam * M_B) - 1 - lam * M_B) / M_B ^ 2) * (p i x * X i x ^ 2) :=
            fun x => by ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 1 + A := by
          rw [hp_sum i]
          have h1 := mul_le_mul_of_nonneg_left (hmean i) (le_of_lt hlam)
          have h2 := mul_le_mul_of_nonneg_left (hsq i) hphi_nn
          dsimp [A]; linarith
      _ ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  have hmarkov : ∀ ω : Fin n → Ω,
      (if C ≤ ∑ i : Fin n, X i (ω i) then P ω else 0) ≤
      Real.exp (-lam * C) * ∏ i : Fin n, (p i (ω i) * Real.exp (lam * X i (ω i))) := by
    intro ω
    have hprod_eq : Real.exp (-lam * C) * ∏ i : Fin n, (p i (ω i) * Real.exp (lam * X i (ω i))) =
        P ω * Real.exp (lam * ((∑ i : Fin n, X i (ω i)) - C)) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      have : Real.exp (-lam * C) * Real.exp (lam * ∑ i : Fin n, X i (ω i)) =
          Real.exp (lam * ((∑ i : Fin n, X i (ω i)) - C)) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp [P]; rw [mul_left_comm, this]
    rw [hprod_eq]
    split_ifs with hge
    · have hexp1 : 1 ≤ Real.exp (lam * ((∑ i : Fin n, X i (ω i)) - C)) :=
        Real.one_le_exp (mul_nonneg (le_of_lt hlam) (by linarith))
      nlinarith [hP_nn ω]
    · exact mul_nonneg (hP_nn ω) (le_of_lt (Real.exp_pos _))
  calc ∑ ω : Fin n → Ω, (if C ≤ ∑ i : Fin n, X i (ω i) then P ω else 0)
      ≤ ∑ ω : Fin n → Ω, Real.exp (-lam * C) * ∏ i : Fin n, (p i (ω i) * Real.exp (lam * X i (ω i))) :=
        Finset.sum_le_sum (fun ω _ => hmarkov ω)
    _ = Real.exp (-lam * C) * ∑ ω : Fin n → Ω, ∏ i : Fin n, (p i (ω i) * Real.exp (lam * X i (ω i))) :=
        (Finset.mul_sum _ _ _).symm
    _ = Real.exp (-lam * C) * ∏ i : Fin n, ∑ x : Ω, p i x * Real.exp (lam * X i x) := by
        rw [Fintype.prod_sum]
    _ ≤ Real.exp (-lam * C) * ∏ _i : Fin n, Real.exp A := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
        exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun x _ =>
          mul_nonneg (hp_nn i x) (le_of_lt (Real.exp_pos _)))) (fun i _ => hmgf_coord i)
    _ = Real.exp ((n : ℝ) * A - lam * C) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring

end FiniteProbability

/-! ## Section 2: Centered Residue Reindexing, `distToInt`, and Top-Sine Normalization -/

section EkeraHelpers

private lemma distToInt_add_int (x : ℝ) (z : ℤ) : distToInt (x + (z : ℝ)) = distToInt x := by
  unfold distToInt
  have h1 : x + (z : ℝ) + 1 / 2 = (x + 1 / 2) + (z : ℝ) := by ring
  rw [h1, Int.floor_add_intCast]
  push_cast
  ring_nf

private lemma distToInt_eq_abs_of_mem {y : ℝ} (hlo : -(1 / 2 : ℝ) < y) (hhi : y ≤ 1 / 2) :
    distToInt y = |y| := by
  unfold distToInt
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · norm_num
  · have hf : ⌊y + 1 / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    rw [hf]; simp

private lemma qftProb_topSine_cast {L Q M : ℕ} (hM : M = L * Q) (θ : ℝ) :
    qftProb M (fun a => (topSineWeight L Q (a.cast hM) : ℂ)) θ = topSineKernel L Q θ := by
  unfold topSineKernel qftProb
  subst hM
  rfl

private lemma topSineWeight_sq_sum {L Q : ℕ} (hL : 2 ≤ L) (hQ : 1 ≤ Q) :
    ∑ a : Fin (L * Q), ‖(topSineWeight L Q a : ℂ)‖ ^ 2 = 1 := by
  have hQpos : 0 < Q := by omega
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
  have hrew : ∑ a : Fin (L * Q), ‖(topSineWeight L Q a : ℂ)‖ ^ 2 =
      ∑ p : Fin L × Fin Q, (1 / (Q : ℝ)) * midSineWeight L p.1 ^ 2 := by
    symm
    refine Finset.sum_nbij (fun p : Fin L × Fin Q =>
      (⟨p.1.val * Q + p.2.val, by
        have h1 : (p.1.val + 1) * Q ≤ L * Q := Nat.mul_le_mul_right Q p.1.isLt
        have h2 := p.2.isLt; nlinarith⟩ : Fin (L * Q))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ heq
      have hv : p₁.1.val * Q + p₁.2.val = p₂.1.val * Q + p₂.2.val := congrArg Fin.val heq
      have hq : p₁.1.val = p₂.1.val := by
        have h1 := Nat.mul_add_div hQpos p₁.1.val p₁.2.val
        have h2 := Nat.mul_add_div hQpos p₂.1.val p₂.2.val
        rw [Nat.div_eq_of_lt p₁.2.isLt, add_zero, mul_comm Q p₁.1.val] at h1
        rw [Nat.div_eq_of_lt p₂.2.isLt, add_zero, mul_comm Q p₂.1.val] at h2
        rw [← h1, ← h2, hv]
      rw [hq] at hv
      exact Prod.ext (Fin.ext hq) (Fin.ext (by omega))
    · intro a _
      refine ⟨(⟨a.val / Q, Nat.div_lt_of_lt_mul (Nat.mul_comm L Q ▸ a.isLt)⟩,
        ⟨a.val % Q, Nat.mod_lt _ hQpos⟩), Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp only; rw [mul_comm (a.val / Q) Q, Nat.div_add_mod]
    · intro p _
      unfold topSineWeight
      have hdiv : (p.1.val * Q + p.2.val) / Q = p.1.val := by
        rw [mul_comm p.1.val Q, Nat.mul_add_div hQpos, Nat.div_eq_of_lt p.2.isLt, add_zero]
      have hfin : (⟨(p.1.val * Q + p.2.val) / Q,
          Nat.div_lt_of_lt_mul (Nat.mul_comm L Q ▸ (by
            have h1 : (p.1.val + 1) * Q ≤ L * Q := Nat.mul_le_mul_right Q p.1.isLt
            have h2 := p.2.isLt; nlinarith : p.1.val * Q + p.2.val < L * Q))⟩ : Fin L) = p.1 :=
        Fin.ext hdiv
      rw [hfin, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, one_div_pow,
        Real.sq_sqrt (le_of_lt hQr)]
  rw [hrew, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcancel : ∀ hi : Fin L, (Q : ℝ) * (1 / (Q : ℝ) * midSineWeight L hi ^ 2) =
      midSineWeight L hi ^ 2 := fun hi => by
    have hQ0 : (Q : ℝ) ≠ 0 := ne_of_gt hQr
    field_simp [hQ0]
  simp_rw [hcancel]
  exact midSineWeight_sq_sum hL

/-- Unique representative of `(j - q) mod N` inside `centeredRange N δ`. -/
private noncomputable def fromFin (N : ℕ) (q : ℤ) (δ : ℝ) (j : Fin N) : ℤ :=
  (⌊δ - (N : ℝ) / 2⌋ + 1) + (((j.val : ℤ) - q - (⌊δ - (N : ℝ) / 2⌋ + 1)) % (N : ℤ))

private lemma fromFin_mem {N : ℕ} (hN : 1 ≤ N) (q : ℤ) (δ : ℝ) (j : Fin N) :
    fromFin N q δ j ∈ centeredRange N δ := by
  unfold fromFin centeredRange
  have hNz : (0 : ℤ) < (N : ℤ) := by omega
  have hlo := Int.emod_nonneg ((j.val : ℤ) - q - (⌊δ - (N : ℝ) / 2⌋ + 1)) (ne_of_gt hNz)
  have hhi := Int.emod_lt_of_pos ((j.val : ℤ) - q - (⌊δ - (N : ℝ) / 2⌋ + 1)) hNz
  rw [Finset.mem_Ico]; omega

private lemma fromFin_quot {N : ℕ} (q : ℤ) (δ : ℝ) (j : Fin N) :
    ∃ m : ℤ, (j.val : ℤ) - q = fromFin N q δ j + m * (N : ℤ) := by
  refine ⟨((j.val : ℤ) - q - (⌊δ - (N : ℝ) / 2⌋ + 1)) / (N : ℤ), ?_⟩
  unfold fromFin
  have hdm := Int.emod_add_mul_ediv ((j.val : ℤ) - q - (⌊δ - (N : ℝ) / 2⌋ + 1)) (N : ℤ)
  linarith

private lemma sum_fin_eq_sum_centeredRange {N : ℕ} (hN : 1 ≤ N) (q : ℤ) (δ : ℝ) (f : ℤ → ℝ) :
    ∑ j : Fin N, f (fromFin N q δ j) = ∑ v ∈ centeredRange N δ, f v := by
  have hNz : (0 : ℤ) < (N : ℤ) := by omega
  set u0 : ℤ := ⌊δ - (N : ℝ) / 2⌋ + 1
  refine Finset.sum_nbij (fromFin N q δ) ?_ ?_ ?_ ?_
  · intro j _; exact fromFin_mem hN q δ j
  · intro j₁ _ j₂ _ heq
    rcases fromFin_quot q δ j₁ with ⟨m₁, hm₁⟩
    rcases fromFin_quot q δ j₂ with ⟨m₂, hm₂⟩
    rw [heq] at hm₁
    have hdiff : (j₁.val : ℤ) - (j₂.val : ℤ) = (m₁ - m₂) * (N : ℤ) := by linarith
    have hlt1 : (j₁.val : ℤ) < (N : ℤ) := by exact_mod_cast j₁.isLt
    have hlt2 : (j₂.val : ℤ) < (N : ℤ) := by exact_mod_cast j₂.isLt
    have hm_eq : m₁ - m₂ = 0 := by nlinarith
    rw [hm_eq, zero_mul] at hdiff
    exact Fin.ext (by omega)
  · intro v hv
    have hv' : u0 ≤ v ∧ v < u0 + (N : ℤ) := Finset.mem_Ico.mp hv
    have hnn := Int.emod_nonneg (v + q) (ne_of_gt hNz)
    have hlt := Int.emod_lt_of_pos (v + q) hNz
    refine ⟨⟨((v + q) % (N : ℤ)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    unfold fromFin
    have hcast : ((((v + q) % (N : ℤ)).toNat : ℕ) : ℤ) = (v + q) % (N : ℤ) :=
      Int.toNat_of_nonneg hnn
    have hmod_eq : ((v + q) % (N : ℤ) - q - u0) % (N : ℤ) = (v - u0) % (N : ℤ) := by
      have hm1 : (v + q) % (N : ℤ) ≡ v + q [ZMOD (N : ℤ)] := Int.mod_modEq _ _
      have hm2 : (v + q) % (N : ℤ) - q - u0 ≡ v + q - q - u0 [ZMOD (N : ℤ)] :=
        (hm1.sub_right q).sub_right u0
      have hm3 : (v + q) % (N : ℤ) - q - u0 ≡ v - u0 [ZMOD (N : ℤ)] := by
        simpa [show v + q - q - u0 = v - u0 by ring] using hm2
      exact hm3
    have hmod_id : (v - u0) % (N : ℤ) = v - u0 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    dsimp only
    rw [show ⌊δ - (N : ℝ) / 2⌋ + 1 = u0 from rfl, hcast, hmod_eq, hmod_id]
    ring
  · intro _ _; rfl

end EkeraHelpers

/-! ## Section 3: Proof of Theorem 5 (Multi-Run Ekerå–Shor Concentration) -/

section Theorem5Proof

/-- Pointwise-in-`u` concentration lower bound for fixed Fourier offsets `u : Fin n → Fin r`. -/
private lemma ekera_fixed_u_bounds {m ℓ w ς n B r d : ℕ}
    (_hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (hw : 1 ≤ w) (hς : 2 ≤ ς) (_hn : 1 ≤ n) (hB : 1 ≤ B)
    (hwm : w ≤ m + ς) (_hςw : 2 ^ (ς - 1) < 2 ^ (w - 1)) (_hBℓ : 2 * B < 2 ^ ℓ)
    (hr1 : 1 ≤ r) (hrm : r < 2 ^ m) {C : ℝ} (hC : (n : ℝ) / 4 < C)
    (u : Fin n → Fin r) :
    let M₁ := 2 ^ (m + ς); let M₂ := 2 ^ ℓ
    let ψ₁ : Fin M₁ → ℂ := fun a =>
      (topSineWeight (2 ^ w) (2 ^ (m + ς - w))
        (a.cast (by rw [← Nat.pow_add, Nat.add_sub_of_le hwm])) : ℂ)
    let ψ₂ : Fin M₂ → ℂ := fun b => (midSineWeight M₂ b : ℂ)
    let P₁ : Fin r → Fin M₁ → ℝ := fun u0 j =>
      qftProb M₁ ψ₁ (((j : ℝ) / (M₁ : ℝ)) + ((u0 : ℝ) / (r : ℝ)))
    let P₂ : Fin r → Fin M₂ → ℝ := fun u0 k =>
      qftProb M₂ ψ₂ (((k : ℝ) / (M₂ : ℝ)) - ((u0 : ℝ) * (d : ℝ) / (r : ℝ)))
    let p_eta := 1 / (3 * Real.pi ^ 2 * ((2 ^ (ς - 1) : ℝ) - 1 / 2) ^ 3) +
      (5 / 2) * Real.sin (Real.pi / (2 * (2 ^ w : ℝ))) ^ 2
    let p_trunc := 1 / (3 * Real.pi ^ 2 * ((B : ℝ) + 1 / 2) ^ 3)
    let v₄ := 5 / 48 + 7 / (6 * Real.pi ^ 2) + 9 * ((B : ℝ) - 1) / (8 * Real.pi ^ 2)
    let M_B := ((B : ℝ) + 1 / 2) ^ 2
    let succU := ∑ ω : Fin n → Fin M₁ × Fin M₂,
      if (∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C then
        ∏ i : Fin n, (P₁ (u i) (ω i).1 * P₂ (u i) (ω i).2) else 0
    (1 - (n : ℝ) * p_eta - (n : ℝ) * p_trunc -
      (n : ℝ) * v₄ / ((n : ℝ) * v₄ + (C - (n : ℝ) / 4) ^ 2) ≤ succU) ∧
    (∀ lam : ℝ, 0 < lam →
      1 - (n : ℝ) * p_eta - (n : ℝ) * p_trunc -
        Real.exp ((n : ℝ) * (lam / 4 +
          (Real.exp (lam * M_B) - 1 - lam * M_B) / M_B ^ 2 * v₄) - lam * C) ≤ succU) := by
  intro M₁ M₂ ψ₁ ψ₂ P₁ P₂ p_eta p_trunc v₄ M_B succU
  have hM₁_eq : M₁ = 2 ^ w * 2 ^ (m + ς - w) := by
    dsimp [M₁]; rw [← Nat.pow_add, Nat.add_sub_of_le hwm]
  have hL2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hQ1 : 1 ≤ 2 ^ (m + ς - w) := Nat.one_le_pow _ _ (by norm_num)
  have hM₁_pos : 1 ≤ M₁ := Nat.one_le_pow _ _ (by norm_num)
  have hM₂_2 : 2 ≤ M₂ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  have hM₂_pos : 1 ≤ M₂ := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hM₁r_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM₁r_ne : (M₁ : ℝ) ≠ 0 := ne_of_gt hM₁r_pos
  have hM₂r_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM₂r_ne : (M₂ : ℝ) ≠ 0 := ne_of_gt hM₂r_pos
  -- Offsets `q₁, δ₁` and `q₂, δ₂` for each `u0 : Fin r`
  let x₁ : Fin r → ℝ := fun u0 => -((u0 : ℝ) * (M₁ : ℝ) / (r : ℝ))
  let q₁ : Fin r → ℤ := fun u0 => ⌊x₁ u0 + 1 / 2⌋
  let δ₁ : Fin r → ℝ := fun u0 => x₁ u0 - (q₁ u0 : ℝ)
  have hδ₁ : ∀ u0 : Fin r, |δ₁ u0| ≤ 1 / 2 := by
    intro u0
    have h1 : (q₁ u0 : ℝ) ≤ x₁ u0 + 1 / 2 := Int.floor_le _
    have h2 : x₁ u0 + 1 / 2 < (q₁ u0 : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by dsimp [δ₁]; linarith, by dsimp [δ₁]; linarith⟩
  let x₂ : Fin r → ℝ := fun u0 => (u0 : ℝ) * (d : ℝ) * (M₂ : ℝ) / (r : ℝ)
  let q₂ : Fin r → ℤ := fun u0 => ⌊x₂ u0 + 1 / 2⌋
  let δ₂ : Fin r → ℝ := fun u0 => x₂ u0 - (q₂ u0 : ℝ)
  have hδ₂ : ∀ u0 : Fin r, |δ₂ u0| ≤ 1 / 2 := by
    intro u0
    have h1 : (q₂ u0 : ℝ) ≤ x₂ u0 + 1 / 2 := Int.floor_le _
    have h2 : x₂ u0 + 1 / 2 < (q₂ u0 : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by dsimp [δ₂]; linarith, by dsimp [δ₂]; linarith⟩
  -- Rewrite P₁ and P₂ via `fromFin`
  have hP₁_eq : ∀ (u0 : Fin r) (j : Fin M₁),
      P₁ u0 j = topSineKernel (2 ^ w) (2 ^ (m + ς - w))
        (((fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ) - δ₁ u0) / ((2 ^ w * 2 ^ (m + ς - w) : ℕ) : ℝ)) := by
    intro u0 j
    rcases fromFin_quot (q₁ u0) (δ₁ u0) j with ⟨m1, hm1⟩
    have harg : ((j : ℝ) / (M₁ : ℝ)) + ((u0 : ℝ) / (r : ℝ)) =
        (((fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ) - δ₁ u0) / (M₁ : ℝ)) + (m1 : ℝ) := by
      set v₁ : ℤ := fromFin M₁ (q₁ u0) (δ₁ u0) j
      have hm1r : (j : ℝ) - (q₁ u0 : ℝ) = (v₁ : ℝ) + (m1 : ℝ) * (M₁ : ℝ) := by exact_mod_cast hm1
      have hδ1_eq : δ₁ u0 = -((u0 : ℝ) * (M₁ : ℝ) / (r : ℝ)) - (q₁ u0 : ℝ) := rfl
      rw [hδ1_eq]
      field_simp [hM₁r_ne, hr_ne]
      linarith [congrArg (· * (r : ℝ)) hm1r]
    dsimp [P₁]
    rw [harg, qftProb_periodic, qftProb_topSine_cast hM₁_eq, ← hM₁_eq]
  have hP₂_eq : ∀ (u0 : Fin r) (k : Fin M₂),
      P₂ u0 k = midSineKernel M₂ (((fromFin M₂ (q₂ u0) (δ₂ u0) k : ℝ) - δ₂ u0) / (M₂ : ℝ)) := by
    intro u0 k
    rcases fromFin_quot (q₂ u0) (δ₂ u0) k with ⟨m2, hm2⟩
    have harg : ((k : ℝ) / (M₂ : ℝ)) - ((u0 : ℝ) * (d : ℝ) / (r : ℝ)) =
        (((fromFin M₂ (q₂ u0) (δ₂ u0) k : ℝ) - δ₂ u0) / (M₂ : ℝ)) + (m2 : ℝ) := by
      set v₂ : ℤ := fromFin M₂ (q₂ u0) (δ₂ u0) k
      have hm2r : (k : ℝ) - (q₂ u0 : ℝ) = (v₂ : ℝ) + (m2 : ℝ) * (M₂ : ℝ) := by exact_mod_cast hm2
      have hδ2_eq : δ₂ u0 = (u0 : ℝ) * (d : ℝ) * (M₂ : ℝ) / (r : ℝ) - (q₂ u0 : ℝ) := rfl
      rw [hδ2_eq]
      field_simp [hM₂r_ne, hr_ne]
      linarith [congrArg (· * (r : ℝ)) hm2r]
    dsimp [P₂, ψ₂]
    rw [harg, qftProb_periodic]; rfl
  -- Nonnegativity and normalization of P₁ and P₂
  have hP₁_nn : ∀ u0 j, 0 ≤ P₁ u0 j := fun u0 j => qftProb_nonneg M₁ ψ₁ _
  have hP₂_nn : ∀ u0 k, 0 ≤ P₂ u0 k := fun u0 k => qftProb_nonneg M₂ ψ₂ _
  have hP₁_sum : ∀ u0 : Fin r, ∑ j : Fin M₁, P₁ u0 j = 1 := by
    intro u0
    have hnorm : ∑ a : Fin M₁, ‖ψ₁ a‖ ^ 2 = 1 := by
      have := topSineWeight_sq_sum hL2 hQ1
      rw [← this]
      refine Finset.sum_nbij (Fin.cast hM₁_eq) (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨b.cast hM₁_eq.symm, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun a _ => by rfl)
    have hrew : ∀ j : Fin M₁, P₁ u0 j = qftProb M₁ ψ₁ (((j : ℝ) - x₁ u0) / (M₁ : ℝ)) := by
      intro j; dsimp [P₁, x₁]; congr 1; field_simp [hM₁r_ne, hr_ne]; ring
    simp_rw [hrew]
    rw [qftProb_parseval (by omega) ψ₁ (x₁ u0), hnorm]
  have hP₂_sum : ∀ u0 : Fin r, ∑ k : Fin M₂, P₂ u0 k = 1 := by
    intro u0
    simp_rw [hP₂_eq u0]
    rw [sum_fin_eq_sum_centeredRange hM₂_pos (q₂ u0) (δ₂ u0)
      (fun v => midSineKernel M₂ (((v : ℝ) - δ₂ u0) / (M₂ : ℝ)))]
    exact midSine_sum_one hM₂_2 (δ₂ u0)
  -- Product measure per coordinate `p i (j, k) = P₁ (u i) j * P₂ (u i) k`
  let p : Fin n → Fin M₁ × Fin M₂ → ℝ := fun i jk => P₁ (u i) jk.1 * P₂ (u i) jk.2
  have hp_nn : ∀ i jk, 0 ≤ p i jk := fun i jk => mul_nonneg (hP₁_nn (u i) jk.1) (hP₂_nn (u i) jk.2)
  have hp_sum : ∀ i, ∑ jk : Fin M₁ × Fin M₂, p i jk = 1 := by
    intro i
    dsimp [p]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hP₂_sum (u i), mul_one]
    exact hP₁_sum (u i)
  let P : (Fin n → Fin M₁ × Fin M₂) → ℝ := fun ω => ∏ i : Fin n, p i (ω i)
  have hP_nn : ∀ ω, 0 ≤ P ω := fun ω => Finset.prod_nonneg (fun i _ => hp_nn i (ω i))
  have hP_sum : ∑ ω : Fin n → Fin M₁ × Fin M₂, P ω = 1 := prod_prob_sum_one p hp_sum
  -- Good events for register 1 and register 2
  let B₁ : ℕ := 2 ^ (ς - 1) - 1
  have hB₁_ge1 : 1 ≤ B₁ := by
    have : 2 ≤ 2 ^ (ς - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (ς - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let Good₁ : Fin r → Fin M₁ → Prop := fun u0 j => |fromFin M₁ (q₁ u0) (δ₁ u0) j| ≤ (B₁ : ℤ)
  let Good₂ : Fin r → Fin M₂ → Prop := fun u0 k => |fromFin M₂ (q₂ u0) (δ₂ u0) k| ≤ (B : ℤ)
  -- Key deterministic implication: `Good₁ u0 j` implies exact lattice error equals `|v₂ - δ₂|`
  have herr_of_good1 : ∀ (u0 : Fin r) (j : Fin M₁) (k : Fin M₂),
      Good₁ u0 j →
      ekeraLatticeErr r d M₁ M₂ (j, k) = |(fromFin M₂ (q₂ u0) (δ₂ u0) k : ℝ) - δ₂ u0| := by
    intro u0 j k hgood
    rcases fromFin_quot (q₁ u0) (δ₁ u0) j with ⟨m1, hm1⟩
    have hm1r : (j : ℝ) - (q₁ u0 : ℝ) = (fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ) + (m1 : ℝ) * (M₁ : ℝ) := by
      exact_mod_cast hm1
    have hfrac1 : (r : ℝ) * (j : ℝ) / (M₁ : ℝ) =
        (((r : ℤ) * m1 - (u0 : ℤ) : ℤ) : ℝ) +
        (r : ℝ) * ((fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ) - δ₁ u0) / (M₁ : ℝ) := by
      set v₁ : ℤ := fromFin M₁ (q₁ u0) (δ₁ u0) j
      have hm1r' : (j : ℝ) - (q₁ u0 : ℝ) = (v₁ : ℝ) + (m1 : ℝ) * (M₁ : ℝ) := hm1r
      have hδ1_eq : δ₁ u0 = -((u0 : ℝ) * (M₁ : ℝ) / (r : ℝ)) - (q₁ u0 : ℝ) := rfl
      push_cast; rw [hδ1_eq]
      field_simp [hM₁r_ne, hr_ne]
      linarith [congrArg (· * (r : ℝ)) hm1r']
    -- Bound the residual `< 1 / 2`
    have habs_v1 : |(fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ) - δ₁ u0| < (2 ^ (ς - 1) : ℝ) := by
      have hv1 : |(fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ)| ≤ (B₁ : ℝ) := by
        have := hgood; exact_mod_cast this
      have hB1r : (B₁ : ℝ) = (2 ^ (ς - 1) : ℝ) - 1 := by
        dsimp [B₁]
        have h1 : 1 ≤ 2 ^ (ς - 1) := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.cast_sub h1]; simp
      calc |(fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ) - δ₁ u0|
          ≤ |(fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ)| + |δ₁ u0| := abs_sub _ _
        _ ≤ (B₁ : ℝ) + 1 / 2 := add_le_add hv1 (hδ₁ u0)
        _ < (2 ^ (ς - 1) : ℝ) := by linarith [hB1r]
    have hres_lt : |(r : ℝ) * ((fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ) - δ₁ u0) / (M₁ : ℝ)| < 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hr_pos, abs_of_pos hM₁r_pos, div_lt_iff₀ hM₁r_pos]
      have hrm_r : (r : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast hrm
      have hM1_fac : (M₁ : ℝ) = 2 * (2 ^ m : ℝ) * (2 ^ (ς - 1) : ℝ) := by
        dsimp [M₁]
        have hnat : 2 ^ (m + ς) = 2 * 2 ^ m * 2 ^ (ς - 1) := by
          rw [show m + ς = (m + (ς - 1)) + 1 by omega, pow_succ', pow_add]; ring
        exact_mod_cast hnat
      rw [hM1_fac]
      have h1 : (r : ℝ) * |(fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ) - δ₁ u0| <
          (r : ℝ) * (2 ^ (ς - 1) : ℝ) := mul_lt_mul_of_pos_left habs_v1 hr_pos
      have h2 : (r : ℝ) * (2 ^ (ς - 1) : ℝ) < (2 ^ m : ℝ) * (2 ^ (ς - 1) : ℝ) :=
        mul_lt_mul_of_pos_right hrm_r (by positivity)
      linarith
    have hfloor : ⌊(r : ℝ) * (j : ℝ) / (M₁ : ℝ) + 1 / 2⌋ = (r : ℤ) * m1 - (u0 : ℤ) := by
      rw [hfrac1]
      have hrew : (((r : ℤ) * m1 - (u0 : ℤ) : ℤ) : ℝ) +
          (r : ℝ) * ((fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ) - δ₁ u0) / (M₁ : ℝ) + 1 / 2 =
          ((r : ℝ) * ((fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ) - δ₁ u0) / (M₁ : ℝ) + 1 / 2) +
          (((r : ℤ) * m1 - (u0 : ℤ) : ℤ) : ℝ) := by ring
      rw [hrew, Int.floor_add_intCast]
      have h0 : ⌊(r : ℝ) * ((fromFin M₁ (q₁ u0) (δ₁ u0) j : ℝ) - δ₁ u0) / (M₁ : ℝ) + 1 / 2⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        have := abs_lt.mp hres_lt
        exact ⟨by linarith, by linarith⟩
      rw [h0, zero_add]
    unfold ekeraLatticeErr
    rw [hfloor]
    rcases fromFin_quot (q₂ u0) (δ₂ u0) k with ⟨m2, hm2⟩
    have hm2r : (k : ℝ) - (q₂ u0 : ℝ) = (fromFin M₂ (q₂ u0) (δ₂ u0) k : ℝ) + (m2 : ℝ) * (M₂ : ℝ) := by
      exact_mod_cast hm2
    have harg2 : ((k : ℝ) / (M₂ : ℝ)) + ((d : ℝ) * (((r : ℤ) * m1 - (u0 : ℤ) : ℤ) : ℝ) / (r : ℝ)) =
        (((fromFin M₂ (q₂ u0) (δ₂ u0) k : ℝ) - δ₂ u0) / (M₂ : ℝ)) + (((d : ℤ) * m1 + m2 : ℤ) : ℝ) := by
      set v₂ : ℤ := fromFin M₂ (q₂ u0) (δ₂ u0) k
      have hm2r' : (k : ℝ) - (q₂ u0 : ℝ) = (v₂ : ℝ) + (m2 : ℝ) * (M₂ : ℝ) := hm2r
      have hδ2_eq : δ₂ u0 = (u0 : ℝ) * (d : ℝ) * (M₂ : ℝ) / (r : ℝ) - (q₂ u0 : ℝ) := rfl
      push_cast; rw [hδ2_eq]
      field_simp [hM₂r_ne, hr_ne]
      linarith [congrArg (· * (r : ℝ)) hm2r']
    rw [harg2, distToInt_add_int]
    have hmem2 := mem_centeredRange_bounds (δ₂ u0) (fromFin_mem hM₂_pos (q₂ u0) (δ₂ u0) k)
    have hlo : -(1 / 2 : ℝ) < ((fromFin M₂ (q₂ u0) (δ₂ u0) k : ℝ) - δ₂ u0) / (M₂ : ℝ) := by
      rw [lt_div_iff₀ hM₂r_pos]; linarith [hmem2.1]
    have hhi : ((fromFin M₂ (q₂ u0) (δ₂ u0) k : ℝ) - δ₂ u0) / (M₂ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hM₂r_pos]; linarith [hmem2.2]
    rw [distToInt_eq_abs_of_mem hlo hhi, abs_div, abs_of_pos hM₂r_pos]
    field_simp [hM₂r_ne]
  -- Marginal tail bounds for `¬ Good₁` and `¬ Good₂`
  have hbad1_bd : ∀ i : Fin n,
      ∑ jk : Fin M₁ × Fin M₂, (if ¬ Good₁ (u i) jk.1 then p i jk else 0) ≤ p_eta := by
    intro i
    have hsum_eq : ∑ jk : Fin M₁ × Fin M₂, (if ¬ Good₁ (u i) jk.1 then p i jk else 0) =
        ∑ j : Fin M₁, (if ¬ Good₁ (u i) j then P₁ (u i) j else 0) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro j _
      by_cases hj : Good₁ (u i) j
      · simp [hj]
      · simp only [hj, not_false_eq_true, ↓reduceIte, p]
        rw [← Finset.mul_sum, hP₂_sum (u i), mul_one]
    rw [hsum_eq]
    have hrew : ∑ j : Fin M₁, (if ¬ Good₁ (u i) j then P₁ (u i) j else 0) =
        ∑ v ∈ (centeredRange M₁ (δ₁ (u i))).filter (fun v : ℤ => (B₁ : ℤ) < |v|),
          topSineKernel (2 ^ w) (2 ^ (m + ς - w))
            (((v : ℝ) - δ₁ (u i)) / ((2 ^ w * 2 ^ (m + ς - w) : ℕ) : ℝ)) := by
      have h1 : ∀ j : Fin M₁, (if ¬ Good₁ (u i) j then P₁ (u i) j else 0) =
          (if (B₁ : ℤ) < |fromFin M₁ (q₁ (u i)) (δ₁ (u i)) j| then
            topSineKernel (2 ^ w) (2 ^ (m + ς - w))
              (((fromFin M₁ (q₁ (u i)) (δ₁ (u i)) j : ℝ) - δ₁ (u i)) / ((2 ^ w * 2 ^ (m + ς - w) : ℕ) : ℝ))
          else 0) := by
        intro j; simp only [Good₁, not_le, hP₁_eq (u i) j]
      simp_rw [h1]
      rw [sum_fin_eq_sum_centeredRange hM₁_pos (q₁ (u i)) (δ₁ (u i))
        (fun v => if (B₁ : ℤ) < |v| then
          topSineKernel (2 ^ w) (2 ^ (m + ς - w))
            (((v : ℝ) - δ₁ (u i)) / ((2 ^ w * 2 ^ (m + ς - w) : ℕ) : ℝ)) else 0),
        Finset.sum_filter]
    rw [hrew, hM₁_eq]
    have htail := topSine_tail_bound hL2 hQ1 (hδ₁ (u i)) hB₁_ge1
    have hB1_add : (B₁ : ℝ) + 1 / 2 = (2 ^ (ς - 1) : ℝ) - 1 / 2 := by
      dsimp [B₁]
      have h1 : 1 ≤ 2 ^ (ς - 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [hB1_add] at htail
    simpa [p_eta] using htail
  have hbad2_bd : ∀ i : Fin n,
      ∑ jk : Fin M₁ × Fin M₂, (if ¬ Good₂ (u i) jk.2 then p i jk else 0) ≤ p_trunc := by
    intro i
    have hsum_eq : ∑ jk : Fin M₁ × Fin M₂, (if ¬ Good₂ (u i) jk.2 then p i jk else 0) =
        ∑ k : Fin M₂, (if ¬ Good₂ (u i) k then P₂ (u i) k else 0) := by
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : Good₂ (u i) k
      · simp [hk]
      · simp only [hk, not_false_eq_true, ↓reduceIte, p]
        rw [← Finset.sum_mul, hP₁_sum (u i), one_mul]
    rw [hsum_eq]
    have hrew : ∑ k : Fin M₂, (if ¬ Good₂ (u i) k then P₂ (u i) k else 0) =
        ∑ v ∈ (centeredRange M₂ (δ₂ (u i))).filter (fun v : ℤ => (B : ℤ) < |v|),
          midSineKernel M₂ (((v : ℝ) - δ₂ (u i)) / (M₂ : ℝ)) := by
      have h1 : ∀ k : Fin M₂, (if ¬ Good₂ (u i) k then P₂ (u i) k else 0) =
          (if (B : ℤ) < |fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k| then
            midSineKernel M₂ (((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) / (M₂ : ℝ))
          else 0) := by
        intro k; simp only [Good₂, not_le, hP₂_eq (u i) k]
      simp_rw [h1]
      rw [sum_fin_eq_sum_centeredRange hM₂_pos (q₂ (u i)) (δ₂ (u i))
        (fun v => if (B : ℤ) < |v| then
          midSineKernel M₂ (((v : ℝ) - δ₂ (u i)) / (M₂ : ℝ)) else 0),
        Finset.sum_filter]
    rw [hrew]
    exact midSine_tail_cubic_bound hM₂_2 (hδ₂ (u i)) hB
  -- Truncated squared error variable `X i (j, k)`
  let X : Fin n → Fin M₁ × Fin M₂ → ℝ := fun i jk =>
    if Good₂ (u i) jk.2 then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) jk.2 : ℝ) - δ₂ (u i)) ^ 2 else 0
  have hX_nn : ∀ i jk, 0 ≤ X i jk := by
    intro i jk; dsimp [X]; split_ifs <;> positivity
  have hX_le : ∀ i jk, X i jk ≤ M_B := by
    intro i jk; dsimp [X, M_B]
    split_ifs with hg
    · have hv : |(fromFin M₂ (q₂ (u i)) (δ₂ (u i)) jk.2 : ℝ)| ≤ (B : ℝ) := by
        have := hg; exact_mod_cast this
      have habs : |(fromFin M₂ (q₂ (u i)) (δ₂ (u i)) jk.2 : ℝ) - δ₂ (u i)| ≤ (B : ℝ) + 1 / 2 :=
        (abs_sub _ _).trans (add_le_add hv (hδ₂ (u i)))
      rw [← sq_abs ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) jk.2 : ℝ) - δ₂ (u i))]
      nlinarith [abs_nonneg ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) jk.2 : ℝ) - δ₂ (u i))]
    · positivity
  have hX_mean : ∀ i, ∑ jk : Fin M₁ × Fin M₂, p i jk * X i jk ≤ 1 / 4 := by
    intro i
    have hmarg : ∑ jk : Fin M₁ × Fin M₂, p i jk * X i jk =
        ∑ k : Fin M₂, P₂ (u i) k *
          (if Good₂ (u i) k then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 2 else 0) := by
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro k _
      dsimp [p, X]
      have : ∀ j : Fin M₁,
          P₁ (u i) j * P₂ (u i) k *
            (if Good₂ (u i) k then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 2 else 0) =
          P₁ (u i) j * (P₂ (u i) k *
            (if Good₂ (u i) k then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 2 else 0)) :=
        fun j => by ring
      simp_rw [this, ← Finset.sum_mul, hP₁_sum (u i), one_mul]
    rw [hmarg]
    have hrew : ∑ k : Fin M₂, P₂ (u i) k *
        (if Good₂ (u i) k then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 2 else 0) =
        ∑ v ∈ (centeredRange M₂ (δ₂ (u i))).filter (fun v : ℤ => |v| ≤ (B : ℤ)),
          ((v : ℝ) - δ₂ (u i)) ^ 2 * midSineKernel M₂ (((v : ℝ) - δ₂ (u i)) / (M₂ : ℝ)) := by
      have h1 : ∀ k : Fin M₂, P₂ (u i) k *
          (if Good₂ (u i) k then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 2 else 0) =
          (if |fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k| ≤ (B : ℤ) then
            ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 2 *
              midSineKernel M₂ (((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) / (M₂ : ℝ))
          else 0) := by
        intro k; dsimp [Good₂]; rw [hP₂_eq (u i) k]; split_ifs <;> ring
      simp_rw [h1]
      rw [sum_fin_eq_sum_centeredRange hM₂_pos (q₂ (u i)) (δ₂ (u i))
        (fun v => if |v| ≤ (B : ℤ) then
          ((v : ℝ) - δ₂ (u i)) ^ 2 * midSineKernel M₂ (((v : ℝ) - δ₂ (u i)) / (M₂ : ℝ)) else 0),
        Finset.sum_filter]
    rw [hrew]
    calc ∑ v ∈ (centeredRange M₂ (δ₂ (u i))).filter (fun v : ℤ => |v| ≤ (B : ℤ)),
            ((v : ℝ) - δ₂ (u i)) ^ 2 * midSineKernel M₂ (((v : ℝ) - δ₂ (u i)) / (M₂ : ℝ))
        ≤ ∑ v ∈ centeredRange M₂ (δ₂ (u i)),
            ((v : ℝ) - δ₂ (u i)) ^ 2 * midSineKernel M₂ (((v : ℝ) - δ₂ (u i)) / (M₂ : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (sq_nonneg _) (midSineKernel_nonneg M₂ _))
      _ ≤ 1 / 4 := midSine_second_moment_le_quarter hM₂_2 (hδ₂ (u i))
  have hX_sq : ∀ i, ∑ jk : Fin M₁ × Fin M₂, p i jk * X i jk ^ 2 ≤ v₄ := by
    intro i
    have hmarg : ∑ jk : Fin M₁ × Fin M₂, p i jk * X i jk ^ 2 =
        ∑ k : Fin M₂, P₂ (u i) k *
          (if Good₂ (u i) k then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 4 else 0) := by
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro k _
      dsimp [p, X]
      have hsq_if : (if Good₂ (u i) k then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 2 else 0) ^ 2 =
          if Good₂ (u i) k then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 4 else 0 := by
        split_ifs <;> ring
      simp_rw [hsq_if]
      have : ∀ j : Fin M₁,
          P₁ (u i) j * P₂ (u i) k *
            (if Good₂ (u i) k then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 4 else 0) =
          P₁ (u i) j * (P₂ (u i) k *
            (if Good₂ (u i) k then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 4 else 0)) :=
        fun j => by ring
      simp_rw [this, ← Finset.sum_mul, hP₁_sum (u i), one_mul]
    rw [hmarg]
    have hrew : ∑ k : Fin M₂, P₂ (u i) k *
        (if Good₂ (u i) k then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 4 else 0) =
        ∑ v ∈ (centeredRange M₂ (δ₂ (u i))).filter (fun v : ℤ => |v| ≤ (B : ℤ)),
          ((v : ℝ) - δ₂ (u i)) ^ 4 * midSineKernel M₂ (((v : ℝ) - δ₂ (u i)) / (M₂ : ℝ)) := by
      have h1 : ∀ k : Fin M₂, P₂ (u i) k *
          (if Good₂ (u i) k then ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 4 else 0) =
          (if |fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k| ≤ (B : ℤ) then
            ((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) ^ 4 *
              midSineKernel M₂ (((fromFin M₂ (q₂ (u i)) (δ₂ (u i)) k : ℝ) - δ₂ (u i)) / (M₂ : ℝ))
          else 0) := by
        intro k; dsimp [Good₂]; rw [hP₂_eq (u i) k]; split_ifs <;> ring
      simp_rw [h1]
      rw [sum_fin_eq_sum_centeredRange hM₂_pos (q₂ (u i)) (δ₂ (u i))
        (fun v => if |v| ≤ (B : ℤ) then
          ((v : ℝ) - δ₂ (u i)) ^ 4 * midSineKernel M₂ (((v : ℝ) - δ₂ (u i)) / (M₂ : ℝ)) else 0),
        Finset.sum_filter]
    rw [hrew]
    exact midSine_trunc_fourth_moment_bound hM₂_2 (hδ₂ (u i)) hB
  -- Union bound decomposition of failure probability
  have hunion : 1 - succU ≤ (n : ℝ) * p_eta + (n : ℝ) * p_trunc +
      ∑ ω : Fin n → Fin M₁ × Fin M₂, (if C ≤ ∑ i : Fin n, X i (ω i) then P ω else 0) := by
    have hcomp : 1 - succU = ∑ ω : Fin n → Fin M₁ × Fin M₂,
        (if ¬ ((∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C) then P ω else 0) := by
      have hadd : succU + ∑ ω : Fin n → Fin M₁ × Fin M₂,
          (if ¬ ((∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C) then P ω else 0) = 1 := by
        dsimp [succU, P, p]
        rw [← Finset.sum_add_distrib]
        have : ∀ ω : Fin n → Fin M₁ × Fin M₂,
            (if (∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C then
              ∏ i : Fin n, (P₁ (u i) (ω i).1 * P₂ (u i) (ω i).2) else 0) +
            (if ¬ ((∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C) then
              ∏ i : Fin n, (P₁ (u i) (ω i).1 * P₂ (u i) (ω i).2) else 0) =
            ∏ i : Fin n, (P₁ (u i) (ω i).1 * P₂ (u i) (ω i).2) := by
          intro ω; split_ifs <;> ring
        simp_rw [this]
        exact hP_sum
      linarith
    rw [hcomp]
    have hpw : ∀ ω : Fin n → Fin M₁ × Fin M₂,
        (if ¬ ((∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C) then P ω else 0) ≤
        (∑ i : Fin n, (if ¬ Good₁ (u i) (ω i).1 then P ω else 0)) +
        (∑ i : Fin n, (if ¬ Good₂ (u i) (ω i).2 then P ω else 0)) +
        (if C ≤ ∑ i : Fin n, X i (ω i) then P ω else 0) := by
      intro ω
      have hnn1 : 0 ≤ ∑ i : Fin n, (if ¬ Good₁ (u i) (ω i).1 then P ω else 0) :=
        Finset.sum_nonneg (fun i _ => by by_cases h : Good₁ (u i) (ω i).1 <;> simp [h, hP_nn ω])
      have hnn2 : 0 ≤ ∑ i : Fin n, (if ¬ Good₂ (u i) (ω i).2 then P ω else 0) :=
        Finset.sum_nonneg (fun i _ => by by_cases h : Good₂ (u i) (ω i).2 <;> simp [h, hP_nn ω])
      have hnn3 : 0 ≤ (if C ≤ ∑ i : Fin n, X i (ω i) then P ω else 0) := by
        by_cases h : C ≤ ∑ i : Fin n, X i (ω i) <;> simp [h, hP_nn ω]
      by_cases hlt : (∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C
      · simp only [hlt, not_true_eq_false, ↓reduceIte]; linarith
      · simp only [hlt, not_false_eq_true, ↓reduceIte]
        by_cases hCge : C ≤ ∑ i : Fin n, X i (ω i)
        · simp only [hCge, ↓reduceIte]; linarith
        · simp only [hCge, ↓reduceIte]
          by_cases h1 : ∀ i : Fin n, Good₁ (u i) (ω i).1
          · by_cases h2 : ∀ i : Fin n, Good₂ (u i) (ω i).2
            · exfalso
              have heq_sum : ∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2 =
                  ∑ i : Fin n, X i (ω i) := by
                apply Finset.sum_congr rfl; intro i _
                rw [herr_of_good1 (u i) (ω i).1 (ω i).2 (h1 i)]
                dsimp [X]; simp only [h2 i, ↓reduceIte, sq_abs]
              have hC_lt : ∑ i : Fin n, X i (ω i) < C := lt_of_not_ge hCge
              exact hlt (by linarith)
            · push Not at h2
              rcases h2 with ⟨i₀, hi₀⟩
              have hle2 : P ω ≤ ∑ i : Fin n, (if ¬ Good₂ (u i) (ω i).2 then P ω else 0) := by
                have hterm := Finset.single_le_sum (f := fun i : Fin n =>
                  if ¬ Good₂ (u i) (ω i).2 then P ω else 0)
                  (fun i _ => by by_cases h : Good₂ (u i) (ω i).2 <;> simp [h, hP_nn ω])
                  (Finset.mem_univ i₀)
                simpa [hi₀] using hterm
              linarith
          · push Not at h1
            rcases h1 with ⟨i₀, hi₀⟩
            have hle1 : P ω ≤ ∑ i : Fin n, (if ¬ Good₁ (u i) (ω i).1 then P ω else 0) := by
              have hterm := Finset.single_le_sum (f := fun i : Fin n =>
                if ¬ Good₁ (u i) (ω i).1 then P ω else 0)
                (fun i _ => by by_cases h : Good₁ (u i) (ω i).1 <;> simp [h, hP_nn ω])
                (Finset.mem_univ i₀)
              simpa [hi₀] using hterm
            linarith
    calc ∑ ω : Fin n → Fin M₁ × Fin M₂,
            (if ¬ ((∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C) then P ω else 0)
        ≤ ∑ ω : Fin n → Fin M₁ × Fin M₂,
            ((∑ i : Fin n, (if ¬ Good₁ (u i) (ω i).1 then P ω else 0)) +
             (∑ i : Fin n, (if ¬ Good₂ (u i) (ω i).2 then P ω else 0)) +
             (if C ≤ ∑ i : Fin n, X i (ω i) then P ω else 0)) :=
          Finset.sum_le_sum (fun ω _ => hpw ω)
      _ = (∑ i : Fin n, ∑ ω : Fin n → Fin M₁ × Fin M₂, (if ¬ Good₁ (u i) (ω i).1 then P ω else 0)) +
          (∑ i : Fin n, ∑ ω : Fin n → Fin M₁ × Fin M₂, (if ¬ Good₂ (u i) (ω i).2 then P ω else 0)) +
          ∑ ω : Fin n → Fin M₁ × Fin M₂, (if C ≤ ∑ i : Fin n, X i (ω i) then P ω else 0) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1; congr 1 <;> exact Finset.sum_comm
      _ ≤ (n : ℝ) * p_eta + (n : ℝ) * p_trunc +
          ∑ ω : Fin n → Fin M₁ × Fin M₂, (if C ≤ ∑ i : Fin n, X i (ω i) then P ω else 0) := by
          have hs1 : ∑ i : Fin n, ∑ ω : Fin n → Fin M₁ × Fin M₂,
              (if ¬ Good₁ (u i) (ω i).1 then P ω else 0) ≤ (n : ℝ) * p_eta := by
            calc ∑ i : Fin n, ∑ ω : Fin n → Fin M₁ × Fin M₂,
                    (if ¬ Good₁ (u i) (ω i).1 then P ω else 0)
                = ∑ i : Fin n, ∑ jk : Fin M₁ × Fin M₂, (if ¬ Good₁ (u i) jk.1 then p i jk else 0) := by
                  apply Finset.sum_congr rfl; intro i _
                  have h1 : ∀ ω : Fin n → Fin M₁ × Fin M₂,
                      (if ¬ Good₁ (u i) (ω i).1 then P ω else 0) =
                      P ω * (if ¬ Good₁ (u i) (ω i).1 then 1 else 0) := by
                    intro ω; split_ifs <;> ring
                  have h2 : ∀ jk : Fin M₁ × Fin M₂,
                      (if ¬ Good₁ (u i) jk.1 then p i jk else 0) =
                      p i jk * (if ¬ Good₁ (u i) jk.1 then 1 else 0) := by
                    intro jk; split_ifs <;> ring
                  simp_rw [h1, h2]
                  exact prod_prob_coord_expect p hp_sum i (fun jk => if ¬ Good₁ (u i) jk.1 then 1 else 0)
              _ ≤ ∑ _i : Fin n, p_eta := Finset.sum_le_sum (fun i _ => hbad1_bd i)
              _ = (n : ℝ) * p_eta := by simp
          have hs2 : ∑ i : Fin n, ∑ ω : Fin n → Fin M₁ × Fin M₂,
              (if ¬ Good₂ (u i) (ω i).2 then P ω else 0) ≤ (n : ℝ) * p_trunc := by
            calc ∑ i : Fin n, ∑ ω : Fin n → Fin M₁ × Fin M₂,
                    (if ¬ Good₂ (u i) (ω i).2 then P ω else 0)
                = ∑ i : Fin n, ∑ jk : Fin M₁ × Fin M₂, (if ¬ Good₂ (u i) jk.2 then p i jk else 0) := by
                  apply Finset.sum_congr rfl; intro i _
                  have h1 : ∀ ω : Fin n → Fin M₁ × Fin M₂,
                      (if ¬ Good₂ (u i) (ω i).2 then P ω else 0) =
                      P ω * (if ¬ Good₂ (u i) (ω i).2 then 1 else 0) := by
                    intro ω; split_ifs <;> ring
                  have h2 : ∀ jk : Fin M₁ × Fin M₂,
                      (if ¬ Good₂ (u i) jk.2 then p i jk else 0) =
                      p i jk * (if ¬ Good₂ (u i) jk.2 then 1 else 0) := by
                    intro jk; split_ifs <;> ring
                  simp_rw [h1, h2]
                  exact prod_prob_coord_expect p hp_sum i (fun jk => if ¬ Good₂ (u i) jk.2 then 1 else 0)
              _ ≤ ∑ _i : Fin n, p_trunc := Finset.sum_le_sum (fun i _ => hbad2_bd i)
              _ = (n : ℝ) * p_trunc := by simp
          linarith
  -- Apply Cantelli and Bennett
  have hv4_nn : 0 ≤ v₄ := by
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hsub : 0 ≤ (B : ℝ) - 1 := by linarith
    dsimp [v₄]; positivity
  have hMB_pos : 0 < M_B := by dsimp [M_B]; positivity
  have hC' : (n : ℝ) * (1 / 4 : ℝ) < C := by linarith
  constructor
  · have hcant := finite_cantelli p hp_nn hp_sum X hv4_nn hX_mean hX_sq hC'
    have hrew : C - (n : ℝ) * (1 / 4 : ℝ) = C - (n : ℝ) / 4 := by ring
    rw [hrew] at hcant
    linarith
  · intro lam hlam
    have hben := finite_bennett p hp_nn hp_sum X (C := C) hMB_pos hlam hX_nn hX_le hX_mean hX_sq
    have hrew : lam * (1 / 4 : ℝ) = lam / 4 := by ring
    rw [hrew] at hben
    linarith

public theorem ekera_multirun_concentration_proof {m ℓ w ς n B r d : ℕ}
    (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (hw : 1 ≤ w) (hς : 2 ≤ ς) (hn : 1 ≤ n) (hB : 1 ≤ B)
    (hwm : w ≤ m + ς) (hςw : 2 ^ (ς - 1) < 2 ^ (w - 1)) (hBℓ : 2 * B < 2 ^ ℓ)
    (hr1 : 1 ≤ r) (hrm : r < 2 ^ m) (_hd : d < r) {C : ℝ} (hC : (n : ℝ) / 4 < C) :
    let M₁ := 2 ^ (m + ς); let M₂ := 2 ^ ℓ
    let ψ₁ : Fin M₁ → ℂ := fun a =>
      (topSineWeight (2 ^ w) (2 ^ (m + ς - w))
        (a.cast (by rw [← Nat.pow_add, Nat.add_sub_of_le hwm])) : ℂ)
    let ψ₂ : Fin M₂ → ℂ := fun b => (midSineWeight M₂ b : ℂ)
    let p_eta := 1 / (3 * Real.pi ^ 2 * ((2 ^ (ς - 1) : ℝ) - 1 / 2) ^ 3) +
      (5 / 2) * Real.sin (Real.pi / (2 * (2 ^ w : ℝ))) ^ 2
    let p_trunc := 1 / (3 * Real.pi ^ 2 * ((B : ℝ) + 1 / 2) ^ 3)
    let v₄ := 5 / 48 + 7 / (6 * Real.pi ^ 2) + 9 * ((B : ℝ) - 1) / (8 * Real.pi ^ 2)
    let M_B := ((B : ℝ) + 1 / 2) ^ 2
    let succProb := ∑ ω : Fin n → Fin M₁ × Fin M₂,
      if (∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C then
        ∏ i : Fin n, ekeraJointProb r d M₁ M₂ ψ₁ ψ₂ (ω i) else 0
    (1 - (n : ℝ) * p_eta - (n : ℝ) * p_trunc -
      (n : ℝ) * v₄ / ((n : ℝ) * v₄ + (C - (n : ℝ) / 4) ^ 2) ≤ succProb) ∧
    (∀ lam : ℝ, 0 < lam →
      1 - (n : ℝ) * p_eta - (n : ℝ) * p_trunc -
        Real.exp ((n : ℝ) * (lam / 4 +
          (Real.exp (lam * M_B) - 1 - lam * M_B) / M_B ^ 2 * v₄) - lam * C) ≤ succProb) := by
  intro M₁ M₂ ψ₁ ψ₂ p_eta p_trunc v₄ M_B succProb
  let P₁ : Fin r → Fin M₁ → ℝ := fun u0 j =>
    qftProb M₁ ψ₁ (((j : ℝ) / (M₁ : ℝ)) + ((u0 : ℝ) / (r : ℝ)))
  let P₂ : Fin r → Fin M₂ → ℝ := fun u0 k =>
    qftProb M₂ ψ₂ (((k : ℝ) / (M₂ : ℝ)) - ((u0 : ℝ) * (d : ℝ) / (r : ℝ)))
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrn_pos : (0 : ℝ) < (r : ℝ) ^ n := pow_pos hr_pos n
  have hrn_ne : (r : ℝ) ^ n ≠ 0 := ne_of_gt hrn_pos
  -- Average `succProb` over `u : Fin n → Fin r`
  have havg : succProb = (1 / (r : ℝ) ^ n) * ∑ u : Fin n → Fin r,
      ∑ ω : Fin n → Fin M₁ × Fin M₂,
        if (∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C then
          ∏ i : Fin n, (P₁ (u i) (ω i).1 * P₂ (u i) (ω i).2) else 0 := by
    have hprod : ∀ ω : Fin n → Fin M₁ × Fin M₂,
        ∏ i : Fin n, ekeraJointProb r d M₁ M₂ ψ₁ ψ₂ (ω i) =
        (1 / (r : ℝ) ^ n) * ∑ u : Fin n → Fin r,
          ∏ i : Fin n, (P₁ (u i) (ω i).1 * P₂ (u i) (ω i).2) := by
      intro ω
      unfold ekeraJointProb
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        one_div_pow, Fintype.prod_sum]
    dsimp [succProb]
    simp_rw [hprod]
    have hite : ∀ ω : Fin n → Fin M₁ × Fin M₂,
        (if (∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C then
          (1 / (r : ℝ) ^ n) * ∑ u : Fin n → Fin r,
            ∏ i : Fin n, (P₁ (u i) (ω i).1 * P₂ (u i) (ω i).2) else 0) =
        (1 / (r : ℝ) ^ n) * ∑ u : Fin n → Fin r,
          (if (∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C then
            ∏ i : Fin n, (P₁ (u i) (ω i).1 * P₂ (u i) (ω i).2) else 0) := by
      intro ω; split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hcard : (Fintype.card (Fin n → Fin r) : ℝ) = (r : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hlift : ∀ LB : ℝ,
      (∀ u : Fin n → Fin r, LB ≤ ∑ ω : Fin n → Fin M₁ × Fin M₂,
        if (∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C then
          ∏ i : Fin n, (P₁ (u i) (ω i).1 * P₂ (u i) (ω i).2) else 0) →
      LB ≤ succProb := by
    intro LB hLB
    rw [havg]
    calc LB = (1 / (r : ℝ) ^ n) * ((Fintype.card (Fin n → Fin r) : ℝ) * LB) := by
            rw [hcard]; field_simp [hrn_ne]
      _ = (1 / (r : ℝ) ^ n) * ∑ _u : Fin n → Fin r, LB := by simp
      _ ≤ (1 / (r : ℝ) ^ n) * ∑ u : Fin n → Fin r,
            ∑ ω : Fin n → Fin M₁ × Fin M₂,
              if (∑ i : Fin n, ekeraLatticeErr r d M₁ M₂ (ω i) ^ 2) < C then
                ∏ i : Fin n, (P₁ (u i) (ω i).1 * P₂ (u i) (ω i).2) else 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => hLB u)) (by positivity)
  constructor
  · exact hlift _ (fun u => (ekera_fixed_u_bounds hm hℓ hw hς hn hB hwm hςw hBℓ hr1 hrm hC u).1)
  · intro lam hlam
    exact hlift _ (fun u => (ekera_fixed_u_bounds hm hℓ hw hς hn hB hwm hςw hBℓ hr1 hrm hC u).2 lam hlam)

end Theorem5Proof

/-! ## Section 4: Proof of Theorem 6 (Certified `secp256k1` Fleet Reduction) -/

section Theorem6Proof

private lemma ballVol_21_eq {S : ℝ} (hS : 0 ≤ S) :
    ballVol 21 (Real.sqrt S) = (2 ^ 11 * Real.pi ^ 10 / 13749310575) * (S ^ 10 * Real.sqrt S) := by
  unfold ballVol
  have hpi_pow : Real.pi ^ ((21 : ℝ) / 2) = Real.pi ^ 10 * Real.sqrt Real.pi := by
    rw [show (21 : ℝ) / 2 = (10 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hgam : Real.Gamma ((21 : ℝ) / 2 + 1) = (13749310575 : ℝ) * Real.sqrt Real.pi / 2 ^ 11 := by
    have harg : (21 : ℝ) / 2 + 1 = ((10 : ℕ) : ℝ) + 1 + 1 / 2 := by norm_num
    rw [harg, Real.Gamma_nat_add_one_add_half 10]
    have hdf : Nat.doubleFactorial (2 * 10 + 1) = 13749310575 := by decide
    rw [hdf]; norm_num
  have hsq_pow : Real.sqrt S ^ 21 = S ^ 10 * Real.sqrt S := by
    rw [show (21 : ℕ) = 2 * 10 + 1 by norm_num, pow_succ, pow_mul, Real.sq_sqrt hS]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  simp only [Nat.cast_ofNat]
  rw [hpi_pow, hgam, hsq_pow]
  field_simp [hsqrt_ne]

private lemma ballVol_20_eq {S : ℝ} (hS : 0 ≤ S) :
    ballVol 20 (Real.sqrt S) = (Real.pi ^ 10 / 3628800) * S ^ 10 := by
  unfold ballVol
  have hpi_pow : Real.pi ^ ((20 : ℝ) / 2) = Real.pi ^ 10 := by
    rw [show (20 : ℝ) / 2 = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hgam : Real.Gamma ((20 : ℝ) / 2 + 1) = 3628800 := by
    have harg : (20 : ℝ) / 2 + 1 = ((10 : ℕ) : ℝ) + 1 := by norm_num
    rw [harg, Real.Gamma_nat_eq_factorial 10]
    have hfac : Nat.factorial 10 = 3628800 := by decide
    rw [hfac]; norm_num
  have hsq_pow : Real.sqrt S ^ 20 = S ^ 10 := by
    rw [show (20 : ℕ) = 2 * 10 by norm_num, pow_mul, Real.sq_sqrt hS]
  simp only [Nat.cast_ofNat]
  rw [hpi_pow, hgam, hsq_pow]

private lemma ekeraVolQuotient_20_lt_two {sumSq dFrac : ℝ}
    (hS_nn : 0 ≤ sumSq) (hS_lt : sumSq < 108) (hd_nn : 0 ≤ dFrac) (hd_lt : dFrac < 1) :
    ekeraVolQuotient 256 16 20 sumSq dFrac < 2 := by
  unfold ekeraVolQuotient
  have harg_nn : 0 ≤ sumSq + dFrac ^ 2 := by positivity
  have harg_lt : sumSq + dFrac ^ 2 < 109 := by nlinarith
  rw [show (20 : ℕ) + 1 = 21 from rfl, ballVol_21_eq harg_nn]
  have hpow_le : (sumSq + dFrac ^ 2) ^ 10 ≤ (109 : ℝ) ^ 10 :=
    pow_le_pow_left₀ harg_nn (le_of_lt harg_lt) 10
  have hsqrt_lt : Real.sqrt (sumSq + dFrac ^ 2) < 10.4404 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [show (109 : ℝ) < 10.4404 ^ 2 by norm_num]
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi10_lt : Real.pi ^ 10 < 3.1416 ^ 10 :=
    pow_lt_pow_left₀ hpi_lt (le_of_lt Real.pi_pos) (by norm_num)
  have hfac1 : (2 ^ 11 * Real.pi ^ 10 / 13749310575) *
      ((sumSq + dFrac ^ 2) ^ 10 * Real.sqrt (sumSq + dFrac ^ 2)) <
      (2 ^ 11 * 3.1416 ^ 10 / 13749310575) * (109 ^ 10 * 10.4404) := by
    have h1 : 2 ^ 11 * Real.pi ^ 10 / 13749310575 < 2 ^ 11 * 3.1416 ^ 10 / 13749310575 := by
      gcongr
    have h2 : (sumSq + dFrac ^ 2) ^ 10 * Real.sqrt (sumSq + dFrac ^ 2) < 109 ^ 10 * 10.4404 := by
      calc (sumSq + dFrac ^ 2) ^ 10 * Real.sqrt (sumSq + dFrac ^ 2)
          ≤ 109 ^ 10 * Real.sqrt (sumSq + dFrac ^ 2) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)
        _ < 109 ^ 10 * 10.4404 := mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
    calc (2 ^ 11 * Real.pi ^ 10 / 13749310575) *
            ((sumSq + dFrac ^ 2) ^ 10 * Real.sqrt (sumSq + dFrac ^ 2))
        ≤ (2 ^ 11 * Real.pi ^ 10 / 13749310575) * (109 ^ 10 * 10.4404) :=
          mul_le_mul_of_nonneg_left (le_of_lt h2) (by positivity)
      _ < (2 ^ 11 * 3.1416 ^ 10 / 13749310575) * (109 ^ 10 * 10.4404) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
  have hpow_ratio : (2 : ℝ) ^ 256 / (2 : ℝ) ^ (20 * 16) = 1 / (2 : ℝ) ^ 64 := by
    rw [show 20 * 16 = 256 + 64 by norm_num, pow_add]
    have hne : (2 : ℝ) ^ 256 ≠ 0 := by positivity
    field_simp [hne]
  rw [hpow_ratio]
  have hmul := mul_lt_mul_of_pos_right hfac1 (show (0 : ℝ) < 1 / (2 : ℝ) ^ 64 by positivity)
  linarith [show (2 ^ 11 * 3.1416 ^ 10 / 13749310575) * (109 ^ 10 * 10.4404) * (1 / (2 : ℝ) ^ 64) < 2 by
    norm_num]

private lemma ekeraVolQuotient_19_lt_two {sumSq dFrac : ℝ}
    (hS_nn : 0 ≤ sumSq) (hS_lt : sumSq < 42) (hd_nn : 0 ≤ dFrac) (hd_lt : dFrac < 1) :
    ekeraVolQuotient 256 16 19 sumSq dFrac < 2 := by
  unfold ekeraVolQuotient
  have harg_nn : 0 ≤ sumSq + dFrac ^ 2 := by positivity
  have harg_lt : sumSq + dFrac ^ 2 < 43 := by nlinarith
  rw [show (19 : ℕ) + 1 = 20 from rfl, ballVol_20_eq harg_nn]
  have hpow_lt : (sumSq + dFrac ^ 2) ^ 10 < (43 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ harg_lt harg_nn (by norm_num)
  have hpi10_lt : Real.pi ^ 10 < 3.1416 ^ 10 :=
    pow_lt_pow_left₀ Real.pi_lt_d4 (le_of_lt Real.pi_pos) (by norm_num)
  have hfac1 : (Real.pi ^ 10 / 3628800) * (sumSq + dFrac ^ 2) ^ 10 <
      (3.1416 ^ 10 / 3628800) * 43 ^ 10 := by
    have h1 : Real.pi ^ 10 / 3628800 < 3.1416 ^ 10 / 3628800 := by gcongr
    calc (Real.pi ^ 10 / 3628800) * (sumSq + dFrac ^ 2) ^ 10
        ≤ (Real.pi ^ 10 / 3628800) * 43 ^ 10 :=
          mul_le_mul_of_nonneg_left (le_of_lt hpow_lt) (by positivity)
      _ < (3.1416 ^ 10 / 3628800) * 43 ^ 10 :=
          mul_lt_mul_of_pos_right h1 (by positivity)
  have hpow_ratio : (2 : ℝ) ^ 256 / (2 : ℝ) ^ (19 * 16) = 1 / (2 : ℝ) ^ 48 := by
    rw [show 19 * 16 = 256 + 48 by norm_num, pow_add]
    have hne : (2 : ℝ) ^ 256 ≠ 0 := by positivity
    field_simp [hne]
  rw [hpow_ratio]
  have hmul := mul_lt_mul_of_pos_right hfac1 (show (0 : ℝ) < 1 / (2 : ℝ) ^ 48 by positivity)
  linarith [show (3.1416 ^ 10 / 3628800) * 43 ^ 10 * (1 / (2 : ℝ) ^ 48) < 2 by norm_num]

private lemma ekeraJointProb_nonneg (r d M₁ M₂ : ℕ) (ψ₁ : Fin M₁ → ℂ) (ψ₂ : Fin M₂ → ℂ)
    (jk : Fin M₁ × Fin M₂) : 0 ≤ ekeraJointProb r d M₁ M₂ ψ₁ ψ₂ jk := by
  unfold ekeraJointProb
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (qftProb_nonneg _ _ _) (qftProb_nonneg _ _ _))

private lemma sin_sq_le_sq_of_nonneg_le_pi {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    Real.sin x ^ 2 ≤ x ^ 2 := by
  have h1 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
  have h2 : Real.sin x ≤ x := Real.sin_le hx0
  nlinarith

public theorem secp256k1_fleet_reduction_certified_proof {d : ℕ} (hd : d < secp256k1_r) :
    (let M₁ := 2 ^ (256 + 4); let M₂ := 2 ^ 16
     let ψ₁ : Fin M₁ → ℂ := fun a =>
       (topSineWeight (2 ^ 16) (2 ^ 244) (a.cast (by rw [← Nat.pow_add])) : ℂ)
     let ψ₂ : Fin M₂ → ℂ := fun b => (midSineWeight M₂ b : ℂ)
     (995 : ℝ) / 1000 ≤ ∑ ω : Fin 20 → Fin M₁ × Fin M₂,
       if ekeraVolQuotient 256 16 20
           (∑ i : Fin 20, ekeraLatticeErr secp256k1_r d M₁ M₂ (ω i) ^ 2)
           ((d : ℝ) / (2 ^ 256 : ℝ)) < 2 then
         ∏ i : Fin 20, ekeraJointProb secp256k1_r d M₁ M₂ ψ₁ ψ₂ (ω i) else 0) ∧
    (let M₁ := 2 ^ (256 + 5); let M₂ := 2 ^ 16
     let ψ₁ : Fin M₁ → ℂ := fun a =>
       (topSineWeight (2 ^ 16) (2 ^ 245) (a.cast (by rw [← Nat.pow_add])) : ℂ)
     let ψ₂ : Fin M₂ → ℂ := fun b => (midSineWeight M₂ b : ℂ)
     (99 : ℝ) / 100 ≤ ∑ ω : Fin 19 → Fin M₁ × Fin M₂,
       if ekeraVolQuotient 256 16 19
           (∑ i : Fin 19, ekeraLatticeErr secp256k1_r d M₁ M₂ (ω i) ^ 2)
           ((d : ℝ) / (2 ^ 256 : ℝ)) < 2 then
         ∏ i : Fin 19, ekeraJointProb secp256k1_r d M₁ M₂ ψ₁ ψ₂ (ω i) else 0) := by
  have hr1 : 1 ≤ secp256k1_r := by unfold secp256k1_r; norm_num
  have hrm : secp256k1_r < 2 ^ 256 := by unfold secp256k1_r; norm_num
  have hd_frac_nn : 0 ≤ (d : ℝ) / (2 ^ 256 : ℝ) := by positivity
  have hd_frac_lt : (d : ℝ) / (2 ^ 256 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have : d < 2 ^ 256 := lt_trans hd hrm
    exact_mod_cast this
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hsin_w : Real.sin (Real.pi / (2 * (2 ^ 16 : ℝ))) ^ 2 ≤ (3.1416 / (2 * (2 ^ 16 : ℝ))) ^ 2 := by
    have hx0 : 0 ≤ Real.pi / (2 * (2 ^ 16 : ℝ)) := by positivity
    have hxpi : Real.pi / (2 * (2 ^ 16 : ℝ)) ≤ Real.pi := by
      have : (1 : ℝ) ≤ 2 * (2 ^ 16 : ℝ) := by norm_num
      exact div_le_self (le_of_lt Real.pi_pos) this
    calc Real.sin (Real.pi / (2 * (2 ^ 16 : ℝ))) ^ 2
        ≤ (Real.pi / (2 * (2 ^ 16 : ℝ))) ^ 2 := sin_sq_le_sq_of_nonneg_le_pi hx0 hxpi
      _ ≤ (3.1416 / (2 * (2 ^ 16 : ℝ))) ^ 2 := by
          have : Real.pi / (2 * (2 ^ 16 : ℝ)) ≤ 3.1416 / (2 * (2 ^ 16 : ℝ)) := by gcongr
          nlinarith
  constructor
  · -- Part 1: `n = 20, ς = 4, w = 16, ℓ = 16, B = 9, C = 108` via Cantelli
    intro M₁ M₂ ψ₁ ψ₂
    have hconc := (ekera_multirun_concentration_proof (m := 256) (ℓ := 16) (w := 16) (ς := 4)
      (n := 20) (B := 9) (r := secp256k1_r) (d := d) (C := 108)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hr1 hrm hd (by norm_num)).1
    have hmono :
        (∑ ω : Fin 20 → Fin M₁ × Fin M₂,
          if (∑ i : Fin 20, ekeraLatticeErr secp256k1_r d M₁ M₂ (ω i) ^ 2) < 108 then
            ∏ i : Fin 20, ekeraJointProb secp256k1_r d M₁ M₂ ψ₁ ψ₂ (ω i) else 0) ≤
        (∑ ω : Fin 20 → Fin M₁ × Fin M₂,
          if ekeraVolQuotient 256 16 20
              (∑ i : Fin 20, ekeraLatticeErr secp256k1_r d M₁ M₂ (ω i) ^ 2)
              ((d : ℝ) / (2 ^ 256 : ℝ)) < 2 then
            ∏ i : Fin 20, ekeraJointProb secp256k1_r d M₁ M₂ ψ₁ ψ₂ (ω i) else 0) := by
      apply Finset.sum_le_sum; intro ω _
      have hprod_nn : 0 ≤ ∏ i : Fin 20, ekeraJointProb secp256k1_r d M₁ M₂ ψ₁ ψ₂ (ω i) :=
        Finset.prod_nonneg (fun i _ => ekeraJointProb_nonneg _ _ _ _ _ _ _)
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        exact ekeraVolQuotient_20_lt_two
          (Finset.sum_nonneg (fun i _ => sq_nonneg _)) h1 hd_frac_nn hd_frac_lt
      · exact hprod_nn
      · exact le_rfl
    -- Numerical bounds on `p_eta`, `p_trunc`, `v₄`, and Cantelli term
    let p_eta : ℝ := 1 / (3 * Real.pi ^ 2 * ((2 ^ (4 - 1) : ℝ) - 1 / 2) ^ 3) +
      (5 / 2) * Real.sin (Real.pi / (2 * (2 ^ 16 : ℝ))) ^ 2
    let p_trunc : ℝ := 1 / (3 * Real.pi ^ 2 * ((9 : ℝ) + 1 / 2) ^ 3)
    let v₄ : ℝ := 5 / 48 + 7 / (6 * Real.pi ^ 2) + 9 * ((9 : ℝ) - 1) / (8 * Real.pi ^ 2)
    have hp_eta_le : p_eta ≤ 1 / (3 * 3.1415 ^ 2 * (15 / 2) ^ 3) +
        (5 / 2) * (3.1416 / (2 * (2 ^ 16 : ℝ))) ^ 2 := by
      dsimp [p_eta]
      have h1 : 1 / (3 * Real.pi ^ 2 * ((2 ^ (4 - 1) : ℝ) - 1 / 2) ^ 3) ≤
          1 / (3 * 3.1415 ^ 2 * (15 / 2) ^ 3) := by
        have heq : ((2 ^ (4 - 1) : ℝ) - 1 / 2) = 15 / 2 := by norm_num
        rw [heq]; gcongr
      linarith [mul_le_mul_of_nonneg_left hsin_w (show (0 : ℝ) ≤ 5 / 2 by norm_num)]
    have hp_trunc_le : p_trunc ≤ 1 / (3 * 3.1415 ^ 2 * (19 / 2) ^ 3) := by
      dsimp [p_trunc]
      rw [show (9 : ℝ) + 1 / 2 = 19 / 2 by norm_num]; gcongr
    have hv4_le : v₄ ≤ 5 / 48 + 7 / (6 * 3.1415 ^ 2) + 9 * 8 / (8 * 3.1415 ^ 2) := by
      dsimp [v₄]
      have h1 : 7 / (6 * Real.pi ^ 2) ≤ 7 / (6 * 3.1415 ^ 2) := by gcongr
      have h2 : 9 * ((9 : ℝ) - 1) / (8 * Real.pi ^ 2) ≤ 9 * 8 / (8 * 3.1415 ^ 2) := by
        rw [show (9 : ℝ) - 1 = 8 by norm_num]; gcongr
      linarith
    have hv4_nn : 0 ≤ v₄ := by dsimp [v₄]; norm_num; positivity
    let v4_hi : ℝ := 5 / 48 + 7 / (6 * 3.1415 ^ 2) + 9 * 8 / (8 * 3.1415 ^ 2)
    have hcant_le : (20 : ℝ) * v₄ / ((20 : ℝ) * v₄ + (108 - (20 : ℝ) / 4) ^ 2) ≤
        (20 : ℝ) * v4_hi / ((20 : ℝ) * v4_hi + (108 - (20 : ℝ) / 4) ^ 2) := by
      have hden1 : 0 < (20 : ℝ) * v₄ + (108 - (20 : ℝ) / 4) ^ 2 := by positivity
      have hden2 : 0 < (20 : ℝ) * v4_hi + (108 - (20 : ℝ) / 4) ^ 2 := by dsimp [v4_hi]; positivity
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith [hv4_le]
    have hnum : (995 : ℝ) / 1000 ≤
        1 - 20 * (1 / (3 * 3.1415 ^ 2 * (15 / 2) ^ 3) + (5 / 2) * (3.1416 / (2 * (2 ^ 16 : ℝ))) ^ 2) -
        20 * (1 / (3 * 3.1415 ^ 2 * (19 / 2) ^ 3)) -
        (20 : ℝ) * v4_hi / ((20 : ℝ) * v4_hi + (108 - (20 : ℝ) / 4) ^ 2) := by
      dsimp [v4_hi]; norm_num
    have hlb : (995 : ℝ) / 1000 ≤
        1 - (20 : ℝ) * p_eta - (20 : ℝ) * p_trunc -
        (20 : ℝ) * v₄ / ((20 : ℝ) * v₄ + (108 - (20 : ℝ) / 4) ^ 2) := by
      linarith [hp_eta_le, hp_trunc_le, hcant_le, hnum]
    exact hlb.trans (hconc.trans hmono)
  · -- Part 2: `n = 19, ς = 5, w = 16, ℓ = 16, B = 4, C = 42, lam = 16/81` via Bennett
    intro M₁ M₂ ψ₁ ψ₂
    have hconc := (ekera_multirun_concentration_proof (m := 256) (ℓ := 16) (w := 16) (ς := 5)
      (n := 19) (B := 4) (r := secp256k1_r) (d := d) (C := 42)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hr1 hrm hd (by norm_num)).2
      (16 / 81) (by norm_num)
    have hmono :
        (∑ ω : Fin 19 → Fin M₁ × Fin M₂,
          if (∑ i : Fin 19, ekeraLatticeErr secp256k1_r d M₁ M₂ (ω i) ^ 2) < 42 then
            ∏ i : Fin 19, ekeraJointProb secp256k1_r d M₁ M₂ ψ₁ ψ₂ (ω i) else 0) ≤
        (∑ ω : Fin 19 → Fin M₁ × Fin M₂,
          if ekeraVolQuotient 256 16 19
              (∑ i : Fin 19, ekeraLatticeErr secp256k1_r d M₁ M₂ (ω i) ^ 2)
              ((d : ℝ) / (2 ^ 256 : ℝ)) < 2 then
            ∏ i : Fin 19, ekeraJointProb secp256k1_r d M₁ M₂ ψ₁ ψ₂ (ω i) else 0) := by
      apply Finset.sum_le_sum; intro ω _
      have hprod_nn : 0 ≤ ∏ i : Fin 19, ekeraJointProb secp256k1_r d M₁ M₂ ψ₁ ψ₂ (ω i) :=
        Finset.prod_nonneg (fun i _ => ekeraJointProb_nonneg _ _ _ _ _ _ _)
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        exact ekeraVolQuotient_19_lt_two
          (Finset.sum_nonneg (fun i _ => sq_nonneg _)) h1 hd_frac_nn hd_frac_lt
      · exact hprod_nn
      · exact le_rfl
    let p_eta : ℝ := 1 / (3 * Real.pi ^ 2 * ((2 ^ (5 - 1) : ℝ) - 1 / 2) ^ 3) +
      (5 / 2) * Real.sin (Real.pi / (2 * (2 ^ 16 : ℝ))) ^ 2
    let p_trunc : ℝ := 1 / (3 * Real.pi ^ 2 * ((4 : ℝ) + 1 / 2) ^ 3)
    let v₄ : ℝ := 5 / 48 + 7 / (6 * Real.pi ^ 2) + 9 * ((4 : ℝ) - 1) / (8 * Real.pi ^ 2)
    let M_B : ℝ := ((4 : ℝ) + 1 / 2) ^ 2
    have hp_eta_le : p_eta ≤ 1 / (3 * 3.1415 ^ 2 * (31 / 2) ^ 3) +
        (5 / 2) * (3.1416 / (2 * (2 ^ 16 : ℝ))) ^ 2 := by
      dsimp [p_eta]
      have h1 : 1 / (3 * Real.pi ^ 2 * ((2 ^ (5 - 1) : ℝ) - 1 / 2) ^ 3) ≤
          1 / (3 * 3.1415 ^ 2 * (31 / 2) ^ 3) := by
        have heq : ((2 ^ (5 - 1) : ℝ) - 1 / 2) = 31 / 2 := by norm_num
        rw [heq]; gcongr
      linarith [mul_le_mul_of_nonneg_left hsin_w (show (0 : ℝ) ≤ 5 / 2 by norm_num)]
    have hp_trunc_le : p_trunc ≤ 1 / (3 * 3.1415 ^ 2 * (9 / 2) ^ 3) := by
      dsimp [p_trunc]
      rw [show (4 : ℝ) + 1 / 2 = 9 / 2 by norm_num]; gcongr
    let v4_hi : ℝ := 5 / 48 + 7 / (6 * 3.1415 ^ 2) + 9 * 3 / (8 * 3.1415 ^ 2)
    have hv4_le : v₄ ≤ v4_hi := by
      dsimp [v₄, v4_hi]
      have h1 : 7 / (6 * Real.pi ^ 2) ≤ 7 / (6 * 3.1415 ^ 2) := by gcongr
      have h2 : 9 * ((4 : ℝ) - 1) / (8 * Real.pi ^ 2) ≤ 9 * 3 / (8 * 3.1415 ^ 2) := by
        rw [show (4 : ℝ) - 1 = 3 by norm_num]; gcongr
      linarith
    have hv4_nn : 0 ≤ v₄ := by dsimp [v₄]; norm_num; positivity
    have hlam_MB : (16 / 81 : ℝ) * M_B = 4 := by dsimp [M_B]; norm_num
    have hexp4_lt : Real.exp 4 < 2.7182818286 ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hexp_arg_le :
        (19 : ℝ) * ((16 / 81 : ℝ) / 4 +
          (Real.exp ((16 / 81 : ℝ) * M_B) - 1 - (16 / 81 : ℝ) * M_B) / M_B ^ 2 * v₄) -
          (16 / 81 : ℝ) * 42 ≤ -6 := by
      rw [hlam_MB]
      have hphi_nn : 0 ≤ (Real.exp 4 - 1 - 4) / M_B ^ 2 := by
        have : (4 : ℝ) + 1 ≤ Real.exp 4 := Real.add_one_le_exp 4
        exact div_nonneg (by linarith) (sq_nonneg _)
      have hphi_lt : (Real.exp 4 - 1 - 4) / M_B ^ 2 ≤ (2.7182818286 ^ 4 - 5) / (81 / 4) ^ 2 := by
        have hMB_eq : M_B = 81 / 4 := by dsimp [M_B]; norm_num
        rw [hMB_eq]
        exact div_le_div_of_nonneg_right (by linarith [hexp4_lt]) (by positivity)
      have hprod_le : (Real.exp 4 - 1 - 4) / M_B ^ 2 * v₄ ≤
          (2.7182818286 ^ 4 - 5) / (81 / 4) ^ 2 * v4_hi :=
        mul_le_mul hphi_lt hv4_le hv4_nn (by norm_num)
      have hnum_exp :
          (19 : ℝ) * ((16 / 81 : ℝ) / 4 + (2.7182818286 ^ 4 - 5) / (81 / 4) ^ 2 * v4_hi) -
          (16 / 81 : ℝ) * 42 ≤ -6 := by dsimp [v4_hi]; norm_num
      linarith
    have hben_le :
        Real.exp ((19 : ℝ) * ((16 / 81 : ℝ) / 4 +
          (Real.exp ((16 / 81 : ℝ) * M_B) - 1 - (16 / 81 : ℝ) * M_B) / M_B ^ 2 * v₄) -
          (16 / 81 : ℝ) * 42) ≤ 1 / 2.7182818283 ^ 6 := by
      calc Real.exp ((19 : ℝ) * ((16 / 81 : ℝ) / 4 +
              (Real.exp ((16 / 81 : ℝ) * M_B) - 1 - (16 / 81 : ℝ) * M_B) / M_B ^ 2 * v₄) -
              (16 / 81 : ℝ) * 42)
          ≤ Real.exp (-6) := Real.exp_le_exp.mpr hexp_arg_le
        _ = 1 / Real.exp 1 ^ 6 := by
            rw [Real.exp_neg, show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul, one_div]
        _ ≤ 1 / 2.7182818283 ^ 6 := by
            have hpow : (2.7182818283 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
              pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
            exact one_div_le_one_div_of_le (by positivity) (le_of_lt hpow)
    have hnum : (99 : ℝ) / 100 ≤
        1 - 19 * (1 / (3 * 3.1415 ^ 2 * (31 / 2) ^ 3) + (5 / 2) * (3.1416 / (2 * (2 ^ 16 : ℝ))) ^ 2) -
        19 * (1 / (3 * 3.1415 ^ 2 * (9 / 2) ^ 3)) -
        1 / 2.7182818283 ^ 6 := by norm_num
    have hlb : (99 : ℝ) / 100 ≤
        1 - (19 : ℝ) * p_eta - (19 : ℝ) * p_trunc -
        Real.exp ((19 : ℝ) * ((16 / 81 : ℝ) / 4 +
          (Real.exp ((16 / 81 : ℝ) * M_B) - 1 - (16 / 81 : ℝ) * M_B) / M_B ^ 2 * v₄) -
          (16 / 81 : ℝ) * 42) := by
      linarith [hp_eta_le, hp_trunc_le, hben_le, hnum]
    exact hlb.trans (hconc.trans hmono)

end Theorem6Proof

end ShorWindowed
