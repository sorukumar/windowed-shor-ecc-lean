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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Exact Midpoint & Dirichlet Sine QFT Kernels, Quartic Decay, and Dual Wirtinger Optimality

Machine-checked proofs of Theorems 1 and 2, plus reusable QFT and analytic inequalities
consumed by `MomentsAndTopSine.lean`:
- Theorem 1 (`midSineKernel_closed_form_and_quartic_bound_proof`): unit norm, standard DSP
  closed form and removable singularities at `± 1/(2N)`, finite-`N` constant-1 quartic upper
  bound via monotonicity of `csc z - 1/z`, and the contrasting quadratic lower bound for the
  flat Hadamard window.
- Theorem 2 (`discrete_wirtinger_dual_optimality_proof`): exact phase-error formula, unique
  average-case Dirichlet optimality (formalizing Berry–Wiseman 2000) via the discrete Picone
  identity, and exact minimax optimality of the midpoint sine state.
-/

namespace ShorWindowed

section ComplexGeomAndTrig

public lemma qftProb_periodic (N : ℕ) (ψ : Fin N → ℂ) (θ : ℝ) (m : ℤ) :
    qftProb N ψ (θ + (m : ℝ)) = qftProb N ψ θ := by
  unfold qftProb
  congr 3
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have h : (2 * Real.pi * Complex.I * (a : ℂ) * ((θ + (m : ℝ) : ℝ) : ℂ)) =
      (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ)) +
      ((a.val : ℤ) * m : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

public lemma qftProb_nonneg (N : ℕ) (ψ : Fin N → ℂ) (θ : ℝ) : 0 ≤ qftProb N ψ θ := by
  unfold qftProb
  positivity

public lemma qftProb_even_real (N : ℕ) (w : Fin N → ℝ) (θ : ℝ) :
    qftProb N (fun a => (w a : ℂ)) (-θ) = qftProb N (fun a => (w a : ℂ)) θ := by
  unfold qftProb
  congr 2
  have hconj :
      ∑ a : Fin N, (w a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((-θ : ℝ) : ℂ)) =
      starRingEnd ℂ
        (∑ a : Fin N, (w a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ))) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_I, map_ofNat]
  rw [hconj, Complex.norm_conj]

public lemma midSineKernel_even (N : ℕ) (θ : ℝ) : midSineKernel N (-θ) = midSineKernel N θ :=
  qftProb_even_real N (midSineWeight N) θ

public lemma midSineKernel_periodic (N : ℕ) (θ : ℝ) (m : ℤ) :
    midSineKernel N (θ + (m : ℝ)) = midSineKernel N θ :=
  qftProb_periodic N _ θ m

public lemma midSineKernel_nonneg (N : ℕ) (θ : ℝ) : 0 ≤ midSineKernel N θ :=
  qftProb_nonneg N _ θ

/-- Helper: `Complex.exp (I * x) = 1 ↔ ∃ k : ℤ, x = k * (2 * π)`, specialized to `sin (x / 2) ≠ 0`. -/
private lemma exp_two_mul_I_ne_one_of_sin_ne_zero {x : ℝ} (hs : Real.sin x ≠ 0) :
    Complex.exp (2 * (x : ℂ) * Complex.I) ≠ 1 := by
  intro h
  have hsub : Complex.exp ((x : ℂ) * Complex.I) *
      (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I)) = 0 := by
    have h1 : Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) =
        Complex.exp (2 * (x : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [mul_sub, h1, h2, h, sub_self]
  have hne : Complex.exp ((x : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hdiff : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) = 0 :=
    (mul_eq_zero.mp hsub).resolve_left hne
  have hsin : (Real.sin x : ℂ) = 0 := by
    rw [Complex.ofReal_sin, Complex.sin]
    calc (Complex.exp (-(x : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I)) * Complex.I / 2
        = -(Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I)) * Complex.I / 2 := by ring
      _ = 0 := by rw [hdiff]; ring
  exact hs (Complex.ofReal_eq_zero.mp hsin)

private lemma exp_sub_one_eq_two_I_sin (x : ℝ) :
    Complex.exp (2 * (x : ℂ) * Complex.I) - 1 =
      2 * Complex.I * (Real.sin x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : Complex.exp (2 * (x : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-(x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  calc Complex.exp (2 * (x : ℂ) * Complex.I) - 1
      = Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) -
          Complex.exp (-(x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) := by rw [h1, h2]
    _ = 2 * Complex.I *
          ((Complex.exp (-(x : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I)) * Complex.I / 2) *
          Complex.exp ((x : ℂ) * Complex.I) := by
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I)) *
          Complex.exp ((x : ℂ) * Complex.I) * hI

private lemma exp_add_one_eq_two_cos (x : ℝ) :
    Complex.exp (2 * (x : ℂ) * Complex.I) + 1 =
      2 * (Real.cos x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : Complex.exp (2 * (x : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-(x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  calc Complex.exp (2 * (x : ℂ) * Complex.I) + 1
      = Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) +
          Complex.exp (-(x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) := by rw [h1, h2]
    _ = 2 * ((Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I)) / 2) *
          Complex.exp ((x : ℂ) * Complex.I) := by ring

/-- Exact finite geometric sum `∑_{a : Fin N} exp(2 i a x)` when `sin x ≠ 0`. -/
private lemma sum_exp_two_mul_I (N : ℕ) {x : ℝ} (hs : Real.sin x ≠ 0) :
    ∑ a : Fin N, Complex.exp (2 * (a : ℂ) * (x : ℂ) * Complex.I) =
      (Complex.exp (2 * (N : ℂ) * (x : ℂ) * Complex.I) - 1) /
        (Complex.exp (2 * (x : ℂ) * Complex.I) - 1) := by
  have hterm : ∀ a : Fin N,
      Complex.exp (2 * (a : ℂ) * (x : ℂ) * Complex.I) =
        (Complex.exp (2 * (x : ℂ) * Complex.I)) ^ a.val := by
    intro a; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k => (Complex.exp (2 * (x : ℂ) * Complex.I)) ^ k)]
  rw [geom_sum_eq (exp_two_mul_I_ne_one_of_sin_ne_zero hs), ← Complex.exp_nat_mul]
  congr 3; ring

/-- Orthogonality of `N`-th roots of unity: for `k : ℤ`, `∑_{v : Fin N} exp(2π i k v / N)` equals
`N` if `N ∣ k` and `0` otherwise. -/
private lemma sum_exp_roots_of_unity {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∑ v : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (v : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have h1 : ∀ v : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * ((N * q : ℤ) : ℂ) * (v : ℂ) / (N : ℂ)) = 1 := by
      intro v
      have hexp : 2 * Real.pi * Complex.I * ((N * q : ℤ) : ℂ) * (v : ℂ) / (N : ℂ) =
          ((q * (v.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN0]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · have hsin : Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) ≠ 0 := by
      intro hs
      rw [Real.sin_eq_zero_iff] at hs
      rcases hs with ⟨q, hq⟩
      have hk : (k : ℝ) = (q : ℝ) * (N : ℝ) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have h1 : (q : ℝ) * Real.pi * (N : ℝ) / Real.pi = Real.pi * (k : ℝ) / (N : ℝ) * (N : ℝ) / Real.pi :=
          congrArg (fun t => t * (N : ℝ) / Real.pi) hq
        field_simp [hpi, hNr] at h1
        linarith
      have hkz : k = (N : ℤ) * q := by
        have : (k : ℝ) = ((N : ℤ) * q : ℤ) := by push_cast; linarith
        exact_mod_cast this
      exact hdvd ⟨q, hkz⟩
    have hrew : ∀ v : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (v : ℂ) / (N : ℂ)) =
        Complex.exp (2 * (v : ℂ) * ((Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
      intro v; congr 1; push_cast; ring
    simp_rw [hrew]
    rw [sum_exp_two_mul_I N hsin]
    have hnum : Complex.exp (2 * (N : ℂ) * ((Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      have hexp : 2 * (N : ℂ) * ((Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN0]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [hnum, sub_self, zero_div]

/-- Exact Parseval identity for the `N`-point shifted QFT probability distribution. -/
public lemma qftProb_parseval {N : ℕ} (hN : 0 < N) (ψ : Fin N → ℂ) (δ : ℝ) :
    ∑ v : Fin N, qftProb N ψ (((v : ℝ) - δ) / (N : ℝ)) = ∑ a : Fin N, ‖ψ a‖ ^ 2 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  -- Prove the identity in `ℂ` via `normSq` and extract `.re`.
  have hC :
      ((∑ v : Fin N, qftProb N ψ (((v : ℝ) - δ) / (N : ℝ)) : ℝ) : ℂ) =
      ((∑ a : Fin N, ‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ v : Fin N,
        ((qftProb N ψ (((v : ℝ) - δ) / (N : ℝ)) : ℝ) : ℂ) =
        (1 / (N : ℂ)) * ∑ a : Fin N, ∑ b : Fin N,
          ψ a * starRingEnd ℂ (ψ b) *
          Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) * (δ : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (v : ℂ) / (N : ℂ)) := by
      intro v
      unfold qftProb
      push_cast
      congr 1
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [map_mul, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ))) =
          -(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ))) := by
        simp only [map_mul, map_div₀, map_sub, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        ring
      rw [hconj]
      calc ψ a * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ))) *
            (starRingEnd ℂ (ψ b) *
              Complex.exp (-(2 * Real.pi * Complex.I * (b : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ)))))
          = ψ a * starRingEnd ℂ (ψ b) *
              (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ))) *
                Complex.exp (-(2 * Real.pi * Complex.I * (b : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ))))) := by ring
        _ = ψ a * starRingEnd ℂ (ψ b) *
              (Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) * (δ : ℂ) / (N : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) * (v : ℂ) / (N : ℂ))) := by
              congr 1
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 1; field_simp [hNc]; ring
        _ = _ := by ring
    rw [Complex.ofReal_sum]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin N,
        ∑ v : Fin N, ∑ b : Fin N,
          ψ a * starRingEnd ℂ (ψ b) *
          Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) * (δ : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (v : ℂ) / (N : ℂ)) =
        (N : ℂ) * (ψ a * starRingEnd ℂ (ψ a)) := by
      intro a
      rw [Finset.sum_comm]
      have hterm2 : ∀ b : Fin N,
          ∑ v : Fin N,
            ψ a * starRingEnd ℂ (ψ b) *
            Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) * (δ : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (v : ℂ) / (N : ℂ)) =
          if b = a then (N : ℂ) * (ψ a * starRingEnd ℂ (ψ a)) else 0 := by
        intro b
        rw [← Finset.mul_sum, sum_exp_roots_of_unity hN ((a.val : ℤ) - (b.val : ℤ))]
        have hdvd_iff : (N : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) ↔ b = a := by
          constructor
          · intro ⟨q, hq⟩
            have ha := a.isLt; have hb := b.isLt
            have hq0 : q = 0 := by nlinarith
            subst hq0; exact Fin.ext (by omega)
          · intro h; subst h; simp
        simp only [hdvd_iff]
        split_ifs with hba
        · subst hba; simp; ring
        · simp
      simp only [hterm2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hNc, one_mul]
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Complex.ofReal_pow]
    exact Complex.mul_conj' (ψ a)
  exact Complex.ofReal_injective hC

/-- Normalization of the midpoint sine window (`N ≥ 2`). -/
public lemma midSineWeight_sq_sum {N : ℕ} (hN : 2 ≤ N) :
    ∑ a : Fin N, midSineWeight N a ^ 2 = 1 := by
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hcos_sum : ∑ a : Fin N, Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) = 0 := by
    have hre :
        (∑ a : Fin N, Complex.exp (Real.pi * Complex.I / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * (a : ℂ) / (N : ℂ))).re =
        ∑ a : Fin N, Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Complex.exp_add]
      have hexp : Real.pi * Complex.I / (N : ℂ) +
          2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (a : ℂ) / (N : ℂ) =
          ((Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.exp_ofReal_mul_I_re]
    rw [← hre, ← Finset.mul_sum, sum_exp_roots_of_unity hNpos 1]
    have hndvd : ¬ ((N : ℤ) ∣ (1 : ℤ)) := by
      intro h
      have := Int.le_of_dvd (by norm_num) h
      omega
    simp [hndvd]
  have hterm : ∀ a : Fin N,
      midSineWeight N a ^ 2 =
        (1 / (N : ℝ)) * (1 - Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ))) := by
    intro a
    unfold midSineWeight
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ) =
        2 * (Real.pi * ((a : ℝ) + 1 / 2) / (N : ℝ)) := by ring
    rw [h2, Real.cos_two_mul']
    have hpy := Real.sin_sq_add_cos_sq (Real.pi * ((a : ℝ) + 1 / 2) / (N : ℝ))
    linear_combination (1 / (N : ℝ)) * hpy
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hcos_sum, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel (ne_of_gt hNr)

/-- Normalization of the Dirichlet sine window (`N ≥ 1`). -/
public lemma dirSineWeight_sq_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ a : Fin N, dirSineWeight N a ^ 2 = 1 := by
  have hM : 2 ≤ N + 1 := by omega
  have hMpos : 0 < N + 1 := by omega
  have hMr : (0 : ℝ) < ((N : ℝ) + 1) := by positivity
  have hcos_sum : ∑ j : Fin (N + 1), Real.cos (2 * Real.pi * (j : ℝ) / ((N : ℝ) + 1)) = 0 := by
    have hre :
        (∑ j : Fin (N + 1),
          Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * (j : ℂ) / ((N + 1 : ℕ) : ℂ))).re =
        ∑ j : Fin (N + 1), Real.cos (2 * Real.pi * (j : ℝ) / ((N : ℝ) + 1)) := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hexp : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (j : ℂ) / ((N + 1 : ℕ) : ℂ) =
          ((2 * Real.pi * (j : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.exp_ofReal_mul_I_re]
    rw [← hre, sum_exp_roots_of_unity hMpos 1]
    have hndvd : ¬ (((N + 1 : ℕ) : ℤ) ∣ (1 : ℤ)) := by
      intro h; have := Int.le_of_dvd (by norm_num) h; omega
    simp only [hndvd, ↓reduceIte, Complex.zero_re]
  have hsin_sum :
      ∑ a : Fin N, Real.sin (Real.pi * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2 =
      ∑ j : Fin (N + 1), Real.sin (Real.pi * (j : ℝ) / ((N : ℝ) + 1)) ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp [Nat.cast_add]
  have hterm_j : ∀ j : Fin (N + 1),
      Real.sin (Real.pi * (j : ℝ) / ((N : ℝ) + 1)) ^ 2 =
        (1 - Real.cos (2 * Real.pi * (j : ℝ) / ((N : ℝ) + 1))) / 2 := by
    intro j
    have h2 : 2 * Real.pi * (j : ℝ) / ((N : ℝ) + 1) =
        2 * (Real.pi * (j : ℝ) / ((N : ℝ) + 1)) := by ring
    rw [h2, Real.cos_two_mul']
    have hpy := Real.sin_sq_add_cos_sq (Real.pi * (j : ℝ) / ((N : ℝ) + 1))
    linarith
  have hsin_val : ∑ a : Fin N, Real.sin (Real.pi * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2 =
      ((N : ℝ) + 1) / 2 := by
    rw [hsin_sum]
    simp_rw [hterm_j, ← Finset.sum_div, Finset.sum_sub_distrib, hcos_sum, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  have hterm : ∀ a : Fin N,
      dirSineWeight N a ^ 2 =
        (2 / ((N : ℝ) + 1)) * Real.sin (Real.pi * ((a : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2 := by
    intro a
    unfold dirSineWeight
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp_rw [hterm, ← Finset.mul_sum, hsin_val]
  field_simp [ne_of_gt hMr]

/-- Exact closed form of the uniform (Hadamard) kernel when `sin(π θ) ≠ 0`. -/
public lemma unifKernel_closed_form {N : ℕ} (hN : 1 ≤ N) {θ : ℝ}
    (hs : Real.sin (Real.pi * θ) ≠ 0) :
    unifKernel N θ = Real.sin (Real.pi * (N : ℝ) * θ) ^ 2 /
      ((N : ℝ) ^ 2 * Real.sin (Real.pi * θ) ^ 2) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold unifKernel qftProb
  simp_rw [← Finset.mul_sum]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    div_pow, one_pow, Real.sq_sqrt (le_of_lt hNr), one_div]
  have hsum :
      ∑ a : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ)) =
      (Complex.exp (2 * (N : ℂ) * ((Real.pi * θ : ℝ) : ℂ) * Complex.I) - 1) /
        (Complex.exp (2 * ((Real.pi * θ : ℝ) : ℂ) * Complex.I) - 1) := by
    have hrew : ∀ a : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ)) =
        Complex.exp (2 * (a : ℂ) * ((Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
      intro a; congr 1; push_cast; ring
    simp_rw [hrew]
    exact sum_exp_two_mul_I N hs
  rw [hsum]
  have hnum : Complex.exp (2 * (N : ℂ) * ((Real.pi * θ : ℝ) : ℂ) * Complex.I) - 1 =
      2 * Complex.I * (Real.sin (Real.pi * (N : ℝ) * θ) : ℂ) *
        Complex.exp (((Real.pi * (N : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    have := exp_sub_one_eq_two_I_sin (Real.pi * (N : ℝ) * θ)
    convert this using 3; push_cast; ring
  rw [hnum, exp_sub_one_eq_two_I_sin (Real.pi * θ)]
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one, mul_one, mul_one]
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hnorm2, div_pow, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  field_simp [ne_of_gt hNr, hs]

/-- Universal bound `unifKernel N θ ≤ 1` for all `N ≥ 1` and `θ : ℝ`. -/
public lemma unifKernel_le_one {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) : unifKernel N θ ≤ 1 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold unifKernel qftProb
  simp_rw [← Finset.mul_sum]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    div_pow, one_pow, Real.sq_sqrt (le_of_lt hNr), one_div]
  have htri : ‖∑ a : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ))‖ ≤ (N : ℝ) := by
    calc ‖∑ a : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ))‖
        ≤ ∑ a : Fin N, ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _a : Fin N, (1 : ℝ) := by
          apply Finset.sum_congr rfl; intro a _
          have hexp : 2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ) =
              ((2 * Real.pi * (a : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hexp, Complex.norm_exp_ofReal_mul_I]
      _ = (N : ℝ) := by simp
  have hsq : ‖∑ a : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ))‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (∑ a : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ)))]
  have h1 : (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ *
      ‖∑ a : Fin N, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ))‖ ^ 2) ≤
      (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * (N : ℝ) ^ 2) := by
    gcongr
  have h2 : (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * (N : ℝ) ^ 2) = 1 := by field_simp [ne_of_gt hNr]
  linarith

/-- Exact closed form of the midpoint sine kernel away from `sin²(π θ) = sin²(π/(2N))`. -/
public lemma midSineKernel_closed_form {N : ℕ} (hN : 2 ≤ N) {θ : ℝ}
    (hden : Real.sin (Real.pi * θ) ^ 2 ≠ Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2) :
    midSineKernel N θ =
      2 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 * Real.cos (Real.pi * θ) ^ 2 *
        Real.cos (Real.pi * (N : ℝ) * θ) ^ 2 /
      ((N : ℝ) ^ 2 * (Real.sin (Real.pi * θ) ^ 2 - Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2) ^ 2) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := Real.pi / (2 * (N : ℝ))
  set φ : ℝ := Real.pi * θ
  have hprod_sin : Real.sin (φ + α) * Real.sin (φ - α) = Real.sin φ ^ 2 - Real.sin α ^ 2 := by
    rw [Real.sin_add, Real.sin_sub]
    have hc1 := Real.sin_sq_add_cos_sq φ
    have hc2 := Real.sin_sq_add_cos_sq α
    nlinarith
  have hsin_p : Real.sin (φ + α) ≠ 0 := by
    intro h; apply hden; linarith [hprod_sin, show Real.sin (φ + α) * Real.sin (φ - α) = 0 by rw [h, zero_mul]]
  have hsin_m : Real.sin (φ - α) ≠ 0 := by
    intro h; apply hden; linarith [hprod_sin, show Real.sin (φ + α) * Real.sin (φ - α) = 0 by rw [h, mul_zero]]
  unfold midSineKernel qftProb
  have hfact :
      ∑ a : Fin N, (midSineWeight N a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ)) =
      (Real.sqrt (2 / (N : ℝ)) : ℂ) *
        ∑ a : Fin N, (Real.sin (Real.pi * ((a : ℝ) + 1 / 2) / (N : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    unfold midSineWeight; rw [Complex.ofReal_mul, mul_assoc]
  rw [hfact, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]
  -- Express the trigonometric sum via two complex geometric sums.
  have hS :
      ∑ a : Fin N,
        (Real.sin (Real.pi * ((a : ℝ) + 1 / 2) / (N : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ)) =
      Complex.exp ((((N : ℝ) - 1) * φ : ℝ) * Complex.I) *
        (-((Real.sin α * Real.cos φ * Real.cos ((N : ℝ) * φ) /
            (Real.sin φ ^ 2 - Real.sin α ^ 2) : ℝ) : ℂ)) := by
    have hterm : ∀ a : Fin N,
        (Real.sin (Real.pi * ((a : ℝ) + 1 / 2) / (N : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ)) =
        (1 / (2 * Complex.I)) *
          (Complex.exp ((α : ℂ) * Complex.I) *
            Complex.exp (2 * (a : ℂ) * ((φ + α : ℝ) : ℂ) * Complex.I) -
           Complex.exp (-(α : ℂ) * Complex.I) *
            Complex.exp (2 * (a : ℂ) * ((φ - α : ℝ) : ℂ) * Complex.I)) := by
      intro a
      have hang : Real.pi * ((a : ℝ) + 1 / 2) / (N : ℝ) = α + 2 * (a : ℝ) * α := by
        simp only [α]; field_simp [ne_of_gt hNr]; ring
      have hsin_eq : (Real.sin (α + 2 * (a : ℝ) * α) : ℂ) =
          (Complex.exp (((α + 2 * (a : ℝ) * α : ℝ) : ℂ) * Complex.I) -
           Complex.exp (-((α + 2 * (a : ℝ) * α : ℝ) : ℂ) * Complex.I)) / (2 * Complex.I) := by
        rw [Complex.ofReal_sin, Complex.sin]
        have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        field_simp [hI0]
        rw [hI2]; ring
      rw [hang, hsin_eq]
      have h1 : Complex.exp ((((α + 2 * (a : ℝ) * α : ℝ) : ℂ)) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ)) =
          Complex.exp ((α : ℂ) * Complex.I) *
            Complex.exp (2 * (a : ℂ) * ((φ + α : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [φ]; push_cast; ring
      have h2 : Complex.exp (-(((α + 2 * (a : ℝ) * α : ℝ) : ℂ)) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ)) =
          Complex.exp (-(α : ℂ) * Complex.I) *
            Complex.exp (2 * (a : ℂ) * ((φ - α : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [φ]; push_cast; ring
      rw [div_mul_eq_mul_div, sub_mul, h1, h2]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_exp_two_mul_I N hsin_p, sum_exp_two_mul_I N hsin_m]
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNp : Complex.exp (2 * (N : ℂ) * ((φ + α : ℝ) : ℂ) * Complex.I) =
        -Complex.exp (2 * ((N : ℝ) * φ : ℝ) * Complex.I) := by
      have hexp : 2 * (N : ℂ) * ((φ + α : ℝ) : ℂ) * Complex.I =
          2 * ((N : ℝ) * φ : ℝ) * Complex.I + Real.pi * Complex.I := by
        simp only [α]; push_cast; field_simp [hNc]
      rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have hNm : Complex.exp (2 * (N : ℂ) * ((φ - α : ℝ) : ℂ) * Complex.I) =
        -Complex.exp (2 * ((N : ℝ) * φ : ℝ) * Complex.I) := by
      have hexp : 2 * (N : ℂ) * ((φ - α : ℝ) : ℂ) * Complex.I =
          2 * ((N : ℝ) * φ : ℝ) * Complex.I - Real.pi * Complex.I := by
        simp only [α]; push_cast; field_simp [hNc]
      rw [hexp, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    rw [hNp, hNm, exp_sub_one_eq_two_I_sin (φ + α), exp_sub_one_eq_two_I_sin (φ - α)]
    have hnum_cos : -Complex.exp (2 * ((N : ℝ) * φ : ℝ) * Complex.I) - 1 =
        -(2 * (Real.cos ((N : ℝ) * φ) : ℂ) * Complex.exp (((N : ℝ) * φ : ℝ) * Complex.I)) := by
      rw [← exp_add_one_eq_two_cos ((N : ℝ) * φ)]; ring
    rw [hnum_cos]
    have he_p : Complex.exp ((α : ℂ) * Complex.I) / Complex.exp (((φ + α : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(φ : ℂ) * Complex.I) := by
      rw [← Complex.exp_sub]; congr 1; push_cast; ring
    have he_m : Complex.exp (-(α : ℂ) * Complex.I) / Complex.exp (((φ - α : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(φ : ℂ) * Complex.I) := by
      rw [← Complex.exp_sub]; congr 1; push_cast; ring
    have he_comb : Complex.exp (-(φ : ℂ) * Complex.I) * Complex.exp (((N : ℝ) * φ : ℝ) * Complex.I) =
        Complex.exp ((((N : ℝ) - 1) * φ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have htrig_diff : Real.sin (φ - α) - Real.sin (φ + α) = -2 * Real.cos φ * Real.sin α := by
      rw [Real.sin_sub, Real.sin_add]; ring
    have hspC : (Real.sin (φ + α) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_p
    have hsmC : (Real.sin (φ - α) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_m
    have hdenC : ((Real.sin φ ^ 2 - Real.sin α ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hden)
    have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have h1 : Complex.exp ((α : ℂ) * Complex.I) *
        (-(2 * (Real.cos ((N : ℝ) * φ) : ℂ) * Complex.exp (((N : ℝ) * φ : ℝ) * Complex.I)) /
          (2 * Complex.I * (Real.sin (φ + α) : ℂ) * Complex.exp (((φ + α : ℝ) : ℂ) * Complex.I))) =
        Complex.exp ((((N : ℝ) - 1) * φ : ℝ) * Complex.I) *
          (-(Real.cos ((N : ℝ) * φ) : ℂ) / (Complex.I * (Real.sin (φ + α) : ℂ))) := by
      calc Complex.exp ((α : ℂ) * Complex.I) *
            (-(2 * (Real.cos ((N : ℝ) * φ) : ℂ) * Complex.exp (((N : ℝ) * φ : ℝ) * Complex.I)) /
              (2 * Complex.I * (Real.sin (φ + α) : ℂ) * Complex.exp (((φ + α : ℝ) : ℂ) * Complex.I)))
          = (Complex.exp ((α : ℂ) * Complex.I) / Complex.exp (((φ + α : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((N : ℝ) * φ : ℝ) * Complex.I) *
              (-(Real.cos ((N : ℝ) * φ) : ℂ) / (Complex.I * (Real.sin (φ + α) : ℂ))) := by
                field_simp [hI0, hspC, Complex.exp_ne_zero]
        _ = _ := by rw [he_p, he_comb]
    have h2 : Complex.exp (-(α : ℂ) * Complex.I) *
        (-(2 * (Real.cos ((N : ℝ) * φ) : ℂ) * Complex.exp (((N : ℝ) * φ : ℝ) * Complex.I)) /
          (2 * Complex.I * (Real.sin (φ - α) : ℂ) * Complex.exp (((φ - α : ℝ) : ℂ) * Complex.I))) =
        Complex.exp ((((N : ℝ) - 1) * φ : ℝ) * Complex.I) *
          (-(Real.cos ((N : ℝ) * φ) : ℂ) / (Complex.I * (Real.sin (φ - α) : ℂ))) := by
      calc Complex.exp (-(α : ℂ) * Complex.I) *
            (-(2 * (Real.cos ((N : ℝ) * φ) : ℂ) * Complex.exp (((N : ℝ) * φ : ℝ) * Complex.I)) /
              (2 * Complex.I * (Real.sin (φ - α) : ℂ) * Complex.exp (((φ - α : ℝ) : ℂ) * Complex.I)))
          = (Complex.exp (-(α : ℂ) * Complex.I) / Complex.exp (((φ - α : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((N : ℝ) * φ : ℝ) * Complex.I) *
              (-(Real.cos ((N : ℝ) * φ) : ℂ) / (Complex.I * (Real.sin (φ - α) : ℂ))) := by
                field_simp [hI0, hsmC, Complex.exp_ne_zero]
        _ = _ := by rw [he_m, he_comb]
    rw [h1, h2]
    have hprodC : (Real.sin (φ + α) : ℂ) * (Real.sin (φ - α) : ℂ) =
        ((Real.sin φ ^ 2 - Real.sin α ^ 2 : ℝ) : ℂ) := by exact_mod_cast hprod_sin
    have hdiffC : (Real.sin (φ - α) : ℂ) - (Real.sin (φ + α) : ℂ) =
        -2 * (Real.cos φ : ℂ) * (Real.sin α : ℂ) := by exact_mod_cast htrig_diff
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hI0, hspC, hsmC, hdenC]
    rw [← hprodC, hI2]
    linear_combination -(Real.cos ((N : ℝ) * φ) : ℂ) * (Real.sin (φ - α) : ℂ) *
      (Real.sin (φ + α) : ℂ) * hdiffC
  rw [hS, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, div_pow, mul_pow, mul_pow]
  have hNphi : (N : ℝ) * φ = Real.pi * (N : ℝ) * θ := by simp only [φ]; ring
  rw [hNphi]
  simp only [α, φ]
  field_simp [ne_of_gt hNr, sub_ne_zero.mpr hden]

/-- Removable singularity value `midSineKernel N (1 / (2N)) = 1/2`. -/
public lemma midSineKernel_at_half_bin {N : ℕ} (hN : 2 ≤ N) :
    midSineKernel N (1 / (2 * (N : ℝ))) = 1 / 2 := by
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  set α : ℝ := Real.pi / (2 * (N : ℝ))
  unfold midSineKernel qftProb
  have hfact :
      ∑ a : Fin N, (midSineWeight N a : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((1 / (2 * (N : ℝ)) : ℝ) : ℂ)) =
      (Real.sqrt (2 / (N : ℝ)) : ℂ) *
        ∑ a : Fin N, (Real.sin (Real.pi * ((a : ℝ) + 1 / 2) / (N : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((1 / (2 * (N : ℝ)) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    unfold midSineWeight; rw [Complex.ofReal_mul, mul_assoc]
  rw [hfact, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]
  have hS :
      ∑ a : Fin N,
        (Real.sin (Real.pi * ((a : ℝ) + 1 / 2) / (N : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((1 / (2 * (N : ℝ)) : ℝ) : ℂ)) =
      Complex.I * (N : ℂ) / 2 * Complex.exp (-(α : ℂ) * Complex.I) := by
    have hterm : ∀ a : Fin N,
        (Real.sin (Real.pi * ((a : ℝ) + 1 / 2) / (N : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((1 / (2 * (N : ℝ)) : ℝ) : ℂ)) =
        (1 / (2 * Complex.I)) *
          (Complex.exp ((α : ℂ) * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * (a : ℂ) / (N : ℂ)) -
           Complex.exp (-(α : ℂ) * Complex.I)) := by
      intro a
      have hang : Real.pi * ((a : ℝ) + 1 / 2) / (N : ℝ) = α + 2 * (a : ℝ) * α := by
        simp only [α]; field_simp [ne_of_gt hNr]; ring
      have hsin_eq : (Real.sin (α + 2 * (a : ℝ) * α) : ℂ) =
          (Complex.exp (((α + 2 * (a : ℝ) * α : ℝ) : ℂ) * Complex.I) -
           Complex.exp (-((α + 2 * (a : ℝ) * α : ℝ) : ℂ) * Complex.I)) / (2 * Complex.I) := by
        rw [Complex.ofReal_sin, Complex.sin]
        have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        field_simp [hI0]
        rw [hI2]; ring
      rw [hang, hsin_eq]
      have h1 : Complex.exp ((((α + 2 * (a : ℝ) * α : ℝ) : ℂ)) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((1 / (2 * (N : ℝ)) : ℝ) : ℂ)) =
          Complex.exp ((α : ℂ) * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * (a : ℂ) / (N : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
        simp only [α]; push_cast; field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hNpos)]; ring
      have h2 : Complex.exp (-(((α + 2 * (a : ℝ) * α : ℝ) : ℂ)) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((1 / (2 * (N : ℝ)) : ℝ) : ℂ)) =
          Complex.exp (-(α : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1
        simp only [α]; push_cast; field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hNpos)]; ring
      rw [div_mul_eq_mul_div, sub_mul, h1, h2]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_exp_roots_of_unity hNpos 1]
    have hndvd : ¬ ((N : ℤ) ∣ (1 : ℤ)) := by
      intro h; have := Int.le_of_dvd (by norm_num) h; omega
    simp only [hndvd, ↓reduceIte, mul_zero, zero_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hI0]
    rw [hI2]; ring
  rw [hS, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
  have he : ‖Complex.exp (-(α : ℂ) * Complex.I)‖ = 1 := by
    have : -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [he, h2, mul_one, div_pow]
  field_simp [ne_of_gt hNr]

end ComplexGeomAndTrig

section AnalyticBounds

/-- Core calculus inequality: `z² cos z ≤ sin² z` for all `z ∈ (0, π)`. -/
private lemma sq_mul_cos_le_sin_sq {z : ℝ} (hz0 : 0 < z) (hzpi : z < Real.pi) :
    z ^ 2 * Real.cos z ≤ Real.sin z ^ 2 := by
  by_cases hhalf : Real.pi / 2 ≤ z
  · have hcos : Real.cos z ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hhalf (by linarith [Real.pi_pos])
    nlinarith [sq_nonneg z, sq_nonneg (Real.sin z)]
  · push Not at hhalf
    have hcos_pos : ∀ t ∈ Set.Ico (0 : ℝ) (Real.pi / 2), 0 < Real.cos t := fun t ht =>
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    let p : ℝ → ℝ := fun t => Real.sin t ^ 2 / Real.cos t - t ^ 2
    let p' : ℝ → ℝ := fun t => Real.sin t * (1 + (Real.cos t ^ 2)⁻¹) - 2 * t
    have hp_deriv : ∀ t ∈ Set.Ico (0 : ℝ) (Real.pi / 2), HasDerivAt p (p' t) t := by
      intro t ht
      have hc : Real.cos t ≠ 0 := ne_of_gt (hcos_pos t ht)
      have h1 : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin t * Real.cos t) t := by
        convert (Real.hasDerivAt_sin t).pow 2 using 1; norm_num
      have h2 : HasDerivAt (fun t => Real.sin t ^ 2 / Real.cos t)
          ((2 * Real.sin t * Real.cos t * Real.cos t - Real.sin t ^ 2 * (-Real.sin t)) /
            Real.cos t ^ 2) t := h1.div (Real.hasDerivAt_cos t) hc
      have h3 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hsub := h2.sub h3
      convert hsub using 1
      simp only [p']
      have hpy : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
      field_simp [hc]
      rw [hpy]
      ring
    have hp'_deriv : ∀ t ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
        HasDerivAt p' ((1 - Real.cos t) ^ 2 / Real.cos t + 2 * Real.sin t ^ 2 / Real.cos t ^ 3) t := by
      intro t ht
      have hc : Real.cos t ≠ 0 := ne_of_gt (hcos_pos t ht)
      have hinv : HasDerivAt (fun t => (Real.cos t ^ 2)⁻¹)
          (-(2 * Real.cos t * (-Real.sin t)) / (Real.cos t ^ 2) ^ 2) t := by
        have hsq : HasDerivAt (fun t => Real.cos t ^ 2) (2 * Real.cos t * (-Real.sin t)) t := by
          convert (Real.hasDerivAt_cos t).pow 2 using 1; norm_num
        exact hsq.inv (pow_ne_zero 2 hc)
      have hbr : HasDerivAt (fun t => 1 + (Real.cos t ^ 2)⁻¹)
          (-(2 * Real.cos t * (-Real.sin t)) / (Real.cos t ^ 2) ^ 2) t := by
        convert (hasDerivAt_const t (1 : ℝ)).add hinv using 1; ring
      have hmul := (Real.hasDerivAt_sin t).mul hbr
      have hlin : HasDerivAt (fun t => 2 * t) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      convert hmul.sub hlin using 1
      field_simp [hc]
      ring
    have hp'_mono : MonotoneOn p' (Set.Icc 0 z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
      · intro t ht
        exact (hp'_deriv t ⟨ht.1, lt_of_le_of_lt ht.2 hhalf⟩).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hp'_deriv t ⟨le_of_lt ht.1, lt_trans ht.2 hhalf⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_in : t ∈ Set.Ico (0 : ℝ) (Real.pi / 2) := ⟨le_of_lt ht.1, lt_trans ht.2 hhalf⟩
        rw [(hp'_deriv t ht_in).deriv]
        have hcpos : 0 < Real.cos t := hcos_pos t ht_in
        positivity
    have hp'_nonneg : ∀ t ∈ Set.Icc 0 z, 0 ≤ p' t := by
      intro t ht
      have hp'0 : p' 0 = 0 := by simp [p']
      rw [← hp'0]
      exact hp'_mono ⟨le_rfl, le_of_lt hz0⟩ ht ht.1
    have hp_mono : MonotoneOn p (Set.Icc 0 z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
      · intro t ht
        exact (hp_deriv t ⟨ht.1, lt_of_le_of_lt ht.2 hhalf⟩).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hp_deriv t ⟨le_of_lt ht.1, lt_trans ht.2 hhalf⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_in : t ∈ Set.Ico (0 : ℝ) (Real.pi / 2) := ⟨le_of_lt ht.1, lt_trans ht.2 hhalf⟩
        rw [(hp_deriv t ht_in).deriv]
        exact hp'_nonneg t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hpz : 0 ≤ p z := by
      have hp0 : p 0 = 0 := by simp [p]
      rw [← hp0]
      exact hp_mono ⟨le_rfl, le_of_lt hz0⟩ ⟨le_of_lt hz0, le_rfl⟩ (le_of_lt hz0)
    have hcz : 0 < Real.cos z := hcos_pos z ⟨le_of_lt hz0, hhalf⟩
    have hdiv : z ^ 2 ≤ Real.sin z ^ 2 / Real.cos z := by simp only [p] at hpz; linarith
    exact (le_div_iff₀ hcz).mp hdiv

/-- Monotonicity of `z ↦ (sin z)⁻¹ - z⁻¹` on `(0, π)`. -/
private lemma csc_sub_inv_mono :
    MonotoneOn (fun z : ℝ => (Real.sin z)⁻¹ - z⁻¹) (Set.Ioo 0 Real.pi) := by
  have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => (Real.sin t)⁻¹ - t⁻¹)
        ((Real.sin z ^ 2 - z ^ 2 * Real.cos z) / (z ^ 2 * Real.sin z ^ 2)) z := by
    intro z hz
    have hsz : Real.sin z ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
    have hz0 : z ≠ 0 := ne_of_gt hz.1
    have h1 : HasDerivAt (fun t => (Real.sin t)⁻¹) (-Real.cos z / Real.sin z ^ 2) z :=
      (Real.hasDerivAt_sin z).inv hsz
    have h2 : HasDerivAt (fun t : ℝ => t⁻¹) (-(1 : ℝ) / z ^ 2) z := by
      convert hasDerivAt_inv hz0 using 1; ring
    convert h1.sub h2 using 1
    field_simp [hsz, hz0]
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 Real.pi)
  · intro z hz; exact (hderiv z hz).continuousAt.continuousWithinAt
  · intro z hz; rw [interior_Ioo] at hz; exact (hderiv z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Ioo] at hz
    rw [(hderiv z hz).deriv]
    have hnum : 0 ≤ Real.sin z ^ 2 - z ^ 2 * Real.cos z :=
      sub_nonneg.mpr (sq_mul_cos_le_sin_sq hz.1 hz.2)
    positivity

/-- Exact constant-1 quartic upper bound for the midpoint sine kernel on `1/2 < |u| ≤ N/2`. -/
public lemma midSineKernel_quartic_ub {N : ℕ} (hN : 2 ≤ N) {u : ℝ}
    (hu1 : 1 / 2 < |u|) (hu2 : |u| ≤ (N : ℝ) / 2) :
    midSineKernel N (u / (N : ℝ)) ≤
      Real.cos (Real.pi * u) ^ 2 / (2 * Real.pi ^ 2 * (u ^ 2 - 1 / 4) ^ 2) := by
  -- Reduce to `u > 0` using even symmetry of `midSineKernel`.
  suffices hpos : ∀ v : ℝ, 1 / 2 < v → v ≤ (N : ℝ) / 2 →
      midSineKernel N (v / (N : ℝ)) ≤
        Real.cos (Real.pi * v) ^ 2 / (2 * Real.pi ^ 2 * (v ^ 2 - 1 / 4) ^ 2) by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu] at hu1 hu2
      exact hpos u hu1 hu2
    · rw [abs_of_nonpos hu] at hu1 hu2
      have h1 := hpos (-u) hu1 hu2
      have hev : midSineKernel N (-u / (N : ℝ)) = midSineKernel N (u / (N : ℝ)) := by
        rw [neg_div, midSineKernel_even]
      rw [hev] at h1
      simpa [mul_neg, Real.cos_neg] using h1
  intro v hv1 hv2
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set a : ℝ := Real.pi / (2 * (N : ℝ))
  set x : ℝ := Real.pi * v / (N : ℝ)
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ Real.pi / 4 := by
    have h2N : (4 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) h2N
  have hax : a < x := by
    simp only [a, x]
    rw [div_lt_div_iff₀ (by positivity) hNr]
    nlinarith [mul_pos Real.pi_pos hNr]
  have hx_le : x ≤ Real.pi / 2 := by
    simp only [x]
    rw [div_le_iff₀ hNr]
    nlinarith [Real.pi_pos]
  have hxm_pos : 0 < x - a := by linarith
  have hxp_lt : x + a < Real.pi := by linarith [Real.pi_pos]
  have hsin_lt : Real.sin a < Real.sin x :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hx_le hax
  have hsin_a_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha_pos (by linarith [Real.pi_pos])
  have hden_pos : 0 < Real.sin x ^ 2 - Real.sin a ^ 2 := by nlinarith
  have hden_ne : Real.sin (Real.pi * (v / (N : ℝ))) ^ 2 ≠ Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 := by
    have hx' : Real.pi * (v / (N : ℝ)) = x := by simp only [x]; ring
    rw [hx']; exact ne_of_gt (sub_pos.mp hden_pos)
  rw [midSineKernel_closed_form hN hden_ne]
  have hx' : Real.pi * (v / (N : ℝ)) = x := by simp only [x]; ring
  have hNv : Real.pi * (N : ℝ) * (v / (N : ℝ)) = Real.pi * v := by field_simp [ne_of_gt hNr]
  rw [hx', hNv]
  -- Apply monotonicity of `csc z - 1/z` to `0 < x - a < x + a < π`.
  have hmono := csc_sub_inv_mono ⟨hxm_pos, by linarith⟩ ⟨by linarith, hxp_lt⟩ (by linarith : x - a ≤ x + a)
  have hsin_xm_pos : 0 < Real.sin (x - a) := Real.sin_pos_of_pos_of_lt_pi hxm_pos (by linarith)
  have hsin_xp_pos : 0 < Real.sin (x + a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hxp_lt
  have htrig_pf :
      2 * Real.sin a * Real.cos x / (Real.sin x ^ 2 - Real.sin a ^ 2) =
      (Real.sin (x - a))⁻¹ - (Real.sin (x + a))⁻¹ := by
    have hprod : Real.sin (x - a) * Real.sin (x + a) = Real.sin x ^ 2 - Real.sin a ^ 2 := by
      rw [Real.sin_sub, Real.sin_add]
      have h1 := Real.sin_sq_add_cos_sq x; have h2 := Real.sin_sq_add_cos_sq a; nlinarith
    have hdiff : Real.sin (x + a) - Real.sin (x - a) = 2 * Real.sin a * Real.cos x := by
      rw [Real.sin_add, Real.sin_sub]; ring
    rw [inv_sub_inv (ne_of_gt hsin_xm_pos) (ne_of_gt hsin_xp_pos), hdiff, hprod]
  have halg_pf : 2 * a / (x ^ 2 - a ^ 2) = (x - a)⁻¹ - (x + a)⁻¹ := by
    have h1 : x - a ≠ 0 := ne_of_gt hxm_pos
    have h2 : x + a ≠ 0 := by linarith
    have h3 : x ^ 2 - a ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]; ring
  have hcos_nn : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hx_le⟩
  have hineq : 2 * Real.sin a * Real.cos x / (Real.sin x ^ 2 - Real.sin a ^ 2) ≤
      2 * a / (x ^ 2 - a ^ 2) := by
    rw [htrig_pf, halg_pf]; linarith
  have hlhs_nn : 0 ≤ 2 * Real.sin a * Real.cos x / (Real.sin x ^ 2 - Real.sin a ^ 2) := by positivity
  have hsq : (2 * Real.sin a * Real.cos x / (Real.sin x ^ 2 - Real.sin a ^ 2)) ^ 2 ≤
      (2 * a / (x ^ 2 - a ^ 2)) ^ 2 := by nlinarith
  have hxa : 2 * a / (x ^ 2 - a ^ 2) = (N : ℝ) / (Real.pi * (v ^ 2 - 1 / 4)) := by
    simp only [a, x]
    have hv4 : v ^ 2 - 1 / 4 ≠ 0 := by nlinarith
    field_simp [ne_of_gt hNr, Real.pi_ne_zero, hv4]
    ring
  rw [hxa] at hsq
  have hscaled := mul_le_mul_of_nonneg_right hsq (show 0 ≤ Real.cos (Real.pi * v) ^ 2 / (2 * (N : ℝ) ^ 2) by positivity)
  have hL : (2 * Real.sin a * Real.cos x / (Real.sin x ^ 2 - Real.sin a ^ 2)) ^ 2 *
      (Real.cos (Real.pi * v) ^ 2 / (2 * (N : ℝ) ^ 2)) =
      2 * Real.sin a ^ 2 * Real.cos x ^ 2 * Real.cos (Real.pi * v) ^ 2 /
        ((N : ℝ) ^ 2 * (Real.sin x ^ 2 - Real.sin a ^ 2) ^ 2) := by
    field_simp [ne_of_gt hNr, ne_of_gt hden_pos]
  have hR : ((N : ℝ) / (Real.pi * (v ^ 2 - 1 / 4))) ^ 2 *
      (Real.cos (Real.pi * v) ^ 2 / (2 * (N : ℝ) ^ 2)) =
      Real.cos (Real.pi * v) ^ 2 / (2 * Real.pi ^ 2 * (v ^ 2 - 1 / 4) ^ 2) := by
    have hv4 : v ^ 2 - 1 / 4 ≠ 0 := by nlinarith
    field_simp [ne_of_gt hNr, Real.pi_ne_zero, hv4]
  rw [hL, hR] at hscaled
  exact hscaled

/-- Main-lobe lower bound for `|u| < 1/2` (key input to the exact finite-telescoping second moment `≤ 1/4`). -/
public lemma midSineKernel_main_lobe_lb {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu : |u| < 1 / 2) :
    Real.cos (Real.pi * u) ^ 2 / (2 * Real.pi ^ 2 * (1 / 4 - u ^ 2) ^ 2) ≤
      midSineKernel N (u / (N : ℝ)) := by
  suffices hpos : ∀ v : ℝ, 0 ≤ v → v < 1 / 2 →
      Real.cos (Real.pi * v) ^ 2 / (2 * Real.pi ^ 2 * (1 / 4 - v ^ 2) ^ 2) ≤
        midSineKernel N (v / (N : ℝ)) by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hu; exact hpos u hu0 hu
    · rw [abs_of_nonpos hu0] at hu
      have h1 := hpos (-u) (by linarith) hu
      have hev : midSineKernel N (-u / (N : ℝ)) = midSineKernel N (u / (N : ℝ)) := by
        rw [neg_div, midSineKernel_even]
      rw [hev] at h1
      simpa [mul_neg, Real.cos_neg] using h1
  intro v hv0 hv1
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set a : ℝ := Real.pi / (2 * (N : ℝ))
  set x : ℝ := Real.pi * v / (N : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hxa : x < a := by
    simp only [a, x]
    rw [div_lt_div_iff₀ hNr (by positivity)]
    nlinarith [mul_pos Real.pi_pos hNr]
  have ha_le : a ≤ Real.pi / 4 := by
    have h2N : (4 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) h2N
  have hsin_lt : Real.sin x < Real.sin a :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hxa
  have hsin_x_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_nn (by linarith [Real.pi_pos])
  have hden_pos : 0 < Real.sin a ^ 2 - Real.sin x ^ 2 := by nlinarith
  have hden_ne : Real.sin (Real.pi * (v / (N : ℝ))) ^ 2 ≠ Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 := by
    have hx' : Real.pi * (v / (N : ℝ)) = x := by simp only [x]; ring
    rw [hx']; exact ne_of_lt (sub_pos.mp hden_pos)
  rw [midSineKernel_closed_form hN hden_ne]
  have hx' : Real.pi * (v / (N : ℝ)) = x := by simp only [x]; ring
  have hNv : Real.pi * (N : ℝ) * (v / (N : ℝ)) = Real.pi * v := by field_simp [ne_of_gt hNr]
  rw [hx', hNv]
  have ham_pos : 0 < a - x := by linarith
  have hap_pos : 0 < a + x := by linarith
  have hsin_am_pos : 0 < Real.sin (a - x) := Real.sin_pos_of_pos_of_lt_pi ham_pos (by linarith [Real.pi_pos])
  have hsin_ap_pos : 0 < Real.sin (a + x) := Real.sin_pos_of_pos_of_lt_pi hap_pos (by linarith [Real.pi_pos])
  have hsin_am_le : Real.sin (a - x) ≤ a - x := Real.sin_le (le_of_lt ham_pos)
  have hsin_ap_le : Real.sin (a + x) ≤ a + x := Real.sin_le (le_of_lt hap_pos)
  have hinv_m : (a - x)⁻¹ ≤ (Real.sin (a - x))⁻¹ := (inv_le_inv₀ ham_pos hsin_am_pos).mpr hsin_am_le
  have hinv_p : (a + x)⁻¹ ≤ (Real.sin (a + x))⁻¹ := (inv_le_inv₀ hap_pos hsin_ap_pos).mpr hsin_ap_le
  have htrig_pf :
      2 * Real.sin a * Real.cos x / (Real.sin a ^ 2 - Real.sin x ^ 2) =
      (Real.sin (a - x))⁻¹ + (Real.sin (a + x))⁻¹ := by
    have hprod : Real.sin (a - x) * Real.sin (a + x) = Real.sin a ^ 2 - Real.sin x ^ 2 := by
      rw [Real.sin_sub, Real.sin_add]
      have h1 := Real.sin_sq_add_cos_sq a; have h2 := Real.sin_sq_add_cos_sq x; nlinarith
    have hsum : Real.sin (a - x) + Real.sin (a + x) = 2 * Real.sin a * Real.cos x := by
      rw [Real.sin_add, Real.sin_sub]; ring
    rw [inv_add_inv (ne_of_gt hsin_am_pos) (ne_of_gt hsin_ap_pos), hsum, hprod]
  have halg_pf : 2 * a / (a ^ 2 - x ^ 2) = (a - x)⁻¹ + (a + x)⁻¹ := by
    have h1 : a - x ≠ 0 := ne_of_gt ham_pos
    have h2 : a + x ≠ 0 := ne_of_gt hap_pos
    have h3 : a ^ 2 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]; ring
  have hineq : 2 * a / (a ^ 2 - x ^ 2) ≤
      2 * Real.sin a * Real.cos x / (Real.sin a ^ 2 - Real.sin x ^ 2) := by
    rw [htrig_pf, halg_pf]; linarith
  have hax_pos : 0 ≤ 2 * a / (a ^ 2 - x ^ 2) := by
    have : 0 < a ^ 2 - x ^ 2 := by nlinarith
    positivity
  have hsq : (2 * a / (a ^ 2 - x ^ 2)) ^ 2 ≤
      (2 * Real.sin a * Real.cos x / (Real.sin a ^ 2 - Real.sin x ^ 2)) ^ 2 := by nlinarith
  have hxa_eq : 2 * a / (a ^ 2 - x ^ 2) = (N : ℝ) / (Real.pi * (1 / 4 - v ^ 2)) := by
    simp only [a, x]
    have hv4 : 1 / 4 - v ^ 2 ≠ 0 := by nlinarith
    field_simp [ne_of_gt hNr, Real.pi_ne_zero, hv4]; ring
  rw [hxa_eq] at hsq
  have hscaled := mul_le_mul_of_nonneg_right hsq
    (show 0 ≤ Real.cos (Real.pi * v) ^ 2 / (2 * (N : ℝ) ^ 2) by positivity)
  have hL : ((N : ℝ) / (Real.pi * (1 / 4 - v ^ 2))) ^ 2 *
      (Real.cos (Real.pi * v) ^ 2 / (2 * (N : ℝ) ^ 2)) =
      Real.cos (Real.pi * v) ^ 2 / (2 * Real.pi ^ 2 * (1 / 4 - v ^ 2) ^ 2) := by
    have hv4 : 1 / 4 - v ^ 2 ≠ 0 := by nlinarith
    field_simp [ne_of_gt hNr, Real.pi_ne_zero, hv4]
  have hR : (2 * Real.sin a * Real.cos x / (Real.sin a ^ 2 - Real.sin x ^ 2)) ^ 2 *
      (Real.cos (Real.pi * v) ^ 2 / (2 * (N : ℝ) ^ 2)) =
      2 * Real.sin a ^ 2 * Real.cos x ^ 2 * Real.cos (Real.pi * v) ^ 2 /
        ((N : ℝ) ^ 2 * (Real.sin x ^ 2 - Real.sin a ^ 2) ^ 2) := by
    have hd1 : Real.sin a ^ 2 - Real.sin x ^ 2 ≠ 0 := ne_of_gt hden_pos
    have hd2 : Real.sin x ^ 2 - Real.sin a ^ 2 ≠ 0 := by linarith
    field_simp [ne_of_gt hNr, hd1, hd2]; ring
  rw [hL, hR] at hscaled
  exact hscaled

public theorem midSineKernel_closed_form_and_quartic_bound_proof {N : ℕ} (hN : 2 ≤ N) :
    (∑ a : Fin N, midSineWeight N a ^ 2 = 1) ∧
    (∀ θ : ℝ, Real.sin (Real.pi * θ) ^ 2 ≠ Real.sin (Real.pi / (2 * N)) ^ 2 →
      midSineKernel N θ =
        2 * Real.sin (Real.pi / (2 * N)) ^ 2 * Real.cos (Real.pi * θ) ^ 2 *
          Real.cos (Real.pi * N * θ) ^ 2 /
        ((N : ℝ) ^ 2 * (Real.sin (Real.pi * θ) ^ 2 - Real.sin (Real.pi / (2 * N)) ^ 2) ^ 2)) ∧
    midSineKernel N (1 / (2 * (N : ℝ))) = 1 / 2 ∧
    midSineKernel N (-(1 / (2 * (N : ℝ)))) = 1 / 2 ∧
    (∀ u : ℝ, 1 / 2 < |u| → |u| ≤ (N : ℝ) / 2 →
      midSineKernel N (u / N) ≤ Real.cos (Real.pi * u) ^ 2 / (2 * Real.pi ^ 2 * (u ^ 2 - 1 / 4) ^ 2)) ∧
    (∀ u : ℝ, 0 < |u| → |u| ≤ (N : ℝ) / 2 →
      Real.sin (Real.pi * u) ^ 2 / (Real.pi ^ 2 * u ^ 2) ≤ unifKernel N (u / N)) := by
  refine ⟨midSineWeight_sq_sum hN, fun θ h => midSineKernel_closed_form hN h,
    midSineKernel_at_half_bin hN,
    by rw [midSineKernel_even]; exact midSineKernel_at_half_bin hN,
    fun u h1 h2 => midSineKernel_quartic_ub hN h1 h2, ?_⟩
  intro u hu0 huN
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < Real.pi * |u| / (N : ℝ) := by positivity
  have hx_le : Real.pi * |u| / (N : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hNr]; nlinarith [Real.pi_pos]
  have hsin_abs_pos : 0 < Real.sin (Real.pi * |u| / (N : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_pos])
  have hsin_ne : Real.sin (Real.pi * (u / (N : ℝ))) ≠ 0 := by
    intro hs
    have habs : |Real.sin (Real.pi * (u / (N : ℝ)))| = 0 := by simp [hs]
    have heq : |Real.sin (Real.pi * (u / (N : ℝ)))| = Real.sin (Real.pi * |u| / (N : ℝ)) := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu, mul_div_assoc]
        exact abs_of_pos (by simpa [abs_of_nonneg hu, mul_div_assoc] using hsin_abs_pos)
      · rw [abs_of_nonpos hu]
        have : Real.pi * (u / (N : ℝ)) = -(Real.pi * (-u) / (N : ℝ)) := by ring
        rw [this, Real.sin_neg, abs_neg]
        exact abs_of_pos (by simpa [abs_of_nonpos hu] using hsin_abs_pos)
    linarith
  rw [unifKernel_closed_form (by omega : 1 ≤ N) hsin_ne]
  have hNu : Real.pi * (N : ℝ) * (u / (N : ℝ)) = Real.pi * u := by field_simp [ne_of_gt hNr]
  rw [hNu]
  have hsin_le : |Real.sin (Real.pi * (u / (N : ℝ)))| ≤ Real.pi * |u| / (N : ℝ) := by
    calc |Real.sin (Real.pi * (u / (N : ℝ)))| ≤ |Real.pi * (u / (N : ℝ))| := Real.abs_sin_le_abs
      _ = Real.pi * |u| / (N : ℝ) := by
          rw [abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos hNr, mul_div_assoc]
  have hsq_le : (N : ℝ) ^ 2 * Real.sin (Real.pi * (u / (N : ℝ))) ^ 2 ≤ Real.pi ^ 2 * u ^ 2 := by
    have h1 : Real.sin (Real.pi * (u / (N : ℝ))) ^ 2 ≤ (Real.pi * |u| / (N : ℝ)) ^ 2 := by
      rw [← sq_abs (Real.sin _)]
      nlinarith [abs_nonneg (Real.sin (Real.pi * (u / (N : ℝ))))]
    have h2 : (N : ℝ) ^ 2 * (Real.pi * |u| / (N : ℝ)) ^ 2 = Real.pi ^ 2 * u ^ 2 := by
      rw [div_pow, mul_pow, sq_abs]; field_simp [ne_of_gt hNr]
    nlinarith [sq_nonneg (N : ℝ)]
  have hden1 : 0 < (N : ℝ) ^ 2 * Real.sin (Real.pi * (u / (N : ℝ))) ^ 2 := by positivity
  exact div_le_div_of_nonneg_left (sq_nonneg _) hden1 hsq_le

end AnalyticBounds

section WirtingerOptimality

/-- Exact phase-error identity for any `ψ : Fin N → ℂ` (`N ≥ 2`). -/
private lemma phaseError_exact_formula {N : ℕ} (hN : 2 ≤ N)
    (ψ : Fin N → ℂ) (hψ : ∑ a : Fin N, ‖ψ a‖ ^ 2 = 1) (δ : ℝ) :
    phaseError N ψ δ =
      2 - 2 * (∑ k : Fin (N - 1),
        starRingEnd ℂ (ψ ⟨k.val, by omega⟩) * ψ ⟨k.val + 1, by omega⟩).re -
      2 * (Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
        starRingEnd ℂ (ψ ⟨0, by omega⟩) * ψ ⟨N - 1, by omega⟩).re := by
  have hNpos : 0 < N := by omega
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hNpos)
  -- Helper for the shift sum `∑_v qftProb * exp(2π i (v - δ)/N)`.
  have hshift :
      ∑ v : Fin N, ((qftProb N ψ (((v : ℝ) - δ) / (N : ℝ)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((v : ℝ) - δ) / (N : ℝ) : ℂ)) =
      (∑ k : Fin (N - 1), ψ ⟨k.val, by omega⟩ * starRingEnd ℂ (ψ ⟨k.val + 1, by omega⟩)) +
      Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
        ψ ⟨N - 1, by omega⟩ * starRingEnd ℂ (ψ ⟨0, by omega⟩) := by
    have hterm : ∀ v : Fin N,
        ((qftProb N ψ (((v : ℝ) - δ) / (N : ℝ)) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((v : ℝ) - δ) / (N : ℝ) : ℂ)) =
        (1 / (N : ℂ)) * ∑ a : Fin N, ∑ b : Fin N,
          ψ a * starRingEnd ℂ (ψ b) *
          Complex.exp (-2 * Real.pi * Complex.I * (((a.val : ℤ) - (b.val : ℤ) + 1 : ℤ) : ℂ) * (δ : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) - (b.val : ℤ) + 1 : ℤ) : ℂ) * (v : ℂ) / (N : ℂ)) := by
      intro v
      unfold qftProb
      push_cast
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [map_mul, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ))) =
          -(2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ))) := by
        simp only [map_mul, map_div₀, map_sub, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        ring
      rw [hconj]
      have hexp_all :
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (b : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ)))) *
          Complex.exp (2 * Real.pi * Complex.I * (((v : ℂ) - (δ : ℂ)) / (N : ℂ))) =
          Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ) + 1) * (δ : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ) + 1) * (v : ℂ) / (N : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; field_simp [hNc]; ring
      calc (1 / (N : ℂ)) *
            (ψ a * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ))) *
              (starRingEnd ℂ (ψ b) *
                Complex.exp (-(2 * Real.pi * Complex.I * (b : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ)))))) *
            Complex.exp (2 * Real.pi * Complex.I * (((v : ℂ) - (δ : ℂ)) / (N : ℂ)))
          = (1 / (N : ℂ)) * (ψ a * starRingEnd ℂ (ψ b) *
              (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ))) *
                Complex.exp (-(2 * Real.pi * Complex.I * (b : ℂ) * (((v : ℂ) - (δ : ℂ)) / (N : ℂ)))) *
                Complex.exp (2 * Real.pi * Complex.I * (((v : ℂ) - (δ : ℂ)) / (N : ℂ))))) := by ring
        _ = _ := by rw [hexp_all]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin N,
        ∑ v : Fin N, ∑ b : Fin N,
          ψ a * starRingEnd ℂ (ψ b) *
          Complex.exp (-2 * Real.pi * Complex.I * (((a.val : ℤ) - (b.val : ℤ) + 1 : ℤ) : ℂ) * (δ : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) - (b.val : ℤ) + 1 : ℤ) : ℂ) * (v : ℂ) / (N : ℂ)) =
        if h : a.val + 1 < N then
          (N : ℂ) * (ψ a * starRingEnd ℂ (ψ ⟨a.val + 1, h⟩))
        else
          (N : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
            ψ a * starRingEnd ℂ (ψ ⟨0, hNpos⟩)) := by
      intro a
      rw [Finset.sum_comm]
      have hterm2 : ∀ b : Fin N,
          ∑ v : Fin N,
            ψ a * starRingEnd ℂ (ψ b) *
            Complex.exp (-2 * Real.pi * Complex.I * (((a.val : ℤ) - (b.val : ℤ) + 1 : ℤ) : ℂ) * (δ : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) - (b.val : ℤ) + 1 : ℤ) : ℂ) * (v : ℂ) / (N : ℂ)) =
          if b = (if h : a.val + 1 < N then ⟨a.val + 1, h⟩ else ⟨0, hNpos⟩) then
            if h : a.val + 1 < N then
              (N : ℂ) * (ψ a * starRingEnd ℂ (ψ ⟨a.val + 1, h⟩))
            else
              (N : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
                ψ a * starRingEnd ℂ (ψ ⟨0, hNpos⟩))
          else 0 := by
        intro b
        rw [← Finset.mul_sum, sum_exp_roots_of_unity hNpos ((a.val : ℤ) - (b.val : ℤ) + 1)]
        have hdvd_iff : (N : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) + 1 ↔
            b = (if h : a.val + 1 < N then ⟨a.val + 1, h⟩ else ⟨0, hNpos⟩) := by
          have ha := a.isLt; have hb := b.isLt
          constructor
          · rintro ⟨q, hq⟩
            split_ifs with hlt
            · have hq0 : q = 0 := by nlinarith
              subst hq0; exact Fin.ext (by dsimp; omega)
            · have hq1 : q = 1 := by nlinarith
              subst hq1; exact Fin.ext (by dsimp; omega)
          · intro hb_eq
            split_ifs at hb_eq with hlt
            · subst hb_eq; exact ⟨0, by dsimp; omega⟩
            · subst hb_eq; exact ⟨1, by dsimp; omega⟩
        simp only [hdvd_iff]
        by_cases hlt : a.val + 1 < N
        · simp only [hlt, ↓reduceDIte]
          split_ifs with hb_eq
          · subst hb_eq
            have hz : ((a.val : ℤ) - ((a.val + 1 : ℕ) : ℤ) + 1 : ℤ) = 0 := by push_cast; omega
            dsimp only
            rw [hz]; simp; ring
          · simp
        · simp only [hlt, ↓reduceDIte]
          split_ifs with hb_eq
          · subst hb_eq
            have hNval : a.val = N - 1 := by omega
            have hN1 : ((a.val : ℤ) - ((0 : ℕ) : ℤ) + 1 : ℤ) = (N : ℤ) := by omega
            dsimp only
            rw [hN1]
            push_cast
            have hdiv : -2 * Real.pi * Complex.I * (N : ℂ) * (δ : ℂ) / (N : ℂ) =
                -2 * Real.pi * Complex.I * (δ : ℂ) := by field_simp [hNc]
            rw [hdiv]; ring
          · simp
      simp only [hterm2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    have hsplit :
        ∑ a : Fin N,
          (if h : a.val + 1 < N then (N : ℂ) * (ψ a * starRingEnd ℂ (ψ ⟨a.val + 1, h⟩))
           else (N : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
             ψ a * starRingEnd ℂ (ψ ⟨0, hNpos⟩))) =
        (N : ℂ) * ((∑ k : Fin (N - 1), ψ ⟨k.val, by omega⟩ * starRingEnd ℂ (ψ ⟨k.val + 1, by omega⟩)) +
          Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
            ψ ⟨N - 1, by omega⟩ * starRingEnd ℂ (ψ ⟨0, hNpos⟩)) := by
      have hlast : (⟨N - 1, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hlast]
      have hnot : ¬ ((N - 1) + 1 < N) := by omega
      simp only [hnot, ↓reduceDIte]
      have hrest :
          ∑ a ∈ (Finset.univ : Finset (Fin N)).erase ⟨N - 1, by omega⟩,
            (if h : a.val + 1 < N then (N : ℂ) * (ψ a * starRingEnd ℂ (ψ ⟨a.val + 1, h⟩))
             else (N : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
               ψ a * starRingEnd ℂ (ψ ⟨0, hNpos⟩))) =
          (N : ℂ) * ∑ k : Fin (N - 1), ψ ⟨k.val, by omega⟩ * starRingEnd ℂ (ψ ⟨k.val + 1, by omega⟩) := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_nbij (fun k : Fin (N - 1) => (⟨k.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
        · intro k _
          exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            Finset.mem_univ _⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro a ha
          have hne : a.val ≠ N - 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          exact ⟨⟨a.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro k _
          have hk : k.val + 1 < N := by omega
          simp [hk]
      rw [hrest]; ring
    rw [hsplit, ← mul_assoc, one_div_mul_cancel hNc, one_mul]
  -- Extract the real part of `2 - 2 * Re(hshift)` using `4 sin²(x) = 2 - 2 cos(2x)`.
  have hcos_eq : ∀ v : Fin N,
      4 * Real.sin (Real.pi * ((v : ℝ) - δ) / (N : ℝ)) ^ 2 =
      2 - 2 * (Complex.exp (2 * Real.pi * Complex.I * (((v : ℝ) - δ) / (N : ℝ) : ℂ))).re := by
    intro v
    have hexp : 2 * Real.pi * Complex.I * (((v : ℝ) - δ) / (N : ℝ) : ℂ) =
        ((2 * (Real.pi * ((v : ℝ) - δ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * ((v : ℝ) - δ) / (N : ℝ))]
  unfold phaseError
  simp_rw [hcos_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    qftProb_parseval hNpos ψ δ, hψ, one_mul]
  have hre_shift :
      ∑ v : Fin N, qftProb N ψ (((v : ℝ) - δ) / (N : ℝ)) *
        (2 * (Complex.exp (2 * Real.pi * Complex.I * (((v : ℝ) - δ) / (N : ℝ) : ℂ))).re) =
      2 * (∑ v : Fin N, ((qftProb N ψ (((v : ℝ) - δ) / (N : ℝ)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((v : ℝ) - δ) / (N : ℝ) : ℂ))).re := by
    rw [Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hre_shift, hshift, Complex.add_re]
  have hconj1 :
      (∑ k : Fin (N - 1), ψ ⟨k.val, by omega⟩ * starRingEnd ℂ (ψ ⟨k.val + 1, by omega⟩)).re =
      (∑ k : Fin (N - 1), starRingEnd ℂ (ψ ⟨k.val, by omega⟩) * ψ ⟨k.val + 1, by omega⟩).re := by
    rw [← Complex.conj_re, map_sum]
    apply congrArg Complex.re
    apply Finset.sum_congr rfl; intro k _
    rw [map_mul, Complex.conj_conj, mul_comm]
  have hconj2 :
      (Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
        ψ ⟨N - 1, by omega⟩ * starRingEnd ℂ (ψ ⟨0, by omega⟩)).re =
      (Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
        starRingEnd ℂ (ψ ⟨0, by omega⟩) * ψ ⟨N - 1, by omega⟩).re := by
    congr 1; ring
  rw [hconj1, hconj2]
  ring

/-- Discrete Picone sum-of-squares identity for the Dirichlet path Laplacian (`N ≥ 2`). -/
private lemma dirichlet_picone_identity {N : ℕ} (hN : 2 ≤ N) (ψ : Fin N → ℂ) :
    2 * (∑ a : Fin N, ‖ψ a‖ ^ 2) -
      2 * (∑ k : Fin (N - 1),
        starRingEnd ℂ (ψ ⟨k.val, by omega⟩) * ψ ⟨k.val + 1, by omega⟩).re =
    4 * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 * (∑ a : Fin N, ‖ψ a‖ ^ 2) +
    ∑ k : Fin (N - 1),
      Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) *
      Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) *
      ‖ψ ⟨k.val + 1, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) : ℂ) -
        ψ ⟨k.val, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ)‖ ^ 2 := by
  let g : ℕ → ℝ := fun j => Real.sin (Real.pi * (j : ℝ) / ((N : ℝ) + 1))
  have hg_pos : ∀ a : Fin N, 0 < g (a.val + 1) := by
    intro a
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have ha : ((a.val + 1 : ℕ) : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ a.isLt
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  have hg_rec : ∀ a : Fin N,
      g a.val + g (a.val + 2) = 2 * Real.cos (Real.pi / ((N : ℝ) + 1)) * g (a.val + 1) := by
    intro a
    simp only [g]
    have h1 : Real.pi * (a.val : ℝ) / ((N : ℝ) + 1) =
        Real.pi * ((a.val : ℝ) + 1) / ((N : ℝ) + 1) - Real.pi / ((N : ℝ) + 1) := by ring
    have h2 : Real.pi * ((a.val + 2 : ℕ) : ℝ) / ((N : ℝ) + 1) =
        Real.pi * ((a.val : ℝ) + 1) / ((N : ℝ) + 1) + Real.pi / ((N : ℝ) + 1) := by push_cast; ring
    have h3 : Real.pi * ((a.val + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) =
        Real.pi * ((a.val : ℝ) + 1) / ((N : ℝ) + 1) := by push_cast; ring
    rw [h1, h2, h3, Real.sin_sub, Real.sin_add]; ring
  have hg0 : g 0 = 0 := by simp [g]
  have hgN : g (N + 1) = 0 := by
    simp only [g]
    have : Real.pi * ((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = Real.pi := by
      push_cast; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
    rw [this, Real.sin_pi]
  -- Expand each term of the Picone sum.
  have hpic_term : ∀ k : Fin (N - 1),
      Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) *
      Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) *
      ‖ψ ⟨k.val + 1, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) : ℂ) -
        ψ ⟨k.val, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ)‖ ^ 2 =
      (g (k.val + 1) / g (k.val + 2)) * ‖ψ ⟨k.val + 1, by omega⟩‖ ^ 2 +
      (g (k.val + 2) / g (k.val + 1)) * ‖ψ ⟨k.val, by omega⟩‖ ^ 2 -
      2 * (starRingEnd ℂ (ψ ⟨k.val, by omega⟩) * ψ ⟨k.val + 1, by omega⟩).re := by
    intro k
    have hg1 : 0 < g (k.val + 1) := hg_pos ⟨k.val, by omega⟩
    have hg2 : 0 < g (k.val + 2) := hg_pos ⟨k.val + 1, by omega⟩
    have hg1_eq : Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) = g (k.val + 1) := by
      simp [g]
    have hg2_eq : Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) = g (k.val + 2) := by
      simp [g]
    rw [hg1_eq, hg2_eq]
    set u : ℂ := ψ ⟨k.val + 1, by omega⟩ / (g (k.val + 2) : ℂ)
    set v : ℂ := ψ ⟨k.val, by omega⟩ / (g (k.val + 1) : ℂ)
    have hsq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (starRingEnd ℂ v * u).re := by
      have hc : (((‖u - v‖ ^ 2 : ℝ) : ℂ)) =
          ((‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (starRingEnd ℂ v * u).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub]
        have hu := Complex.mul_conj' u
        have hv := Complex.mul_conj' v
        have hre : 2 * ((starRingEnd ℂ v * u).re : ℂ) =
            starRingEnd ℂ v * u + v * starRingEnd ℂ u := by
          have h := Complex.add_conj (starRingEnd ℂ v * u)
          rw [map_mul, Complex.conj_conj] at h
          push_cast at h
          exact h.symm
        push_cast
        rw [← hu, ← hv, hre]
        ring
      exact Complex.ofReal_injective hc
    rw [hsq]
    have hnu : ‖u‖ ^ 2 = ‖ψ ⟨k.val + 1, by omega⟩‖ ^ 2 / g (k.val + 2) ^ 2 := by
      simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg2), div_pow]
    have hnv : ‖v‖ ^ 2 = ‖ψ ⟨k.val, by omega⟩‖ ^ 2 / g (k.val + 1) ^ 2 := by
      simp only [v, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg1), div_pow]
    have hcross : (starRingEnd ℂ v * u).re =
        (starRingEnd ℂ (ψ ⟨k.val, by omega⟩) * ψ ⟨k.val + 1, by omega⟩).re /
          (g (k.val + 1) * g (k.val + 2)) := by
      simp only [u, v, map_div₀, Complex.conj_ofReal]
      have hdiv : starRingEnd ℂ (ψ ⟨k.val, by omega⟩) / (g (k.val + 1) : ℂ) *
            (ψ ⟨k.val + 1, by omega⟩ / (g (k.val + 2) : ℂ)) =
          (starRingEnd ℂ (ψ ⟨k.val, by omega⟩) * ψ ⟨k.val + 1, by omega⟩) *
            (((1 / (g (k.val + 1) * g (k.val + 2)) : ℝ) : ℂ)) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hg1),
          Complex.ofReal_ne_zero.mpr (ne_of_gt hg2)]
      rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [hnu, hnv, hcross]
    field_simp [ne_of_gt hg1, ne_of_gt hg2]
  simp_rw [hpic_term, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Reindex the two diagonal sums to `∑ a : Fin N`.
  have hdiag1 :
      ∑ k : Fin (N - 1), (g (k.val + 1) / g (k.val + 2)) * ‖ψ ⟨k.val + 1, by omega⟩‖ ^ 2 =
      ∑ a : Fin N, (g a.val / g (a.val + 1)) * ‖ψ a‖ ^ 2 := by
    have h0 : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0, hg0, zero_div, zero_mul, zero_add]
    refine Finset.sum_nbij (fun k : Fin (N - 1) => (⟨k.val + 1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
    · intro k₁ _ k₂ _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    · intro a ha
      have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      exact ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro k _; rfl
  have hdiag2 :
      ∑ k : Fin (N - 1), (g (k.val + 2) / g (k.val + 1)) * ‖ψ ⟨k.val, by omega⟩‖ ^ 2 =
      ∑ a : Fin N, (g (a.val + 2) / g (a.val + 1)) * ‖ψ a‖ ^ 2 := by
    have hlast : (⟨N - 1, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hlast]
    have hgN' : g ((N - 1) + 2) = 0 := by
      have : (N - 1) + 2 = N + 1 := by omega
      rw [this, hgN]
    have hzero_term : g ((⟨N - 1, by omega⟩ : Fin N).val + 2) /
        g ((⟨N - 1, by omega⟩ : Fin N).val + 1) * ‖ψ ⟨N - 1, by omega⟩‖ ^ 2 = 0 := by
      dsimp only; rw [hgN', zero_div, zero_mul]
    rw [hzero_term, zero_add]
    refine Finset.sum_nbij (fun k : Fin (N - 1) => (⟨k.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_erase.mpr
        ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro a ha
      have haN : a.val ≠ N - 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      exact ⟨⟨a.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro k _; rfl
  rw [hdiag1, hdiag2, ← Finset.sum_add_distrib]
  have hdiag_comb :
      ∑ a : Fin N, ((g a.val / g (a.val + 1)) * ‖ψ a‖ ^ 2 + (g (a.val + 2) / g (a.val + 1)) * ‖ψ a‖ ^ 2) =
      2 * Real.cos (Real.pi / ((N : ℝ) + 1)) * ∑ a : Fin N, ‖ψ a‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    have hgp := ne_of_gt (hg_pos a)
    calc (g a.val / g (a.val + 1)) * ‖ψ a‖ ^ 2 + (g (a.val + 2) / g (a.val + 1)) * ‖ψ a‖ ^ 2
        = ((g a.val + g (a.val + 2)) / g (a.val + 1)) * ‖ψ a‖ ^ 2 := by ring
      _ = (2 * Real.cos (Real.pi / ((N : ℝ) + 1)) * g (a.val + 1) / g (a.val + 1)) * ‖ψ a‖ ^ 2 := by
          rw [hg_rec a]
      _ = 2 * Real.cos (Real.pi / ((N : ℝ) + 1)) * ‖ψ a‖ ^ 2 := by field_simp [hgp]
  rw [hdiag_comb]
  have hcos_sin : 2 * Real.cos (Real.pi / ((N : ℝ) + 1)) +
      4 * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 = 2 := by
    have h2 : Real.pi / ((N : ℝ) + 1) = 2 * (Real.pi / (2 * ((N : ℝ) + 1))) := by
      field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
    rw [h2, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * ((N : ℝ) + 1)))]
  have hre_sum : (∑ k : Fin (N - 1),
      starRingEnd ℂ (ψ ⟨k.val, by omega⟩) * ψ ⟨k.val + 1, by omega⟩).re =
      ∑ k : Fin (N - 1), (starRingEnd ℂ (ψ ⟨k.val, by omega⟩) * ψ ⟨k.val + 1, by omega⟩).re :=
    Complex.re_sum _ _
  rw [hre_sum]
  linear_combination -(∑ a : Fin N, ‖ψ a‖ ^ 2) * hcos_sin

/-- Exact phase-error closed form for the midpoint sine state (`N ≥ 2`). -/
public lemma phaseError_midSine_exact {N : ℕ} (hN : 2 ≤ N) (δ : ℝ) :
    phaseError N (fun a => (midSineWeight N a : ℂ)) δ =
      4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 * (1 - 2 * Real.cos (Real.pi * δ) ^ 2 / (N : ℝ)) := by
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hnorm : ∑ a : Fin N, ‖(midSineWeight N a : ℂ)‖ ^ 2 = 1 := by
    simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact midSineWeight_sq_sum hN
  rw [phaseError_exact_formula hN _ hnorm δ]
  -- Evaluate the cross-term sum using `2 sin A sin B = cos(A-B) - cos(A+B)`.
  have hcos_sum : ∑ k : Fin (N - 1), Real.cos (2 * Real.pi * ((k.val : ℝ) + 1) / (N : ℝ)) = -1 := by
    have hfull : ∑ j : Fin N, Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) = 0 := by
      have hre :
          (∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * (j : ℂ) / (N : ℂ))).re =
          ∑ j : Fin N, Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl; intro j _
        have hexp : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (j : ℂ) / (N : ℂ) =
            ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hexp, Complex.exp_ofReal_mul_I_re]
      rw [← hre, sum_exp_roots_of_unity hNpos 1]
      have hndvd : ¬ ((N : ℤ) ∣ (1 : ℤ)) := by
        intro h; have := Int.le_of_dvd (by norm_num) h; omega
      simp [hndvd]
    have h0 : (⟨0, hNpos⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0] at hfull
    have htail :
        ∑ j ∈ (Finset.univ : Finset (Fin N)).erase ⟨0, hNpos⟩,
          Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) =
        ∑ k : Fin (N - 1), Real.cos (2 * Real.pi * ((k.val : ℝ) + 1) / (N : ℝ)) := by
      symm
      refine Finset.sum_nbij (fun k : Fin (N - 1) => (⟨k.val + 1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      · intro k₁ _ k₂ _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
      · intro j hj
        have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro k _; simp [Nat.cast_add]
    rw [htail] at hfull
    simp at hfull
    linarith
  have hsum_adj :
      (∑ k : Fin (N - 1),
        starRingEnd ℂ (midSineWeight N ⟨k.val, by omega⟩ : ℂ) *
          (midSineWeight N ⟨k.val + 1, by omega⟩ : ℂ)).re =
      (((N : ℝ) - 1) * Real.cos (Real.pi / (N : ℝ)) + 1) / (N : ℝ) := by
    rw [Complex.re_sum]
    have hterm : ∀ k : Fin (N - 1),
        (starRingEnd ℂ (midSineWeight N ⟨k.val, by omega⟩ : ℂ) *
          (midSineWeight N ⟨k.val + 1, by omega⟩ : ℂ)).re =
        (1 / (N : ℝ)) *
          (Real.cos (Real.pi / (N : ℝ)) - Real.cos (2 * Real.pi * ((k.val : ℝ) + 1) / (N : ℝ))) := by
      intro k
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      unfold midSineWeight
      have hsq : Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ)) = 2 / (N : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      set A : ℝ := Real.pi * ((k.val : ℝ) + 1 / 2) / (N : ℝ)
      set B : ℝ := Real.pi * (((k.val + 1 : ℕ) : ℝ) + 1 / 2) / (N : ℝ)
      have hBA : B - A = Real.pi / (N : ℝ) := by simp only [A, B]; push_cast; ring
      have hAB : A + B = 2 * Real.pi * ((k.val : ℝ) + 1) / (N : ℝ) := by
        simp only [A, B]; push_cast; ring
      have hprod : 2 * (Real.sin A * Real.sin B) = Real.cos (B - A) - Real.cos (A + B) := by
        rw [Real.cos_sub, Real.cos_add]; ring
      calc Real.sqrt (2 / (N : ℝ)) * Real.sin A * (Real.sqrt (2 / (N : ℝ)) * Real.sin B)
          = (Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ))) * (Real.sin A * Real.sin B) := by ring
        _ = (1 / (N : ℝ)) * (2 * (Real.sin A * Real.sin B)) := by rw [hsq]; ring
        _ = _ := by rw [hprod, hBA, hAB]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hcos_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    ring
  have hbdry :
      (Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
        starRingEnd ℂ (midSineWeight N ⟨0, by omega⟩ : ℂ) *
        (midSineWeight N ⟨N - 1, by omega⟩ : ℂ)).re =
      Real.cos (2 * Real.pi * δ) * (2 / (N : ℝ)) * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 := by
    rw [Complex.conj_ofReal, mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hexp : -2 * Real.pi * Complex.I * (δ : ℂ) = ((-2 * Real.pi * δ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
    have hcos_neg : Real.cos (-2 * Real.pi * δ) = Real.cos (2 * Real.pi * δ) := by
      rw [show -2 * Real.pi * δ = -(2 * Real.pi * δ) by ring, Real.cos_neg]
    rw [hcos_neg]
    have hw0 : midSineWeight N ⟨0, by omega⟩ =
        Real.sqrt (2 / (N : ℝ)) * Real.sin (Real.pi / (2 * (N : ℝ))) := by
      unfold midSineWeight; congr 2; simp; ring
    have hwN : midSineWeight N ⟨N - 1, by omega⟩ =
        Real.sqrt (2 / (N : ℝ)) * Real.sin (Real.pi / (2 * (N : ℝ))) := by
      unfold midSineWeight; congr 1
      have harg : Real.pi * (((N - 1 : ℕ) : ℝ) + 1 / 2) / (N : ℝ) =
          Real.pi - Real.pi / (2 * (N : ℝ)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        field_simp [ne_of_gt hNr]; ring
      rw [harg, Real.sin_pi_sub]
    rw [hw0, hwN]
    have hsq := Real.mul_self_sqrt (show 0 ≤ 2 / (N : ℝ) by positivity)
    calc Real.cos (2 * Real.pi * δ) *
          (Real.sqrt (2 / (N : ℝ)) * Real.sin (Real.pi / (2 * (N : ℝ))) *
            (Real.sqrt (2 / (N : ℝ)) * Real.sin (Real.pi / (2 * (N : ℝ)))))
        = Real.cos (2 * Real.pi * δ) *
          (Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ))) *
          Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 := by ring
      _ = _ := by rw [hsq]
  rw [hsum_adj, hbdry]
  have hcN : Real.cos (Real.pi / (N : ℝ)) = 1 - 2 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 := by
    have h2 : Real.pi / (N : ℝ) = 2 * (Real.pi / (2 * (N : ℝ))) := by
      field_simp [ne_of_gt hNr]
    rw [h2, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * (N : ℝ)))]
  have hcD : Real.cos (2 * Real.pi * δ) = 2 * Real.cos (Real.pi * δ) ^ 2 - 1 := by
    have h2 : 2 * Real.pi * δ = 2 * (Real.pi * δ) := by ring
    rw [h2, Real.cos_two_mul]
  rw [hcN, hcD]
  field_simp [ne_of_gt hNr]
  ring

public theorem discrete_wirtinger_dual_optimality_proof {N : ℕ} (hN : 2 ≤ N)
    (ψ : Fin N → ℂ) (hψ : ∑ a : Fin N, ‖ψ a‖ ^ 2 = 1) :
    (∀ δ : ℝ, phaseError N ψ δ =
      2 - 2 * (∑ k : Fin (N - 1),
        starRingEnd ℂ (ψ ⟨k.val, by omega⟩) * ψ ⟨k.val + 1, by omega⟩).re -
      2 * (Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
        starRingEnd ℂ (ψ ⟨0, by omega⟩) * ψ ⟨N - 1, by omega⟩).re) ∧
    (∀ δ : ℝ, 4 * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 ≤
      (phaseError N ψ δ + phaseError N ψ (δ + 1 / 2)) / 2) ∧
    ((∀ δ : ℝ, (phaseError N ψ δ + phaseError N ψ (δ + 1 / 2)) / 2 =
      4 * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2) ↔
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ a : Fin N, ψ a = γ * (dirSineWeight N a : ℂ)) ∧
    4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 ≤ phaseError N ψ (1 / 2) ∧
    (∀ δ : ℝ, phaseError N (fun a => (midSineWeight N a : ℂ)) δ =
      4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 * (1 - 2 * Real.cos (Real.pi * δ) ^ 2 / (N : ℝ))) := by
  have hexact := phaseError_exact_formula hN ψ hψ
  -- Compute the average `(phaseError δ + phaseError (δ + 1/2)) / 2` independent of `δ`.
  have havg : ∀ δ : ℝ,
      (phaseError N ψ δ + phaseError N ψ (δ + 1 / 2)) / 2 =
      4 * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 +
      ∑ k : Fin (N - 1),
        Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) *
        Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) *
        ‖ψ ⟨k.val + 1, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) : ℂ) -
          ψ ⟨k.val, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ)‖ ^ 2 := by
    intro δ
    rw [hexact δ, hexact (δ + 1 / 2)]
    have hflip : Complex.exp (-2 * Real.pi * Complex.I * ((δ + 1 / 2 : ℝ) : ℂ)) =
        -Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) := by
      have hexp : -2 * Real.pi * Complex.I * ((δ + 1 / 2 : ℝ) : ℂ) =
          -2 * Real.pi * Complex.I * (δ : ℂ) - Real.pi * Complex.I := by push_cast; ring
      rw [hexp, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    rw [hflip]
    have hre_neg : (-Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
        starRingEnd ℂ (ψ ⟨0, by omega⟩) * ψ ⟨N - 1, by omega⟩).re =
        -(Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
          starRingEnd ℂ (ψ ⟨0, by omega⟩) * ψ ⟨N - 1, by omega⟩).re := by
      have : -Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
          starRingEnd ℂ (ψ ⟨0, by omega⟩) * ψ ⟨N - 1, by omega⟩ =
          -(Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
            starRingEnd ℂ (ψ ⟨0, by omega⟩) * ψ ⟨N - 1, by omega⟩) := by ring
      rw [this, Complex.neg_re]
    rw [hre_neg]
    have hpic := dirichlet_picone_identity hN ψ
    rw [hψ, mul_one, mul_one] at hpic
    linarith
  have hsin_pos : ∀ j : ℕ, 1 ≤ j → j ≤ N → 0 < Real.sin (Real.pi * (j : ℝ) / ((N : ℝ) + 1)) := by
    intro j hj1 hjN
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      positivity
    · have : (j : ℝ) < (N : ℝ) + 1 := by
        have : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
        linarith
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  have hpic_nn : ∀ k : Fin (N - 1),
      0 ≤ Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) *
        Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) *
        ‖ψ ⟨k.val + 1, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) : ℂ) -
          ψ ⟨k.val, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ)‖ ^ 2 := by
    intro k
    have h1 := hsin_pos (k.val + 1) (by omega) (by omega)
    have h2 := hsin_pos (k.val + 2) (by omega) (by omega)
    push_cast at h1 h2
    positivity
  refine ⟨hexact, ?_, ?_, ?_, phaseError_midSine_exact hN⟩
  · intro δ
    rw [havg δ]
    linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => hpic_nn k)]
  · constructor
    · intro heq
      have hsum0 :
          ∑ k : Fin (N - 1),
            Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) *
            Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) *
            ‖ψ ⟨k.val + 1, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) : ℂ) -
              ψ ⟨k.val, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ)‖ ^ 2 = 0 := by
        have := heq 0; rw [havg 0] at this; linarith
      have hall0 : ∀ k : Fin (N - 1),
          ψ ⟨k.val + 1, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) : ℂ) =
          ψ ⟨k.val, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ) := by
        intro k
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpic_nn j)).mp hsum0 k (Finset.mem_univ k)
        have h1 := hsin_pos (k.val + 1) (by omega) (by omega)
        have h2 := hsin_pos (k.val + 2) (by omega) (by omega)
        push_cast at h1 h2
        have hnorm0 : ‖ψ ⟨k.val + 1, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) : ℂ) -
            ψ ⟨k.val, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ)‖ ^ 2 = 0 := by
          have hprod_ne : Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) *
              Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) ≠ 0 :=
            mul_ne_zero (ne_of_gt h1) (ne_of_gt h2)
          exact (mul_eq_zero.mp hterm0).resolve_left hprod_ne
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      let c : ℂ := ψ ⟨0, by omega⟩ / (Real.sin (Real.pi * ((0 : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ)
      have hconst : ∀ a : Fin N,
          ψ a = c * (Real.sin (Real.pi * ((a : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ) := by
        intro ⟨m, hm⟩
        induction m with
        | zero =>
          have h1 := hsin_pos 1 (by omega) (by omega)
          push_cast at h1
          have hne : (Real.sin (Real.pi * ((0 : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (by simpa using ne_of_gt h1)
          simp only [c, Nat.cast_zero]
          exact (div_mul_cancel₀ _ hne).symm
        | succ m ih =>
          have hstep := hall0 ⟨m, by omega⟩
          have hprev := ih (by omega)
          have hm1 := hsin_pos (m + 1) (by omega) (by omega)
          have hm2 := hsin_pos (m + 2) (by omega) (by omega)
          push_cast at hm1 hm2
          have hne1 : (Real.sin (Real.pi * ((m : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt hm1)
          have hne2 : (Real.sin (Real.pi * ((m : ℝ) + 2) / ((N : ℝ) + 1)) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt hm2)
          rw [hprev, mul_div_cancel_right₀ _ hne1] at hstep
          have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
          rw [hcast]
          exact (div_eq_iff hne2).mp hstep
      let γ : ℂ := c / (Real.sqrt (2 / ((N : ℝ) + 1)) : ℂ)
      have hsqrt_pos : 0 < Real.sqrt (2 / ((N : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
      have hψγ : ∀ a : Fin N, ψ a = γ * (dirSineWeight N a : ℂ) := by
        intro a
        rw [hconst a]
        unfold dirSineWeight
        push_cast
        have hne : (Real.sqrt (2 / ((N : ℝ) + 1)) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrt_pos)
        simp only [γ]
        field_simp [hne]
      refine ⟨γ, ?_, hψγ⟩
      have h1 : ∑ a : Fin N, ‖ψ a‖ ^ 2 = ‖γ‖ ^ 2 * ∑ a : Fin N, dirSineWeight N a ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [hψγ a, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hψ, dirSineWeight_sq_sum (by omega : 1 ≤ N), mul_one] at h1
      nlinarith [norm_nonneg γ]
    · rintro ⟨γ, hγ, hψγ⟩ δ
      rw [havg δ]
      have hsum0 :
          ∑ k : Fin (N - 1),
            Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) *
            Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) *
            ‖ψ ⟨k.val + 1, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) : ℂ) -
              ψ ⟨k.val, by omega⟩ / (Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ)‖ ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have h1 := hsin_pos (k.val + 1) (by omega) (by omega)
        have h2 := hsin_pos (k.val + 2) (by omega) (by omega)
        push_cast at h1 h2
        have hne1 : (Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt h1)
        have hne2 : (Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt h2)
        have hcast : ((k.val + 1 : ℕ) : ℝ) + 1 = (k.val : ℝ) + 2 := by push_cast; ring
        rw [hψγ ⟨k.val + 1, by omega⟩, hψγ ⟨k.val, by omega⟩]
        unfold dirSineWeight
        simp only [Complex.ofReal_mul]
        rw [hcast]
        have heq1 : γ * ((Real.sqrt (2 / ((N : ℝ) + 1)) : ℂ) *
            (Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) : ℂ)) /
            (Real.sin (Real.pi * ((k.val : ℝ) + 2) / ((N : ℝ) + 1)) : ℂ) =
            γ * (Real.sqrt (2 / ((N : ℝ) + 1)) : ℂ) := by field_simp [hne2]
        have heq2 : γ * ((Real.sqrt (2 / ((N : ℝ) + 1)) : ℂ) *
            (Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ)) /
            (Real.sin (Real.pi * ((k.val : ℝ) + 1) / ((N : ℝ) + 1)) : ℂ) =
            γ * (Real.sqrt (2 / ((N : ℝ) + 1)) : ℂ) := by field_simp [hne1]
        rw [heq1, heq2, sub_self, norm_zero, zero_pow (by norm_num), mul_zero]
      rw [hsum0, add_zero]
  · -- Part 4: Minimax lower bound `4 sin²(π/(2N)) ≤ phaseError N ψ (1/2)`
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm_ge : ∀ v : Fin N,
        4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 * qftProb N ψ (((v : ℝ) - 1 / 2) / (N : ℝ)) ≤
        qftProb N ψ (((v : ℝ) - 1 / 2) / (N : ℝ)) *
          (4 * Real.sin (Real.pi * ((v : ℝ) - 1 / 2) / (N : ℝ)) ^ 2) := by
      intro v
      rw [mul_comm (4 * Real.sin _ ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (qftProb_nonneg N ψ _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hsin_ge : Real.sin (Real.pi / (2 * (N : ℝ))) ≤
          |Real.sin (Real.pi * ((v : ℝ) - 1 / 2) / (N : ℝ))| := by
        rcases Nat.eq_zero_or_pos v.val with hv0 | hvpos
        · have harg : Real.pi * ((v : ℝ) - 1 / 2) / (N : ℝ) = -(Real.pi / (2 * (N : ℝ))) := by
            rw [hv0]; simp; ring
          rw [harg, Real.sin_neg, abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
            (by
              have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
              rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]))]
        · set t := Real.pi * ((v : ℝ) - 1 / 2) / (N : ℝ)
          have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvpos
          have hvN : (v : ℝ) ≤ (N : ℝ) - 1 := by
            have : v.val + 1 ≤ N := v.isLt
            have : (v : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
            linarith
          have ht_lo : Real.pi / (2 * (N : ℝ)) ≤ t := by
            simp only [t]; rw [div_le_div_iff₀ (by positivity) hNr]; nlinarith [mul_pos Real.pi_pos hNr]
          have ht_hi : t ≤ Real.pi - Real.pi / (2 * (N : ℝ)) := by
            simp only [t]
            have h1 : Real.pi - Real.pi / (2 * (N : ℝ)) = Real.pi * (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) := by
              field_simp [ne_of_gt hNr]
            rw [h1, div_le_div_iff₀ hNr (by positivity)]
            nlinarith [mul_pos Real.pi_pos hNr]
          have hsin_pos : 0 < Real.sin t :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith [show 0 < Real.pi / (2 * (N : ℝ)) by positivity])
              (by linarith [show 0 < Real.pi / (2 * (N : ℝ)) by positivity])
          rw [abs_of_pos hsin_pos]
          by_cases hhalf : t ≤ Real.pi / 2
          · exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos, show 0 < Real.pi / (2 * (N : ℝ)) by positivity]) hhalf ht_lo
          · push Not at hhalf
            rw [← Real.sin_pi_sub t]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos, show 0 < Real.pi / (2 * (N : ℝ)) by positivity])
              (by linarith) (by linarith)
      have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 * (N : ℝ))) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
      rw [← sq_abs (Real.sin (Real.pi * ((v : ℝ) - 1 / 2) / (N : ℝ)))]
      nlinarith
    calc 4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2
        = 4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 *
            ∑ v : Fin N, qftProb N ψ (((v : ℝ) - 1 / 2) / (N : ℝ)) := by
          rw [qftProb_parseval (by omega : 0 < N) ψ (1 / 2), hψ, mul_one]
      _ = ∑ v : Fin N,
            4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 * qftProb N ψ (((v : ℝ) - 1 / 2) / (N : ℝ)) :=
          Finset.mul_sum _ _ _
      _ ≤ phaseError N ψ (1 / 2) := Finset.sum_le_sum (fun v _ => hterm_ge v)

end WirtingerOptimality

end ShorWindowed
