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
import ShorWindowed.SineKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Exact Finite-Telescoping Moments, Cubic Tail Bounds, and Top-`w`-Bit Sine Factorization

Machine-checked proofs of Theorems 3 and 4:
- Theorem 3 (`midSine_exact_moments_and_tail_proof`): normalization over `centeredRange N δ`,
  exact telescoping cubic tail bound `≤ 1/(3π²(B+1/2)³)`, sharp finite-telescoping second-moment
  bound `≤ 1/4` (with exact equality at `δ = 1/2`), and the elementary truncated fourth-moment
  bound `≤ 5/48 + 7/(6π²) + 9(B-1)/(8π²)`.
- Theorem 4 (`topSine_factorization_and_tail_bound_proof`): exact product factorization
  `K^top_{L,Q}(θ) = K_{sin,L}(Qθ) · K_{unif,Q}(θ)` and unconditional central + alias-band
  tail bound `≤ 1/(3π²(B+1/2)³) + (5/2) sin²(π/(2L))`.
-/

namespace ShorWindowed

section CenteredRangeHelpers

public lemma mem_centeredRange_iff {N : ℕ} (δ : ℝ) (u : ℤ) :
    u ∈ centeredRange N δ ↔ -((N : ℝ) / 2) < (u : ℝ) - δ ∧ (u : ℝ) - δ ≤ (N : ℝ) / 2 := by
  simp only [centeredRange, Finset.mem_Ico]
  constructor
  · rintro ⟨hlo, hhi⟩
    have h1 : δ - (N : ℝ) / 2 < ((⌊δ - (N : ℝ) / 2⌋ + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one _
    have h2 : ((⌊δ - (N : ℝ) / 2⌋ : ℤ) : ℝ) ≤ δ - (N : ℝ) / 2 := Int.floor_le _
    have hlo' : ((⌊δ - (N : ℝ) / 2⌋ + 1 : ℤ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hlo
    have hhi_z : u ≤ ⌊δ - (N : ℝ) / 2⌋ + (N : ℤ) := by omega
    have hhi' : (u : ℝ) ≤ ((⌊δ - (N : ℝ) / 2⌋ : ℤ) : ℝ) + (N : ℝ) := by exact_mod_cast hhi_z
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    have h1 : ⌊δ - (N : ℝ) / 2⌋ < u := by rw [Int.floor_lt]; linarith
    have h2 : u - (N : ℤ) ≤ ⌊δ - (N : ℝ) / 2⌋ := by rw [Int.le_floor]; push_cast; linarith
    omega

public lemma mem_centeredRange_bounds {N : ℕ} (δ : ℝ) {u : ℤ}
    (hu : u ∈ centeredRange N δ) :
    -((N : ℝ) / 2) < (u : ℝ) - δ ∧ (u : ℝ) - δ ≤ (N : ℝ) / 2 :=
  (mem_centeredRange_iff δ u).mp hu

public lemma sum_centeredRange_eq_sum_fin {N : ℕ} (hN : 1 ≤ N) (δ : ℝ) (f : ℝ → ℝ)
    (hper : ∀ θ : ℝ, ∀ m : ℤ, f (θ + (m : ℝ)) = f θ) :
    ∑ u ∈ centeredRange N δ, f (((u : ℝ) - δ) / (N : ℝ)) =
      ∑ v : Fin N, f (((v : ℝ) - δ) / (N : ℝ)) := by
  have hNpos : 0 < N := by omega
  have hNz : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hNpos
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hNpos)
  set u0 : ℤ := ⌊δ - (N : ℝ) / 2⌋ + 1
  refine Finset.sum_nbij (fun u => (⟨(u % (N : ℤ)).toNat, by
      have hnn := Int.emod_nonneg u (ne_of_gt hNz)
      have hlt := Int.emod_lt_of_pos u hNz
      omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u₁ hu₁ u₂ hu₂ heq
    have hmod_eq : u₁ % (N : ℤ) = u₂ % (N : ℤ) := by
      have hv := congrArg Fin.val heq
      dsimp only at hv
      have hnn1 := Int.emod_nonneg u₁ (ne_of_gt hNz)
      have hnn2 := Int.emod_nonneg u₂ (ne_of_gt hNz)
      have h1 : ((u₁ % (N : ℤ)).toNat : ℤ) = u₁ % (N : ℤ) := Int.toNat_of_nonneg hnn1
      have h2 : ((u₂ % (N : ℤ)).toNat : ℤ) = u₂ % (N : ℤ) := Int.toNat_of_nonneg hnn2
      omega
    have hu1' : u0 ≤ u₁ ∧ u₁ < u0 + (N : ℤ) := Finset.mem_Ico.mp hu₁
    have hu2' : u0 ≤ u₂ ∧ u₂ < u0 + (N : ℤ) := Finset.mem_Ico.mp hu₂
    have hdiv : (N : ℤ) ∣ (u₁ - u₂) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
    rcases hdiv with ⟨q, hq⟩
    have hq0 : q = 0 := by nlinarith [hu1'.1, hu1'.2, hu2'.1, hu2'.2]
    subst hq0; linarith
  · intro v _
    set r := ((v.val : ℤ) - u0) % (N : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hNz)
    have hr_lt : r < (N : ℤ) := Int.emod_lt_of_pos _ hNz
    refine ⟨u0 + r, ?_, ?_⟩
    · exact Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩
    · apply Fin.ext
      dsimp only
      have hmod : (u0 + r) % (N : ℤ) = (v.val : ℤ) := by
        calc (u0 + r) % (N : ℤ) = (u0 + ((v.val : ℤ) - u0)) % (N : ℤ) := by
              rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
          _ = (v.val : ℤ) % (N : ℤ) := by ring_nf
          _ = (v.val : ℤ) := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast v.isLt)
      rw [hmod]
      exact Int.toNat_natCast v.val
  · intro u _
    have hnn := Int.emod_nonneg u (ne_of_gt hNz)
    have hdm : ((u % (N : ℤ)).toNat : ℤ) = u % (N : ℤ) := Int.toNat_of_nonneg hnn
    have hdecomp : (u : ℝ) = (((u % (N : ℤ)).toNat : ℕ) : ℝ) + (N : ℝ) * ((u / (N : ℤ) : ℤ) : ℝ) := by
      have hz : u = (u % (N : ℤ)) + (N : ℤ) * (u / (N : ℤ)) := by
        linarith [Int.emod_add_mul_ediv u (N : ℤ)]
      have hz' : u = ((u % (N : ℤ)).toNat : ℤ) + (N : ℤ) * (u / (N : ℤ)) := by rwa [hdm]
      exact_mod_cast hz'
    have harg : ((u : ℝ) - δ) / (N : ℝ) =
        ((((u % (N : ℤ)).toNat : ℕ) : ℝ) - δ) / (N : ℝ) + ((u / (N : ℤ) : ℤ) : ℝ) := by
      rw [hdecomp]; field_simp [hNr]; ring
    dsimp only
    rw [harg, hper]

end CenteredRangeHelpers

section CosineAndTelescoping

private lemma neg_one_zpow_sq (u : ℤ) : ((-1 : ℝ) ^ u) ^ 2 = 1 := by
  rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), show u + u = 2 * u by ring, zpow_mul]
  norm_num

private lemma cos_sq_int_sub (u : ℤ) (δ : ℝ) :
    Real.cos (Real.pi * ((u : ℝ) - δ)) ^ 2 = Real.cos (Real.pi * δ) ^ 2 := by
  have h1 : Real.pi * ((u : ℝ) - δ) = -(Real.pi * δ) + (u : ℝ) * Real.pi := by ring
  rw [h1, Real.cos_add_int_mul_pi, mul_pow, neg_one_zpow_sq, Real.cos_neg, one_mul]

private lemma sin_sq_add_int_pi (x : ℝ) (q : ℤ) :
    Real.sin (x + (q : ℝ) * Real.pi) ^ 2 = Real.sin x ^ 2 := by
  rw [Real.sin_add_int_mul_pi, mul_pow, neg_one_zpow_sq, one_mul]

/-- Elementary inequality `cos(π δ) ≤ 1 - 4 δ²` for all `δ ∈ [0, 1/2]`. -/
private lemma cos_pi_mul_le_one_sub_four_sq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    Real.cos (Real.pi * δ) ≤ 1 - 4 * δ ^ 2 := by
  let f : ℝ → ℝ := fun t => 1 - 4 * t ^ 2 - Real.cos (Real.pi * t)
  let f' : ℝ → ℝ := fun t => -8 * t + Real.pi * Real.sin (Real.pi * t)
  let f'' : ℝ → ℝ := fun t => -8 + Real.pi ^ 2 * Real.cos (Real.pi * t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => 1 - 4 * x ^ 2) (-8 * t) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert (hasDerivAt_const t (1 : ℝ)).sub (hp.const_mul (4 : ℝ)) using 1; ring
    have hm : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h2 : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x)) (-Real.sin (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_cos (Real.pi * t)).comp t hm
    convert h1.sub h2 using 1
    simp only [f']; ring
  have hf'_deriv : ∀ t : ℝ, HasDerivAt f' (f'' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -8 * x) (-8) t := by
      simpa using (hasDerivAt_id t).const_mul (-8 : ℝ)
    have hm : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h2 : HasDerivAt (fun x : ℝ => Real.pi * Real.sin (Real.pi * x))
        (Real.pi * (Real.cos (Real.pi * t) * Real.pi)) t :=
      ((Real.hasDerivAt_sin (Real.pi * t)).comp t hm).const_mul Real.pi
    convert h1.add h2 using 1
    simp only [f'']; ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (8 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hrat_nn : 0 ≤ 8 / Real.pi ^ 2 := by positivity
  have hrat_mem : 8 / Real.pi ^ 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    exact ⟨by linarith, (div_le_one (by positivity)).mpr (le_of_lt hpi2)⟩
  set t0 : ℝ := Real.arccos (8 / Real.pi ^ 2) / Real.pi
  have ht0_pos : 0 ≤ t0 := by
    have := Real.arccos_nonneg (8 / Real.pi ^ 2); positivity
  have ht0_le : t0 ≤ 1 / 2 := by
    have hlt : Real.arccos (8 / Real.pi ^ 2) ≤ Real.pi / 2 := by
      rw [Real.arccos_le_pi_div_two]; exact hrat_nn
    simp only [t0]; rw [div_le_iff₀ Real.pi_pos]; linarith
  have hcos_t0 : Real.cos (Real.pi * t0) = 8 / Real.pi ^ 2 := by
    have harg : Real.pi * t0 = Real.arccos (8 / Real.pi ^ 2) := by
      simp only [t0]; field_simp [Real.pi_ne_zero]
    rw [harg, Real.cos_arccos hrat_mem.1 hrat_mem.2]
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_half : f (1 / 2) = 0 := by
    simp only [f]
    have harg : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two]; ring
  have hf'_zero : f' 0 = 0 := by simp [f']
  have hf'_mono_left : MonotoneOn f' (Set.Icc 0 t0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
    · exact fun t _ => (hf'_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf'_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf'_deriv t).deriv]
      have hcos_ge : Real.cos (Real.pi * t0) ≤ Real.cos (Real.pi * t) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt ht.1))
          (by nlinarith [Real.pi_pos, ht0_le]) (by nlinarith [Real.pi_pos, ht.2])
      rw [hcos_t0] at hcos_ge
      simp only [f'']
      have hmul := mul_le_mul_of_nonneg_left hcos_ge (show 0 ≤ Real.pi ^ 2 by positivity)
      have hcancel : Real.pi ^ 2 * (8 / Real.pi ^ 2) = 8 := by field_simp [Real.pi_ne_zero]
      linarith
  have hf_mono_left : MonotoneOn f (Set.Icc 0 t0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
    · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf_deriv t).deriv, ← hf'_zero]
      exact hf'_mono_left ⟨le_rfl, ht0_pos⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (le_of_lt ht.1)
  have hf_t0_nn : 0 ≤ f t0 := by
    rw [← hf_zero]
    exact hf_mono_left ⟨le_rfl, ht0_pos⟩ ⟨ht0_pos, le_rfl⟩ ht0_pos
  have hf'_anti_right : AntitoneOn f' (Set.Icc t0 (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t0 (1 / 2))
    · exact fun t _ => (hf'_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf'_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf'_deriv t).deriv]
      have hcos_le : Real.cos (Real.pi * t) ≤ Real.cos (Real.pi * t0) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (le_of_lt Real.pi_pos) ht0_pos)
          (by nlinarith [Real.pi_pos, ht.2]) (by nlinarith [Real.pi_pos, ht.1])
      rw [hcos_t0] at hcos_le
      simp only [f'']
      have hmul := mul_le_mul_of_nonneg_left hcos_le (show 0 ≤ Real.pi ^ 2 by positivity)
      have hcancel : Real.pi ^ 2 * (8 / Real.pi ^ 2) = 8 := by field_simp [Real.pi_ne_zero]
      linarith
  suffices hfn : 0 ≤ f δ by simp only [f] at hfn; linarith
  by_cases hle : δ ≤ t0
  · rw [← hf_zero]
    exact hf_mono_left ⟨le_rfl, ht0_pos⟩ ⟨hδ0, hle⟩ hδ0
  · push Not at hle
    by_cases hlt : δ < 1 / 2
    · by_contra hneg
      push Not at hneg
      have hmvt1 := exists_hasDerivAt_eq_slope f f' hle
        (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => hf_deriv t)
      rcases hmvt1 with ⟨c₁, hc₁_mem, hc₁_eq⟩
      have hf'_c1_neg : f' c₁ < 0 := by
        rw [hc₁_eq]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      have hmvt2 := exists_hasDerivAt_eq_slope f f' hlt
        (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => hf_deriv t)
      rcases hmvt2 with ⟨c₂, hc₂_mem, hc₂_eq⟩
      have hf'_c2_pos : 0 < f' c₂ := by
        rw [hc₂_eq, hf_half]
        exact div_pos (by linarith) (by linarith)
      have hanti := hf'_anti_right
        ⟨le_of_lt hc₁_mem.1, by linarith [hc₁_mem.2]⟩
        ⟨by linarith [hc₂_mem.1], le_of_lt hc₂_mem.2⟩
        (by linarith [hc₁_mem.2, hc₂_mem.1])
      linarith
    · have hdeq : δ = 1 / 2 := by linarith
      rw [hdeq, hf_half]

/-- For every `A ≥ 3/2` and `|δ| ≤ 1/2`, the symmetric cubic tail factor is maximized at `δ = 0`. -/
private lemma cos_sq_cubic_tail_le {A δ : ℝ} (hA : 3 / 2 ≤ A) (hδ : |δ| ≤ 1 / 2) :
    Real.cos (Real.pi * δ) ^ 2 * (1 / (A - δ) ^ 3 + 1 / (A + δ) ^ 3) ≤ 2 / A ^ 3 := by
  suffices hpos : ∀ d : ℝ, 0 ≤ d → d ≤ 1 / 2 →
      Real.cos (Real.pi * d) ^ 2 * (1 / (A - d) ^ 3 + 1 / (A + d) ^ 3) ≤ 2 / A ^ 3 by
    rcases le_total 0 δ with h | h
    · rw [abs_of_nonneg h] at hδ; exact hpos δ h hδ
    · rw [abs_of_nonpos h] at hδ
      have h1 := hpos (-δ) (by linarith) hδ
      have hrew : Real.cos (Real.pi * -δ) ^ 2 * (1 / (A - -δ) ^ 3 + 1 / (A + -δ) ^ 3) =
          Real.cos (Real.pi * δ) ^ 2 * (1 / (A - δ) ^ 3 + 1 / (A + δ) ^ 3) := by
        rw [mul_neg, Real.cos_neg]; ring
      rwa [hrew] at h1
  intro d hd0 hd1
  have hAm_pos : 0 < A - d := by linarith
  have hAp_pos : 0 < A + d := by linarith
  have hA_pos : 0 < A := by linarith
  set t : ℝ := d / A
  have ht_nn : 0 ≤ t := div_nonneg hd0 (le_of_lt hA_pos)
  have ht_le : t ≤ (2 / 3) * d := by
    simp only [t]; rw [div_le_iff₀ hA_pos]; nlinarith
  set s : ℝ := d ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg d
  have hs_le : s ≤ 1 / 4 := by nlinarith
  have ht2_le : t ^ 2 ≤ (4 / 9) * s := by
    have : t ^ 2 ≤ ((2 / 3) * d) ^ 2 := by nlinarith
    linarith [show ((2 / 3) * d) ^ 2 = (4 / 9) * s by simp only [s]; ring]
  have hcos_nn : 0 ≤ Real.cos (Real.pi * d) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_le : Real.cos (Real.pi * d) ≤ 1 - 4 * s := by
    simpa [s] using cos_pi_mul_le_one_sub_four_sq hd0 hd1
  have hcos2_le : Real.cos (Real.pi * d) ^ 2 ≤ (1 - 4 * s) ^ 2 := by nlinarith
  have hsum_id : 1 / (A - d) ^ 3 + 1 / (A + d) ^ 3 =
      (2 / A ^ 3) * ((1 + 3 * t ^ 2) / (1 - t ^ 2) ^ 3) := by
    have ht_lt1 : t ^ 2 < 1 := by nlinarith
    have h1t : 1 - t ^ 2 ≠ 0 := by linarith
    have hA2d2 : A ^ 2 - d ^ 2 ≠ 0 := by nlinarith
    simp only [t] at h1t ⊢
    field_simp [ne_of_gt hAm_pos, ne_of_gt hAp_pos, ne_of_gt hA_pos, h1t, hA2d2]
    ring
  rw [hsum_id]
  have h1t_pos : 0 < 1 - t ^ 2 := by nlinarith
  have h1s_pos : 0 < 1 - (4 / 9) * s := by nlinarith
  have hrat_mono : (1 + 3 * t ^ 2) / (1 - t ^ 2) ^ 3 ≤ (1 + (4 / 3) * s) / (1 - (4 / 9) * s) ^ 3 := by
    rw [div_le_div_iff₀ (pow_pos h1t_pos 3) (pow_pos h1s_pos 3)]
    have hnum : 1 + 3 * t ^ 2 ≤ 1 + (4 / 3) * s := by linarith
    have hden : (1 - (4 / 9) * s) ^ 3 ≤ (1 - t ^ 2) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt h1s_pos) (by linarith) 3
    exact mul_le_mul hnum hden (pow_nonneg (le_of_lt h1s_pos) 3) (by positivity)
  have hpoly : (1 - 4 * s) ^ 2 * (1 + (4 / 3) * s) ≤ (1 - (4 / 9) * s) ^ 3 := by
    have hdiff : (1 - (4 / 9) * s) ^ 3 - (1 - 4 * s) ^ 2 * (1 + (4 / 3) * s) =
        s * (16 / 3 - 128 / 27 * s - 15616 / 729 * s ^ 2) := by ring
    have hbr : 0 ≤ 16 / 3 - 128 / 27 * s - 15616 / 729 * s ^ 2 := by nlinarith
    nlinarith
  have hprod_le1 : Real.cos (Real.pi * d) ^ 2 * ((1 + 3 * t ^ 2) / (1 - t ^ 2) ^ 3) ≤ 1 := by
    calc Real.cos (Real.pi * d) ^ 2 * ((1 + 3 * t ^ 2) / (1 - t ^ 2) ^ 3)
        ≤ (1 - 4 * s) ^ 2 * ((1 + (4 / 3) * s) / (1 - (4 / 9) * s) ^ 3) := by
          apply mul_le_mul hcos2_le hrat_mono (by positivity) (sq_nonneg _)
      _ = ((1 - 4 * s) ^ 2 * (1 + (4 / 3) * s)) / (1 - (4 / 9) * s) ^ 3 := by ring
      _ ≤ 1 := (div_le_one (pow_pos h1s_pos 3)).mpr hpoly
  have hscaled := mul_le_mul_of_nonneg_left hprod_le1 (show 0 ≤ 2 / A ^ 3 by positivity)
  linarith

/-- Pointwise telescoping step for the cubic tail: `1/(x² - 1/4)² ≤ (1/3)(1/(x-1/2)³ - 1/(x+1/2)³)`. -/
private lemma quartic_le_cubic_diff {x : ℝ} (hx : 1 / 2 < x) :
    1 / (x ^ 2 - 1 / 4) ^ 2 ≤ (1 / 3) * (1 / (x - 1 / 2) ^ 3 - 1 / (x + 1 / 2) ^ 3) := by
  have hm : 0 < x - 1 / 2 := by linarith
  have hp : 0 < x + 1 / 2 := by linarith
  have hsq : 0 < x ^ 2 - 1 / 4 := by nlinarith
  have hfac : x ^ 2 - 1 / 4 = (x - 1 / 2) * (x + 1 / 2) := by ring
  have hrhs : (1 / 3) * (1 / (x - 1 / 2) ^ 3 - 1 / (x + 1 / 2) ^ 3) =
      (3 * x ^ 2 + 1 / 4) / (3 * (x ^ 2 - 1 / 4) ^ 3) := by
    have hm3 : (x - 1 / 2) ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hm)
    have hp3 : (x + 1 / 2) ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hp)
    rw [div_sub_div _ _ hm3 hp3, ← mul_pow, ← hfac, div_mul_div_comm]
    congr 1; ring
  rw [hrhs, div_le_div_iff₀ (pow_pos hsq 2) (by positivity)]
  nlinarith [pow_pos hsq 2]

/-- Finite telescoping sum for the quartic tail over `k ∈ [B+1, B+1+M)`. -/
private lemma sum_quartic_telescoping (B M : ℕ) (hB : 1 ≤ B) {α : ℝ} (hα : |α| ≤ 1 / 2) :
    ∑ k ∈ Finset.Ico (B + 1) (B + 1 + M), 1 / (((k : ℝ) - α) ^ 2 - 1 / 4) ^ 2 ≤
      1 / (3 * ((B : ℝ) + 1 / 2 - α) ^ 3) := by
  have htele : ∀ m : ℕ,
      ∑ k ∈ Finset.Ico (B + 1) (B + 1 + m), 1 / (((k : ℝ) - α) ^ 2 - 1 / 4) ^ 2 ≤
      (1 / 3) * (1 / ((B : ℝ) + 1 / 2 - α) ^ 3 - 1 / ((B : ℝ) + (m : ℝ) + 1 / 2 - α) ^ 3) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show B + 1 + (m + 1) = (B + 1 + m) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : B + 1 ≤ B + 1 + m)]
      have hα_le : α ≤ 1 / 2 := (abs_le.mp hα).2
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have hx : 1 / 2 < ((B + 1 + m : ℕ) : ℝ) - α := by push_cast; linarith
      have hstep := quartic_le_cubic_diff hx
      have heq1 : ((B + 1 + m : ℕ) : ℝ) - α - 1 / 2 = (B : ℝ) + (m : ℝ) + 1 / 2 - α := by
        push_cast; ring
      have heq2 : ((B + 1 + m : ℕ) : ℝ) - α + 1 / 2 = (B : ℝ) + ((m + 1 : ℕ) : ℝ) + 1 / 2 - α := by
        push_cast; ring
      rw [heq1, heq2] at hstep
      linarith
  have h1 := htele M
  have hα_le : α ≤ 1 / 2 := (abs_le.mp hα).2
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hpos : 0 < (B : ℝ) + (M : ℝ) + 1 / 2 - α := by linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
  have htail_nn : 0 ≤ 1 / ((B : ℝ) + (M : ℝ) + 1 / 2 - α) ^ 3 := by positivity
  have heq : (1 / 3) * (1 / ((B : ℝ) + 1 / 2 - α) ^ 3) =
      1 / (3 * ((B : ℝ) + 1 / 2 - α) ^ 3) := by field_simp
  linarith

/-- Finite telescoping sum for the second-moment reciprocal `1/((k-α)² - 1/4)` over `k ∈ [1, 1+M)`. -/
private lemma sum_inv_sq_telescoping (M : ℕ) {α : ℝ} (hα : α < 1 / 2) :
    ∑ k ∈ Finset.Ico 1 (1 + M), 1 / (((k : ℝ) - α) ^ 2 - 1 / 4) ≤ 1 / (1 / 2 - α) := by
  have htele : ∀ m : ℕ,
      ∑ k ∈ Finset.Ico 1 (1 + m), 1 / (((k : ℝ) - α) ^ 2 - 1 / 4) =
      1 / (1 / 2 - α) - 1 / ((m : ℝ) + 1 / 2 - α) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 1 + m), ih]
      set y : ℝ := (m : ℝ) + 1 / 2 - α
      have hy1 : 0 < y := by simp only [y]; linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
      have hy2 : 0 < y + 1 := by linarith
      have hfac : (((1 + m : ℕ) : ℝ) - α) ^ 2 - 1 / 4 = y * (y + 1) := by
        simp only [y]; push_cast; ring
      have hstep : 1 / (y * (y + 1)) = 1 / y - 1 / (y + 1) := by
        have hy1' := ne_of_gt hy1; have hy2' := ne_of_gt hy2; field_simp [hy1', hy2']; ring
      have hy_succ : ((m + 1 : ℕ) : ℝ) + 1 / 2 - α = y + 1 := by
        simp only [y]; push_cast; ring
      rw [hfac, hstep, hy_succ]
      ring
  rw [htele M]
  have hnn : 0 ≤ 1 / ((M : ℝ) + 1 / 2 - α) := by
    have : 0 < (M : ℝ) + 1 / 2 - α := by linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
    positivity
  linarith

end CosineAndTelescoping

section Theorem3Proof

public lemma midSine_tail_cubic_bound {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : |δ| ≤ 1 / 2)
    {B : ℕ} (hB : 1 ≤ B) :
    ∑ u ∈ (centeredRange N δ).filter (fun u => (B : ℤ) < |u|),
      midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤
      1 / (3 * Real.pi ^ 2 * ((B : ℝ) + 1 / 2) ^ 3) := by
  set S := (centeredRange N δ).filter (fun u => (B : ℤ) < |u|)
  set Spos := S.filter (fun u : ℤ => 0 < u)
  set Sneg := S.filter (fun u : ℤ => ¬ (0 < u))
  have hsplit : ∑ u ∈ S, midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) =
      (∑ u ∈ Spos, midSineKernel N (((u : ℝ) - δ) / (N : ℝ))) +
      (∑ u ∈ Sneg, midSineKernel N (((u : ℝ) - δ) / (N : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not S (fun u : ℤ => 0 < u) _).symm
  rw [hsplit]
  have hpos_bd :
      ∑ u ∈ Spos, midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤
      Real.cos (Real.pi * δ) ^ 2 / (6 * Real.pi ^ 2) * (1 / ((B : ℝ) + 1 / 2 - δ) ^ 3) := by
    have hsub : Spos.image Int.toNat ⊆ Finset.Ico (B + 1) (B + 1 + N) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
      simp only [Spos, S, Finset.mem_filter] at hu
      have hb := mem_centeredRange_bounds δ hu.1.1
      have hδ_le : δ ≤ 1 / 2 := (abs_le.mp hδ).2
      have hu_gt : (B : ℤ) < u := by
        have hgt := hu.1.2; rwa [abs_of_pos hu.2] at hgt
      have hu_le_z : u ≤ (N : ℤ) := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have h1 : (u : ℝ) < ((N + 1 : ℤ) : ℝ) := by push_cast; linarith [hb.2]
        have h2 : u < (N : ℤ) + 1 := by exact_mod_cast h1
        omega
      simp only [Finset.mem_Ico]
      omega
    have hsum_nat :
        ∑ u ∈ Spos, midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤
        ∑ k ∈ Spos.image Int.toNat,
          Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((k : ℝ) - δ) ^ 2 - 1 / 4) ^ 2) := by
      calc ∑ u ∈ Spos, midSineKernel N (((u : ℝ) - δ) / (N : ℝ))
          ≤ ∑ u ∈ Spos,
              Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((u : ℝ) - δ) ^ 2 - 1 / 4) ^ 2) := by
            apply Finset.sum_le_sum; intro u hu
            simp only [Spos, S, Finset.mem_filter] at hu
            have hb := mem_centeredRange_bounds δ hu.1.1
            have hu_gt : (B : ℤ) < u := by
              have hgt := hu.1.2; rwa [abs_of_pos hu.2] at hgt
            have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
            have hu_ge : (B : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast (show (B : ℤ) + 1 ≤ u by omega)
            have hδ_le : δ ≤ 1 / 2 := (abs_le.mp hδ).2
            have hu1 : 1 / 2 < |(u : ℝ) - δ| := by rw [abs_of_pos (by linarith)]; linarith
            have hu2 : |(u : ℝ) - δ| ≤ (N : ℝ) / 2 := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
            have hq := midSineKernel_quartic_ub hN hu1 hu2
            rw [cos_sq_int_sub] at hq
            have hrew : Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2 * (((u : ℝ) - δ) ^ 2 - 1 / 4) ^ 2) =
                Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((u : ℝ) - δ) ^ 2 - 1 / 4) ^ 2) := by
              rw [div_mul_div_comm, mul_one]
            linarith
        _ = ∑ k ∈ Spos.image Int.toNat,
              Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((k : ℝ) - δ) ^ 2 - 1 / 4) ^ 2) := by
            refine Finset.sum_nbij Int.toNat ?_ ?_ ?_ ?_
            · intro u hu; exact Finset.mem_image_of_mem _ hu
            · intro u₁ hu₁ u₂ hu₂ heq
              have h1 : 0 < u₁ := (Finset.mem_filter.mp hu₁).2
              have h2 : 0 < u₂ := (Finset.mem_filter.mp hu₂).2
              omega
            · intro k hk
              rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
              exact ⟨u, hu, rfl⟩
            · intro u hu
              have h1 : 0 ≤ u := le_of_lt (Finset.mem_filter.mp hu).2
              have hc : ((u.toNat : ℕ) : ℝ) = (u : ℝ) := by
                have : (u.toNat : ℤ) = u := Int.toNat_of_nonneg h1
                exact_mod_cast this
              rw [hc]
    calc ∑ u ∈ Spos, midSineKernel N (((u : ℝ) - δ) / (N : ℝ))
        ≤ ∑ k ∈ Finset.Ico (B + 1) (B + 1 + N),
            Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((k : ℝ) - δ) ^ 2 - 1 / 4) ^ 2) :=
          hsum_nat.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      _ = Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) *
            ∑ k ∈ Finset.Ico (B + 1) (B + 1 + N), 1 / (((k : ℝ) - δ) ^ 2 - 1 / 4) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (3 * ((B : ℝ) + 1 / 2 - δ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (sum_quartic_telescoping B N hB hδ) (by positivity)
      _ = Real.cos (Real.pi * δ) ^ 2 / (6 * Real.pi ^ 2) * (1 / ((B : ℝ) + 1 / 2 - δ) ^ 3) := by
          rw [div_mul_div_comm, div_mul_div_comm]; ring_nf
  have hneg_bd :
      ∑ u ∈ Sneg, midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤
      Real.cos (Real.pi * δ) ^ 2 / (6 * Real.pi ^ 2) * (1 / ((B : ℝ) + 1 / 2 + δ) ^ 3) := by
    have hsub : Sneg.image (fun u => (-u).toNat) ⊆ Finset.Ico (B + 1) (B + 1 + N) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
      simp only [Sneg, S, Finset.mem_filter] at hu
      have hb := mem_centeredRange_bounds δ hu.1.1
      have hδ_ge : -(1 / 2 : ℝ) ≤ δ := (abs_le.mp hδ).1
      have hu_np : u ≤ 0 := not_lt.mp hu.2
      have hu_lt : (B : ℤ) < -u := by
        have hgt := hu.1.2; rwa [abs_of_nonpos hu_np] at hgt
      have hmu_le_z : -u ≤ (N : ℤ) := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have h1 : ((-u : ℤ) : ℝ) < ((N + 1 : ℤ) : ℝ) := by push_cast; linarith [hb.1]
        have h2 : -u < (N : ℤ) + 1 := by exact_mod_cast h1
        omega
      simp only [Finset.mem_Ico]
      omega
    have hsum_nat :
        ∑ u ∈ Sneg, midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤
        ∑ k ∈ Sneg.image (fun u => (-u).toNat),
          Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((k : ℝ) - (-δ)) ^ 2 - 1 / 4) ^ 2) := by
      calc ∑ u ∈ Sneg, midSineKernel N (((u : ℝ) - δ) / (N : ℝ))
          ≤ ∑ u ∈ Sneg,
              Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) *
                (1 / ((((-u : ℤ) : ℝ) - (-δ)) ^ 2 - 1 / 4) ^ 2) := by
            apply Finset.sum_le_sum; intro u hu
            simp only [Sneg, S, Finset.mem_filter] at hu
            have hb := mem_centeredRange_bounds δ hu.1.1
            have hu_np : u ≤ 0 := not_lt.mp hu.2
            have hu_lt : (B : ℤ) < -u := by
              have hgt := hu.1.2; rwa [abs_of_nonpos hu_np] at hgt
            have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
            have hmu_ge : (B : ℝ) + 1 ≤ ((-u : ℤ) : ℝ) := by
              exact_mod_cast (show (B : ℤ) + 1 ≤ -u by omega)
            have hδ_ge : -(1 / 2 : ℝ) ≤ δ := (abs_le.mp hδ).1
            have hu1 : 1 / 2 < |(u : ℝ) - δ| := by
              have hneg : (u : ℝ) - δ < 0 := by push_cast at hmu_ge; linarith
              rw [abs_of_neg hneg]; push_cast at hmu_ge; linarith
            have hu2 : |(u : ℝ) - δ| ≤ (N : ℝ) / 2 := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
            have hq := midSineKernel_quartic_ub hN hu1 hu2
            rw [cos_sq_int_sub] at hq
            have hsq_eq : ((u : ℝ) - δ) ^ 2 = (((-u : ℤ) : ℝ) - (-δ)) ^ 2 := by push_cast; ring
            rw [hsq_eq] at hq
            have hrew : Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2 * ((((-u : ℤ) : ℝ) - (-δ)) ^ 2 - 1 / 4) ^ 2) =
                Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) *
                  (1 / ((((-u : ℤ) : ℝ) - (-δ)) ^ 2 - 1 / 4) ^ 2) := by
              rw [div_mul_div_comm, mul_one]
            linarith
        _ = ∑ k ∈ Sneg.image (fun u => (-u).toNat),
              Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) *
                (1 / (((k : ℝ) - (-δ)) ^ 2 - 1 / 4) ^ 2) := by
            refine Finset.sum_nbij (fun u => (-u).toNat) ?_ ?_ ?_ ?_
            · intro u hu; exact Finset.mem_image_of_mem _ hu
            · intro u₁ hu₁ u₂ hu₂ heq
              have h1 : 0 ≤ -u₁ := by have := not_lt.mp (Finset.mem_filter.mp hu₁).2; omega
              have h2 : 0 ≤ -u₂ := by have := not_lt.mp (Finset.mem_filter.mp hu₂).2; omega
              have hc1 : ((-u₁).toNat : ℤ) = -u₁ := Int.toNat_of_nonneg h1
              have hc2 : ((-u₂).toNat : ℤ) = -u₂ := Int.toNat_of_nonneg h2
              have heqz : ((-u₁).toNat : ℤ) = ((-u₂).toNat : ℤ) := by exact_mod_cast heq
              omega
            · intro k hk
              rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
              exact ⟨u, hu, rfl⟩
            · intro u hu
              have h1 : 0 ≤ -u := by have := not_lt.mp (Finset.mem_filter.mp hu).2; omega
              have hc : (((-u).toNat : ℕ) : ℝ) = ((-u : ℤ) : ℝ) := by
                have : ((-u).toNat : ℤ) = -u := Int.toNat_of_nonneg h1
                exact_mod_cast this
              rw [hc]
    have hδ_neg : |-δ| ≤ 1 / 2 := by rwa [abs_neg]
    calc ∑ u ∈ Sneg, midSineKernel N (((u : ℝ) - δ) / (N : ℝ))
        ≤ ∑ k ∈ Finset.Ico (B + 1) (B + 1 + N),
            Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((k : ℝ) - (-δ)) ^ 2 - 1 / 4) ^ 2) :=
          hsum_nat.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      _ = Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) *
            ∑ k ∈ Finset.Ico (B + 1) (B + 1 + N), 1 / (((k : ℝ) - (-δ)) ^ 2 - 1 / 4) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (3 * ((B : ℝ) + 1 / 2 - (-δ)) ^ 3)) :=
          mul_le_mul_of_nonneg_left (sum_quartic_telescoping B N hB hδ_neg) (by positivity)
      _ = Real.cos (Real.pi * δ) ^ 2 / (6 * Real.pi ^ 2) * (1 / ((B : ℝ) + 1 / 2 + δ) ^ 3) := by
          rw [div_mul_div_comm, div_mul_div_comm]; ring_nf
  have hB32 : (3 / 2 : ℝ) ≤ (B : ℝ) + 1 / 2 := by
    have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  have hmax := cos_sq_cubic_tail_le hB32 hδ
  have hcomb :
      Real.cos (Real.pi * δ) ^ 2 / (6 * Real.pi ^ 2) * (1 / ((B : ℝ) + 1 / 2 - δ) ^ 3) +
      Real.cos (Real.pi * δ) ^ 2 / (6 * Real.pi ^ 2) * (1 / ((B : ℝ) + 1 / 2 + δ) ^ 3) =
      (1 / (6 * Real.pi ^ 2)) *
        (Real.cos (Real.pi * δ) ^ 2 * (1 / (((B : ℝ) + 1 / 2) - δ) ^ 3 + 1 / (((B : ℝ) + 1 / 2) + δ) ^ 3)) := by
    ring
  calc (∑ u ∈ Spos, midSineKernel N (((u : ℝ) - δ) / (N : ℝ))) +
        (∑ u ∈ Sneg, midSineKernel N (((u : ℝ) - δ) / (N : ℝ)))
      ≤ Real.cos (Real.pi * δ) ^ 2 / (6 * Real.pi ^ 2) * (1 / ((B : ℝ) + 1 / 2 - δ) ^ 3) +
        Real.cos (Real.pi * δ) ^ 2 / (6 * Real.pi ^ 2) * (1 / ((B : ℝ) + 1 / 2 + δ) ^ 3) :=
        add_le_add hpos_bd hneg_bd
    _ = (1 / (6 * Real.pi ^ 2)) *
          (Real.cos (Real.pi * δ) ^ 2 * (1 / (((B : ℝ) + 1 / 2) - δ) ^ 3 + 1 / (((B : ℝ) + 1 / 2) + δ) ^ 3)) :=
        hcomb
    _ ≤ (1 / (6 * Real.pi ^ 2)) * (2 / ((B : ℝ) + 1 / 2) ^ 3) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = 1 / (3 * Real.pi ^ 2 * ((B : ℝ) + 1 / 2) ^ 3) := by
        rw [div_mul_div_comm]; field_simp; ring

public lemma midSine_sum_one {N : ℕ} (hN : 2 ≤ N) (δ : ℝ) :
    ∑ u ∈ centeredRange N δ, midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) = 1 := by
  rw [sum_centeredRange_eq_sum_fin (by omega : 1 ≤ N) δ (midSineKernel N) (midSineKernel_periodic N)]
  unfold midSineKernel
  rw [qftProb_parseval (by omega : 0 < N)]
  simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact midSineWeight_sq_sum hN

private lemma midSine_second_moment_at_half {N : ℕ} (hN : 2 ≤ N) :
    ∑ u ∈ centeredRange N (1 / 2), ((u : ℝ) - 1 / 2) ^ 2 *
      midSineKernel N (((u : ℝ) - 1 / 2) / (N : ℝ)) = 1 / 4 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h0_mem : (0 : ℤ) ∈ centeredRange N (1 / 2) := by
    rw [mem_centeredRange_iff]; push_cast; constructor <;> linarith
  have h1_mem : (1 : ℤ) ∈ centeredRange N (1 / 2) := by
    rw [mem_centeredRange_iff]; push_cast; constructor <;> linarith
  have hother_zero : ∀ u ∈ centeredRange N (1 / 2), u ≠ 0 → u ≠ 1 →
      ((u : ℝ) - 1 / 2) ^ 2 * midSineKernel N (((u : ℝ) - 1 / 2) / (N : ℝ)) = 0 := by
    intro u hu hu0 hu1
    have hb := mem_centeredRange_bounds (1 / 2) hu
    have hgt : 1 / 2 < |(u : ℝ) - 1 / 2| := by
      rcases lt_or_gt_of_ne hu0 with hlt | hgt'
      · have hle : u ≤ -1 := by omega
        have hle' : (u : ℝ) ≤ -1 := by exact_mod_cast hle
        rw [abs_of_neg (by linarith)]; linarith
      · have hge : (2 : ℤ) ≤ u := by omega
        have hge' : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hge
        rw [abs_of_pos (by linarith)]; linarith
    have hleN : |(u : ℝ) - 1 / 2| ≤ (N : ℝ) / 2 := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
    have hub := midSineKernel_quartic_ub hN hgt hleN
    rw [cos_sq_int_sub, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two] at hub
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hub
    have hnn := midSineKernel_nonneg N (((u : ℝ) - 1 / 2) / (N : ℝ))
    rw [le_antisymm hub hnn, mul_zero]
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have h1_mem' : (1 : ℤ) ∈ (centeredRange N (1 / 2)).erase 0 :=
    Finset.mem_erase.mpr ⟨by norm_num, h1_mem⟩
  rw [← Finset.add_sum_erase _ _ h1_mem']
  have hrest :
      ∑ x ∈ ((centeredRange N (1 / 2)).erase 0).erase 1,
        ((x : ℝ) - 1 / 2) ^ 2 * midSineKernel N (((x : ℝ) - 1 / 2) / (N : ℝ)) = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    have hx1 := Finset.mem_erase.mp hx
    have hx0 := Finset.mem_erase.mp hx1.2
    exact hother_zero x hx0.2 hx0.1 hx1.1
  rw [hrest, add_zero]
  have hk0' : midSineKernel N ((((0 : ℤ) : ℝ) - 1 / 2) / (N : ℝ)) = 1 / 2 := by
    have harg : ((((0 : ℤ) : ℝ) - 1 / 2) / (N : ℝ)) = -(1 / (2 * (N : ℝ))) := by push_cast; ring
    rw [harg, midSineKernel_even, midSineKernel_at_half_bin hN]
  have hk1' : midSineKernel N ((((1 : ℤ) : ℝ) - 1 / 2) / (N : ℝ)) = 1 / 2 := by
    have harg : ((((1 : ℤ) : ℝ) - 1 / 2) / (N : ℝ)) = 1 / (2 * (N : ℝ)) := by push_cast; ring
    rw [harg, midSineKernel_at_half_bin hN]
  rw [hk0', hk1']
  norm_num

private lemma midSine_second_moment_at_neg_half {N : ℕ} (hN : 2 ≤ N) :
    ∑ u ∈ centeredRange N (-(1 / 2)), ((u : ℝ) - (-(1 / 2))) ^ 2 *
      midSineKernel N (((u : ℝ) - (-(1 / 2))) / (N : ℝ)) = 1 / 4 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h0_mem : (0 : ℤ) ∈ centeredRange N (-(1 / 2)) := by
    rw [mem_centeredRange_iff]; push_cast; constructor <;> linarith
  have hm1_mem : (-1 : ℤ) ∈ centeredRange N (-(1 / 2)) := by
    rw [mem_centeredRange_iff]; push_cast; constructor <;> linarith
  have hother_zero : ∀ u ∈ centeredRange N (-(1 / 2)), u ≠ 0 → u ≠ -1 →
      ((u : ℝ) - (-(1 / 2))) ^ 2 * midSineKernel N (((u : ℝ) - (-(1 / 2))) / (N : ℝ)) = 0 := by
    intro u hu hu0 hum1
    have hb := mem_centeredRange_bounds (-(1 / 2)) hu
    have hgt : 1 / 2 < |(u : ℝ) - (-(1 / 2))| := by
      rcases lt_or_gt_of_ne hu0 with hlt | hgt'
      · have hle : u ≤ -2 := by omega
        have hle' : (u : ℝ) ≤ -2 := by exact_mod_cast hle
        rw [abs_of_neg (by linarith)]; linarith
      · have hge : (1 : ℤ) ≤ u := by omega
        have hge' : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hge
        rw [abs_of_pos (by linarith)]; linarith
    have hleN : |(u : ℝ) - (-(1 / 2))| ≤ (N : ℝ) / 2 := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
    have hub := midSineKernel_quartic_ub hN hgt hleN
    rw [cos_sq_int_sub, show Real.pi * (-(1 / 2)) = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two] at hub
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hub
    have hnn := midSineKernel_nonneg N (((u : ℝ) - (-(1 / 2))) / (N : ℝ))
    rw [le_antisymm hub hnn, mul_zero]
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have hm1_mem' : (-1 : ℤ) ∈ (centeredRange N (-(1 / 2))).erase 0 :=
    Finset.mem_erase.mpr ⟨by norm_num, hm1_mem⟩
  rw [← Finset.add_sum_erase _ _ hm1_mem']
  have hrest :
      ∑ x ∈ ((centeredRange N (-(1 / 2))).erase 0).erase (-1),
        ((x : ℝ) - (-(1 / 2))) ^ 2 * midSineKernel N (((x : ℝ) - (-(1 / 2))) / (N : ℝ)) = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    have hx1 := Finset.mem_erase.mp hx
    have hx0 := Finset.mem_erase.mp hx1.2
    exact hother_zero x hx0.2 hx0.1 hx1.1
  rw [hrest, add_zero]
  have hk0' : midSineKernel N ((((0 : ℤ) : ℝ) - (-(1 / 2))) / (N : ℝ)) = 1 / 2 := by
    have harg : ((((0 : ℤ) : ℝ) - (-(1 / 2))) / (N : ℝ)) = 1 / (2 * (N : ℝ)) := by push_cast; ring
    rw [harg, midSineKernel_at_half_bin hN]
  have hkm1' : midSineKernel N ((((-1 : ℤ) : ℝ) - (-(1 / 2))) / (N : ℝ)) = 1 / 2 := by
    have harg : ((((-1 : ℤ) : ℝ) - (-(1 / 2))) / (N : ℝ)) = -(1 / (2 * (N : ℝ))) := by push_cast; ring
    rw [harg, midSineKernel_even, midSineKernel_at_half_bin hN]
  rw [hk0', hkm1']
  norm_num

/-- Sharp exact finite-telescoping second-moment bound `𝔼_N[(Δ - δ)²] ≤ 1/4` for all `N ≥ 2`, `|δ| ≤ 1/2`. -/
public lemma midSine_second_moment_le_quarter {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    ∑ u ∈ centeredRange N δ, ((u : ℝ) - δ) ^ 2 * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤ 1 / 4 := by
  rcases eq_or_lt_of_le hδ with heq | hlt
  · rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
    · exact le_of_eq (midSine_second_moment_at_half hN)
    · exact le_of_eq (midSine_second_moment_at_neg_half hN)
  · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hδ_lo : -(1 / 2 : ℝ) < δ := (abs_lt.mp hlt).1
    have hδ_hi : δ < 1 / 2 := (abs_lt.mp hlt).2
    have hdiff_eq :
        (∑ u ∈ centeredRange N δ, ((u : ℝ) - δ) ^ 2 * midSineKernel N (((u : ℝ) - δ) / (N : ℝ))) - 1 / 4 =
        ∑ u ∈ centeredRange N δ, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) := by
      have h1 := midSine_sum_one hN δ
      calc (∑ u ∈ centeredRange N δ, ((u : ℝ) - δ) ^ 2 * midSineKernel N (((u : ℝ) - δ) / (N : ℝ))) - 1 / 4
          = (∑ u ∈ centeredRange N δ, ((u : ℝ) - δ) ^ 2 * midSineKernel N (((u : ℝ) - δ) / (N : ℝ))) -
            ∑ u ∈ centeredRange N δ, (1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) := by
              rw [← Finset.mul_sum, h1, mul_one]
        _ = _ := by rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
    suffices hle0 :
        ∑ u ∈ centeredRange N δ, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤ 0 by
      linarith
    have h0_mem : (0 : ℤ) ∈ centeredRange N δ := by
      rw [mem_centeredRange_iff]; push_cast; constructor <;> linarith
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hu0_bd :
        ((((0 : ℤ) : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N ((((0 : ℤ) : ℝ) - δ) / (N : ℝ)) ≤
        -(Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2 * (1 / 4 - δ ^ 2))) := by
      have hlb := midSineKernel_main_lobe_lb hN hlt
      have hev : midSineKernel N ((((0 : ℤ) : ℝ) - δ) / (N : ℝ)) = midSineKernel N (δ / (N : ℝ)) := by
        push_cast; rw [zero_sub, neg_div, midSineKernel_even]
      rw [hev]
      have hneg : (((0 : ℤ) : ℝ) - δ) ^ 2 - 1 / 4 = -(1 / 4 - δ ^ 2) := by push_cast; ring
      have hpos : 0 < 1 / 4 - δ ^ 2 := by nlinarith
      rw [hneg]
      have hmul := mul_le_mul_of_nonneg_left hlb (le_of_lt hpos)
      have hsimp : (1 / 4 - δ ^ 2) * (Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2 * (1 / 4 - δ ^ 2) ^ 2)) =
          Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2 * (1 / 4 - δ ^ 2)) := by
        have : 1 / 4 - δ ^ 2 ≠ 0 := ne_of_gt hpos
        field_simp [this]
      linarith
    set R := (centeredRange N δ).erase 0
    set Rpos := R.filter (fun u : ℤ => 0 < u)
    set Rneg := R.filter (fun u : ℤ => ¬ (0 < u))
    have hsplit :
        ∑ u ∈ R, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) =
        (∑ u ∈ Rpos, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ))) +
        (∑ u ∈ Rneg, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not R (fun u : ℤ => 0 < u) _).symm
    have hpos_bd :
        ∑ u ∈ Rpos, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤
        Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (1 / 2 - δ)) := by
      have hsub : Rpos.image Int.toNat ⊆ Finset.Ico 1 (1 + N) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
        simp only [Rpos, R, Finset.mem_filter, Finset.mem_erase] at hu
        have hb := mem_centeredRange_bounds δ hu.1.2
        have h1 : (u : ℝ) < ((N + 1 : ℤ) : ℝ) := by push_cast; linarith [hb.2]
        have h2 : u < (N : ℤ) + 1 := by exact_mod_cast h1
        simp only [Finset.mem_Ico]; omega
      have hsum_nat :
          ∑ u ∈ Rpos, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤
          ∑ k ∈ Rpos.image Int.toNat,
            Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((k : ℝ) - δ) ^ 2 - 1 / 4)) := by
        calc ∑ u ∈ Rpos, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ))
            ≤ ∑ u ∈ Rpos,
                Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((u : ℝ) - δ) ^ 2 - 1 / 4)) := by
              apply Finset.sum_le_sum; intro u hu
              simp only [Rpos, R, Finset.mem_filter, Finset.mem_erase] at hu
              have hb := mem_centeredRange_bounds δ hu.1.2
              have hu1r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ u by omega)
              have hu1 : 1 / 2 < |(u : ℝ) - δ| := by rw [abs_of_pos (by linarith)]; linarith
              have hu2 : |(u : ℝ) - δ| ≤ (N : ℝ) / 2 := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
              have hq := midSineKernel_quartic_ub hN hu1 hu2
              rw [cos_sq_int_sub] at hq
              have hpos_f : 0 < ((u : ℝ) - δ) ^ 2 - 1 / 4 := by nlinarith
              have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hpos_f)
              have hsimp : (((u : ℝ) - δ) ^ 2 - 1 / 4) *
                  (Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2 * (((u : ℝ) - δ) ^ 2 - 1 / 4) ^ 2)) =
                  Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((u : ℝ) - δ) ^ 2 - 1 / 4)) := by
                have hf := ne_of_gt hpos_f; field_simp [hf]
              linarith
          _ = ∑ k ∈ Rpos.image Int.toNat,
                Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((k : ℝ) - δ) ^ 2 - 1 / 4)) := by
              refine Finset.sum_nbij Int.toNat ?_ ?_ ?_ ?_
              · intro u hu; exact Finset.mem_image_of_mem _ hu
              · intro u₁ hu₁ u₂ hu₂ heq
                have h1 : 0 < u₁ := (Finset.mem_filter.mp hu₁).2
                have h2 : 0 < u₂ := (Finset.mem_filter.mp hu₂).2
                omega
              · intro k hk; rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
              · intro u hu
                have h1 : 0 ≤ u := le_of_lt (Finset.mem_filter.mp hu).2
                have hc : ((u.toNat : ℕ) : ℝ) = (u : ℝ) := by
                  have : (u.toNat : ℤ) = u := Int.toNat_of_nonneg h1
                  exact_mod_cast this
                rw [hc]
      calc ∑ u ∈ Rpos, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ))
          ≤ ∑ k ∈ Finset.Ico 1 (1 + N),
              Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((k : ℝ) - δ) ^ 2 - 1 / 4)) :=
            hsum_nat.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => by
              simp only [Finset.mem_Ico] at hk
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
              have hden : 0 < ((k : ℝ) - δ) ^ 2 - 1 / 4 := by nlinarith
              positivity))
        _ = Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) *
              ∑ k ∈ Finset.Ico 1 (1 + N), 1 / (((k : ℝ) - δ) ^ 2 - 1 / 4) := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (1 / 2 - δ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_telescoping N hδ_hi) (by positivity)
    have hneg_bd :
        ∑ u ∈ Rneg, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤
        Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (1 / 2 + δ)) := by
      have hsub : Rneg.image (fun u => (-u).toNat) ⊆ Finset.Ico 1 (1 + N) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
        simp only [Rneg, R, Finset.mem_filter, Finset.mem_erase] at hu
        have hb := mem_centeredRange_bounds δ hu.1.2
        have h1 : ((-u : ℤ) : ℝ) < ((N + 1 : ℤ) : ℝ) := by push_cast; linarith [hb.1]
        have h2 : -u < (N : ℤ) + 1 := by exact_mod_cast h1
        have hu_neg : u < 0 := by omega
        simp only [Finset.mem_Ico]; omega
      have hsum_nat :
          ∑ u ∈ Rneg, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤
          ∑ k ∈ Rneg.image (fun u => (-u).toNat),
            Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((k : ℝ) - (-δ)) ^ 2 - 1 / 4)) := by
        calc ∑ u ∈ Rneg, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ))
            ≤ ∑ u ∈ Rneg,
                Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) *
                  (1 / ((((-u : ℤ) : ℝ) - (-δ)) ^ 2 - 1 / 4)) := by
              apply Finset.sum_le_sum; intro u hu
              simp only [Rneg, R, Finset.mem_filter, Finset.mem_erase] at hu
              have hb := mem_centeredRange_bounds δ hu.1.2
              have hu_neg : u ≤ -1 := by omega
              have hmu1 : (1 : ℝ) ≤ ((-u : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -u by omega)
              have hu1 : 1 / 2 < |(u : ℝ) - δ| := by
                push_cast at hmu1; rw [abs_of_neg (by linarith)]; linarith
              have hu2 : |(u : ℝ) - δ| ≤ (N : ℝ) / 2 := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
              have hq := midSineKernel_quartic_ub hN hu1 hu2
              rw [cos_sq_int_sub] at hq
              have hpos_f : 0 < ((u : ℝ) - δ) ^ 2 - 1 / 4 := by
                have : 1 / 4 < ((u : ℝ) - δ) ^ 2 := by nlinarith [sq_abs ((u : ℝ) - δ)]
                linarith
              have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hpos_f)
              have hsq_eq : ((u : ℝ) - δ) ^ 2 = (((-u : ℤ) : ℝ) - (-δ)) ^ 2 := by push_cast; ring
              have hsimp : (((u : ℝ) - δ) ^ 2 - 1 / 4) *
                  (Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2 * (((u : ℝ) - δ) ^ 2 - 1 / 4) ^ 2)) =
                  Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) *
                    (1 / ((((-u : ℤ) : ℝ) - (-δ)) ^ 2 - 1 / 4)) := by
                rw [hsq_eq]
                have hpos_f' : (((-u : ℤ) : ℝ) - (-δ)) ^ 2 - 1 / 4 ≠ 0 := by rw [← hsq_eq]; exact ne_of_gt hpos_f
                field_simp [hpos_f']
              linarith
          _ = ∑ k ∈ Rneg.image (fun u => (-u).toNat),
                Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((k : ℝ) - (-δ)) ^ 2 - 1 / 4)) := by
              refine Finset.sum_nbij (fun u => (-u).toNat) ?_ ?_ ?_ ?_
              · intro u hu; exact Finset.mem_image_of_mem _ hu
              · intro u₁ hu₁ u₂ hu₂ heq
                have h1 : 0 ≤ -u₁ := by have := not_lt.mp (Finset.mem_filter.mp hu₁).2; omega
                have h2 : 0 ≤ -u₂ := by have := not_lt.mp (Finset.mem_filter.mp hu₂).2; omega
                have hc1 : ((-u₁).toNat : ℤ) = -u₁ := Int.toNat_of_nonneg h1
                have hc2 : ((-u₂).toNat : ℤ) = -u₂ := Int.toNat_of_nonneg h2
                have heqz : ((-u₁).toNat : ℤ) = ((-u₂).toNat : ℤ) := by exact_mod_cast heq
                omega
              · intro k hk; rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
              · intro u hu
                have h1 : 0 ≤ -u := by have := not_lt.mp (Finset.mem_filter.mp hu).2; omega
                have hc : (((-u).toNat : ℕ) : ℝ) = ((-u : ℤ) : ℝ) := by
                  have : ((-u).toNat : ℤ) = -u := Int.toNat_of_nonneg h1
                  exact_mod_cast this
                rw [hc]
      have hδn : -δ < 1 / 2 := by linarith
      calc ∑ u ∈ Rneg, (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ))
          ≤ ∑ k ∈ Finset.Ico 1 (1 + N),
              Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (((k : ℝ) - (-δ)) ^ 2 - 1 / 4)) :=
            hsum_nat.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => by
              simp only [Finset.mem_Ico] at hk
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
              have hden : 0 < ((k : ℝ) - (-δ)) ^ 2 - 1 / 4 := by nlinarith
              positivity))
        _ = Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) *
              ∑ k ∈ Finset.Ico 1 (1 + N), 1 / (((k : ℝ) - (-δ)) ^ 2 - 1 / 4) := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (1 / 2 - (-δ))) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_telescoping N hδn) (by positivity)
        _ = Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (1 / 2 + δ)) := by ring
    have hcancel :
        Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (1 / 2 - δ)) +
        Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (1 / 2 + δ)) =
        Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2 * (1 / 4 - δ ^ 2)) := by
      have hm : 1 / 2 - δ ≠ 0 := by linarith
      have hp : 1 / 2 + δ ≠ 0 := by linarith
      have hfac : 1 / 4 - δ ^ 2 = (1 / 2 - δ) * (1 / 2 + δ) := by ring
      have hadd : 1 / (1 / 2 - δ) + 1 / (1 / 2 + δ) = 1 / (1 / 4 - δ ^ 2) := by
        rw [one_div_add_one_div hm hp, ← hfac]; ring
      calc Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (1 / 2 - δ)) +
            Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (1 / 2 + δ))
          = Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (1 / 2 - δ) + 1 / (1 / 2 + δ)) := by ring
        _ = Real.cos (Real.pi * δ) ^ 2 / (2 * Real.pi ^ 2) * (1 / (1 / 4 - δ ^ 2)) := by rw [hadd]
        _ = _ := by rw [div_mul_div_comm, mul_one]
    linarith [hsplit, hu0_bd, hpos_bd, hneg_bd, hcancel]

/-- Pointwise 4th-moment helper for `1/2 ≤ v ≤ 1`. -/
private lemma fourth_moment_term_near {N : ℕ} (hN : 2 ≤ N) {v : ℝ}
    (hv1 : 1 / 2 ≤ v) (hv2 : v ≤ 1) (hvN : v ≤ (N : ℝ) / 2) :
    v ^ 2 * (v ^ 2 - 1 / 4) * midSineKernel N (v / (N : ℝ)) ≤ 1 / 24 + 1 / (2 * Real.pi ^ 2) := by
  rcases eq_or_lt_of_le hv1 with rfl | hgt
  · have hzero : (1 / 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2 - 1 / 4) * midSineKernel N ((1 / 2 : ℝ) / (N : ℝ)) = 0 := by ring
    rw [hzero]; positivity
  · have hq := midSineKernel_quartic_ub hN (u := v) (by rw [abs_of_pos (by linarith)]; exact hgt)
      (by rw [abs_of_pos (by linarith)]; exact hvN)
    have hpos_f : 0 < v ^ 2 - 1 / 4 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ v ^ 2 * (v ^ 2 - 1 / 4) by positivity)
    have hsimp : v ^ 2 * (v ^ 2 - 1 / 4) *
        (Real.cos (Real.pi * v) ^ 2 / (2 * Real.pi ^ 2 * (v ^ 2 - 1 / 4) ^ 2)) =
        Real.cos (Real.pi * v) ^ 2 / (2 * Real.pi ^ 2) +
        Real.cos (Real.pi * v) ^ 2 / (8 * Real.pi ^ 2 * (v - 1 / 2) * (v + 1 / 2)) := by
      have hfac : v ^ 2 - 1 / 4 = (v - 1 / 2) * (v + 1 / 2) := by ring
      have hsplit : v ^ 2 / (v ^ 2 - 1 / 4) = 1 + (1 / 4) / (v ^ 2 - 1 / 4) := by
        rw [one_add_div (ne_of_gt hpos_f)]; ring
      calc v ^ 2 * (v ^ 2 - 1 / 4) *
            (Real.cos (Real.pi * v) ^ 2 / (2 * Real.pi ^ 2 * (v ^ 2 - 1 / 4) ^ 2))
          = (Real.cos (Real.pi * v) ^ 2 / (2 * Real.pi ^ 2)) * (v ^ 2 / (v ^ 2 - 1 / 4)) := by
              have hf := ne_of_gt hpos_f; field_simp [hf]
        _ = (Real.cos (Real.pi * v) ^ 2 / (2 * Real.pi ^ 2)) * (1 + (1 / 4) / (v ^ 2 - 1 / 4)) := by
              rw [hsplit]
        _ = _ := by
              have hm' : v - 1 / 2 ≠ 0 := by linarith
              have hp' : v + 1 / 2 ≠ 0 := by linarith
              rw [hfac]; field_simp [hm', hp']; ring
    have h1 : Real.cos (Real.pi * v) ^ 2 / (2 * Real.pi ^ 2) ≤ 1 / (2 * Real.pi ^ 2) := by
      gcongr; exact Real.cos_sq_le_one _
    have hcos_sin : |Real.cos (Real.pi * v)| ≤ Real.pi * (v - 1 / 2) := by
      have harg : Real.pi * v = Real.pi * (v - 1 / 2) + Real.pi / 2 := by ring
      rw [harg, Real.cos_add_pi_div_two, abs_neg]
      calc |Real.sin (Real.pi * (v - 1 / 2))| ≤ |Real.pi * (v - 1 / 2)| := Real.abs_sin_le_abs
        _ = Real.pi * (v - 1 / 2) := abs_of_pos (mul_pos Real.pi_pos (by linarith))
    have hcos2 : Real.cos (Real.pi * v) ^ 2 ≤ Real.pi ^ 2 * (v - 1 / 2) ^ 2 := by
      rw [← sq_abs (Real.cos (Real.pi * v))]
      have := mul_le_mul hcos_sin hcos_sin (abs_nonneg _) (by positivity)
      linarith [show (Real.pi * (v - 1 / 2)) * (Real.pi * (v - 1 / 2)) =
        Real.pi ^ 2 * (v - 1 / 2) ^ 2 by ring]
    have h2 : Real.cos (Real.pi * v) ^ 2 / (8 * Real.pi ^ 2 * (v - 1 / 2) * (v + 1 / 2)) ≤ 1 / 24 := by
      have hm_pos : 0 < v - 1 / 2 := by linarith
      have hp_pos : 0 < v + 1 / 2 := by linarith
      have hden : 0 < 8 * Real.pi ^ 2 * (v - 1 / 2) * (v + 1 / 2) := by positivity
      rw [div_le_iff₀ hden]
      have hfrac : v - 1 / 2 ≤ (1 / 3) * (v + 1 / 2) := by linarith
      have hkey : Real.pi ^ 2 * (v - 1 / 2) ^ 2 ≤
          (1 / 24) * (8 * Real.pi ^ 2 * (v - 1 / 2) * (v + 1 / 2)) := by
        have hstep : (v - 1 / 2) ^ 2 ≤ (1 / 3) * (v - 1 / 2) * (v + 1 / 2) := by nlinarith
        have hmul' := mul_le_mul_of_nonneg_left hstep (show 0 ≤ Real.pi ^ 2 by positivity)
        linarith
      linarith
    linarith

/-- Pointwise 4th-moment helper for `1 ≤ v ≤ N/2`. -/
private lemma fourth_moment_term_mid {N : ℕ} (hN : 2 ≤ N) {v : ℝ}
    (hv1 : 1 ≤ v) (hvN : v ≤ (N : ℝ) / 2) :
    v ^ 2 * (v ^ 2 - 1 / 4) * midSineKernel N (v / (N : ℝ)) ≤ 2 / (3 * Real.pi ^ 2) := by
  have hq := midSineKernel_quartic_ub hN (u := v) (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith)]; exact hvN)
  have hpos_f : 0 < v ^ 2 - 1 / 4 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ v ^ 2 * (v ^ 2 - 1 / 4) by positivity)
  have hsimp : v ^ 2 * (v ^ 2 - 1 / 4) *
      (Real.cos (Real.pi * v) ^ 2 / (2 * Real.pi ^ 2 * (v ^ 2 - 1 / 4) ^ 2)) =
      Real.cos (Real.pi * v) ^ 2 * v ^ 2 / (2 * Real.pi ^ 2 * (v ^ 2 - 1 / 4)) := by
    have hf := ne_of_gt hpos_f; field_simp [hf]
  have hrat : Real.cos (Real.pi * v) ^ 2 * v ^ 2 / (2 * Real.pi ^ 2 * (v ^ 2 - 1 / 4)) ≤
      2 / (3 * Real.pi ^ 2) := by
    have hden1 : 0 < 2 * Real.pi ^ 2 * (v ^ 2 - 1 / 4) := by positivity
    have hden2 : 0 < 3 * Real.pi ^ 2 := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hcos1 : Real.cos (Real.pi * v) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hbase : 3 * (Real.cos (Real.pi * v) ^ 2 * v ^ 2) ≤ 4 * (v ^ 2 - 1 / 4) := by
      have : Real.cos (Real.pi * v) ^ 2 * v ^ 2 ≤ v ^ 2 := by nlinarith [sq_nonneg v]
      nlinarith
    have hmul' := mul_le_mul_of_nonneg_left hbase (show 0 ≤ Real.pi ^ 2 by positivity)
    linarith
  linarith

/-- Pointwise 4th-moment helper for `3/2 ≤ |v| ≤ N/2`. -/
private lemma fourth_moment_term_far {N : ℕ} (hN : 2 ≤ N) {v : ℝ}
    (hv1 : 3 / 2 ≤ |v|) (hvN : |v| ≤ (N : ℝ) / 2) :
    v ^ 2 * (v ^ 2 - 1 / 4) * midSineKernel N (v / (N : ℝ)) ≤ 9 / (16 * Real.pi ^ 2) := by
  have hq := midSineKernel_quartic_ub hN (by linarith) hvN
  have hv2 : 9 / 4 ≤ v ^ 2 := by rw [← sq_abs v]; nlinarith
  have hpos_f : 0 < v ^ 2 - 1 / 4 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ v ^ 2 * (v ^ 2 - 1 / 4) by positivity)
  have hsimp : v ^ 2 * (v ^ 2 - 1 / 4) *
      (Real.cos (Real.pi * v) ^ 2 / (2 * Real.pi ^ 2 * (v ^ 2 - 1 / 4) ^ 2)) =
      Real.cos (Real.pi * v) ^ 2 * v ^ 2 / (2 * Real.pi ^ 2 * (v ^ 2 - 1 / 4)) := by
    have hf := ne_of_gt hpos_f; field_simp [hf]
  have hrat : Real.cos (Real.pi * v) ^ 2 * v ^ 2 / (2 * Real.pi ^ 2 * (v ^ 2 - 1 / 4)) ≤
      9 / (16 * Real.pi ^ 2) := by
    have hden1 : 0 < 2 * Real.pi ^ 2 * (v ^ 2 - 1 / 4) := by positivity
    have hden2 : 0 < 16 * Real.pi ^ 2 := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hcos1 : Real.cos (Real.pi * v) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hbase : 16 * (Real.cos (Real.pi * v) ^ 2 * v ^ 2) ≤ 18 * (v ^ 2 - 1 / 4) := by
      have : Real.cos (Real.pi * v) ^ 2 * v ^ 2 ≤ v ^ 2 := by nlinarith [sq_nonneg v]
      linarith
    have hmul' := mul_le_mul_of_nonneg_left hbase (show 0 ≤ Real.pi ^ 2 by positivity)
    linarith
  linarith

/-- Elementary truncated fourth-moment bound for all `N ≥ 2`, `|δ| ≤ 1/2`, `B ≥ 1`. -/
public lemma midSine_trunc_fourth_moment_bound {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : |δ| ≤ 1 / 2)
    {B : ℕ} (hB : 1 ≤ B) :
    ∑ u ∈ (centeredRange N δ).filter (fun u => |u| ≤ (B : ℤ)),
      ((u : ℝ) - δ) ^ 4 * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤
      5 / 48 + 7 / (6 * Real.pi ^ 2) + 9 * ((B : ℝ) - 1) / (8 * Real.pi ^ 2) := by
  set S := (centeredRange N δ).filter (fun u => |u| ≤ (B : ℤ))
  let g : ℤ → ℝ := fun u =>
    ((u : ℝ) - δ) ^ 2 * (((u : ℝ) - δ) ^ 2 - 1 / 4) * midSineKernel N (((u : ℝ) - δ) / (N : ℝ))
  have hsplit :
      ∑ u ∈ S, ((u : ℝ) - δ) ^ 4 * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) =
      (1 / 4) * (∑ u ∈ S, ((u : ℝ) - δ) ^ 2 * midSineKernel N (((u : ℝ) - δ) / (N : ℝ))) +
      ∑ u ∈ S, g u := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _; simp only [g]; ring
  rw [hsplit]
  have hpart1 :
      (1 / 4) * (∑ u ∈ S, ((u : ℝ) - δ) ^ 2 * midSineKernel N (((u : ℝ) - δ) / (N : ℝ))) ≤ 1 / 16 := by
    have hsub : ∑ u ∈ S, ((u : ℝ) - δ) ^ 2 * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) ≤
        ∑ u ∈ centeredRange N δ, ((u : ℝ) - δ) ^ 2 * midSineKernel N (((u : ℝ) - δ) / (N : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => mul_nonneg (sq_nonneg _) (midSineKernel_nonneg N _))
    linarith [midSine_second_moment_le_quarter hN hδ]
  set S1 := S.filter (fun u : ℤ => |u| ≤ 1)
  set S2 := S.filter (fun u : ℤ => ¬ (|u| ≤ 1))
  have hS_split : ∑ u ∈ S, g u = (∑ u ∈ S1, g u) + (∑ u ∈ S2, g u) :=
    (Finset.sum_filter_add_sum_filter_not S (fun u : ℤ => |u| ≤ 1) g).symm
  have hS1_bd : ∑ u ∈ S1, g u ≤ 1 / 24 + 7 / (6 * Real.pi ^ 2) := by
    have hg0 : g 0 ≤ 0 := by
      simp only [g]; push_cast
      have hle : (0 - δ) ^ 2 - 1 / 4 ≤ 0 := by nlinarith [abs_le.mp hδ]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle)
        (midSineKernel_nonneg N _)
    have hg_pm1_nn : ∀ u : ℤ, u = 1 ∨ u = -1 → 0 ≤ g u := by
      intro u hu
      have hsq_ge : 0 ≤ ((u : ℝ) - δ) ^ 2 - 1 / 4 := by
        rcases hu with rfl | rfl <;> push_cast
        · nlinarith [(abs_le.mp hδ).2]
        · nlinarith [(abs_le.mp hδ).1]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) hsq_ge) (midSineKernel_nonneg N _)
    have hsub : S1.filter (fun u : ℤ => u ≠ 0) ⊆ ({1, -1} : Finset ℤ) := by
      intro u hu
      have h1 := (Finset.mem_filter.mp hu).1
      have hne0 := (Finset.mem_filter.mp hu).2
      have habs : |u| ≤ 1 := (Finset.mem_filter.mp h1).2
      have hcases : u = 1 ∨ u = -1 := by
        rcases le_total 0 u with h | h
        · rw [abs_of_nonneg h] at habs; left; omega
        · rw [abs_of_nonpos h] at habs; right; omega
      simp [hcases]
    have hS1_le_pair : ∑ u ∈ S1, g u ≤
        (if (1 : ℤ) ∈ S1 then g 1 else 0) + (if (-1 : ℤ) ∈ S1 then g (-1) else 0) := by
      have hdrop0 : ∑ u ∈ S1, g u ≤ ∑ u ∈ S1.filter (fun u : ℤ => u ≠ 0), g u := by
        rw [← Finset.sum_filter_add_sum_filter_not S1 (fun u : ℤ => u ≠ 0) g]
        have h0sum : ∑ u ∈ S1.filter (fun u : ℤ => ¬ (u ≠ 0)), g u ≤ 0 :=
          Finset.sum_nonpos (fun u hu => by
            have : u = 0 := by simpa using (Finset.mem_filter.mp hu).2
            rwa [this])
        linarith
      have hpair : ∑ u ∈ ({1, -1} : Finset ℤ), (if u ∈ S1 then g u else 0) =
          (if (1 : ℤ) ∈ S1 then g 1 else 0) + (if (-1 : ℤ) ∈ S1 then g (-1) else 0) :=
        Finset.sum_pair (by norm_num)
      rw [← hpair]
      calc ∑ u ∈ S1, g u ≤ ∑ u ∈ S1.filter (fun u : ℤ => u ≠ 0), g u := hdrop0
        _ = ∑ u ∈ S1.filter (fun u : ℤ => u ≠ 0), (if u ∈ S1 then g u else 0) := by
            apply Finset.sum_congr rfl; intro u hu; simp [(Finset.mem_filter.mp hu).1]
        _ ≤ ∑ u ∈ ({1, -1} : Finset ℤ), (if u ∈ S1 then g u else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => by
              split_ifs with hmem
              · exact hg_pm1_nn u (by simpa using hu)
              · exact le_rfl)
    have hcase : (if (1 : ℤ) ∈ S1 then g 1 else 0) + (if (-1 : ℤ) ∈ S1 then g (-1) else 0) ≤
        1 / 24 + 7 / (6 * Real.pi ^ 2) := by
      rcases le_total 0 δ with hδ0 | hδ0
      · have hδ1 : δ ≤ 1 / 2 := (abs_le.mp hδ).2
        have hb1 : (if (1 : ℤ) ∈ S1 then g 1 else 0) ≤ 1 / 24 + 1 / (2 * Real.pi ^ 2) := by
          split_ifs with hmem
          · have hb := mem_centeredRange_bounds δ (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1
            exact fourth_moment_term_near hN (by push_cast; linarith) (by push_cast; linarith) (by simpa using hb.2)
          · positivity
        have hbm1 : (if (-1 : ℤ) ∈ S1 then g (-1) else 0) ≤ 2 / (3 * Real.pi ^ 2) := by
          split_ifs with hmem
          · have hb := mem_centeredRange_bounds δ (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1
            have hev : g (-1) = (1 + δ) ^ 2 * ((1 + δ) ^ 2 - 1 / 4) * midSineKernel N ((1 + δ) / (N : ℝ)) := by
              simp only [g]; push_cast
              have harg : (-1 - δ) / (N : ℝ) = -((1 + δ) / (N : ℝ)) := by ring
              rw [harg, midSineKernel_even]; ring
            rw [hev]
            exact fourth_moment_term_mid hN (by linarith) (by push_cast at hb; linarith [hb.1])
          · positivity
        linarith [show 1 / (2 * Real.pi ^ 2) + 2 / (3 * Real.pi ^ 2) = 7 / (6 * Real.pi ^ 2) by ring]
      · have hδ1 : -(1 / 2 : ℝ) ≤ δ := (abs_le.mp hδ).1
        have hbm1 : (if (-1 : ℤ) ∈ S1 then g (-1) else 0) ≤ 1 / 24 + 1 / (2 * Real.pi ^ 2) := by
          split_ifs with hmem
          · have hb := mem_centeredRange_bounds δ (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1
            have hev : g (-1) = (1 + δ) ^ 2 * ((1 + δ) ^ 2 - 1 / 4) * midSineKernel N ((1 + δ) / (N : ℝ)) := by
              simp only [g]; push_cast
              have harg : (-1 - δ) / (N : ℝ) = -((1 + δ) / (N : ℝ)) := by ring
              rw [harg, midSineKernel_even]; ring
            rw [hev]
            exact fourth_moment_term_near hN (by linarith) (by linarith) (by push_cast at hb; linarith [hb.1])
          · positivity
        have hb1 : (if (1 : ℤ) ∈ S1 then g 1 else 0) ≤ 2 / (3 * Real.pi ^ 2) := by
          split_ifs with hmem
          · have hb := mem_centeredRange_bounds δ (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1
            exact fourth_moment_term_mid hN (by push_cast; linarith) (by simpa using hb.2)
          · positivity
        linarith [show 1 / (2 * Real.pi ^ 2) + 2 / (3 * Real.pi ^ 2) = 7 / (6 * Real.pi ^ 2) by ring]
    exact hS1_le_pair.trans hcase
  have hS2_bd : ∑ u ∈ S2, g u ≤ 9 * ((B : ℝ) - 1) / (8 * Real.pi ^ 2) := by
    have hcard_le : S2.card ≤ 2 * (B - 1) := by
      have hsub : S2 ⊆ Finset.Icc (-(B : ℤ)) (-2) ∪ Finset.Icc 2 (B : ℤ) := by
        intro u hu
        simp only [S2, S, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc] at hu ⊢
        have hab1 : |u| ≤ (B : ℤ) := hu.1.2
        have hab2 : ¬ (|u| ≤ 1) := hu.2
        rcases le_total 0 u with h | h
        · rw [abs_of_nonneg h] at hab1 hab2; right; omega
        · rw [abs_of_nonpos h] at hab1 hab2; left; omega
      have hdisj : Disjoint (Finset.Icc (-(B : ℤ)) (-2)) (Finset.Icc (2 : ℤ) (B : ℤ)) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      calc S2.card ≤ (Finset.Icc (-(B : ℤ)) (-2) ∪ Finset.Icc 2 (B : ℤ)).card := Finset.card_le_card hsub
        _ = (Finset.Icc (-(B : ℤ)) (-2)).card + (Finset.Icc (2 : ℤ) (B : ℤ)).card :=
            Finset.card_union_of_disjoint hdisj
        _ = 2 * (B - 1) := by
            rw [Int.card_Icc, Int.card_Icc]; omega
    have hterm_le : ∀ u ∈ S2, g u ≤ 9 / (16 * Real.pi ^ 2) := by
      intro u hu
      simp only [S2, S, Finset.mem_filter] at hu
      have hb := mem_centeredRange_bounds δ hu.1.1
      have hu2_int : (2 : ℤ) ≤ |u| := by omega
      have hu2_real : (2 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast hu2_int
      have hv_ge : 3 / 2 ≤ |(u : ℝ) - δ| := by
        have htri := abs_sub_abs_le_abs_sub (u : ℝ) δ
        linarith
      have hv_le : |(u : ℝ) - δ| ≤ (N : ℝ) / 2 := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
      exact fourth_moment_term_far hN hv_ge hv_le
    calc ∑ u ∈ S2, g u ≤ ∑ _u ∈ S2, (9 / (16 * Real.pi ^ 2)) := Finset.sum_le_sum hterm_le
      _ = (S2.card : ℝ) * (9 / (16 * Real.pi ^ 2)) := by simp
      _ ≤ ((2 * (B - 1) : ℕ) : ℝ) * (9 / (16 * Real.pi ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ = 9 * ((B : ℝ) - 1) / (8 * Real.pi ^ 2) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hB, Nat.cast_one]; ring
  linarith

public theorem midSine_exact_moments_and_tail_proof {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    (∑ u ∈ centeredRange N δ, midSineKernel N (((u : ℝ) - δ) / N) = 1) ∧
    (∀ B : ℕ, 1 ≤ B →
      ∑ u ∈ (centeredRange N δ).filter (fun u => (B : ℤ) < |u|),
        midSineKernel N (((u : ℝ) - δ) / N) ≤ 1 / (3 * Real.pi ^ 2 * ((B : ℝ) + 1 / 2) ^ 3)) ∧
    (∑ u ∈ centeredRange N δ, ((u : ℝ) - δ) ^ 2 * midSineKernel N (((u : ℝ) - δ) / N) ≤ 1 / 4) ∧
    (∑ u ∈ centeredRange N (1 / 2), ((u : ℝ) - 1 / 2) ^ 2 *
      midSineKernel N (((u : ℝ) - 1 / 2) / N) = 1 / 4) ∧
    (∀ B : ℕ, 1 ≤ B →
      ∑ u ∈ (centeredRange N δ).filter (fun u => |u| ≤ (B : ℤ)),
        ((u : ℝ) - δ) ^ 4 * midSineKernel N (((u : ℝ) - δ) / N) ≤
        5 / 48 + 7 / (6 * Real.pi ^ 2) + 9 * ((B : ℝ) - 1) / (8 * Real.pi ^ 2)) :=
  ⟨midSine_sum_one hN δ, fun _ hB => midSine_tail_cubic_bound hN hδ hB,
    midSine_second_moment_le_quarter hN hδ, midSine_second_moment_at_half hN,
    fun _ hB => midSine_trunc_fourth_moment_bound hN hδ hB⟩

end Theorem3Proof

section Theorem4Proof

/-- Exact product factorization `topSineKernel L Q θ = midSineKernel L (Q θ) * unifKernel Q θ`. -/
public lemma topSineKernel_factorization {L Q : ℕ} (_hL : 2 ≤ L) (hQ : 1 ≤ Q) (θ : ℝ) :
    topSineKernel L Q θ = midSineKernel L ((Q : ℝ) * θ) * unifKernel Q θ := by
  have hQpos : 0 < Q := by omega
  unfold topSineKernel midSineKernel unifKernel qftProb
  have hsum :
      ∑ a : Fin (L * Q), (topSineWeight L Q a : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ)) =
      (∑ hi : Fin L, (midSineWeight L hi : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (hi : ℂ) * (((Q : ℝ) * θ : ℝ) : ℂ))) *
      (∑ lo : Fin Q, (((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (lo : ℂ) * (θ : ℂ))) := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    symm
    refine Finset.sum_nbij (fun p : Fin L × Fin Q =>
      (⟨p.1.val * Q + p.2.val, by
        have h1 : (p.1.val + 1) * Q ≤ L * Q := Nat.mul_le_mul_right Q p.1.isLt
        have h2 := p.2.isLt
        nlinarith⟩ : Fin (L * Q))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ heq
      have hv : p₁.1.val * Q + p₁.2.val = p₂.1.val * Q + p₂.2.val := congrArg Fin.val heq
      have hq : p₁.1.val = p₂.1.val := by
        have h1 := Nat.mul_add_div hQpos p₁.1.val p₁.2.val
        have h2 := Nat.mul_add_div hQpos p₂.1.val p₂.2.val
        rw [Nat.div_eq_of_lt p₁.2.isLt, add_zero] at h1
        rw [Nat.div_eq_of_lt p₂.2.isLt, add_zero] at h2
        rw [mul_comm Q p₁.1.val] at h1; rw [mul_comm Q p₂.1.val] at h2
        rw [← h1, ← h2, hv]
      rw [hq] at hv
      have hr : p₁.2.val = p₂.2.val := by omega
      exact Prod.ext (Fin.ext hq) (Fin.ext hr)
    · intro a _
      refine ⟨(⟨a.val / Q, Nat.div_lt_of_lt_mul (Nat.mul_comm L Q ▸ a.isLt)⟩,
        ⟨a.val % Q, Nat.mod_lt _ hQpos⟩), Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp only
      rw [mul_comm (a.val / Q) Q, Nat.div_add_mod]
    · intro p _
      dsimp only
      unfold topSineWeight
      have hdiv : (p.1.val * Q + p.2.val) / Q = p.1.val := by
        rw [mul_comm p.1.val Q, Nat.mul_add_div hQpos, Nat.div_eq_of_lt p.2.isLt, add_zero]
      have hfin : (⟨(p.1.val * Q + p.2.val) / Q,
          Nat.div_lt_of_lt_mul (Nat.mul_comm L Q ▸ (by
            have h1 : (p.1.val + 1) * Q ≤ L * Q := Nat.mul_le_mul_right Q p.1.isLt
            have h2 := p.2.isLt; nlinarith : p.1.val * Q + p.2.val < L * Q))⟩ : Fin L) = p.1 :=
        Fin.ext hdiv
      rw [hfin]
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * (((p.1.val * Q + p.2.val : ℕ) : ℂ)) * (θ : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) * (((Q : ℝ) * θ : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; simp only [Complex.ofReal_mul]; ring
  rw [hsum, norm_mul, mul_pow, Nat.cast_mul]
  simp only [one_div, mul_inv]
  ring

/-- Elementary finite telescoping bound `2 ∑_{k=1}^Q 1/(2k - 1)² ≤ 5/2`. -/
private lemma two_mul_sum_inv_odd_sq_le (Q : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 Q, (1 : ℝ) / ((2 * (k : ℝ) - 1) ^ 2) ≤ 5 / 2 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp; norm_num
  · have htele : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((2 * (k : ℝ) - 1) ^ 2) ≤ 5 / 4 - 1 / (4 * (m : ℝ)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp; norm_num
        · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
          have hstep : (1 : ℝ) / ((2 * ((m + 1 : ℕ) : ℝ) - 1) ^ 2) ≤
              1 / (4 * (m : ℝ)) - 1 / (4 * ((m + 1 : ℕ) : ℝ)) := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
            have h1 : (2 * ((m + 1 : ℕ) : ℝ) - 1) ^ 2 = (2 * (m : ℝ) + 1) ^ 2 := by push_cast; ring
            rw [h1]
            have hsub : 1 / (4 * (m : ℝ)) - 1 / (4 * ((m + 1 : ℕ) : ℝ)) =
                1 / (4 * (m : ℝ) * ((m : ℝ) + 1)) := by
              push_cast; field_simp [ne_of_gt hm_pos, show (m : ℝ) + 1 ≠ 0 by positivity]; ring
            rw [hsub]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          linarith [ih hmpos]
    have h1 := htele Q hQ
    have hnn : (0 : ℝ) ≤ 1 / (4 * (Q : ℝ)) := by positivity
    linarith

public lemma topSine_tail_bound {L Q : ℕ} (hL : 2 ≤ L) (hQ : 1 ≤ Q)
    {δ : ℝ} (hδ : |δ| ≤ 1 / 2) {B : ℕ} (hB : 1 ≤ B) :
    ∑ u ∈ (centeredRange (L * Q) δ).filter (fun u => (B : ℤ) < |u|),
      topSineKernel L Q (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ)) ≤
      1 / (3 * Real.pi ^ 2 * ((B : ℝ) + 1 / 2) ^ 3) +
      (5 / 2) * Real.sin (Real.pi / (2 * (L : ℝ))) ^ 2 := by
  have hLpos : 0 < L := by omega
  have hQpos : 0 < Q := by omega
  have hLr : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
  set S := (centeredRange (L * Q) δ).filter (fun u => (B : ℤ) < |u|)
  set S1 := S.filter (fun u => u ∈ centeredRange L δ)
  set S2 := S.filter (fun u => u ∉ centeredRange L δ)
  have hsplit : ∑ u ∈ S, topSineKernel L Q (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ)) =
      (∑ u ∈ S1, topSineKernel L Q (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ))) +
      (∑ u ∈ S2, topSineKernel L Q (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not S (fun u => u ∈ centeredRange L δ) _).symm
  rw [hsplit]
  have hS1_bd : ∑ u ∈ S1, topSineKernel L Q (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ)) ≤
      1 / (3 * Real.pi ^ 2 * ((B : ℝ) + 1 / 2) ^ 3) := by
    have hsub : S1 ⊆ (centeredRange L δ).filter (fun u => (B : ℤ) < |u|) := by
      intro u hu
      simp only [S1, S, Finset.mem_filter] at hu ⊢
      exact ⟨hu.2, hu.1.2⟩
    calc ∑ u ∈ S1, topSineKernel L Q (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ))
        ≤ ∑ u ∈ S1, midSineKernel L (((u : ℝ) - δ) / (L : ℝ)) := by
          apply Finset.sum_le_sum; intro u _
          rw [topSineKernel_factorization hL hQ]
          have harg : (Q : ℝ) * (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ)) = ((u : ℝ) - δ) / (L : ℝ) := by
            push_cast; field_simp [ne_of_gt hLr, ne_of_gt hQr]
          rw [harg]
          calc midSineKernel L (((u : ℝ) - δ) / (L : ℝ)) * unifKernel Q (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ))
              ≤ midSineKernel L (((u : ℝ) - δ) / (L : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left (unifKernel_le_one hQ _) (midSineKernel_nonneg L _)
            _ = midSineKernel L (((u : ℝ) - δ) / (L : ℝ)) := mul_one _
      _ ≤ ∑ u ∈ (centeredRange L δ).filter (fun u => (B : ℤ) < |u|),
            midSineKernel L (((u : ℝ) - δ) / (L : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => midSineKernel_nonneg L _)
      _ ≤ 1 / (3 * Real.pi ^ 2 * ((B : ℝ) + 1 / 2) ^ 3) := midSine_tail_cubic_bound hL hδ hB
  have hS2_bd : ∑ u ∈ S2, topSineKernel L Q (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ)) ≤
      (5 / 2) * Real.sin (Real.pi / (2 * (L : ℝ))) ^ 2 := by
    set u0 := ⌊δ - (L : ℝ) / 2⌋ + 1
    let qOf : ℤ → ℤ := fun u => (u - u0) / (L : ℤ)
    let rOf : ℤ → ℤ := fun u => u0 + (u - u0) % (L : ℤ)
    have hLz : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hLpos
    have hdecomp : ∀ u : ℤ, u = qOf u * (L : ℤ) + rOf u := by
      intro u; simp only [qOf, rOf]; linarith [Int.emod_add_mul_ediv (u - u0) (L : ℤ)]
    have hr_mem : ∀ u : ℤ, rOf u ∈ centeredRange L δ := by
      intro u; simp only [rOf, centeredRange, Finset.mem_Ico]
      have h1 := Int.emod_nonneg (u - u0) (ne_of_gt hLz)
      have h2 := Int.emod_lt_of_pos (u - u0) hLz
      omega
    set Qset : Finset ℤ := Finset.Icc 1 (Q : ℤ) ∪ Finset.Icc (-(Q : ℤ)) (-1)
    have hq_mem : ∀ u ∈ S2, qOf u ∈ Qset := by
      intro u hu
      simp only [S2, S, Finset.mem_filter] at hu
      have hq_ne : qOf u ≠ 0 := by
        intro hq0
        have heq : u = rOf u := by have := hdecomp u; rw [hq0, zero_mul, zero_add] at this; exact this
        exact hu.2 (heq ▸ hr_mem u)
      have hbu := mem_centeredRange_bounds δ hu.1.1
      have hbr := mem_centeredRange_bounds δ (hr_mem u)
      have hu_eq : (u : ℝ) - δ = (qOf u : ℝ) * (L : ℝ) + ((rOf u : ℝ) - δ) := by
        have hc : (u : ℝ) = (qOf u : ℝ) * (L : ℝ) + (rOf u : ℝ) := by exact_mod_cast hdecomp u
        linarith
      have hq_abs_z : |qOf u| ≤ (Q : ℤ) := by
        have h1 : |(u : ℝ) - δ| ≤ ((L * Q : ℕ) : ℝ) / 2 := abs_le.mpr ⟨by linarith [hbu.1], hbu.2⟩
        have h2 : |(rOf u : ℝ) - δ| ≤ (L : ℝ) / 2 := abs_le.mpr ⟨by linarith [hbr.1], hbr.2⟩
        have h3 : |(qOf u : ℝ)| * (L : ℝ) ≤ (L : ℝ) * (Q : ℝ) / 2 + (L : ℝ) / 2 := by
          have htri : |(qOf u : ℝ) * (L : ℝ)| = |((u : ℝ) - δ) - ((rOf u : ℝ) - δ)| := by
            congr 1; linarith
          rw [abs_mul, abs_of_pos hLr] at htri
          have hab := abs_sub ((u : ℝ) - δ) ((rOf u : ℝ) - δ)
          push_cast at h1; linarith
        have h4 : |(qOf u : ℝ)| < (Q : ℝ) + 1 := by
          nlinarith [show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ]
        have h4z : |qOf u| < (Q : ℤ) + 1 := by exact_mod_cast h4
        omega
      have hbounds := abs_le.mp hq_abs_z
      simp only [Qset, Finset.mem_union, Finset.mem_Icc]
      rcases lt_or_gt_of_ne hq_ne with hlt | hgt
      · right; exact ⟨hbounds.1, by omega⟩
      · left; exact ⟨by omega, hbounds.2⟩
    have hterm : ∀ u ∈ S2,
        topSineKernel L Q (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ)) ≤
        (midSineKernel L (((rOf u : ℝ) - δ) / (L : ℝ)) *
          Real.sin (Real.pi * ((rOf u : ℝ) - δ) / (L : ℝ)) ^ 2) *
        (1 / ((2 * (|qOf u| : ℝ) - 1) ^ 2)) := by
      intro u hu
      simp only [S2, S, Finset.mem_filter] at hu
      have hbu := mem_centeredRange_bounds δ hu.1.1
      have hbr := mem_centeredRange_bounds δ (hr_mem u)
      set θ : ℝ := ((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ)
      have hQθ : (Q : ℝ) * θ = ((rOf u : ℝ) - δ) / (L : ℝ) + (qOf u : ℝ) := by
        have hc : (u : ℝ) = (qOf u : ℝ) * (L : ℝ) + (rOf u : ℝ) := by exact_mod_cast hdecomp u
        simp only [θ]; rw [hc]; push_cast; field_simp [ne_of_gt hLr, ne_of_gt hQr]; ring
      rw [topSineKernel_factorization hL hQ, hQθ, midSineKernel_periodic L _ (qOf u)]
      have hθ_ne : θ ≠ 0 := by
        intro h0
        have huδ : (u : ℝ) = δ := by
          simp only [θ] at h0
          have hne : ((L * Q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
          linarith [(div_eq_zero_iff.mp h0).resolve_right hne]
        have hu_abs : (1 : ℝ) < |(u : ℝ)| := by
          have : (B : ℝ) < |(u : ℝ)| := by exact_mod_cast hu.1.2
          have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
          linarith
        rw [huδ] at hu_abs; linarith
      have hθ_abs_pos : 0 < |θ| := abs_pos.mpr hθ_ne
      have hθ_abs_le : |θ| ≤ 1 / 2 := by
        have hLQ_pos : (0 : ℝ) < ((L * Q : ℕ) : ℝ) := by positivity
        simp only [θ, abs_div, abs_of_pos hLQ_pos]
        rw [div_le_iff₀ hLQ_pos]
        have : |(u : ℝ) - δ| ≤ ((L * Q : ℕ) : ℝ) / 2 := abs_le.mpr ⟨by linarith [hbu.1], hbu.2⟩
        linarith
      have hjordan : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
        have hx0 : 0 ≤ Real.pi * |θ| := by positivity
        have hx1 : Real.pi * |θ| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
        have hj := Real.mul_le_sin hx0 hx1
        have hsin_eq : |Real.sin (Real.pi * θ)| = Real.sin (Real.pi * |θ|) := by
          rcases le_total 0 θ with h | h
          · rw [abs_of_nonneg h]
            exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
              (mul_nonneg (le_of_lt Real.pi_pos) h)
              (by rw [abs_of_nonneg h] at hθ_abs_le; nlinarith [Real.pi_pos]))
          · have hnt : 0 ≤ -θ := by linarith
            rw [abs_of_nonpos h, show Real.pi * θ = -(Real.pi * (-θ)) by ring, Real.sin_neg, abs_neg]
            exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
              (mul_nonneg (le_of_lt Real.pi_pos) hnt)
              (by rw [abs_of_nonpos h] at hθ_abs_le; nlinarith [Real.pi_pos]))
        rw [hsin_eq]
        have hsimp : (2 / Real.pi) * (Real.pi * |θ|) = 2 * |θ| := by field_simp [Real.pi_ne_zero]
        linarith
      have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hjordan; linarith
      rw [unifKernel_closed_form hQ hsin_ne]
      have hsin_num : Real.sin (Real.pi * (Q : ℝ) * θ) ^ 2 =
          Real.sin (Real.pi * ((rOf u : ℝ) - δ) / (L : ℝ)) ^ 2 := by
        have harg : Real.pi * (Q : ℝ) * θ = Real.pi * ((rOf u : ℝ) - δ) / (L : ℝ) + (qOf u : ℝ) * Real.pi := by
          rw [mul_assoc, hQθ]; ring
        rw [harg, sin_sq_add_int_pi]
      rw [hsin_num]
      have hq_ge1 : (1 : ℝ) ≤ |(qOf u : ℝ)| := by
        have hq_ne : qOf u ≠ 0 := by
          intro hq0
          have heq : u = rOf u := by have := hdecomp u; rw [hq0, zero_mul, zero_add] at this; exact this
          exact hu.2 (heq ▸ hr_mem u)
        have h1z : (1 : ℤ) ≤ |qOf u| := by
          rcases lt_or_gt_of_ne hq_ne with h | h
          · rw [abs_of_neg h]; omega
          · rw [abs_of_pos h]; omega
        exact_mod_cast h1z
      have h2q_pos : 0 < 2 * |(qOf u : ℝ)| - 1 := by linarith
      have hQθ_ge : |(qOf u : ℝ)| - 1 / 2 ≤ (Q : ℝ) * |θ| := by
        have h1 : (Q : ℝ) * |θ| = |(qOf u : ℝ) + ((rOf u : ℝ) - δ) / (L : ℝ)| := by
          rw [← abs_of_pos hQr, ← abs_mul, hQθ, add_comm]
        have h2 : |((rOf u : ℝ) - δ) / (L : ℝ)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hLr, div_le_iff₀ hLr]
          have := abs_le.mpr ⟨by linarith [hbr.1], hbr.2⟩
          linarith
        have h3 := abs_sub_abs_le_abs_sub (qOf u : ℝ) (-(((rOf u : ℝ) - δ) / (L : ℝ)))
        rw [sub_neg_eq_add, abs_neg] at h3
        linarith
      have hden_ge : (2 * (|qOf u| : ℝ) - 1) ^ 2 ≤ (Q : ℝ) ^ 2 * Real.sin (Real.pi * θ) ^ 2 := by
        have hcast : (|qOf u| : ℝ) = |(qOf u : ℝ)| := by exact_mod_cast Int.cast_abs.symm
        rw [hcast]
        have h1 : 2 * |(qOf u : ℝ)| - 1 ≤ (Q : ℝ) * |Real.sin (Real.pi * θ)| := by
          have := mul_le_mul_of_nonneg_left hjordan (le_of_lt hQr)
          linarith
        have hsq : (2 * |(qOf u : ℝ)| - 1) ^ 2 ≤ ((Q : ℝ) * |Real.sin (Real.pi * θ)|) ^ 2 := by nlinarith
        rw [mul_pow, sq_abs] at hsq
        exact hsq
      have hunif_bd :
          Real.sin (Real.pi * ((rOf u : ℝ) - δ) / (L : ℝ)) ^ 2 / ((Q : ℝ) ^ 2 * Real.sin (Real.pi * θ) ^ 2) ≤
          Real.sin (Real.pi * ((rOf u : ℝ) - δ) / (L : ℝ)) ^ 2 * (1 / ((2 * (|qOf u| : ℝ) - 1) ^ 2)) := by
        rw [mul_one_div]
        have h2q_pos' : 0 < 2 * (|qOf u| : ℝ) - 1 := by
          have hcast : (|qOf u| : ℝ) = |(qOf u : ℝ)| := by exact_mod_cast Int.cast_abs.symm
          linarith
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos h2q_pos' 2) hden_ge
      calc midSineKernel L (((rOf u : ℝ) - δ) / (L : ℝ)) *
            (Real.sin (Real.pi * ((rOf u : ℝ) - δ) / (L : ℝ)) ^ 2 / ((Q : ℝ) ^ 2 * Real.sin (Real.pi * θ) ^ 2))
          ≤ midSineKernel L (((rOf u : ℝ) - δ) / (L : ℝ)) *
            (Real.sin (Real.pi * ((rOf u : ℝ) - δ) / (L : ℝ)) ^ 2 * (1 / ((2 * (|qOf u| : ℝ) - 1) ^ 2))) :=
            mul_le_mul_of_nonneg_left hunif_bd (midSineKernel_nonneg L _)
        _ = _ := by ring
    have hprod_sum :
        ∑ u ∈ S2,
          (midSineKernel L (((rOf u : ℝ) - δ) / (L : ℝ)) *
            Real.sin (Real.pi * ((rOf u : ℝ) - δ) / (L : ℝ)) ^ 2) *
          (1 / ((2 * (|qOf u| : ℝ) - 1) ^ 2)) ≤
        (∑ r ∈ centeredRange L δ,
          midSineKernel L (((r : ℝ) - δ) / (L : ℝ)) *
            Real.sin (Real.pi * ((r : ℝ) - δ) / (L : ℝ)) ^ 2) *
        (∑ q ∈ Qset, (1 : ℝ) / ((2 * (|q| : ℝ) - 1) ^ 2)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have himg_sub : S2.image (fun u => (rOf u, qOf u)) ⊆ centeredRange L δ ×ˢ Qset := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
        exact Finset.mem_product.mpr ⟨hr_mem u, hq_mem u hu⟩
      have heq_img :
          ∑ u ∈ S2,
            (midSineKernel L (((rOf u : ℝ) - δ) / (L : ℝ)) *
              Real.sin (Real.pi * ((rOf u : ℝ) - δ) / (L : ℝ)) ^ 2) *
            (1 / ((2 * (|qOf u| : ℝ) - 1) ^ 2)) =
          ∑ p ∈ S2.image (fun u => (rOf u, qOf u)),
            (midSineKernel L (((p.1 : ℝ) - δ) / (L : ℝ)) *
              Real.sin (Real.pi * ((p.1 : ℝ) - δ) / (L : ℝ)) ^ 2) *
            (1 / ((2 * (|p.2| : ℝ) - 1) ^ 2)) := by
        refine Finset.sum_nbij (fun u => (rOf u, qOf u)) ?_ ?_ ?_ ?_
        · intro u hu; exact Finset.mem_image_of_mem _ hu
        · intro u₁ _ u₂ _ h
          have ⟨hr, hq⟩ := Prod.mk.inj h
          rw [hdecomp u₁, hdecomp u₂, hr, hq]
        · intro p hp; rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
        · intro _ _; rfl
      rw [heq_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ =>
        mul_nonneg (mul_nonneg (midSineKernel_nonneg L _) (sq_nonneg _)) (by positivity))
    have hfac1 :
        ∑ r ∈ centeredRange L δ,
          midSineKernel L (((r : ℝ) - δ) / (L : ℝ)) *
            Real.sin (Real.pi * ((r : ℝ) - δ) / (L : ℝ)) ^ 2 ≤
        Real.sin (Real.pi / (2 * (L : ℝ))) ^ 2 := by
      have hper : ∀ θ : ℝ, ∀ m : ℤ,
          midSineKernel L (θ + (m : ℝ)) * Real.sin (Real.pi * (θ + (m : ℝ))) ^ 2 =
          midSineKernel L θ * Real.sin (Real.pi * θ) ^ 2 := by
        intro θ m
        rw [midSineKernel_periodic L θ m]
        congr 1
        rw [mul_add, mul_comm Real.pi (m : ℝ), sin_sq_add_int_pi]
      have hrew := sum_centeredRange_eq_sum_fin (by omega : 1 ≤ L) δ
        (fun θ => midSineKernel L θ * Real.sin (Real.pi * θ) ^ 2) hper
      have harg_eq : ∀ r : ℤ, Real.pi * (((r : ℝ) - δ) / (L : ℝ)) = Real.pi * ((r : ℝ) - δ) / (L : ℝ) := by
        intro r; ring
      have harg_fin : ∀ v : Fin L, Real.pi * (((v : ℝ) - δ) / (L : ℝ)) = Real.pi * ((v : ℝ) - δ) / (L : ℝ) := by
        intro v; ring
      simp_rw [harg_eq, harg_fin] at hrew
      rw [hrew]
      have hpe : 4 * ∑ v : Fin L,
          midSineKernel L (((v : ℝ) - δ) / (L : ℝ)) * Real.sin (Real.pi * ((v : ℝ) - δ) / (L : ℝ)) ^ 2 =
          phaseError L (fun a => (midSineWeight L a : ℂ)) δ := by
        rw [Finset.mul_sum]; unfold phaseError midSineKernel
        apply Finset.sum_congr rfl; intro v _; ring
      have hpe_val := phaseError_midSine_exact hL δ
      have hsub_le : 1 - 2 * Real.cos (Real.pi * δ) ^ 2 / (L : ℝ) ≤ 1 := by
        have : 0 ≤ 2 * Real.cos (Real.pi * δ) ^ 2 / (L : ℝ) := by positivity
        linarith
      nlinarith [sq_nonneg (Real.sin (Real.pi / (2 * (L : ℝ))))]
    have hfac2 : ∑ q ∈ Qset, (1 : ℝ) / ((2 * (|q| : ℝ) - 1) ^ 2) ≤ 5 / 2 := by
      have hdisj : Disjoint (Finset.Icc (1 : ℤ) (Q : ℤ)) (Finset.Icc (-(Q : ℤ)) (-1)) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [Finset.sum_union hdisj]
      have hpos_eq : ∑ q ∈ Finset.Icc (1 : ℤ) (Q : ℤ), (1 : ℝ) / ((2 * (|q| : ℝ) - 1) ^ 2) =
          ∑ k ∈ Finset.Icc 1 Q, (1 : ℝ) / ((2 * (k : ℝ) - 1) ^ 2) := by
        refine Finset.sum_nbij Int.toNat ?_ ?_ ?_ ?_
        · intro q hq; have := Finset.mem_Icc.mp hq; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro q₁ hq₁ q₂ hq₂ h
          have h1 := Finset.mem_Icc.mp hq₁; have h2 := Finset.mem_Icc.mp hq₂; omega
        · intro k hk; have := Finset.mem_Icc.mp hk
          exact ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast k⟩
        · intro q hq
          have hq' := Finset.mem_Icc.mp hq
          have hz : |q| = (q.toNat : ℤ) := by
            rw [abs_of_pos (by omega), Int.toNat_of_nonneg (by omega)]
          have hab : (|q| : ℝ) = ((q.toNat : ℕ) : ℝ) := by exact_mod_cast hz
          rw [hab]
      have hneg_eq : ∑ q ∈ Finset.Icc (-(Q : ℤ)) (-1), (1 : ℝ) / ((2 * (|q| : ℝ) - 1) ^ 2) =
          ∑ k ∈ Finset.Icc 1 Q, (1 : ℝ) / ((2 * (k : ℝ) - 1) ^ 2) := by
        refine Finset.sum_nbij (fun q => (-q).toNat) ?_ ?_ ?_ ?_
        · intro q hq; have := Finset.mem_Icc.mp hq; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro q₁ hq₁ q₂ hq₂ h
          have h1 := Finset.mem_Icc.mp hq₁; have h2 := Finset.mem_Icc.mp hq₂
          have hc1 : ((-q₁).toNat : ℤ) = -q₁ := Int.toNat_of_nonneg (by omega)
          have hc2 : ((-q₂).toNat : ℤ) = -q₂ := Int.toNat_of_nonneg (by omega)
          have hz : ((-q₁).toNat : ℤ) = ((-q₂).toNat : ℤ) := by exact_mod_cast h
          omega
        · intro k hk; have := Finset.mem_Icc.mp hk
          exact ⟨-(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
        · intro q hq
          have hq' := Finset.mem_Icc.mp hq
          have hz : |q| = ((-q).toNat : ℤ) := by
            rw [abs_of_neg (by omega), Int.toNat_of_nonneg (by omega)]
          have hab : (|q| : ℝ) = (((-q).toNat : ℕ) : ℝ) := by exact_mod_cast hz
          rw [hab]
      rw [hpos_eq, hneg_eq, ← two_mul]
      exact two_mul_sum_inv_odd_sq_le Q
    calc ∑ u ∈ S2, topSineKernel L Q (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ))
        ≤ ∑ u ∈ S2,
            (midSineKernel L (((rOf u : ℝ) - δ) / (L : ℝ)) *
              Real.sin (Real.pi * ((rOf u : ℝ) - δ) / (L : ℝ)) ^ 2) *
            (1 / ((2 * (|qOf u| : ℝ) - 1) ^ 2)) := Finset.sum_le_sum hterm
      _ ≤ (∑ r ∈ centeredRange L δ,
            midSineKernel L (((r : ℝ) - δ) / (L : ℝ)) *
              Real.sin (Real.pi * ((r : ℝ) - δ) / (L : ℝ)) ^ 2) *
          (∑ q ∈ Qset, (1 : ℝ) / ((2 * (|q| : ℝ) - 1) ^ 2)) := hprod_sum
      _ ≤ Real.sin (Real.pi / (2 * (L : ℝ))) ^ 2 * (5 / 2) :=
          mul_le_mul hfac1 hfac2 (Finset.sum_nonneg (fun _ _ => by positivity)) (sq_nonneg _)
      _ = (5 / 2) * Real.sin (Real.pi / (2 * (L : ℝ))) ^ 2 := mul_comm _ _
  linarith

public theorem topSine_factorization_and_tail_bound_proof {L Q : ℕ} (hL : 2 ≤ L) (hQ : 1 ≤ Q) :
    (∀ θ : ℝ, topSineKernel L Q θ = midSineKernel L ((Q : ℝ) * θ) * unifKernel Q θ) ∧
    (∀ δ : ℝ, |δ| ≤ 1 / 2 → ∀ B : ℕ, 1 ≤ B → 2 * B < L →
      ∑ u ∈ (centeredRange (L * Q) δ).filter (fun u => (B : ℤ) < |u|),
        topSineKernel L Q (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ)) ≤
        1 / (3 * Real.pi ^ 2 * ((B : ℝ) + 1 / 2) ^ 3) +
        (5 / 2) * Real.sin (Real.pi / (2 * (L : ℝ))) ^ 2) :=
  ⟨topSineKernel_factorization hL hQ, fun _ hδ _ hB _ => topSine_tail_bound hL hQ hδ hB⟩

end Theorem4Proof

end ShorWindowed
