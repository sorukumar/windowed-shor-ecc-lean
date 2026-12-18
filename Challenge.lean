/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Exact Analytic Theory and Machine-Checked Foundation for Sine-Windowed and Distributed Shor's Algorithm

States ten unconditional theorems (two formalizing `arXiv:2612.13694`, four combining classical or
prior results with new bounds/identities/applications, and four original analytic results):
- **Theorems 1–4:** Exact midpoint sine QFT kernel (standard DSP closed form) with finite-`N`
  quartic tail and flat-Hadamard bounds (Thm 1); Berry–Wiseman Dirichlet optimality (conjuncts 2–3)
  with new `δ / (δ + 1/2)` averaging, minimax, and midpoint identities (Thm 2); exact finite-`N`
  moments and cubic tail (Thm 3); and top-`w`-bit sine kernel factorization and alias-band bound
  analyzing Guang et al.'s sine-window idea (Thm 4).
- **Theorems 5–6:** Unconditional finite-sample Cantelli & Bennett lower bounds for the
  measured-pair rounded-index statistic `ekeraLatticeErr` (whose rounded index `⌊r j / M₁ + 1/2⌋`
  agrees modulo `r` with the latent peak on the good-rounding event `|v₁| ≤ 2^(ς-1) - 1`) (Thm 5),
  and `secp256k1` unconditional lower bounds on `Pr[ekeraVolQuotient < 2]` (`ν = 0`) at
  `(n = 20, ς = 4)` (`≥ 0.995`) and `(n = 19, ς = 5)` (`≥ 0.99`), proving a volume-quotient
  version of the `n = 19` estimate in `arXiv:2612.13694` §II.3 (a heuristic proxy for, not a proof
  of, recovering `d`) (Thm 6).
- **Theorems 7–10:** Formalization of `arXiv:2612.13694` Theorem 1 with arbitrary `G`-valued
  controlled shifts (Thm 7); algebraic core of Theorems 2–3 (`char(K) ≠ 2` quadratic-twist masking
  and all-characteristic affine sextic scaling on `weierstrassAff 0 b`, with `j = 0` elliptic-curve
  interpretation for `char(K) ∉ {2, 3}`, plus `secp256k1` checks) (Thm 8); classical Jacobi-quartic
  bijection (Washington §2.5.3) applied to inversion-free `j = 1728` masking with exact acceptance
  count (Thm 9); and standard pure-state trace-distance identities applied to the `(n-1)`-copy
  state-preparation component of §IV.2 and certified `secp256k1` bound `< 2^(-126)` (Thm 10).
-/

@[expose] public section

namespace ShorWindowed

noncomputable def midSineWeight (N : ℕ) (a : Fin N) : ℝ :=
  Real.sqrt (2 / (N : ℝ)) * Real.sin (Real.pi * ((a : ℝ) + 1 / 2) / (N : ℝ))
noncomputable def dirSineWeight (N : ℕ) (a : Fin N) : ℝ :=
  Real.sqrt (2 / ((N : ℝ) + 1)) * Real.sin (Real.pi * ((a : ℝ) + 1) / ((N : ℝ) + 1))
noncomputable def topSineWeight (L Q : ℕ) (a : Fin (L * Q)) : ℝ :=
  (1 / Real.sqrt (Q : ℝ)) *
    midSineWeight L ⟨a.val / Q, Nat.div_lt_of_lt_mul (Nat.mul_comm L Q ▸ a.isLt)⟩
noncomputable def qftProb (N : ℕ) (ψ : Fin N → ℂ) (θ : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ‖∑ a : Fin N, ψ a * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (θ : ℂ))‖ ^ 2
noncomputable def midSineKernel (N : ℕ) (θ : ℝ) : ℝ := qftProb N (fun a => (midSineWeight N a : ℂ)) θ
noncomputable def unifKernel (N : ℕ) (θ : ℝ) : ℝ := qftProb N (fun _ => ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) θ
noncomputable def topSineKernel (L Q : ℕ) (θ : ℝ) : ℝ := qftProb (L * Q) (fun a => (topSineWeight L Q a : ℂ)) θ
noncomputable def centeredRange (N : ℕ) (δ : ℝ) : Finset ℤ :=
  Finset.Ico (⌊δ - (N : ℝ) / 2⌋ + 1) (⌊δ - (N : ℝ) / 2⌋ + 1 + (N : ℤ))
noncomputable def phaseError (N : ℕ) (ψ : Fin N → ℂ) (δ : ℝ) : ℝ :=
  ∑ v : Fin N, qftProb N ψ (((v : ℝ) - δ) / (N : ℝ)) * (4 * Real.sin (Real.pi * ((v : ℝ) - δ) / (N : ℝ)) ^ 2)
noncomputable def distToInt (x : ℝ) : ℝ := |x - (⌊x + 1 / 2⌋ : ℝ)|
noncomputable def ekeraJointProb (r d M₁ M₂ : ℕ) (ψ₁ : Fin M₁ → ℂ) (ψ₂ : Fin M₂ → ℂ) (jk : Fin M₁ × Fin M₂) : ℝ :=
  (1 / (r : ℝ)) * ∑ u : Fin r,
    qftProb M₁ ψ₁ (((jk.1 : ℝ) / (M₁ : ℝ)) + ((u : ℝ) / (r : ℝ))) *
    qftProb M₂ ψ₂ (((jk.2 : ℝ) / (M₂ : ℝ)) - ((u : ℝ) * (d : ℝ) / (r : ℝ)))
noncomputable def ekeraLatticeErr (r d M₁ M₂ : ℕ) (jk : Fin M₁ × Fin M₂) : ℝ :=
  (M₂ : ℝ) * distToInt (((jk.2 : ℝ) / (M₂ : ℝ)) +
    ((d : ℝ) * (⌊((r : ℝ) * (jk.1 : ℝ) / (M₁ : ℝ)) + 1 / 2⌋ : ℝ) / (r : ℝ)))
noncomputable def ballVol (d : ℕ) (R : ℝ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) * R ^ d
noncomputable def ekeraVolQuotient (m ℓ n : ℕ) (sumSqErr dFrac : ℝ) : ℝ :=
  ballVol (n + 1) (Real.sqrt (sumSqErr + dFrac ^ 2)) * ((2 : ℝ) ^ m / (2 : ℝ) ^ (n * ℓ))

def secp256k1_p : ℕ := 2 ^ 256 - 2 ^ 32 - 977
def secp256k1_r : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def secp256k1_Gx : ℕ := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
def secp256k1_Gy : ℕ := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def applySubStep {G : Type*} [AddCommGroup G] {n : ℕ} (p c : Fin n) (ψ : (Fin n → G) → ℂ) : (Fin n → G) → ℂ :=
  fun z => ψ (Function.update z p (z p + z c))
def treeCloneAux {G : Type*} [AddCommGroup G] {n : ℕ} (parent : Fin (n - 1) → Fin n) :
    ℕ → ((Fin n → G) → ℂ) → ((Fin n → G) → ℂ)
  | 0, ψ => ψ
  | k + 1, ψ =>
    if hk : k < n - 1 then applySubStep (parent ⟨k, hk⟩) ⟨k + 1, Nat.add_lt_of_lt_sub hk⟩ (treeCloneAux parent k ψ)
    else treeCloneAux parent k ψ
def treeClone {G : Type*} [AddCommGroup G] {n : ℕ} (parent : Fin (n - 1) → Fin n)
    (ψ : (Fin n → G) → ℂ) : (Fin n → G) → ℂ := treeCloneAux parent (n - 1) ψ
noncomputable def initPrimingState (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (n : ℕ) (hn : 0 < n) (z : Fin n → G) : ℂ :=
  if z ⟨0, hn⟩ = 0 then (((1 / Real.sqrt (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ) else 0
noncomputable def hyperplaneState (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (n : ℕ) (z : Fin n → G) : ℂ :=
  if ∑ i : Fin n, z i = 0 then (((1 / Real.sqrt (Fintype.card G : ℝ)) ^ (n - 1) : ℝ) : ℂ) else 0
def applyCtrlAdds {C G : Type*} [AddCommGroup G] {n K : ℕ} (f : Fin K → C → G) (reg : Fin K → Fin n)
    (ψ : C → (Fin n → G) → ℂ) (c : C) (z : Fin n → G) : ℂ :=
  ψ c (fun i => z i - ∑ t : Fin K, if reg t = i then f t c else 0)
def seqCtrlAdds {C G : Type*} [AddCommGroup G] [DecidableEq G] {K : ℕ}
    (f : Fin K → C → G) (α : C → ℂ) (c : C) (g : G) : ℂ :=
  if g = ∑ t : Fin K, f t c then α c else 0
def reducedDensity {C W : Type*} [Fintype W] (ψ : C → W → ℂ) (c₁ c₂ : C) : ℂ :=
  ∑ w : W, ψ c₁ w * starRingEnd ℂ (ψ c₂ w)
noncomputable def subsetUniformState {G : Type*} [Fintype G] [DecidableEq G] (S : Finset G) (g : G) : ℂ :=
  if g ∈ S then ((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) else 0
noncomputable def pureTraceDist {X : Type*} [Fintype X] (ψ φ : X → ℂ) : ℝ :=
  Real.sqrt (1 - ‖∑ x : X, starRingEnd ℂ (ψ x) * φ x‖ ^ 2)
def weierstrassAff {K : Type*} [Field K] [Fintype K] [DecidableEq K] (a b : K) : Finset (K × K) :=
  Finset.univ.filter (fun p => p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b)
def jacobiQuarticAff {K : Type*} [Field K] [Fintype K] [DecidableEq K] (c : K) : Finset (K × K) :=
  Finset.univ.filter (fun p => p.2 ^ 2 = p.1 ^ 4 + c)

/-- **Theorem 1.** Exact midpoint sine QFT kernel (standard DSP form) & finite-`N` quartic/Hadamard bounds. -/
theorem midSineKernel_closed_form_and_quartic_bound {N : ℕ} (hN : 2 ≤ N) :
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
      Real.sin (Real.pi * u) ^ 2 / (Real.pi ^ 2 * u ^ 2) ≤ unifKernel N (u / N)) := by sorry

/-- **Theorem 2.** Discrete Wirtinger optimality (Berry–Wiseman Dirichlet uniqueness & midpoint minimax). -/
theorem discrete_wirtinger_dual_optimality {N : ℕ} (hN : 2 ≤ N)
    (ψ : Fin N → ℂ) (hψ : ∑ a : Fin N, ‖ψ a‖ ^ 2 = 1) :
    (∀ δ : ℝ, phaseError N ψ δ =
      2 - 2 * (∑ k : Fin (N - 1),
        starRingEnd ℂ (ψ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le N 1)⟩) *
          ψ ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩).re -
      2 * (Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ)) *
        starRingEnd ℂ (ψ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩) *
          ψ ⟨N - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hN) Nat.zero_lt_one⟩).re) ∧
    (∀ δ : ℝ, 4 * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 ≤
      (phaseError N ψ δ + phaseError N ψ (δ + 1 / 2)) / 2) ∧
    ((∀ δ : ℝ, (phaseError N ψ δ + phaseError N ψ (δ + 1 / 2)) / 2 =
      4 * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2) ↔
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ a : Fin N, ψ a = γ * (dirSineWeight N a : ℂ)) ∧
    4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 ≤ phaseError N ψ (1 / 2) ∧
    (∀ δ : ℝ, phaseError N (fun a => (midSineWeight N a : ℂ)) δ =
      4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 * (1 - 2 * Real.cos (Real.pi * δ) ^ 2 / (N : ℝ))) := by sorry

/-- **Theorem 3.** Exact normalization, cubic tail, sharp second moment `≤ 1/4`, and truncated 4th moment. -/
theorem midSine_exact_moments_and_tail {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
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
        5 / 48 + 7 / (6 * Real.pi ^ 2) + 9 * ((B : ℝ) - 1) / (8 * Real.pi ^ 2)) := by sorry

/-- **Theorem 4.** Top-`w`-bit sine kernel factorization and central + alias-band tail bound. -/
theorem topSine_factorization_and_tail_bound {L Q : ℕ} (hL : 2 ≤ L) (hQ : 1 ≤ Q) :
    (∀ θ : ℝ, topSineKernel L Q θ = midSineKernel L ((Q : ℝ) * θ) * unifKernel Q θ) ∧
    (∀ δ : ℝ, |δ| ≤ 1 / 2 → ∀ B : ℕ, 1 ≤ B → 2 * B < L →
      ∑ u ∈ (centeredRange (L * Q) δ).filter (fun u => (B : ℤ) < |u|),
        topSineKernel L Q (((u : ℝ) - δ) / ((L * Q : ℕ) : ℝ)) ≤
        1 / (3 * Real.pi ^ 2 * ((B : ℝ) + 1 / 2) ^ 3) +
        (5 / 2) * Real.sin (Real.pi / (2 * (L : ℝ))) ^ 2) := by sorry

/-- **Theorem 5.** Finite-sample Cantelli & Bennett concentration for sine-windowed multi-run Ekerå–Shor. -/
theorem ekera_multirun_concentration {m ℓ w ς n B r d : ℕ}
    (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (hw : 1 ≤ w) (hς : 2 ≤ ς) (hn : 1 ≤ n) (hB : 1 ≤ B)
    (hwm : w ≤ m + ς) (hςw : 2 ^ (ς - 1) < 2 ^ (w - 1)) (hBℓ : 2 * B < 2 ^ ℓ)
    (hr1 : 1 ≤ r) (hrm : r < 2 ^ m) (hd : d < r) {C : ℝ} (hC : (n : ℝ) / 4 < C) :
    let M₁ := 2 ^ (m + ς); let M₂ := 2 ^ ℓ
    let ψ₁ : Fin M₁ → ℂ := fun a =>
      (topSineWeight (2 ^ w) (2 ^ (m + ς - w))
        (a.cast ((congrArg (2 ^ ·) (Nat.add_sub_of_le hwm).symm).trans (Nat.pow_add 2 w (m + ς - w)))) : ℂ)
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
          (Real.exp (lam * M_B) - 1 - lam * M_B) / M_B ^ 2 * v₄) - lam * C) ≤ succProb) := by sorry

/-- **Theorem 6.** Unconditional `secp256k1` bounds on `Pr[ekeraVolQuotient < 2]` (`ν = 0`, rounded-index `ekeraLatticeErr`) at `(n = 20, ς = 4)` and `(n = 19, ς = 5)`. -/
theorem secp256k1_fleet_reduction_certified {d : ℕ} (hd : d < secp256k1_r) :
    (let M₁ := 2 ^ (256 + 4); let M₂ := 2 ^ 16
     let ψ₁ : Fin M₁ → ℂ := fun a =>
       (topSineWeight (2 ^ 16) (2 ^ 244)
         (a.cast ((congrArg ((2 : ℕ) ^ ·) (show 256 + 4 = 16 + 244 from rfl) :
           (2 : ℕ) ^ (256 + 4) = 2 ^ (16 + 244)).trans (pow_add 2 16 244))) : ℂ)
     let ψ₂ : Fin M₂ → ℂ := fun b => (midSineWeight M₂ b : ℂ)
     (995 : ℝ) / 1000 ≤ ∑ ω : Fin 20 → Fin M₁ × Fin M₂,
       if ekeraVolQuotient 256 16 20
           (∑ i : Fin 20, ekeraLatticeErr secp256k1_r d M₁ M₂ (ω i) ^ 2)
           ((d : ℝ) / (2 ^ 256 : ℝ)) < 2 then
         ∏ i : Fin 20, ekeraJointProb secp256k1_r d M₁ M₂ ψ₁ ψ₂ (ω i) else 0) ∧
    (let M₁ := 2 ^ (256 + 5); let M₂ := 2 ^ 16
     let ψ₁ : Fin M₁ → ℂ := fun a =>
       (topSineWeight (2 ^ 16) (2 ^ 245)
         (a.cast ((congrArg ((2 : ℕ) ^ ·) (show 256 + 5 = 16 + 245 from rfl) :
           (2 : ℕ) ^ (256 + 5) = 2 ^ (16 + 245)).trans (pow_add 2 16 245))) : ℂ)
     let ψ₂ : Fin M₂ → ℂ := fun b => (midSineWeight M₂ b : ℂ)
     (99 : ℝ) / 100 ≤ ∑ ω : Fin 19 → Fin M₁ × Fin M₂,
       if ekeraVolQuotient 256 16 19
           (∑ i : Fin 19, ekeraLatticeErr secp256k1_r d M₁ M₂ (ω i) ^ 2)
           ((d : ℝ) / (2 ^ 256 : ℝ)) < 2 then
         ∏ i : Fin 19, ekeraJointProb secp256k1_r d M₁ M₂ ψ₁ ψ₂ (ω i) else 0) := by sorry

/-- **Theorem 7.** Cloned priming equivalence (`arXiv:2612.13694` Thm 1, arbitrary `G`-valued shifts). -/
theorem cloned_priming_abelian_equivalence
    {G C : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype C] [DecidableEq C]
    {n K : ℕ} (hn : 0 < n) (parent : Fin (n - 1) → Fin n)
    (htree : ∀ k : Fin (n - 1), (parent k).val ≤ k.val)
    (α : C → ℂ) (f : Fin K → C → G) (reg : Fin K → Fin n) :
    treeClone parent (initPrimingState G n hn) = hyperplaneState G n ∧
    reducedDensity
      (applyCtrlAdds f reg (fun c z => α c * treeClone parent (initPrimingState G n hn) z)) =
    reducedDensity (seqCtrlAdds f α) := by sorry

/-- **Theorem 8.** Algebraic core of short Weierstrass (`char ≠ 2`) & affine sextic scaling (`all char`, `j = 0` EC for `char ∉ {2, 3}`) + `secp256k1` checks. -/
theorem short_weierstrass_and_sextic_twist_masking :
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
    secp256k1_Gy ^ 2 % secp256k1_p = (secp256k1_Gx ^ 3 + 7) % secp256k1_p := by sorry

/-- **Theorem 9.** Inversion-free `j = 1728` quartic-twist masking via classical Jacobi-quartic bijection. -/
theorem quartic_twist_jacobi_masking_j1728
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
    Nat.gcd 4 (Fintype.card K - 1) * acc.card = (Fintype.card K - 1) * E_nz.card := by sorry

/-- **Theorem 10.** Exact pure-state trace-distance propagation (state-preparation component of §IV.2). -/
theorem subset_state_trace_distance_propagation :
    (∀ {G : Type} [Fintype G] [DecidableEq G] (S : Finset G), S.Nonempty →
      pureTraceDist (subsetUniformState S) (subsetUniformState Finset.univ) =
        Real.sqrt (((Fintype.card G - S.card : ℕ) : ℝ) / (Fintype.card G : ℝ))) ∧
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G), S.Nonempty →
      ∀ {n : ℕ} (hn : 0 < n) (U : Equiv.Perm (Fin n → G)),
        let initS : (Fin n → G) → ℂ := fun z =>
          if z ⟨0, hn⟩ = 0 then ∏ i : Fin (n - 1), subsetUniformState S (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) else 0
        let initU : (Fin n → G) → ℂ := fun z =>
          if z ⟨0, hn⟩ = 0 then ∏ i : Fin (n - 1), subsetUniformState Finset.univ (z ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) else 0
        let k : ℝ := ((Fintype.card G - S.card : ℕ) : ℝ); let N : ℝ := (Fintype.card G : ℝ)
        pureTraceDist (fun z => initS (U.symm z)) (fun z => initU (U.symm z)) =
          Real.sqrt (1 - (1 - k / N) ^ (n - 1)) ∧
        pureTraceDist (fun z => initS (U.symm z)) (fun z => initU (U.symm z)) ≤
          Real.sqrt (((n - 1 : ℕ) : ℝ) * k / N) ∧
        pureTraceDist (fun z => initS (U.symm z)) (fun z => initU (U.symm z)) ≤
          ((n - 1 : ℕ) : ℝ) * Real.sqrt (k / N)) ∧
    Real.sqrt (1 - (1 - 1 / (secp256k1_r : ℝ)) ^ 12) < (2 : ℝ) ^ (-126 : ℤ) := by sorry

end ShorWindowed
