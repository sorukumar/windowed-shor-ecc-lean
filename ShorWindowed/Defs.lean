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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Core Definitions for Sine-Windowed and Distributed Shor's Algorithm

Exact mirror of all definitions in `Challenge.lean`.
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

end ShorWindowed
