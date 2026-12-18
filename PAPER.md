# Exact Analytic Theory and Machine-Checked Foundation for Sine-Windowed and Distributed Shor's Algorithm

**Author:** Saurabh Kumar (ORCID: 0009-0004-7944-3492)  
**Lean 4 Formalization:** `windowed-shor-ecc-lean` (Lean `v4.35.0` + Mathlib)

---

## Abstract

In *Quantum attacks on elliptic curve cryptography within the block times of most cryptocurrencies* ([arXiv:2612.13694](https://arxiv.org/abs/2612.13694), December 2026), Khattar, Zalcman, Ekerå, Babbush, and Gidney analyze distributing Shor's algorithm for the elliptic curve discrete logarithm problem (ECDLP) on `secp256k1` across either a classically networked fleet (via Ekerå's multi-run lattice post-processing [Eke26, Eke24]) or a quantumly networked fleet (via upfront cloned priming and twist-based superposition masking). Their classical-fleet resource estimate uses flat Hadamard superpositions ($n = 37$ machines, padding $\varsigma = 13$ qubits, simulated via Qunundrum for $\ge 99\%$ recovery probability with Babai nearest-plane post-processing). In Section II.3 they note the proposal of Guang, Xiong, Chen, and Gao ([arXiv:2611.31585](https://arxiv.org/abs/2611.31585)) to initialize the top window to a sine-like state and state preliminary AI-assisted estimates that $n = 19$ runs suffice for $\ge 99\%$ success probability, while noting the lack of a rigorous non-uniform analysis of Ekerå's multi-run tradeoffs.

This work develops a finite-sample analytic theory of discrete sine-windowed quantum Fourier transform (QFT) phase estimation and delivers a complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization of **ten unconditional theorems**: **two formalizations of `arXiv:2612.13694`** (Theorems 7–8), **four mixed theorems combining classical or prior results with new bounds, identities, or applications** (Theorems 1, 2, 6, and 9), and **four original analytic theorems** (Theorems 3, 4, 5, and 10):

1. **Midpoint Sine QFT Kernel & Finite-$N$ Quartic/Hadamard Bounds (Theorem 1 — Mixed: standard DSP closed form; original finite-$N$ bounds):** For every $N \ge 2$, we prove unit normalization, the classical DSP closed-form identity for the midpoint sine QFT probability kernel $P_{\sin, N}(\theta)$ (cf. Harris [Har78]), its exact half-bin value $P_{\sin, N}(\pm 1/(2N)) = 1/2$, the constant-1 quartic tail upper bound $P_{\sin, N}(u/N) \le \cos^2(\pi u) / (2\pi^2(u^2 - 1/4)^2)$ for all $1/2 < |u| \le N/2$, and the contrasting quadratic lower bound $P_{\mathrm{unif}, N}(u/N) \ge \sin^2(\pi u) / (\pi^2 u^2)$ for flat Hadamard registers.
2. **Discrete Wirtinger Optimality: Berry–Wiseman Uniqueness & Midpoint Minimax (Theorem 2 — Mixed: formalizes Berry–Wiseman [BW00] in conjuncts 2–3; original in conjuncts 1, 4–5):** For every $N \ge 2$ and every unit-norm state $\psi \in \mathbb{C}^N$, we derive an exact quadratic-form identity for the periodic phase error $\mathcal{E}_N(\psi, \delta) = \mathbb{E}_\psi[4\sin^2(\pi(v - \delta)/N)]$ (conjunct 1) and prove two complementary optimality theorems:
   - *Average-case uniqueness (formalizing Berry–Wiseman [BW00], conjuncts 2–3):* $(\mathcal{E}_N(\psi, \delta) + \mathcal{E}_N(\psi, \delta + 1/2))/2 \ge 4\sin^2(\pi/(2(N+1)))$, with equality for all $\delta \in \mathbb{R}$ **if and only if** $\psi$ equals the Dirichlet sine state up to a global phase.
   - *Worst-case minimax optimality (original, conjuncts 4–5):* $\mathcal{E}_N(\psi, 1/2) \ge 4\sin^2(\pi/(2N))$, attained by the midpoint sine state, which obeys the exact formula $\mathcal{E}_N(w^{\mathrm{mid}}, \delta) = 4\sin^2(\pi/(2N))(1 - 2\cos^2(\pi\delta)/N)$.
3. **Exact Finite-Telescoping Second Moment $\le 1/4$, Cubic Tail, and Truncated Fourth Moment (Theorem 3 — Original):** For every $N \ge 2$ and every fractional offset $|\delta| \le 1/2$, we prove unconditionally that $\sum_{u \in I_N(\delta)} P_{\sin, N}((u-\delta)/N) = 1$, that the tail beyond $|u| > B$ ($B \ge 1$) is at most $1/(3\pi^2(B + 1/2)^3)$, that the exact discrete second moment obeys $\mathbb{E}[(u - \delta)^2] \le 1/4$ (sharp, with exact equality $= 1/4$ at $\delta = 1/2$), and that the truncated fourth moment over $|u| \le B$ is at most $\frac{5}{48} + \frac{7}{6\pi^2} + \frac{9(B - 1)}{8\pi^2}$.
4. **Top-$w$-Bit Sine Kernel Factorization & Alias-Band Tail Bound (Theorem 4 — Original analysis of Guang et al.'s sine-window idea):** Modeling the top-$w$-bit sine priming of Guang et al. [GXCG26] (`arXiv:2612.13694` §II.3) with $L \ge 2$ coarse bins and $Q \ge 1$ uniform sub-bins, we prove $P_{\mathrm{top}, L, Q}(\theta) = P_{\sin, L}(Q\theta) \cdot P_{\mathrm{unif}, Q}(\theta)$ and the explicit central-plus-alias tail bound $\frac{1}{3\pi^2(B + 1/2)^3} + \frac{5}{2}\sin^2(\pi/(2L))$ for $1 \le B$ with $2B < L$.
5. **Multi-Run Ekerå–Shor Concentration & `secp256k1` Volume-Quotient Bounds (Theorem 5 — Original analysis of Guang et al.'s sine-window idea; Theorem 6 — Mixed: proves an unconditional volume-quotient version of the $n = 19$ estimate in `arXiv:2612.13694` §II.3):** Combining Theorems 3–4 with finite-sample Cantelli and Bennett inequalities, we prove **unconditional** lower bounds on $\Pr[\sum_{i=1}^n \mathrm{err}_i^2 < C]$ over all measured pairs `(j_i, k_i)` via the explicitly rounded statistic `ekeraLatticeErr` (using $\lfloor r j / M_1 + 1/2 \rfloor$, which agrees modulo $r$ with the latent peak index on the good-rounding event $|v_{1,i}| \le 2^{\varsigma - 1} - 1$) (Theorem 5). Instantiating Theorem 5 at `secp256k1`'s exact order $r$ ($m = 256, \ell = 16, w = 16$) proves unconditional lower bounds on the probability that the Gaussian-heuristic volume quotient $v_d$ (with $\nu = 0$, evaluated on `ekeraLatticeErr`) is below $2$ for every secret key $0 \le d < r$ (Theorem 6):
   - At **$(n = 20, \varsigma = 4)$**: $\Pr[v_d < 2] \ge 0.995$ (Cantelli, $B = 9, C = 108$).
   - At **$(n = 19, \varsigma = 5)$**: $\Pr[v_d < 2] \ge 0.99$ (Bennett, $B = 4, C = 42, \lambda = 16/81$).
   - *Scope note:* As in `arXiv:2612.13694` §II.2.2 and [Eke26], $v_d < 2$ is a **heuristic proxy** (under the Gaussian heuristic) for, not a proof of, successful lattice recovery of $d$; no classical lattice-reduction/CVP algorithm (Babai/LLL/BKZ) and no comparison with the $n = 37$ uniform-window Qunundrum simulation baseline are formalized.
6. **Cloned Priming Equivalence (Theorem 7 — Formalizes `arXiv:2612.13694` Theorem 1, with a mild generalization):** Formalizes `arXiv:2612.13694` Theorem 1 (which is already stated for a finite abelian parent group $\mathcal{G}$ and tree subtractions), mildly generalizing controlled shifts to arbitrary $G$-valued functions $f : \mathrm{Fin}\,K \to C \to G$ over any finite control type $C$, proving both the exact zero-sum hyperplane identity and exact equality of the control-register reduced density matrix with single-register sequential evaluation.
7. **Finite-Field Twist-Based Superposition Masking (Theorems 8–9):**
   - *Theorem 8 (Formalizes the algebraic core of `arXiv:2612.13694` Theorems 2–3, with exact counts):* Exact algebraic bijections and exact acceptance cardinalities $2|\mathrm{acc}| = (|K| - 1)|E_{a,b}^{\mathrm{aff}} \setminus \{y=0\}|$ (general short Weierstrass, $\mathrm{char}(K) \neq 2$) and the affine bijection and count $\gcd(6, |K|-1)|\mathrm{acc}| = (|K|-1)|\mathrm{weierstrassAff}\,0\,b|$ on $Y^2 = X^3 + b$ ($b \neq 0$) over **all** finite fields $K$ regardless of characteristic (with the nonsingular $j = 0$ elliptic-curve interpretation restricted to $\mathrm{char}(K) \notin \{2, 3\}$), plus explicit `secp256k1` arithmetic checks ($p \equiv 1 \pmod 6$, $7 \not\equiv 0 \pmod p$, $G_y^2 \equiv G_x^3 + 7 \pmod p$). Quantum circuit implementations, gate counts (squarings, cubings, inverses, multiplications), and qubit counts are not formalized.
   - *Theorem 9 (Mixed: formalizes classical Jacobi-quartic bijection [Was08, §2.5.3]; original inversion-free $j = 1728$ superposition-masking application & exact count):* For any $j = 1728$ elliptic curve $E_{a,0}: y^2 = x^3 + ax$ ($a \in K^\times, \mathrm{char}(K) \neq 2$), formalizes the classical birational bijection $(X, Y) \mapsto (2(Y + X^2),\, 4X(Y + X^2))$ from the Jacobi quartic $Y^2 = X^4 - a/4$ onto $E_{a,0}^{\mathrm{aff}} \setminus \{(0, 0)\}$ (Washington [Was08, §2.5.3]; cf. Billet–Joye [BJ03]), and applies it to inversion-free quartic-twist superposition masking with exact acceptance count $\gcd(4, |K| - 1)|\mathrm{acc}| = (|K| - 1)|E_{a,0}^{\mathrm{aff}} \setminus \{(0, 0)\}|$. Exact acceptance rates are $\frac{|K|-1}{\gcd(4, |K|-1)|K|^2}|E_{a,0}^{\mathrm{aff}} \setminus \{(0,0)\}|$ over $K^2$ (target $E_{a,0}^{\mathrm{aff}} \setminus \{(0,0)\}$) versus Theorem 8's $\frac{|E_{a,0}^{\mathrm{aff}} \setminus \{y=0\}|}{2|K|}$ over $K \times K^\times$ (target $E_{a,0}^{\mathrm{aff}} \setminus \{y=0\}$); $\approx 1/4$ vs. $\approx 1/2$ holds as a large-field asymptotic (small fields can reverse the order, e.g., over $\mathbb{F}_5$ with $a=1, b=0$, Theorem 8 accepts 0 pairs while Theorem 9 accepts 2).
8. **Exact Non-Asymptotic Pure-State Trace Distance Propagation (Theorem 10 — Original application of standard trace-distance identities for the state-preparation component of `arXiv:2612.13694` §IV.2):** Applying the standard pure-state trace-distance identity $\sqrt{1 - |\langle\psi|\phi\rangle|^2}$, tensor-product overlap multiplicativity, and unitary invariance to $(n-1)$-copy subset-uniform priming yields the exact formula $D(U|\Psi_S\rangle, U|\Psi_G\rangle) = \sqrt{1 - (1 - k/N)^{n-1}} \le \sqrt{(n-1)k/N} \le (n-1)\sqrt{k/N}$ under any exact permutation unitary $U$ on $(\mathrm{Fin}\,n \to G)$, instantiated at $n = 13, k = 1, N = \texttt{secp256k1\_r}$ to certify $D < 2^{-126}$. Exceptional-input errors in incomplete affine Weierstrass subtraction ($A = \mathcal{O}, B = \mathcal{O}, A_x = B_x$) are not modeled, and $k = 1, N = r$ assumes the unformalized identity $|E(\mathbb{F}_p)| = r$.

---

## 1. Midpoint Sine QFT Kernel and Discrete Wirtinger Optimality

### 1.1 Definitions
For $N \ge 2$ and $\psi : \mathrm{Fin}\,N \to \mathbb{C}$, the QFT outcome probability density at frequency $\theta \in \mathbb{R}$ is
$$P_N(\psi, \theta) = \frac{1}{N} \left| \sum_{a=0}^{N-1} \psi_a e^{2\pi i a \theta} \right|^2.$$
The **midpoint sine**, **Dirichlet sine**, **uniform (Hadamard)**, and **top-$w$-bit sine** ($L \ge 2, Q \ge 1$) states are
$$w_a^{\mathrm{mid}} = \sqrt{\frac{2}{N}} \sin\!\left(\frac{\pi(a + 1/2)}{N}\right), \qquad w_a^{\mathrm{dir}} = \sqrt{\frac{2}{N + 1}} \sin\!\left(\frac{\pi(a + 1)}{N + 1}\right),$$
$$w_a^{\mathrm{unif}} = \frac{1}{\sqrt{N}}, \qquad w_a^{\mathrm{top}} = \frac{1}{\sqrt{Q}}\, w_{\lfloor a / Q \rfloor}^{\mathrm{mid}} \quad (a \in \{0, \dots, LQ - 1\}).$$
Denote their QFT kernels by $P_{\sin, N}$, $P_{\mathrm{unif}, N}$, and $P_{\mathrm{top}, L, Q}$.

### 1.2 Theorem 1 (`ShorWindowed.midSineKernel_closed_form_and_quartic_bound`)
*For every $N \ge 2$:*
1. $\sum_{a=0}^{N-1} (w_a^{\mathrm{mid}})^2 = 1$.
2. *For every $\theta \in \mathbb{R}$ with $\sin^2(\pi\theta) \neq \sin^2(\pi/(2N))$,*
   $$P_{\sin, N}(\theta) = \frac{2 \sin^2(\pi/(2N)) \cos^2(\pi\theta) \cos^2(\pi N \theta)}{N^2 \big(\sin^2(\pi\theta) - \sin^2(\pi/(2N))\big)^2}.$$
3. $P_{\sin, N}(1/(2N)) = P_{\sin, N}(-1/(2N)) = 1/2$.
4. *For all $1/2 < |u| \le N/2$,*
   $$P_{\sin, N}\!\left(\frac{u}{N}\right) \le \frac{\cos^2(\pi u)}{2\pi^2 (u^2 - 1/4)^2}.$$
5. *For all $0 < |u| \le N/2$,*
   $$\frac{\sin^2(\pi u)}{\pi^2 u^2} \le P_{\mathrm{unif}, N}\!\left(\frac{u}{N}\right).$$

**Proof sketch (`ShorWindowed/SineKernel.lean`).** Writing $\sin(\pi(a+1/2)/N) = (e^{i\pi(a+1/2)/N} - e^{-i\pi(a+1/2)/N})/(2i)$ splits the QFT sum into two geometric series at angles $\pi(\theta \pm 1/(2N))$, recovering the standard DSP half-sine spectrum (cf. Harris [Har78]) and evaluating directly to $1/2$ at $\theta = \pm 1/(2N)$. For part (4), setting $t = \pi u / N \in (\pi/(2N), \pi/2]$ and $\alpha = \pi/(2N)$, the quartic upper bound reduces to showing
$$\frac{2\sin\alpha \cos t}{\sin^2 t - \sin^2\alpha} \le \frac{N}{\pi(u^2 - 1/4)},$$
proved in Lean via monotonicity of $z \mapsto \csc z - 1/z$ on $(0, \pi/2]$. Part (5) follows from $\sin^2(\pi u / N) \le (\pi u / N)^2$. $\square$

### 1.3 Theorem 2 (`ShorWindowed.discrete_wirtinger_dual_optimality`)
*Define the periodic phase error $\mathcal{E}_N(\psi, \delta) := \sum_{v=0}^{N-1} P_N(\psi, (v-\delta)/N)\cdot 4\sin^2(\pi(v-\delta)/N)$. For every $N \ge 2$ and every unit-norm $\psi \in \mathbb{C}^N$:*
1. $\mathcal{E}_N(\psi, \delta) = 2 - 2\operatorname{Re}\sum_{k=0}^{N-2} \overline{\psi_k}\psi_{k+1} - 2\operatorname{Re}\!\left(e^{-2\pi i \delta}\overline{\psi_0}\psi_{N-1}\right)$ for all $\delta \in \mathbb{R}$.
2. *Dirichlet average-case lower bound (formalizing Berry–Wiseman [BW00]):* $(\mathcal{E}_N(\psi, \delta) + \mathcal{E}_N(\psi, \delta + 1/2))/2 \ge 4\sin^2(\pi/(2(N+1)))$ for all $\delta \in \mathbb{R}$.
3. *Uniqueness (formalizing Berry–Wiseman [BW00]):* Equality holds in (2) for all $\delta \in \mathbb{R}$ iff $\exists \gamma \in \mathbb{C}$ with $|\gamma| = 1$ and $\psi_a = \gamma w_a^{\mathrm{dir}}$ for all $a$.
4. *Midpoint minimax lower bound:* $\mathcal{E}_N(\psi, 1/2) \ge 4\sin^2(\pi/(2N))$.
5. *Exact midpoint formula:* $\mathcal{E}_N(w^{\mathrm{mid}}, \delta) = 4\sin^2(\pi/(2N))(1 - 2\cos^2(\pi\delta)/N)$ for all $\delta \in \mathbb{R}$.

**Proof sketch (`ShorWindowed/SineKernel.lean`).** Writing $4\sin^2(\pi\theta) = 2 - e^{2\pi i \theta} - e^{-2\pi i \theta}$ and applying root-of-unity orthogonality over $v \in \mathrm{Fin}\,N$ yields identity (1): shifting the phase by $1/2$ flips the sign of the boundary term $e^{-2\pi i \delta}\overline{\psi_0}\psi_{N-1}$, so averaging $\delta$ and $\delta + 1/2$ cancels the boundary term completely and leaves the path Laplacian quadratic form $2 - 2\operatorname{Re}\sum_{k=0}^{N-2}\overline{\psi_k}\psi_{k+1}$, whose unique minimizer is the Berry–Wiseman Dirichlet sine state [BW00] (equivalently the Perron eigenvector of the path adjacency matrix). Both the Dirichlet lower bound (2)–(3) and the anti-periodic boundary lower bound (4) at $\delta = 1/2$ are proved via **exact discrete positive-weight sum-of-squares factorizations** (discrete Picone / Wirtinger identities):
$$(\text{quadratic form}) - \lambda_{\min} = \sum_{k=0}^{N-2} s_k s_{k+1} \left| \frac{\psi_{k+1}}{s_{k+1}} - \frac{\psi_k}{s_k} \right|^2 \ge 0$$
using strictly positive weights $s_k = \sin(\pi(k+1)/(N+1))$ (Dirichlet) and $s_k = \sin(\pi(k+1/2)/N)$ (anti-periodic midpoint, where the boundary term $\overline{\psi_0}\psi_{N-1}$ closes the cycle with sign $+1$). Because every factor $s_k s_{k+1} > 0$, equality forces $\psi_k / s_k$ to be constant in $k$, giving immediate uniqueness up to global phase $\gamma$ with $|\gamma| = 1$. $\square$

---

## 2. Exact Finite-Telescoping Moments, Cubic Tails, and Top-$w$-Bit Factorization

### 2.1 Theorem 3 (`ShorWindowed.midSine_exact_moments_and_tail`)
*For every $N \ge 2$ and $|\delta| \le 1/2$, over $I_N(\delta) = \{\lfloor \delta - N/2 \rfloor + 1, \dots, \lfloor \delta - N/2 \rfloor + N\}$:*
1. $\sum_{u \in I_N(\delta)} P_{\sin, N}((u-\delta)/N) = 1$.
2. $\sum_{u \in I_N(\delta),\, |u| > B} P_{\sin, N}((u-\delta)/N) \le \frac{1}{3\pi^2(B + 1/2)^3}$ for every $B \ge 1$.
3. $\sum_{u \in I_N(\delta)} (u - \delta)^2 P_{\sin, N}((u-\delta)/N) \le \frac{1}{4}$, with exact equality $= 1/4$ at $\delta = 1/2$.
4. $\sum_{u \in I_N(\delta),\, |u| \le B} (u - \delta)^4 P_{\sin, N}((u-\delta)/N) \le \frac{5}{48} + \frac{7}{6\pi^2} + \frac{9(B - 1)}{8\pi^2}$ for every $B \ge 1$.

**Proof sketch (`ShorWindowed/MomentsAndTopSine.lean`).**
- *Cubic tail (2):* For $x > 1/2$, $\frac{1}{(x^2 - 1/4)^2} \le \frac{1}{3}\!\left(\frac{1}{(x-1/2)^3} - \frac{1}{(x+1/2)^3}\right)$ telescopes over $k \ge B + 1$ on both sides $u > B$ and $u < -B$. Summing the two sides gives $\frac{\cos^2(\pi\delta)}{6\pi^2}\!\left((A-\delta)^{-3} + (A+\delta)^{-3}\right)$ with $A = B + 1/2 \ge 3/2$. Using $\cos(\pi\delta) \le 1 - 4\delta^2$ on $[0, 1/2]$ and clearing denominators yields $\cos^2(\pi\delta)((A-\delta)^{-3} + (A+\delta)^{-3}) \le 2/A^3$.
- *Exact finite-telescoping second moment (3):* At $\delta = \pm 1/2$, $P_{\sin, N}((u - 1/2)/N)$ is supported solely on $u \in \{0, 1\}$ with mass $1/2$ each, giving $(0 - 1/2)^2(1/2) + (1 - 1/2)^2(1/2) = 1/4$ identically for all $N \ge 2$. For $|\delta| < 1/2$, subtract $1/4 = \frac{1}{4}\sum P_{\sin, N}$ inside the sum: the central term $u = 0$ satisfies $(\delta^2 - 1/4) P_{\sin, N}(-\delta/N) \le -\frac{\cos^2(\pi\delta)}{2\pi^2(1/4 - \delta^2)}$ (via a matching lower bound on the main lobe $P_{\sin, N}(u/N)$ for $|u| < 1/2$), while the positive and negative tails $u \neq 0$ telescope exactly via
  $$\frac{1}{(k - \alpha)^2 - 1/4} = \frac{1}{k - \alpha - 1/2} - \frac{1}{k - \alpha + 1/2} \implies \sum_{k=1}^M \frac{1}{(k-\alpha)^2 - 1/4} \le \frac{1}{1/2 - \alpha}.$$
  Summing $\alpha = \delta$ and $\alpha = -\delta$ gives $\frac{1}{1/2 - \delta} + \frac{1}{1/2 + \delta} = \frac{1}{1/4 - \delta^2}$, canceling the central negative term identically for every finite $N \ge 2$.
- *Truncated fourth moment (4):* Split $(u-\delta)^4 = \frac{1}{4}(u-\delta)^2 + (u-\delta)^2((u-\delta)^2 - 1/4)$. The first part is $\le 1/16$ by (3); for the second part, $u = 0$ is nonpositive, the near/mid bins $|u| = 1$ contribute at most $\frac{1}{24} + \frac{7}{6\pi^2}$, and each of the at most $2(B - 1)$ bins with $2 \le |u| \le B$ contributes at most $\frac{9}{16\pi^2}$. $\square$

### 2.2 Theorem 4 (`ShorWindowed.topSine_factorization_and_tail_bound`)
*For all $L \ge 2$ and $Q \ge 1$:*
1. $P_{\mathrm{top}, L, Q}(\theta) = P_{\sin, L}(Q\theta) \cdot P_{\mathrm{unif}, Q}(\theta)$ for all $\theta \in \mathbb{R}$.
2. *For all $|\delta| \le 1/2$ and $B \ge 1$ with $2B < L$,*
   $$\sum_{\substack{u \in I_{LQ}(\delta) \\ |u| > B}} P_{\mathrm{top}, L, Q}\!\left(\frac{u - \delta}{LQ}\right) \le \frac{1}{3\pi^2(B + 1/2)^3} + \frac{5}{2}\sin^2\!\left(\frac{\pi}{2L}\right).$$

**Proof sketch (`ShorWindowed/MomentsAndTopSine.lean`).** Reindexing $a = \mathrm{hi}\cdot Q + \mathrm{lo}$ factors the QFT sum into a product of the $L$-point midpoint sine sum at $Q\theta$ and the $Q$-point uniform sum at $\theta$. Decomposing $u \in I_{LQ}(\delta)$ into $u = q L + r$ with $q \in \{-Q, \dots, Q\}$ and $r \in I_L(\delta)$ splits the tail into:
- the **central band** $q = 0$, where $P_{\mathrm{unif}, Q} \le 1$ reduces to Theorem 3's cubic bound $\le \frac{1}{3\pi^2(B+1/2)^3}$; and
- the **alias bands** $q \neq 0$, where $P_{\mathrm{unif}, Q}(\frac{qL + r - \delta}{LQ}) = \frac{\sin^2(\pi(r-\delta)/L)}{Q^2 \sin^2(\pi(qL+r-\delta)/(LQ))} \le \frac{4\sin^2(\pi(r-\delta)/L)}{4(2|q|-1)^2}$ (using $\sin x \ge \frac{2}{\pi}x$ on $[0, \pi/2]$ and distance to $qL$), summing over $r \in I_L(\delta)$ yields the exact phase error $\mathcal{E}_L(w^{\mathrm{mid}}, \delta) \le 4\sin^2(\pi/(2L))$ from Theorem 2, and summing over $q \neq 0$ yields $2\sum_{k=1}^Q \frac{1}{(2k-1)^2} \le \frac{5}{2}$ via elementary telescoping. $\square$

---

## 3. Multi-Run Ekerå–Shor Concentration and `secp256k1` Volume-Quotient Bounds

### 3.1 Theorems 5 & 6 (`ekera_multirun_concentration`, `secp256k1_fleet_reduction_certified`)
In Ekerå's multi-run general-DLP algorithm ([Eke26, §§6.1–6.2], [Eke24, §5.5], `arXiv:2612.13694` §II.2.2) with the top-window sine initialization of Guang et al. [GXCG26], each of $n$ independent machines executes a circuit with register lengths $M_1 = 2^{m+\varsigma}$ (top-$w$-bit sine primed) and $M_2 = 2^\ell$ (full midpoint sine primed), measuring $(j_i, k_i) \in \mathrm{Fin}\,M_1 \times \mathrm{Fin}\,M_2$ with ideal joint distribution
$$\Pr[(j, k)] = \frac{1}{r} \sum_{u=0}^{r-1} P_{M_1}\!\left(\psi_1, \frac{j}{M_1} + \frac{u}{r}\right) P_{M_2}\!\left(\psi_2, \frac{k}{M_2} - \frac{ud}{r}\right).$$
The **measured-pair rounded-index distance statistic** (which agrees modulo $r$ with the $\eta_i = 0$ latent distance from the lattice vector $u_d$ on the good-rounding event $|v_{1,i}| \le 2^{\varsigma - 1} - 1$, and depends on the secret $d$) is
$$\mathrm{err}(j, k) = M_2 \cdot \mathrm{dist}_{\mathbb{Z}}\!\left(\frac{k}{M_2} + \frac{d}{r}\left\lfloor \frac{rj}{M_1} + \frac{1}{2} \right\rfloor\right).$$
With $\nu = 0$ (rescaling $L^\nu$ by $2^{m+\varsigma-\ell}$ gives $V_{n+1}(R_d)/\det L^\nu = V_{n+1}(\sqrt{\sum \mathrm{err}_i^2 + (d/2^m)^2}) \cdot 2^{m - n\ell - \nu}$), Ekerå's Gaussian-heuristic volume quotient is
$$v_d = \mathrm{Vol}_{n+1}\!\left(\sqrt{\sum_{i=1}^n \mathrm{err}_i^2 + \left(\frac{d}{2^m}\right)^2}\right) \cdot \frac{2^m}{2^{n\ell}}.$$
Under the Gaussian heuristic (`arXiv:2612.13694` §II.2.2), $v_d < 2$ is heuristically used as a proxy for lattice post-processing success, rather than a formal proof that a classical CVP solver (e.g., Babai nearest-plane) recovers $d$.

**Proof sketch (`ShorWindowed/EkeraConcentration.lean`).**
1. Expanding the $n$-fold product of `ekeraJointProb` averages over all $r^n$ tuples $\mathbf{u} = (u_1, \dots, u_n) \in (\mathrm{Fin}\,r)^n$, reducing to a pointwise-in-$\mathbf{u}$ product distribution with independent coordinates.
2. For each fixed $u_i$, reindex $j_i$ into $I_{M_1}(\delta_{1,i})$ and $k_i$ into $I_{M_2}(\delta_{2,i})$. Whenever $|v_{1,i}| \le 2^{\varsigma - 1} - 1$ (which holds except with probability $\le p_\eta$ by Theorem 4), the rounding residual satisfies $\frac{r|v_{1,i} - \delta_{1,i}|}{M_1} < \frac{2^m \cdot 2^{\varsigma - 1}}{2^{m+\varsigma}} = \frac{1}{2}$, so $\lfloor r j_i / M_1 + 1/2 \rfloor$ recovers the exact integer multiple of $r$ minus $u_i$ (forcing $\eta_i = 0$) and $\mathrm{err}(j_i, k_i) = |v_{2,i} - \delta_{2,i}|$.
3. Truncating $X_i = \mathbf{1}_{|v_{2,i}| \le B} (v_{2,i} - \delta_{2,i})^2 \in [0, M_B]$ incurs per-run truncation mass $\le p_{\mathrm{trunc}}$ (Theorem 3), with $\mathbb{E}[X_i] \le 1/4$ and $\mathbb{E}[X_i^2] \le v_4$ (Theorem 3).
4. A union bound over the $n$ rounding events, $n$ truncation events, and $\{\sum_{i=1}^n X_i \ge C\}$ combined with finite-sample **Cantelli** and **Bennett** inequalities yields Theorem 5 unconditionally.
5. For `secp256k1` ($m = 256, \ell = 16, w = 16$, exact $r$), proving a volume-quotient ($\nu = 0, \eta_i = 0$) version of the $n = 19$ estimate stated in `arXiv:2612.13694` §II.3 (together with $n = 20, \varsigma = 4$):
   - At **$(n = 20, \varsigma = 4)$**, $\mathrm{Vol}_{21}(\sqrt{S}) = \frac{2^{11}\pi^{10}}{21!!} S^{10}\sqrt{S}$ gives $v_d < 1.87 < 2$ whenever $\sum \mathrm{err}_i^2 < 108$; Cantelli at $B = 9, C = 108$ yields failure probability $< 0.00453 < 0.005$, proving $\Pr[v_d < 2] \ge 0.995$.
   - At **$(n = 19, \varsigma = 5)$**, $\mathrm{Vol}_{20}(\sqrt{S}) = \frac{\pi^{10}}{10!} S^{10}$ gives $v_d < 1.982 < 2$ whenever $\sum \mathrm{err}_i^2 < 42$; Bennett at $B = 4, C = 42, \lambda = 16/81$ (where $\lambda M_B = 4$ is an exact integer) gives exponent $< -6$, yielding failure probability $< 0.0097 < 0.01$, proving $\Pr[v_d < 2] \ge 0.99$. $\square$

---

## 4. Distributed Priming, Twist-Based Masking, and Trace-Distance Propagation

### 4.1 Theorem 7 (`ShorWindowed.cloned_priming_abelian_equivalence`)
*Formalizes `arXiv:2612.13694` Theorem 1 (already stated for a finite abelian parent group $\mathcal{G}$ and tree subtractions), mildly generalized to arbitrary $G$-valued controlled shifts $f : \mathrm{Fin}\,K \to C \to G$ and arbitrary finite control types $C$:*
*For any finite abelian group $(G, +)$, finite control type $C$, $n \ge 1$, top-down cloning tree $\mathrm{parent} : \mathrm{Fin}(n-1) \to \mathrm{Fin}\,n$ with $\mathrm{parent}(k) \le k$, control amplitudes $\alpha : C \to \mathbb{C}$, and controlled group additions $f : \mathrm{Fin}\,K \to C \to G$ assigned to arbitrary registers $\mathrm{reg} : \mathrm{Fin}\,K \to \mathrm{Fin}\,n$:*
1. Applying the $n - 1$ reversible subtractions $A \leftarrow A - B$ along `parent` maps $|0\rangle \otimes |\Phi_G\rangle^{\otimes(n-1)}$ identically onto the uniform zero-sum hyperplane state $|\mathcal{H}_n\rangle = |G|^{-(n-1)/2} \sum_{\sum_i z_i = 0} |z\rangle$.
2. Applying `applyCtrlAdds f reg` and tracing out all $n$ work registers produces the exact same reduced density matrix $\rho(c_1, c_2)$ as sequential single-register evaluation `seqCtrlAdds f α`.

**Proof sketch (`ShorWindowed/ClonedPriming.lean`).** Induction on $k \in \{0, \dots, n-1\}$ tracks the invariant $\sum_{i \le k} z_i = 0$: each subtraction step `z (parent k) ↦ z (parent k) + z (k+1)` (in amplitude pullback) extends the sum from $i \le k$ to $i \le k + 1$ because `parent k ≤ k`. For the reduced density matrix, summing over $z \in (\mathrm{Fin}\,n \to G)$ with $\sum z_i = \sum_t f_t(c_1)$ and $\sum z_i = \sum_t f_t(c_2)$ vanishes unless $\sum_t f_t(c_1) = \sum_t f_t(c_2)$, in which case the hyperplane fiber has exact cardinality $|G|^{n-1}$, canceling the normalization factor $|G|^{-(n-1)}$. $\square$

### 4.2 Theorems 8 & 9 (`short_weierstrass_and_sextic_twist_masking`, `quartic_twist_jacobi_masking_j1728`)
- **Theorem 8** formalizes the algebraic core of `arXiv:2612.13694` Theorems 2–3 with exact bijections and exact acceptance counts: short Weierstrass quadratic-twist masking ($\mathrm{char}(K) \neq 2$, $2|\mathrm{acc}| = (|K|-1)|E_{a,b}^{\mathrm{aff}} \setminus \{y=0\}|$) and the sextic-scaling affine bijection and count ($\gcd(6, |K|-1)|\mathrm{acc}| = (|K|-1)|\mathrm{weierstrassAff}\,0\,b|$ on $Y^2 = X^3 + b$, $b \neq 0$) over **all** finite fields $K$ regardless of characteristic (the nonsingular $j = 0$ elliptic-curve interpretation holds for $\mathrm{char}(K) \notin \{2, 3\}$, whereas $Y^2 = X^3 + b$ is singular in characteristics 2 and 3), using $|\ker(s \mapsto s^k)| = \gcd(k, |K|-1)$ in $K^\times$, plus explicit `secp256k1` checks $p \equiv 1 \pmod 6$, $7 \not\equiv 0 \pmod p$, $G_y^2 \equiv G_x^3 + 7 \pmod p$. (Gate/qubit counts and circuit-level output-state uniformity from `arXiv:2612.13694` Theorems 2–3 are not formalized.)
- **Theorem 9** combines the classical Jacobi-quartic to Weierstrass birational equivalence (Washington [Was08, §2.5.3]; cf. Billet–Joye [BJ03]) with an inversion-free superposition-masking application and exact fiber count for $j = 1728$ curves. For any $j = 1728$ elliptic curve $E_{a,0}: y^2 = x^3 + ax$ ($a \in K^\times, \mathrm{char}(K) \neq 2$), let $c = -a/4$. Setting $u = 1/X, v = Y/X^2$ transforms the affine Jacobi quartic $C_c: Y^2 = X^4 + c$ into $v^2 = c u^4 + 1$, for which Washington §2.5.3 yields the **inversion-free polynomial bijection**
  $$\Phi(X, Y) = \big(2(Y + X^2),\, 4X(Y + X^2)\big) \quad \text{onto } E_{a,0}^{\mathrm{aff}} \setminus \{(0, 0)\},$$
  with rational inverse $(x, y) \mapsto (y/(2x),\, x/2 - (y/(2x))^2)$ well-defined on $E_{a,0}^{\mathrm{aff}} \setminus \{(0, 0)\}$ (since $x = 0 \implies y^2 = 0 \implies y = 0$). Scaling $(X, Y) \mapsto (s X, s^2 Y)$ by $s \in K^\times$ maps the quartic twist $s^4(Y^2 - X^4) = c$ bijectively onto $C_c$ and hence via $(X, Y) \mapsto (2s^2(Y + X^2),\, 4s^3 X(Y + X^2))$ onto $E_{a,0}^{\mathrm{aff}} \setminus \{(0, 0)\}$ with **zero modular inversions**. Counting fibers over $(K^\times)^4$ yields $\gcd(4, |K| - 1)|\mathrm{acc}| = (|K| - 1)|E_{a,0}^{\mathrm{aff}} \setminus \{(0, 0)\}|$, i.e., exact acceptance rate $\frac{|K|-1}{\gcd(4, |K|-1)|K|^2}|E_{a,0}^{\mathrm{aff}} \setminus \{(0, 0)\}|$ over $K^2$ (target set $E_{a,0}^{\mathrm{aff}} \setminus \{(0, 0)\}$), compared with Theorem 8's exact rate $\frac{|E_{a,0}^{\mathrm{aff}} \setminus \{y = 0\}|}{2|K|}$ over $K \times K^\times$ (target set $E_{a,0}^{\mathrm{aff}} \setminus \{y = 0\}$). In the large-field asymptotic ($|K| \to \infty$), this gives $\approx 1/4$ (for $|K| \equiv 1 \pmod 4$) versus $\approx 1/2$, trading asymptotic acceptance rate to eliminate modular inversion; on small fields the ordering can reverse (e.g., over $\mathbb{F}_5$ with $a = 1, b = 0$, $E_{1,0}^{\mathrm{aff}} = \{(0,0), (2,0), (3,0)\}$, so Theorem 8 yields $0$ accepted pairs while Theorem 9 yields $2$). $\square$

### 4.3 Theorem 10 (`ShorWindowed.subset_state_trace_distance_propagation`)
For any nonempty subset $S \subseteq G$ with $k = |G| - |S|$ omitted elements ($N = |G|$), the uniform subset state $|\Phi_S\rangle$ has overlap $\langle \Phi_S | \Phi_G \rangle = \sqrt{1 - k/N}$, so $D(|\Phi_S\rangle, |\Phi_G\rangle) = \sqrt{k/N}$. Because any exact permutation unitary $U \in \mathrm{Perm}(\mathrm{Fin}\,n \to G)$ preserves inner products, the $(n-1)$-copy primed initial states satisfy
$$D(U|\Psi_S\rangle, U|\Psi_G\rangle) = \sqrt{1 - \left(1 - \frac{k}{N}\right)^{n - 1}} \le \sqrt{\frac{(n - 1)k}{N}} \le (n - 1)\sqrt{\frac{k}{N}},$$
via Bernoulli's inequality $(1 - x)^m \ge 1 - mx$ and $\sqrt{m} \le m$ for $m \ge 1$. For `secp256k1` with $n = 13$ machines and $k = 1, N = \texttt{secp256k1\_r}$ (assuming the unformalized identity $|E(\mathbb{F}_p)| = r$), $\sqrt{1 - (1 - 1/r)^{12}} < 2^{-126}$. This gives an exact formula for the **state-preparation component** of `arXiv:2612.13694` §IV.2; exceptional-input errors in incomplete affine Weierstrass subtraction ($A = \mathcal{O}, B = \mathcal{O}, A_x = B_x$) are not modeled. $\square$

---

## 5. References

- **[BJ03]** O. Billet and M. Joye, *The Jacobi Model of an Elliptic Curve and Side-Channel Analysis*, AAECC-15, LNCS 2643, Springer (2003), pp. 34–42, `doi:10.1007/3-540-44828-4_5`.
- **[BW00]** D. W. Berry and H. M. Wiseman, *Optimal states and almost optimal adaptive measurements for quantum interferometry*, Phys. Rev. Lett. 85, 5098–5101 (2000), `arXiv:quant-ph/0009117`, `doi:10.1103/PhysRevLett.85.5098`.
- **[Eke24]** M. Ekerå, *On factoring integers, and computing discrete logarithms and orders, quantumly*, Ph.D. Thesis, KTH Royal Institute of Technology, Stockholm (2024), `urn:nbn:se:kth:diva-354170`.
- **[Eke26]** M. Ekerå, *Revisiting Shor's quantum algorithm for computing general discrete logarithms*, v6 (2026-11-16), `arXiv:1905.09084`.
- **[GXCG26]** Y. Guang, Y. Xiong, Y. Chen, and X. Gao, *How Small Can a Single Shor Run Be? Limits and Constructions for secp256k1* (2026), `arXiv:2611.31585`.
- **[Har78]** F. J. Harris, *On the use of windows for harmonic analysis with the discrete Fourier transform*, Proc. IEEE 66(1), 51–83 (1978), `doi:10.1109/PROC.1978.10837`.
- **[KZEBG26]** T. Khattar, A. Zalcman, M. Ekerå, R. Babbush, and C. Gidney, *Quantum attacks on elliptic curve cryptography within the block times of most cryptocurrencies* (2026), `arXiv:2612.13694`.
- **[Was08]** L. C. Washington, *Elliptic Curves: Number Theory and Cryptography*, 2nd ed., Chapman & Hall/CRC (2008), §2.5.3, `doi:10.1201/9781420071474`.

---

## 6. Verification

All ten theorems in [`Challenge.lean`](Challenge.lean) are proved completely in [`Solution.lean`](Solution.lean) and `ShorWindowed/*.lean` under Lean `v4.35.0` + Mathlib, with:
- **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**;
- `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` on all ten compared declarations;
- `Challenge.lean` self-contained over Mathlib imports only (279 lines, 18.7 KiB, zero custom `structure`/`inductive` definitions);
- Local pre-submission verification via `lake build` (0 errors, 0 warnings) and `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` (`Your solution is okay!` across the locally executed checkers: Lean paranoid kernel, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and Lean default kernel; separate from any Palomar Registry verification).
