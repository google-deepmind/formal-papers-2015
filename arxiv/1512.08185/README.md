# Lean 4 Formalization of `arXiv:1512.08185v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of A. A. Lykov, V. A. Malyshev, and M. V. Melikian, *"Phase diagram for one-way traffic flow with local control"* (`arXiv:1512.08185v1`).

## Formalization Notes

The notes below record statement discrepancies and typographical slips observed while formalizing A. A. Lykov, V. A. Malyshev, and M. V. Melikian, *"Phase diagram for one-way traffic flow with local control"*, `arXiv:1512.08185v1` (`main.tex`). All seven quantitative and boundary discrepancies in Subsection 1 below are formally disproved on genuine carriers strictly under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_1512_08185/ErrataCounterexamples.lean), and the amended theorems (together with all downstream results) are proved in full under `namespace Papers.arxiv_1512_08185`.

### 1. Repaired Quantitative and Boundary Statement Discrepancies

#### 1.1 Lemma 2 (`main.tex:660–669`)

- **Literal statement**: For $f(t) = a e^{\lambda_+ t} + b e^{\lambda_- t} + c$ with $b, c > 0$, $a \in \mathbb{R}$, and $\lambda_- < \lambda_+ < 0$, the paper states $|f(t)| \le \max\{c, a + b + c\}$ for all $t \ge 0$.
- **Note**: When $a < 0$, $f$ attains a global minimum on $(0, \infty)$ that can lie strictly below $-\max\{c, a + b + c\}$. For instance, taking $a = -10$, $b = 10$, $c = 1$, $\lambda_- = -2$, $\lambda_+ = -1$, and $t = \ln 2$ satisfies $b, c > 0$, $a + b + c = 1 \ge 0$, and gives $f(\ln 2) = -\frac{3}{2}$, so $|f(\ln 2)| = \frac{3}{2} > 1 = \max\{1, 1\}$.
- **Lean 4 counterexample and formalization**:
  - Disproved in `Papers.arxiv_1512_08185.erratum_lemma_f_t_max`.
  - Amended in `Papers.arxiv_1512_08185.lemma_f_t_max` (showing $f(t) \le \max\{c, a + b + c\}$ for all $b \ge 0$ and $t \ge 0$) and `Papers.arxiv_1512_08185.lemma_f_t_max_abs` (yielding $|f(t)| \le \max\{c, a + b + c\}$ when $f(t) \ge 0$). In Lemma 1, the signed spacing deviation $x_k(t) = r_k(t) - d$ is bounded in absolute value via the triangle inequality as $0 \le |x_k(t)| \le f(t)$ in Equation (25), which automatically guarantees $f(t) \ge 0$ and directly requires only the one-sided upper bound $f(t) \le \max\{c, a + b + c\}$.

#### 1.2 Theorem 5 (`main.tex:456–474`)

- **Literal statement**: Under $\sqrt{2}\omega \le \alpha \le 2\omega$, $\omega \int_0^\infty |z_0(t) - vt|\,dt = \sigma a < \infty$, $\sum_{k=1}^\infty |z_k(0) + ka| \le \theta a$, and $\sum_{k=1}^\infty |\dot{z}_k(0) - v| \le \beta v$, the paper concludes $I \ge (1 - 2\eta)a$ and $S \le (1 + 2\eta)a$ with $\eta = 2(\theta + \beta v / (a\omega) + \sigma)$, without imposing any $L^\infty$ bound on $z_0(t) - vt$.
- **Note**: The $L^1$ integral bound $\omega \int_0^\infty |q_0(t)|\,dt \le \sigma a$ controls $|q_k(t)| \le \eta a$ for every $k \ge 1$ and $t \ge 0$, but leaves $|q_0(t)| = |z_0(t) - vt|$ unconstrained at $t = 0$. Consequently $r_1(0) = a + q_0(0) - q_1(0)$ can violate both $(1 - 2\eta)a \le I$ and collision-freeness $0 < I$. Choosing $\alpha = 2$, $\omega = 1$, $d = 1$, $v = 1$ ($a = 3$), $z_0(t) = t - 10 e^{-100t}$, and stationary initial data for $k \ge 1$ gives $\sigma = \frac{1}{30}$, $\theta = \beta = 0$, $\eta = \frac{1}{15}$, $\theta + \frac{\beta v}{a\omega} + \sigma = \frac{1}{30} < \frac{1}{4}$, and $r_1(0) = -7$.
- **Lean 4 counterexample and formalization**:
  - Disproved in `Papers.arxiv_1512_08185.erratum_th_stability_4`.
  - Tail spacings $r_k(t)$ ($k \ge 2$) satisfy $(1 - 2\eta)a \le r_k(t) \le (1 + 2\eta)a$ unconditionally without an $L^\infty$ leader hypothesis (`th_stability_4_tail`, `th_stability_4_tail_safety`).
  - Full chain stability ($k \ge 1$) holds unconditionally under the general $L^\infty$ hypothesis $|z_0(t) - vt| \le \delta a$ with radius $\max(\delta, \eta) + \eta$ (`th_stability_4_general`), and in particular recovers the paper's exact bounds $(1 - 2\eta)a \le I \le S \le (1 + 2\eta)a$ under $|z_0(t) - vt| \le \eta a$ (`th_stability_4`, `th_stability_4_safety`).

#### 1.3 Theorem 6 (`main.tex:483–501`)

- **Literal statement**: Under $\sqrt{2}\omega \le \alpha \le 2\omega$, $0 \le \theta \le 1$, $\beta, \sigma \ge 0$, and $\eta = 2(\theta + \beta/(\omega d) + \sigma)$, the paper asserts the strict inequalities $I > d(1 - \eta)$ and $S < d(1 + \eta)$.
- **Note**: For exact stationary equilibrium motion $z_k(t) = -k d$ ($\theta = \beta = \sigma = \eta = 0$), every spacing equals $d$, so $I = S = d$ and both strict inequalities fail.
- **Lean 4 counterexample and formalization**:
  - Disproved in `Papers.arxiv_1512_08185.erratum_th_stability_5`.
  - Non-strict bounds $(1 - \eta)d \le I \le S \le (1 + \eta)d$ hold for all $\theta, \beta, \sigma \ge 0$ (`th_stability_5`, `th_stability_5_safety`).
  - Because the sharp contour estimates prove an operator-norm constant strictly below $2$ (`max (6 / π) (1 + √2 / π) < 2`), the strict inequalities $(1 - \eta)d < I \le S < (1 + \eta)d$ genuinely hold whenever at least one perturbation is nonzero, i.e., $0 < \theta + \beta/(\omega d) + \sigma$ (`th_stability_5_strict`).

#### 1.4 Lemma 3 (`main.tex:823–840`, line 836)

- **Literal statement**: Line `main.tex:836` writes "If $\sqrt{2} \le \alpha \le 2\omega$ then $\sup_{k,t} |q_k(t)| \le Q' = 2a + \frac{2b}{\omega} + 2\omega Q$."
- **Note**: The left-hand threshold omits the factor $\omega$ (unlike Theorems 5 and 6, which state $\sqrt{2}\omega \le \alpha \le 2\omega$). When $\sqrt{2} \le \alpha < \sqrt{2}\omega$, the spectrum $\sigma(A)$ crosses strictly into the open right half-plane (so no contour $\Gamma \subset \{\mathrm{Re}(z) \le 0\}$ encloses $\sigma(A)$), and a single-particle velocity impulse yields unbounded growth. At $\alpha = 2, \omega = 10$ ($\sqrt{2} \le 2 \le 20$, $a = 0, b = 1, Q = 0$), $\sup_{k,t} |q_k(t)| = +\infty$.
- **Lean 4 counterexample and formalization**:
  - Disproved in `Papers.arxiv_1512_08185.erratum_lemma_q_k_system`.
  - Proved under the intended hypothesis $\sqrt{2}\omega \le \alpha \le 2\omega$ in `Papers.arxiv_1512_08185.isAuxiliarySolution_restricted_bound` (with sharp `< 2` constants).

#### 1.5 Theorem 7 (`main.tex:518–531`, line 522)

- **Literal statement**: Equation (19) at `main.tex:522` sets $z_k(0) = -ka$ and $\frac{dz_k}{dt}(0) = v$ for $k \ge 0$, alongside $z_0(t) = t v + \sin(\omega_0 t)$ ($\omega_0 \ne 0$).
- **Note**: Differentiating $z_0(t) = t v + \sin(\omega_0 t)$ at $t = 0$ gives $\dot{z}_0(0) = v + \omega_0 \ne v$, contradicting the $k = 0$ case of Equation (19).
- **Lean 4 counterexample and formalization**:
  - Disproved in `Papers.arxiv_1512_08185.erratum_th_instab_1` (and `initial_simplest_zero_velocity_ne`).
  - Amended in `Papers.arxiv_1512_08185.th_instab_1` (and `th_instab_1_infSpacing`, `exists_undamped_resonant_trafficSolution`) by restricting $\dot{z}_k(0) = v$ to follower particles $k \ge 1$ (valid for all $v \in \mathbb{R}$, generalizing $v > 0$).

#### 1.6 Theorem 8 (`main.tex:537–557`, proof lines `1170, 1183–1184, 1264, 1316, 1323–1328`)

- **Literal statement**: Under $\alpha < 2\omega$, $z_0(t) = vt$, equilibrium initial positions, $\dot{z}_1(0) = v + \varepsilon$, and $\dot{z}_k(0) = v$ ($k > 1$), the theorem writes along $t = \mu k$ ($\mu > 1/\tau$)
  $$z_{k+1}(t) - (vt - (k+1)a) \sim \frac{c}{\sqrt{k}} e^{k f(\mu)} \sin(\Omega(\mu)k + \phi_0(\mu))$$
  with stated $c = \varepsilon \sqrt{\frac{2\tau}{\pi \nu \mu}}$ and $\phi_0(\mu) = \arctan(\nu)$ (and the same $f(\mu)$ and $\Omega(\mu) = \nu - \arctan(\nu)$).
- **Note**: Two algebraic slips occur in the proof:
  1. Using Lemma 5 with $q_1(0) = 0$ and $p_1(0) = \varepsilon$ yields $l_1(z) = -\varepsilon (z^2 + \alpha z + \omega^2)^{-1}$, so the Bromwich integrand carries an extra factor $-(z^2 + \alpha z + \omega^2)^{-1}$ (`main.tex:1170` writes only $-\frac{\varepsilon}{2\pi i} \int_\Gamma e^{zt}\phi^k(z)\,dz$). At the saddle points, $z_\pm^2 + \alpha z_\pm + \omega^2 = \frac{2}{\mu^2}(1 \pm i\nu)$, which has modulus $\frac{2\tau}{\mu}$ because $1 + \nu^2 = \mu^2\tau^2$. Dividing by this factor scales the leading prefactor from $\varepsilon \sqrt{\frac{2\tau}{\pi\nu\mu}}$ to $\varepsilon \sqrt{\frac{\mu}{2\pi\tau\nu}}$.
  2. Line `main.tex:1316` writes $\arg(1 + i\nu) = \arg S''(z_-) + \frac{\pi}{2} = \phi_+$, omitting the factor $\frac{1}{2}$ in $\phi_+ = \frac{\pi}{2} - \frac{1}{2}\arg S''(z_+) = \frac{\pi}{2} - \frac{1}{2}\arctan(1/\nu) = \frac{\pi}{4} + \frac{1}{2}\arctan(\nu)$ whereas $\arg(1 + i\nu) = \arctan(\nu)$. Combining the saddle-axis phase $\phi_+$, the sign $-\varepsilon / (2\pi i)$, and the extra factor $(z_+^2 + \alpha z_+ + \omega^2)^{-1} = \frac{\mu}{2\tau} e^{-i \arctan\nu}$ changes the net phase shift to $\phi_0(\mu) = \frac{\pi}{4} - \frac{1}{2}\arctan(\nu)$ while leaving $f(\mu)$ and $\Omega(\mu) = \nu - \arctan(\nu)$ unchanged.
- **Lean 4 counterexample and formalization**:
  - Both the additive difference form and the normalized ratio form using the paper's stated $(c, \phi_0)$ are formally disproved on a genuine traffic solution ($\alpha = 0, \omega = 1, d = 1, v = 0, \varepsilon = 1, \mu = \frac{3}{2}$) in `Papers.arxiv_1512_08185.erratum_th_instab_2`.
  - Repaired with the exact leading amplitude `saddleAmp ε α ω μ = ε * √(μ / (2 * π * τ * ν))` and exact phase `saddlePhase α ω μ = π / 4 - (1 / 2) * arctan ν` in `Papers.arxiv_1512_08185.th_instab_2` (and `th_instab_2_ratio`, `th_instab_2_spacing`).

#### 1.7 Lemma 6 (`main.tex:1337–1345`)

- **Literal statement**: States "If $\alpha \le \sqrt{2}\omega$ there exists $\delta > 0$ such that for all $\mu \in (\frac{1}{r}, \frac{1}{r} + \delta)$, $f(\mu) > 0$" (note also the proof on line `1347` itself writes $\alpha < \sqrt{2}\omega$).
- **Note**: At the boundary $\alpha = \sqrt{2}\omega$, $\tau = \omega / \sqrt{2}$, $f(1/\tau) = h(1/\sqrt{2}) = 0$, and writing $u = \mu \omega / \sqrt{2} > 1$ for any $\mu > 1/\tau$ gives $f(\mu) = \ln u - (u - 1) < 0$. Hence no $\delta > 0$ makes $f(\mu) > 0$ on $(1/\tau, 1/\tau + \delta)$.
- **Lean 4 counterexample and formalization**:
  - Disproved for every $\omega > 0$ in `Papers.arxiv_1512_08185.erratum_lemma_f_mu`.
  - Repaired for strict $0 \le \alpha < \sqrt{2}\omega$ in `Papers.arxiv_1512_08185.lemma_f_mu`, which preserves Corollary 2 in full (`corollary_2`, `corollary_2_posPerturb`, `corollary_2_general_ic`).

---

### 2. Minor Typographical and Proof-Detail Notes (No Semantic Disproof Required)

The following typographical slips in `main.tex` do not invalidate any mathematical claim when read with context, and are handled directly in the formalization:

1. **`main.tex:309` (Theorem 2, part 1)**: Prints $v_k(t) = \dot{z}_k(0) > 0$ instead of $v_k(t) = \dot{z}_k(t) > 0$; formalized as `∀ k t, 0 ≤ t → 0 < derivWithin (z k) (Ici 0) t` (`th_stability_2_part1_pos`).
2. **`main.tex:491` (Theorem 6) & `main.tex:499`**: Prints $\ddot{z}(t)$ for $\ddot{z}_0(t)$ inside the leader $L^1$ integral, and includes an unused trailing token $x = \alpha/\omega$ in the definition of $\eta$; formalized with `z 0` (`th_stability_5`, `th_stability_5_strict`).
3. **`main.tex:568–573` (Post-Corollary 2 general IC remark)**: States tolerances $\epsilon_1, \epsilon_2 \ge 0$ without explicitly excluding $\epsilon_1 = \epsilon_2 = 0$ (where the equilibrium trajectory stays stationary); formalized as `corollary_2_general_ic` under `0 < ε₁ + ε₂`.
4. **`main.tex:912` (Proof of Lemma 3)**: Defines both disks with center $z_1$ ($K_2 = \{z \in \mathbb{C} : |z - z_1| \le \omega\}$); the second disk is centered at $z_2$, and `RestrictedContour.lean` constructs `GammaCont` symmetrically around `zPolePlus` and `zPoleMinus`.
5. **`main.tex:1002, 1012` (Proof of Theorem 7, Equations (40)–(41))**: For $\alpha = 0$ and $z_0(t) = vt + \sin(\omega_0 t)$, the spacing deviation $x_1(t) = r_1(t) - d = z_0(t) - z_1(t) - d$ satisfies $\ddot{x}_1 + \omega^2 x_1 = \ddot{z}_0(t) = -\omega_0^2 \sin(\omega_0 t)$ with $x_1(0) = 0$ and $\dot{x}_1(0) = \omega_0$ (nonzero initial velocity), whereas the stationary trajectory deviation $q_1(t) = z_1(t) - (vt - d) = \sin(\omega_0 t) - x_1(t)$ satisfies $\ddot{q}_1 + \omega^2 q_1 = \omega^2 \sin(\omega_0 t) = -(\omega^2 / \omega_0^2)\ddot{z}_0(t)$ with zero initial data $q_1(0) = \dot{q}_1(0) = 0$, giving $q_1(t) = \frac{\omega^2}{\omega^2 - \omega_0^2}\bigl(\sin(\omega_0 t) - \frac{\omega_0}{\omega}\sin(\omega t)\bigr)$ when $\omega_0^2 \ne \omega^2$. Equation (40) (`main.tex:1002`) instead prints $-\frac{1}{(\omega_0\omega)^2}\ddot{z}_0(t) = \frac{1}{\omega^2}\sin(\omega_0 t)$ with zero initial data, and Equation (41) (`main.tex:1012`) prints $\frac{1}{\omega^2 - \omega_0^2}\bigl(\sin(\omega_0 t) - \frac{\omega_0}{\omega}\sin(\omega t)\bigr) = q_1(t)/\omega^2$ (the zero-initial-data solution for right-hand side $\sin(\omega_0 t) = -\frac{1}{\omega_0^2}\ddot{z}_0(t)$, differing from $q_1(t)$ by a factor of $\omega^2$). Both exact nonresonant (`undamped_first_deviation_nonresonant`) and resonant (`undamped_first_deviation_resonant`) formulas for $q_1(t)$ and $x_1(t)$ are derived from first principles in `ResonanceInstability.lean`.
6. **`main.tex:1338` (Lemma 6) & `main.tex:1369` (Proof of Corollary 2)**: Line `1338` writes $1/r$ in place of $1/\tau$ (`underdampedTau`), and line `1369` assumes $\Omega(\mu)$ is irrational to invoke Weyl equidistribution. Notice `exists_freq_cos_pos_neg` proves directly via trigonometric rotation that for **every** $\Omega \in (0, \pi/2)$ (rational or irrational), both $\cos(k\Omega + \phi) \ge \sqrt{2}/2$ and $\cos(k\Omega + \phi) \le -\sqrt{2}/2$ occur for arbitrarily large integers $k$, making the proof completely elementary and valid for all $\mu > 1/\tau$ with $f(\mu) > 0$ and $\Omega(\mu) \in (0, \pi/2)$.

## Source & Attribution

- **Title**: *Phase diagram for one-way traffic flow with local control*
- **Author(s)**: A. A. Lykov, V. A. Malyshev, M. V. Melikian
- **Copyright**: Copyright © 2015 A. A. Lykov, V. A. Malyshev, M. V. Melikian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1512.08185 (`arXiv:1512.08185v1`); arXiv math-ph (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Statement Repairs

- **Pinned source**: `main.tex` (`arXiv:1512.08185v1`, submitted 2015-12-27; zero figures or external appendices). The LaTeX source is primarily in English with brief LyX Russian-language blocks (`\foreignlanguage{russian}`); all Lean 4 identifiers, docstrings, and documentation are in English while citing compiled theorem/equation numbers and lines from `main.tex`.
- **Lean kernel foundation**: Every declaration lives in `namespace Papers.arxiv_1512_08185` and compiles with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
- **Mathematical scope & statement repairs**: Every compiled definition, lemma, theorem, corollary, and remark in `main.tex` is formalized together with full proofs, and standing-hypothesis joint non-vacuity is verified by explicit witness theorems in [`ErrataCounterexamples.lean`](Papers/arxiv_1512_08185/ErrataCounterexamples.lean). Seven quantitative or boundary statements in the preprint contain repairable discrepancies (missing leader $L^\infty$ control in Theorem 5, strict inequality on stationary flow in Theorem 6, omitted $\omega$ in Lemma 3, $k \ge 0$ velocity initial condition in Theorem 7, missing $(z^2 + \alpha z + \omega^2)^{-1}$ and $\frac{1}{2}$ factor in the saddle-point asymptotic amplitude/phase of Theorem 8, negative-$a$ sign in Lemma 2, and boundary $\alpha = \sqrt{2}\omega$ in Lemma 6). For all seven items, the literal unedited statements are formally disproved on genuine carriers in `ErrataCounterexamples.lean`, and the sharp amended theorems (and all downstream results) are proved unconditionally under standard Lean axioms. See `## Formalization Notes` above for full details.

## Module Map

| Module | Role |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1512_08185/Defs.lean) | `IsC2OnIci`, `IsSecondOrderSol`, `IsTrafficSolution`, `IsAuxiliarySolution`, `EReal` spacing extrema `infSpacing`/`supSpacing`/`particleInfSpacing`, `eqSpacing`, `dStar`, `meanLength`, `LeaderBounds`, coordinate reductions |
| [`ODE.lean`](Papers/arxiv_1512_08185/ODE.lean) | Second-order ODE uniqueness, overdamped/critical/underdamped Duhamel kernels, global chain existence/uniqueness, exponential decay `auxiliarySolution_tendsto_zero`, `remark_finite_dim_asymptotic_stationary` |
| [`OverdampedStability.lean`](Papers/arxiv_1512_08185/OverdampedStability.lean) | Repaired Lemma 2 (`lemma_f_t_max` / `lemma_f_t_max_abs`), Lemma 1 (`lemma_mainLemma`), Theorems 1–3 (`th_stability_1`, `th_stability_2_part1`, `th_stability_2_part2`, `th_stability_3`), critical case Remark 2 (`remark_th3`), Corollary 1 (`corollary_th3`), Remark 3 (`remark_general_stab`) |
| [`FlowDensity.lean`](Papers/arxiv_1512_08185/FlowDensity.lean) | Smooth uniform finite-time bound Lemma 4 (`lemma_uniform_bound`), Theorem 4 (`th_dens`, `th_dens_const_of_bounded_vel`), stationary flow current, Remark 1 random-leader velocity limit (`remark_finite_dim_random_leader`) |
| [`Spectrum.lean`](Papers/arxiv_1512_08185/Spectrum.lean) | Banach space `TrafficPhaseSpace` (`ℓ^∞ × ℓ^∞`), `trafficOp`, Lemma 5 (`lemma_resolvent`), Theorem 9 (`theorem_specTh`), spectral corollaries, Remark 4 (`remark_not_dichotomic`), finite-dimensional `trafficOpFin` spectrum (Remark 1) |
| [`ResonanceInstability.lean`](Papers/arxiv_1512_08185/ResonanceInstability.lean) | Repaired undamped (`α = 0`) resonance Theorem 7 (`th_instab_1`, `th_instab_1_infSpacing`), joint witness `exists_undamped_resonant_trafficSolution`, disproof helper `initial_simplest_zero_velocity_ne` |
| [`ResolventContour.lean`](Papers/arxiv_1512_08185/ResolventContour.lean) | Large-circle contour integral representation `isAuxiliarySolution_eq_contour` for linear and leader-forced parts |
| [`BromwichIntegral.lean`](Papers/arxiv_1512_08185/BromwichIntegral.lean) | Bromwich vertical-line contour deformation for underdamped single-particle velocity and position perturbations |
| [`SaddlePointMethod.lean`](Papers/arxiv_1512_08185/SaddlePointMethod.lean) | Rigorous steepest-descent asymptotic `tendsto_saddleIntegral_scaled` along `a(μ) = -α/2 + 1/μ` via dominated convergence and complex Gaussian integration |
| [`SaddlePointInstability.lean`](Papers/arxiv_1512_08185/SaddlePointInstability.lean) | Repaired Theorem 8 (`th_instab_2` and ratio/spacing versions), repaired Lemma 6 (`lemma_f_mu`), non-irrational oscillation helper `exists_freq_cos_pos_neg`, Corollary 2 (`corollary_2`, `corollary_2_posPerturb`, `corollary_2_general_ic`) |
| [`RestrictedContour.lean`](Papers/arxiv_1512_08185/RestrictedContour.lean) | Piecewise closed contour `Γ` enclosing `σ(A)` in `{Re z ≤ 0}` for `√2 ω ≤ α ≤ 2ω`, with `‖φ(z)‖ ≤ 1` |
| [`RestrictedKernel.lean`](Papers/arxiv_1512_08185/RestrictedKernel.lean) | Proof that the `Γ`-contour integral kernel gives `isAuxiliarySolution_eq_gammaContour` |
| [`RestrictedStability.lean`](Papers/arxiv_1512_08185/RestrictedStability.lean) | Sharp `< 2` integral bounds, repaired Lemma 3 (`isAuxiliarySolution_restricted_bound`), repaired Theorem 5 (`th_stability_4_tail`, `th_stability_4`), repaired Theorem 6 (`th_stability_5`, `th_stability_5_strict`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_1512_08185/ErrataCounterexamples.lean) | 7 standard-Lean-axioms disproofs of literal preprint discrepancies and 10 standing-hypothesis non-vacuity witness theorems |

## Source-to-Lean Correspondence (`main.tex`)

All Lean identifiers below are in `namespace Papers.arxiv_1512_08185`.

| Compiled Source Item (`main.tex`) | Lean Declaration(s) | Status / Notes |
|:--- |:--- |:--- |
| Model ODE Equation (3), spacings `r_k, I, S`, bounds Equation (5) (`main.tex:118–208`) | `IsTrafficSolution`, `spacing`, `infSpacing`, `supSpacing`, `LeaderBounds`, `stationary_isTrafficSolution` | Direct formalization on `Ici 0` and `EReal` |
| Equilibrium spacing `a` Equation (7) (`main.tex:237–238`), `d^*` Equation (14) (`main.tex:335`) | `eqSpacing`, `dStar` | Exact algebraic formulas (`eqSpacing_apply`, `dStar_apply`) |
| Theorem 1, safety condition Equation (12) (`main.tex:247–275`) | `th_stability_1`, `th_stability_1_etacond`, `nonvacuity_th_stability_1` | Direct formalization (`α > 2ω`) |
| Remark 1 (`main.tex:277–300`) | `remark_finite_dim_spectrum`, `remark_finite_dim_asymptotic_stationary`, `remark_finite_dim_random_leader` | Covers finite-`N` spectrum, deterministic asymptotic stationarity, and stationary random-leader expected velocity |
| Theorem 2 (`main.tex:303–325`) | `th_stability_2_part1`, `th_stability_2_part1_iSup`, `th_stability_2_part1_pos`, `th_stability_2_part2`, `nonvacuity_th_stability_2_part1`, `nonvacuity_th_stability_2_part2` | Part 2 generalized to `θ, β ≥ 0`; typo `\dot{z}_k(0) > 0` at `main.tex:309` formalized as `0 < derivWithin (z k) (Ici 0) t` |
| Theorem 3 (`main.tex:339–354`) | `th_stability_3`, `nonvacuity_th_stability_3` | Direct formalization (`α > 2ω`) |
| Remark 2 (`main.tex:356–360`) | `remark_th3`, `nonvacuity_remark_th3` | Critical boundary `α = 2ω` with `θ = β = 0` |
| Corollary 1 (`main.tex:362–376`) | `corollary_th3`, `nonvacuity_corollary_th3` | Covers full range `α ≥ 2ω` |
| Remark 3 (`main.tex:378–391`) | `remark_general_stab`, `nonvacuity_remark_general_stab` | Existence of stabilizing `(α, ω, d)` for arbitrary `0 < A ≤ B, C ≥ 0` |
| Theorem 4, bounded-velocity & current notes (`main.tex:415–446`) | `meanLength`, `th_dens`, `th_dens_const_of_bounded_vel`, `stationary_flow_current`, `tendsto_stationary_flow_current`, `nonvacuity_th_dens` | Exact mean-length ODE + uniform bound proof |
| Theorem 5 (`main.tex:456–480`) | `erratum_th_stability_4`, `th_stability_4_tail`, `th_stability_4_general`, `th_stability_4`, `th_stability_4_safety`, `th_stability_4_tail_safety`, `nonvacuity_th_stability_4` | Repaired: `k ≥ 2` holds unconditionally; `k ≥ 1` requires `L^∞` leader bound `|z_0(t) - vt| ≤ η a` |
| Theorem 6 (`main.tex:483–506`) | `erratum_th_stability_5`, `th_stability_5`, `th_stability_5_strict`, `th_stability_5_safety`, `nonvacuity_th_stability_5` | Repaired: `≤` holds unconditionally (`η ≥ 0`), strict `<` holds for `0 < θ + β/(ω d) + σ` |
| Theorem 7 (`main.tex:518–531, 994–1016`) | `erratum_th_instab_1`, `initial_simplest_zero_velocity_ne`, `th_instab_1`, `th_instab_1_infSpacing`, `exists_undamped_resonant_trafficSolution` | Repaired: initial velocity equality in Equation (19) restricted to `k ≥ 1` (`z_0'(0) = v + ω_0 ≠ v`) |
| Theorem 8 (`main.tex:537–557, 1164–1328`) | `erratum_th_instab_2`, `th_instab_2`, `th_instab_2_ratio`, `th_instab_2_spacing`, `posPerturb_spacing_asymptotic`, `exists_velPerturb_trafficSolution` | Repaired: `saddleAmp = ε √(μ / (2π τ ν))` and `saddlePhase = π/4 - (1/2) arctan ν` |
| Corollary 2 & general IC note (`main.tex:559–573, 1364–1379`) | `corollary_2`, `corollary_2_posPerturb`, `corollary_2_general_ic`, `exists_freq_cos_pos_neg` | Proved without irrationality assumptions on `Ω(μ)`; general IC requires `0 < ε₁ + ε₂` |
| Lemma 1 (`main.tex:598–610`) | `lemma_mainLemma`, `lemma_mainLemma_sSup` | Core overdamped recurrence bound |
| Lemma 2 (`main.tex:660–669`) | `erratum_lemma_f_t_max`, `lemma_f_t_max`, `lemma_f_t_max_abs` | Repaired: upper bound without abs for `b ≥ 0`, and abs bound under `f(t) ≥ 0` |
| Lemma 3, Equation (32) (`main.tex:823–840`) | `erratum_lemma_q_k_system`, `isAuxiliarySolution_restricted_bound` | Repaired left endpoint from `√2 ≤ α` to `√2 ω ≤ α` |
| Lemma 4 (`main.tex:957–962`) | `lemma_uniform_bound` | Proved via the circular contour integral representation (`isAuxiliarySolution_eq_contour`) and smooth bump-function majorization in `FlowDensity.lean` |
| Theorem 9 (`main.tex:1024–1036`) | `theorem_specTh`, `specTh_cor_nonneg`, `specTh_cor_imag_mem`, `specTh_cor_imag_mem_interior`, `specTh_cor_imag` | Full spectrum characterization on `ℓ^∞ × ℓ^∞` |
| Lemma 5 (`main.tex:1045–1058`) | `lemma_resolvent`, `lemma_resolvent_apply` | Exact resolvent component recursion on `TrafficPhaseSpace` |
| Remark 4 (`main.tex:1149–1161`) | `remark_not_dichotomic` | Failure of exponential dichotomy (`0 ∈ σ(A)` for all `α, ω`) |
| Lemma 6 (`main.tex:1337–1345`) | `erratum_lemma_f_mu`, `lemma_f_mu` | Repaired: strict `α < √2 ω` (boundary `α = √2 ω` has `f(μ) < 0` for all `μ > 1/τ`) |

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_1512_08185
```
