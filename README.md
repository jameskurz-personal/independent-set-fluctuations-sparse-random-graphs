# Variance, Edge Projections, and Gaussian Fluctuations of the Independence Number of Sparse Random Graphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

In a large sparse random graph of high average degree $d$, near-optimal independent sets shatter into exponentially many separated clusters, and standard concentration inequalities overshoot the true variance by nearly a factor of $d^2$. This manuscript establishes the exact leading variance constant and proves that, when network size $N$ grows first and average degree $d$ grows second, almost all of the variance of the independence number $\alpha(G(N, d/N))$ is explained linearly by random fluctuations in the total edge count $E_N$, yielding a Gaussian limit law with exact variance $(8 + o_d(1)) N (\log d)^2 / d^3$.

The same constant $8$ and edge-count mechanism were previously established in the polynomially growing degree range $n^{-4/5+\varepsilon} \le p \ll (\log n / n)^{2/3}$ ([Kurz, Hexagon 2612.08088v1](https://hexagonmath.org/2612.08088v1)); Bohman and Hofstad (`arXiv:2208.00117`, `arXiv:2410.05420`) and Chen and Guo (`arXiv:2612.44343`) established complementary anti-concentration and edge-count mechanisms, and Bohman and Hofstad (Theorem 3) and Chen and Guo (Proposition 5.5) found the same $4/e^2$ location shift at growing degree. What is new here is the constant-average-degree sequential regime ($N \to \infty$ first, then $d \to \infty$), raw second-moment convergence, and a sharper constant-degree location theorem with explicit root $\xi(d)$ and window $3\sqrt{\log d}/d$ matching the constant-survey one-step replica-symmetry-breaking (1RSB) correction term by term. The paper also proves unconditional fixed-$d$ moment identities, variance brackets, and the failure of endpoint ($t = 1$) self-averaging of $Q_1$ on a positive-measure set of degrees in $[e, 19.37]$ and on average at large $d$.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Exact finite-N verifier](scripts/verify_sparse_is.py) · [Lean 4 companion](lean/)

## Main results

All logarithms are natural. Let $A_N := \alpha(G(N, d/N))$ and $E_N := |E(G(N, d/N))|$.

1. **Exact edge-scale projection, variance constant, and sequential CLT (Theorem 1.1).** In the sequential limit $N \to \infty$ first and $d \to \infty$ second,
   $$\lim_{d \to \infty} \limsup_{N \to \infty} \frac{d^3}{N (\log d)^2}\,\operatorname{Var}\!\left(A_N + \frac{4 \log d}{d^2}\, E_N\right) = 0.$$
   Consequently, both $\liminf_{N\to\infty}$ and $\limsup_{N\to\infty}$ of $\frac{d^3}{N(\log d)^2}\operatorname{Var}(A_N)$ converge to $8$ as $d \to \infty$, and $(A_N - \mathbb{E} A_N)/\sigma_{N,d}$ (with $\sigma_{N,d} = \sqrt{8N}\log d / d^{3/2}$, or with $\sqrt{\operatorname{Var}(A_N)}$) converges sequentially in Kolmogorov distance to $\mathcal{N}(0, 1)$. For the fixed-edge graph $G(N, m)$ with $m = \lfloor \binom{N}{2} d/N \rfloor$, a two-sided monotonicity sandwich yields
   $$\lim_{d \to \infty} \limsup_{N \to \infty} \frac{d^3}{N (\log d)^2}\,\operatorname{Var}(\alpha(G(N, m))) = 0.$$
   *(Scope note: this is $o_d(1)$ per vertex on the edge scale, not $o(N)$ at any fixed $d$; at fixed $d > 0$, linearly many isolated $4$-vertex tree components switching between $K_{1,3}$ and $P_4$ force $\operatorname{Var}(\alpha(G(N, m))) = \Omega_d(N)$.)*

2. **Sharp location matching the constant-survey 1RSB correction (Theorem 1.2).** Let $y = y(d) > 0$ solve $y/2 + \log y = 1 + \log d$, and let $\xi(d)$ be the unique root near $y$ of the admissible-set rate equation $B_d(z) = d H_2(z/d) - \frac{z^2}{2} - (d - z)e^{-z}(1 + \frac{z}{2}) = 0$. Then
   $$\xi(d) = y(d) - \frac{y^2/2 + y^2/e^2 + y^3/(2e^2)}{d(1 + y/2)} + O\!\left(\frac{(\log d)^4}{d^2}\right) = y(d) - \left(\frac{4}{e^2} + o_d(1)\right)\frac{(\log d)^2}{d},$$
   and with probability tending to $1$ as $N \to \infty$ (for all sufficiently large fixed $d$),
   $$\left|\frac{d}{N}\,\alpha(G(N, d/N)) - \xi(d)\right| \le \frac{3\sqrt{\log d}}{d}.$$
   Remark 1.2 notes that the first correction $B_d(y)/(1 + y/2)$ agrees term by term with the constant-survey 1RSB variational functional (as an independent consistency check on $B_d$, not a proof of the 1RSB prediction).

3. **Poisson-size Erdős–Rényi projection and sequential CLT (Proposition 1.3).** For $\Pi \sim \mathcal{G}_{\mathrm{Pois}}(\Lambda, d/\Lambda)$ with $M \sim \mathrm{Poisson}(\Lambda)$ vertices and $V = \alpha(\Pi)$,
   $$\lim_{d \to \infty} \limsup_{\Lambda \to \infty} \frac{d^2}{\Lambda}\,\operatorname{Var}\!\left(V - \frac{2}{d}\, M\right) = 0,$$
   pinning both sequential variance endpoints to $(4 + o_d(1))\Lambda/d^2$ and giving a sequential Gaussian CLT.

4. **Unconditional fixed-$d$ identities, variance brackets, self-averaging failure, and tree chaos (Theorem 1.4).** For every fixed $d > 0$ in $\mathcal{G}_{\mathrm{Pois}}(\Lambda, d/\Lambda)$ with $\widetilde{E} = E - dM$ and insertion probability $Q_1(\Pi) = \mathbb{E}_W[\Delta_W \alpha(\Pi) \mid \Pi]$:
   - Exact orthogonal $(M, \widetilde{E})$ identity $\operatorname{Cov}(\alpha, \widetilde{E}) = -\frac{\Lambda d}{2}\mathbb{E}[Q_1^2]$, backbone superadditivity ($K_i/\Lambda_i$), and the unconditional lower bound $\liminf_{\Lambda\to\infty}\operatorname{Var}(\alpha)/\Lambda \ge \frac{2 I(d)^2}{d + 2}$ along every sequence $\Lambda \to \infty$.
   - Logarithmic-density-one upper bound $\limsup_{\Lambda \in \mathcal{D}_1}\operatorname{Var}(\alpha)/\Lambda \le \frac{a_m(d) + a_m(d)^2}{2} = (1 + o_d(1))\sqrt{\log d}/d$, via a self-contained Poisson-chaos chord inequality.
   - Proof that endpoint ($t = 1$) self-averaging of $Q_1$ fails for a positive-measure set of degrees in $[e, 19.37]$ and on average at large $d$: $\operatorname{Var}(Q_1(s))$ cannot vanish almost everywhere on $[e, 19.37]$ (contradicting the maximal-independent-set upper bound above $d_* \approx 19.367227$), and averaged over $s \in [d/2, d]$ and logarithmically over $\Lambda$, $\operatorname{Var}(Q_1)$ is at least $(8\log 2 - o_d(1))\log d / d^2 \gg m^2$.
   - Universal Tree Identity $F(T) = \sum_{U \subseteq V(T)} (-1)^{|V|-|U|}\alpha(T[U]) = (-1)^{|V|-1}$ for every finite tree $T$, yielding a conditional tree-chaos series that recovers $v_{\mathrm{tree}}(d) = w - \frac{1}{2} d w^2$ on $(0, e]$ and obstructs vanishing non-adjacent second differences whenever $2(I(d) - \limsup m) > 1/e$.

## Lean 4 companion

A standalone Lean 4.37.0 companion library in [`lean/`](lean/) kernel-verifies **74 public theorems** (41 substantive theorems and 33 structural helper lemmas across [`UniversalTreeIdentity.lean`](lean/UniversalTreeIdentity.lean) and [`EdgeScaleAndBackboneCore.lean`](lean/EdgeScaleAndBackboneCore.lean), all checked in [`Audit.lean`](lean/Audit.lean) with standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **Universal Tree Identity and forest dichotomy (`UniversalTreeIdentity.lean`, 25 theorems):** Full native Mathlib `SimpleGraph` proof of Theorem 1.4(e), eq. (42) ($F(T) = (-1)^{|V|-1}$ for every finite tree `T.IsTree`) via Karp-Sipser leaf reduction and the exact alternating leaf-removal recurrence, along with the exact forest dichotomy ($F(H) = 0$ on every disconnected finite graph or forest), Lemma 6.1 (deterministic adjacent second difference), and Section 6.4 indicator cancellation.
- **Finite edge-scale covariance, backbone derivative, and fixed-$d$ analytic cores (`EdgeScaleAndBackboneCore.lean`, 49 theorems):** Exact finite-$n$ `G(n, p)` variance projection, reverse triangle inequality, Margulis-Russo edge-covariance identity, pivotal-edge compulsory-backbone derivative (Lemma 5.1(a), eq. (26) and eq. (28): $\operatorname{Cov}_p(\alpha, E_n) = -p B_n(p) \le 0$), the deterministic integrand lower bound $-d$ of Lemma 5.1(b), unconditional `tsum` Poisson falling-factorial and degree-2 Charlier polynomial moments for Theorem 1.4(a), the $2 I^2 / (d + 2)$ Cauchy-Schwarz lower bound for Theorem 1.4(b), quadratic inversion $m \le a_m(d)$ for Theorem 1.4(c), and Lambert-$W$ uniqueness, ODE $w'(s) = -w(s)^2 / (1 + s w(s))$, and Lebesgue interval-integral $8 \log 2$ scaling core for Theorem 1.4(d).

**Paper-only boundary:** All large-$N$ and large-$d$ asymptotic proofs (coarse geometry, batch deletion, admissible-set weighted second moments, the shared-star upper variance constant $8$, sequential Gaussian CLTs, the $G(N, m)$ monotonicity sandwich, Poisson Mecke/Pinsker bounds, logarithmic-density-one extraction, and the numerical crossover $d_* \approx 19.367227$) remain paper-only in [`paper/paper.pdf`](paper/paper.pdf). See [`lean/FIDELITY_MANIFEST.md`](lean/FIDELITY_MANIFEST.md) for the complete 74-theorem inventory.

## Scope boundaries

- **Sequential limit only.** Theorems 1.1 and 1.2 and Proposition 1.3 take $N \to \infty$ (or $\Lambda \to \infty$) first and $d \to \infty$ second. No CLT or existence of a variance limit is proved at any individual fixed $d > e$, and no uniform diagonal regime $d = d(N) \to \infty$ is claimed.
- **No explicit finite threshold for $d$.** The coarse location parameters require $d \gg (\log d)^{67}$, so "sufficiently large $d$" is astronomically large and not accessible to simulation.
- **Verification boundary.** The main asymptotic theorems rest on conventional mathematical proofs in [`paper/paper.pdf`](paper/paper.pdf). Exact finite-graph, tree, and analytic cores (74 public theorems) are kernel-verified in [`lean/`](lean/), and the companion Python script [`scripts/verify_sparse_is.py`](scripts/verify_sparse_is.py) independently checks exact finite-$N$ algebraic identities, combinatorial edge bounds, tree alternating sums, and the fixed-$d$ numerical tables; no theorem relies on numerical output.

## Reproducing the checks

Run the zero-dependency Python 3 verifier (Python 3.10 or later; 3.9 supported), YAML metadata check, and temporary-directory LaTeX build:

```sh
./verify_all.sh
```

Or run the finite-$N$ verifier directly under strict warning mode:

```sh
python3 -B -W error scripts/verify_sparse_is.py
```

## Repository layout

- [`paper/`](paper/): Self-contained manuscript ([`paper.tex`](paper/paper.tex) and [`paper.pdf`](paper/paper.pdf)) and CC BY 4.0 notice ([`paper/LICENSE.md`](paper/LICENSE.md)).
- [`lean/`](lean/): Lean 4.37.0 companion library (`UniversalTreeIdentity.lean`, `EdgeScaleAndBackboneCore.lean`, `Audit.lean`, `FIDELITY_MANIFEST.md`, `formalization.yaml`, `SHA256SUMS.txt`, and `verify_all.sh`).
- [`scripts/`](scripts/): Zero-dependency stdlib Python 3 verifier [`verify_sparse_is.py`](scripts/verify_sparse_is.py).
- [`assets/`](assets/): Repository social preview card [`social-preview.png`](assets/social-preview.png).
- [`verify_all.sh`](verify_all.sh): One-command local runner matching [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

## Program Context

The constant-average-degree sparse regime of $G(N, d/N)$ beyond degree $e$ is the focus of this entry in **Program I (Random-Graph Coloring & Independent Sets)** ([`program-random-graph-coloring`](https://github.com/jameskurz-personal?tab=repositories&q=topic:program-random-graph-coloring)), proving exact $L^2$ edge projections, leading variance asymptotics, sequential Gaussian CLTs, and sharp 1RSB location corrections.

- **Growing and fixed densities:** [`chromatic-number-random-graphs`](https://github.com/jameskurz-personal/chromatic-number-random-graphs) (Paper I) and [`chromatic-number-dense-random-graphs`](https://github.com/jameskurz-personal/chromatic-number-dense-random-graphs) (Paper II) trace $\chi$ from sparse thresholds through every fixed $p \in (0, 1)$.
- **Related models:** [`chromatic-number-random-regular-graphs`](https://github.com/jameskurz-personal/chromatic-number-random-regular-graphs) and [`fractional-chromatic-number-random-graphs`](https://github.com/jameskurz-personal/fractional-chromatic-number-random-graphs) treat regular and fractional analogues.
- **Full directory:** Browse all seven research programs at [`jameskurz-personal`](https://github.com/jameskurz-personal/jameskurz-personal).

## About

**Authorship and AI disclosure.** I set the mathematical goals, directed the research, and take full responsibility for the work. AI systems contributed substantially to proof exploration, technical checking, exposition, and verification scripts. I have not independently verified every step of every analytic proof in `paper/paper.pdf` by hand, and the manuscript has not yet undergone external human peer review. Independent specialist scrutiny of Sections 2.5 and 3 in particular is welcomed at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Verification scripts and CI workflows are released under the [MIT License](LICENSE). The manuscript (`paper/paper.pdf`, `paper/paper.tex`), figures, and documentation are released under [CC BY 4.0](paper/LICENSE.md). Citation metadata is provided in [CITATION.cff](CITATION.cff).
