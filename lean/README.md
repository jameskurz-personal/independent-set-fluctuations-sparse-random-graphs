# Lean 4.37.0 Companion Library

This directory contains a standalone Lean 4.37.0 formalization of exact finite-graph, combinatorial, and analytic cores from [`../paper/paper.tex`](../paper/paper.tex). All modules use Lean 4 `module` headers, compile cleanly under `lake build --wfail` (zero errors, zero warnings), pass independent kernel checking via `lake env leanchecker --fresh -v Audit`, and depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `admit`, `native_decide`, `unsafe`, or custom axioms.

## What is formalized (74 public theorems, 100% audited)

1. **`UniversalTreeIdentity.lean` (25 theorems):**
   - Full native Mathlib `SimpleGraph` proof of **Theorem 1.4(e), eq. (42)** (`universal_tree_identity`): for every finite tree $T$ (`T.IsTree`), $F(T) = \sum_{U \subseteq V(T)} (-1)^{|V|-|U|} \alpha(T[U]) = (-1)^{|V|-1}$, proved via Karp-Sipser leaf reduction (`indepNumOn_karp_sipser_leaf`) and the exact alternating leaf-removal recurrence (`altIndepSum_leaf_recurrence`).
   - Exact finite forest dichotomy (`forest_altIndepSum_dichotomy`): $F(H) = (-1)^{|V|-1}$ for every finite tree and $F(H) = 0$ for every disconnected finite graph or forest (including any graph on $|V| \ge 2$ with an isolated vertex).
   - Exact deterministic adjacent second-difference identity (**Lemma 6.1**, `adjacent_second_difference_exact`) and the inclusion-exclusion indicator cancellation used in Section 6.4 (`altIndepSumOn_subset_indicator_cancel`).

2. **`EdgeScaleAndBackboneCore.lean` (49 theorems):**
   - Exact finite `G(n, p)` probability space on `SimpleGraph (Fin n)`: variance projection (`gnpVar_linear_comb`), reverse triangle inequality for standard deviations (`gnpSD_reverse_triangle`), exact edge-count mean and variance (`gnpExp_edgeCount`, `gnpVar_edgeCount`), and the exact Margulis-Russo / edge-covariance identity (`gnpCov_edgeCount_eq_deriv`).
   - Exact pivotal-edge deletion characterization (`indepNum_add_edge_eq`), compulsory-backbone edge derivative (**Lemma 5.1(a), eq. (26)**, `hasDerivAt_gnpExp_indepNum`), exact covariance $\operatorname{Cov}_p(\alpha(G), E_n) = -p B_n(p) \le 0$ (**eq. (28)**, `gnpCov_indepNum_edgeCount`), and the deterministic integrand lower bound $-d$ of **Lemma 5.1(b)** (`backbone_interpolation_integrand_ge_neg_d`).
   - Unconditional `tsum` Poisson falling-factorial moments (`tsum_poissonWeight_mul_descFactorial`), degree-2 Charlier polynomial identities ($\mathbb{E}[h(M)] = 0$, $\mathbb{E}[M h(M)] = 0$, $\operatorname{Var}(h(M)) = 2\Lambda^2$), and exact $\operatorname{Var}(E - dM)$ identity (**Theorem 1.4(a)**, `poisson_etilde_var_exact`).
   - Exact Cauchy-Schwarz backbone variance lower bound $2 I^2 / (d + 2)$ (**Theorem 1.4(b)**, `backbone_var_lower_bound_cauchy_schwarz`), quadratic inversion $m \le a_m(d)$ (**Theorem 1.4(c)**, `quad_am_upper_bound`), Lambert-$W$ strict monotonicity, uniqueness, and ODE $w'(s) = -w(s)^2 / (1 + s w(s))$ (`lambert_branch_ode`), and the exact Lebesgue interval-integral $8 \log 2$ scaling identity (**Theorem 1.4(d), eq. (41)**, `eight_log_two_scaling_identity`).

3. **`Audit.lean`:** Checks exact types and prints axioms for all 74/74 public theorem declarations.

## Paper-only boundaries

All large-$N$ and large-$d$ asymptotic proofs (coarse geometry, batch deletion, admissible-set weighted second moments, the shared-star upper variance constant $8$, sequential Gaussian CLTs, the $G(N, m)$ monotonicity sandwich, Poisson Mecke/Pinsker bounds, logarithmic-density-one extraction, and the numerical crossover $d_* \approx 19.367227$) remain paper-only in [`../paper/paper.pdf`](../paper/paper.pdf). See [`FIDELITY_MANIFEST.md`](FIDELITY_MANIFEST.md) for the full 74-theorem inventory and scope notes.

## Reproducing the Lean verification

Requires Lean `v4.37.0` (pinned in `lean-toolchain`) and Mathlib `v4.37.0` (pinned in `lake-manifest.json`):

```sh
./verify_all.sh
```
