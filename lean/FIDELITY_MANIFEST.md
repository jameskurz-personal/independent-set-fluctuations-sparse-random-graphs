# Sparse Independent Sets: Statement-Fidelity and Lean 4.37.0 Audit Manifest

- **Toolchain:** `leanprover/lean4:v4.37.0`
- **Verification Verdict:** ALL 4 GATES PASSED (`SHA256SUMS.txt`, `lake build --wfail`, `lake env leanchecker --fresh -v Audit`, full axiom audit)
- **Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` across 100% of all declarations (zero `sorry`, zero `admit`, zero `native_decide`, zero `unsafe`, zero custom axioms, zero warnings).
- **Complete Inventory:** **74 / 74** public theorem declarations audited (**100% coverage**, zero omitted helpers): **25** in `UniversalTreeIdentity.lean` + **49** in `EdgeScaleAndBackboneCore.lean` (41 substantive theorems, 33 helper/structural lemmas).

## Explicit Paper-Only Boundaries (Zero Overclaims)

This standalone Lean 4.37.0 companion library formalizes exact finite-graph, combinatorial, and analytic cores of `paper/paper.tex`. It **does NOT** formalize or close the following paper-only asymptotic results:

- Coarse geometry, overlap dichotomy, single-menu exterior exchange, and deterministic batch deletion estimates (Section 2, Lemmas 2.1 and 2.2).
- Sharp location via edge-tilted admissible-set weighted second moments and comparison with the constant-survey 1RSB functional (Theorem 1.2, Section 3).
- Shared-star interpolation derivative upper bound `8` on `Var(alpha(G(N, d/N)))`, sequential Gaussian CLT, fixed-edge `G(N, m)` monotonicity sandwich, and Poisson-size Erdős-Rényi projection (Theorem 1.1 asymptotic limits, Proposition 1.3, Sections 4 and 5.2).
- Finite-size integral assembly of backbone superadditivity `H_{n+m} >= H_n + H_m - d`, likelihood-ratio stability for `B_N(x)`, and compulsory-pair asymptotic lower bound (Lemma 5.1(b) integration and Lemma 5.2).
- Poisson Mecke formula, Poisson KL/Pinsker total-variation estimate, logarithmic-density-one extraction `D_1(d)`, numerical crossover `d_* approx 19.367227`, and the conditional tree-chaos `L^infty` avalanche obstruction (asymptotic parts of Theorem 1.4(a)-(e), Section 6).

## Fidelity Breakdown

| Fidelity Category | Count |
|---|---:|
| `exact paper statement` | 29 |
| `finite core` | 9 |
| `algebraic sub-step` | 36 |
| **Total audited public theorems** | **74** |

## Verified SHA-256 Checksums

```text
af3c37a08dac431e1d2516e7671644f515ef025ef592f920b4e6dbc2f8d82ab7  UniversalTreeIdentity.lean
45b09d3a779dc339f795c3d0f6a0b70a288abd214e0686db43c3a9e1f3b7e9c7  EdgeScaleAndBackboneCore.lean
1f850ce1f41e70b477b7f3c9c39b97eae4ab537d4c7196f6ebadf7059018bb1f  Audit.lean
4f327ac875c9d460e1f25d8a96928ce16a6c0152b4b411e65fc0b93e339244e9  lakefile.toml
c90d4d9d08aff75d6b585bd58a0d07e62f0bf8d786b403c673f11603681bbd83  lake-manifest.json
32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e  lean-toolchain
```

## Per-Theorem Fidelity and Axiom Inventory (74/74 Public Theorems)

### Module 1: `UniversalTreeIdentity.lean` (25/25)

| # | Declaration | Fidelity | Helper? | Axioms | Scope Note |
|---:|---|---|---:|---|---|
| 1 | `card_le_indepNumOn` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Independent subset cardinality upper bound against induced `indepNum`. |
| 2 | `exists_indepSet_card_eq_indepNumOn` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Existence of an independent subset of `U` achieving `indepNumOn G U`. |
| 3 | `indepNumOn_eq_indepNum_univ` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Identification `indepNumOn G univ = G.indepNum`. |
| 4 | `indepNumOn_empty` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Base value `alpha(G[empty]) = 0`. |
| 5 | `indepNumOn_singleton` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Base value `alpha(G[{v}]) = 1`. |
| 6 | `indepNumOn_mono` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Monotonicity of induced independence number under subset inclusion. |
| 7 | `indepNumOn_insert_le` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Single-vertex insertion upper bound `alpha(G[U u {v}]) <= alpha(G[U]) + 1`. |
| 8 | `indepNumOn_insert_isolated` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Isolated vertex increment `alpha(G[U u {v}]) = alpha(G[U]) + 1` (Section 6.4). |
| 9 | `indepNumOn_karp_sipser_leaf` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Karp-Sipser leaf reduction `alpha(G[U u {v}]) = alpha(G[U \ {u}]) + 1` (Section 6.4). |
| 10 | `indepNumOn_insert_adj_pair` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Lemma 6.1 part 1: `alpha(G + x + y) = max(alpha(G + x), alpha(G + y))` for adjacent `x, y`. |
| 11 | `adjacent_second_difference_exact` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Lemma 6.1 part 2 (`lem:adj-d2`): `D^2_{x,y} alpha = -Delta_x alpha * Delta_y alpha`. |
| 12 | `indepNumOn_union_of_no_cross_edges` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Additivity of induced independence number across disjoint vertex sets with no cross edges. |
| 13 | `altIndepSum_eq_altIndepSumOn_univ` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Rewrite relating `altIndepSum G` to `altIndepSumOn G univ`. |
| 14 | `sum_powerset_split` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Inclusion-exclusion pairing of `W` and `insert v W` over `S.powerset`. |
| 15 | `sum_powerset_alt_eq_zero` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Vanishing alternating binomial sum over powerset of any nonempty finset. |
| 16 | `altIndepSumOn_isolated_eq_zero` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Subset-level vanishing `F(G[S]) = 0` when `|S| >= 2` and `S` has an isolated vertex. |
| 17 | `altIndepSumOn_leaf_recurrence` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact leaf-removal recurrence `F(G[S]) = -F(G[S \ {v}])` for `|S| >= 3` (Section 6.4). |
| 18 | `altIndepSumOn_disjoint_union_eq_zero` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Vanishing `F(G[A u B]) = 0` for nonempty disjoint subsets with no cross edges. |
| 19 | `altIndepSumOn_subset_indicator_cancel` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Section 6.4 indicator cancellation `sum_{U' <= U} (-1)^{|U|-|U'|} alpha(U' n S_1) = 1_{S_1=U} F(U)`. |
| 20 | `altIndepSumOn_of_isTree` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Strong induction proving `altIndepSumOn G S = (-1)^{|S|-1}` for induced trees. |
| 21 | `universal_tree_identity` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(e), eq. (42) (`eq:n5-tree`): `F(T) = (-1)^{|V|-1}` for every finite tree `T` (`T.IsTree`). |
| 22 | `altIndepSum_isolated_eq_zero` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Global isolated-vertex vanishing `F(G) = 0` for `|V| >= 2`. |
| 23 | `altIndepSum_leaf_recurrence` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Global leaf-removal recurrence `F(G) = -F(G[V \ {v}])` when `G.degree v = 1` and `|V| >= 3`. |
| 24 | `altIndepSum_disconnected_eq_zero` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Global vanishing `F(G) = 0` for every disconnected finite graph on a nonempty vertex set. |
| 25 | `forest_altIndepSum_dichotomy` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact finite forest dichotomy: `(-1)^{|V|-1}` on connected forests (trees), `0` on disconnected forests. |

### Module 2: `EdgeScaleAndBackboneCore.lean` (49/49)

| # | Declaration | Fidelity | Helper? | Axioms | Scope Note |
|---:|---|---|---:|---|---|
| 1 | `bernoulliWeight_nonneg` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Nonnegativity of Bernoulli product weights for `p in [0, 1]`. |
| 2 | `powersetExp_insert` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Single-coordinate expansion of Boolean-cube Bernoulli expectation. |
| 3 | `powersetExp_const_one` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Normalization `E_p[1] = 1` on `S.powerset`. |
| 4 | `powersetExp_card` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Exact mean `E_p[|E|] = |S| p` on `S.powerset`. |
| 5 | `powersetExp_card_sq` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Exact second moment `E_p[|E|^2] = |S| p (1 - p) + (|S| p)^2` on `S.powerset`. |
| 6 | `hasDerivAt_powersetExp` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact finite-cube Margulis-Russo derivative formula on `S.powerset`. |
| 7 | `mem_edgePairs_iff` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Characterization of non-diagonal unordered pairs in `Fin n`. |
| 8 | `edgeFinset_subset_edgePairs` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Inclusion `G.edgeFinset <= edgePairs n`. |
| 9 | `card_edgePairs` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Exact cardinality `|edgePairs n| = C(n, 2)`. |
| 10 | `edgeFinset_graphOfFinset` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Edge-set recovery from `graphOfFinset`. |
| 11 | `graphOfFinset_edgeFinset` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Graph recovery from `edgeFinset`. |
| 12 | `sum_simpleGraph_eq_sum_powerset` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Bijection converting sums over `SimpleGraph (Fin n)` to `(edgePairs n).powerset`. |
| 13 | `gnpWeight_nonneg` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Nonnegativity of `G(n, p)` graph weights for `p in [0, 1]`. |
| 14 | `gnpExp_eq_powersetExp` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Identification of `gnpExp` with `powersetExp (edgePairs n)`. |
| 15 | `gnpExp_const_one` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Normalization `gnpExp n p 1 = 1`. |
| 16 | `gnpExp_const` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Constant expectation `gnpExp n p c = c`. |
| 17 | `gnpExp_add` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Linearity of `gnpExp` under addition. |
| 18 | `gnpExp_const_mul` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Linearity of `gnpExp` under scalar multiplication. |
| 19 | `gnpVar_nonneg` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Nonnegativity of `gnpVar` for `p in [0, 1]`. |
| 20 | `gnpCov_eq_sub_mul` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Standard covariance identity `Cov(X, Y) = E[XY] - E[X] E[Y]`. |
| 21 | `gnpVar_linear_comb` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact variance expansion `Var(X + c Y) = Var(X) + 2 c Cov(X, Y) + c^2 Var(Y)` (Section 5.2). |
| 22 | `gnpSD_reverse_triangle` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Reverse triangle inequality for standard deviations (Section 5.2). |
| 23 | `gnpExp_edgeCount` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact edge-count mean `E_p[E_n] = C(n, 2) p`. |
| 24 | `gnpVar_edgeCount` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact edge-count variance `Var_p(E_n) = C(n, 2) p (1 - p)` (eq. (28)). |
| 25 | `hasDerivAt_gnpWeight_mul` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Pointwise weight derivative identity `p(1-p) w'(p) = (|E| - C(n,2) p) w(p)`. |
| 26 | `gnpCov_edgeCount_eq_deriv` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Exact edge-covariance identity `Cov_p(f, E) = p(1-p) (d/dp) E_p[f]` (eq. (28), Section 6.1). |
| 27 | `not_both_compulsory_of_adj` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Adjacent vertices cannot both belong to every maximum independent set. |
| 28 | `indepNum_add_edge_eq` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Lemma 5.1(a): adding non-edge `uv` drops `alpha(G)` by `1` iff `u, v` are both compulsory. |
| 29 | `card_pairBothCompulsory_eq` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact compulsory pair count equals `C(K(G), 2)`. |
| 30 | `one_sub_mul_deriv_gnpExp_indepNum` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Lemma 5.1(a) / eq. (26) cleared-denominator form `(1-p) (d/dp) E_p[alpha] = -B_n(p)`. |
| 31 | `hasDerivAt_gnpExp_indepNum` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Lemma 5.1(a) / eq. (26): `HasDerivAt` of `E_p[alpha]` equals `-B_n(p)/(1-p)` for `p != 1`. |
| 32 | `gnpCov_indepNum_edgeCount` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Eq. (28) (`eq:exact-cov`): exact identity `Cov_p(alpha(G), E_n) = -p B_n(p)`. |
| 33 | `gnpCov_indepNum_edgeCount_nonpos` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Non-positivity `Cov_p(alpha(G), E_n) <= 0` for `p in [0, 1]`. |
| 34 | `backbone_interpolation_integrand_ge_neg_d` | `algebraic sub-step` | no | `propext, Classical.choice, Quot.sound` | Lemma 5.1(b) (`eq:superadd`): deterministic integrand lower bound `-d`; path integration remains paper-only. |
| 35 | `summable_poissonWeight_mul_descFactorial` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Summability of Poisson falling-factorial moment series for every `r : N`. |
| 36 | `tsum_poissonWeight_mul_descFactorial` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Unconditional `tsum` Poisson falling-factorial moment `E[(M)_r] = Lambda^r`. |
| 37 | `poisson_charlier2_mean` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(a): exact Charlier polynomial mean `E[h(M)] = 0` for `h(M) = (M - Lambda)^2 - M`. |
| 38 | `poisson_charlier2_cov_id` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(a): exact orthogonality `E[M h(M)] = 0` (yielding `Cov(M, E - d M) = 0`). |
| 39 | `poisson_charlier2_var` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(a): exact Charlier variance `E[h(M)^2] = 2 Lambda^2`. |
| 40 | `poisson_etilde_var_exact` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(a): exact `Var(E - d M) = (Lambda d / 2)(1 - d/Lambda) + d^2 / 2`. |
| 41 | `backbone_var_lower_bound_cauchy_schwarz` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(b), eq. (38): Cauchy-Schwarz lower bound `x^2 + (2/d) y^2 >= 2(x + y)^2 / (d + 2)`. |
| 42 | `backbone_var_lower_bound_of_sum_ge` | `algebraic sub-step` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(b): implication `I <= x + y` -> `2 I^2 / (d + 2) <= x^2 + (2/d) y^2`. |
| 43 | `quad_am_upper_bound` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(c): quadratic inversion `m + (d/2) m^2 <= a_IS` -> `m <= a_m(d)`. |
| 44 | `strictMonoOn_mul_exp` | `algebraic sub-step` | no | `propext, Classical.choice, Quot.sound` | Strict monotonicity of `w -> w exp w` on `[0, infty)`. |
| 45 | `lambertW_unique` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(d): uniqueness of nonnegative solutions to `w exp w = s`. |
| 46 | `karp_sipser_branch_unique` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(d): uniqueness of nonnegative Karp-Sipser branch `w = exp(-s w)` for `s > 0`. |
| 47 | `lambert_branch_ode` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(d): exact ODE `w'(s) = -w(s)^2 / (1 + s w(s))` and `(d/ds)(s w + s^2 w^2 / 2) = w`. |
| 48 | `integral_two_log_div_self_exact` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(d): exact interval integral `int_{d/2}^d (2 log s / s) ds = (2 log 2) log d - (log 2)^2`. |
| 49 | `eight_log_two_scaling_identity` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Theorem 1.4(d), eq. (41): exact `8 log 2` scaling `(1/(d/2)^2) int_{d/2}^d (2 log s / s) ds`. |
