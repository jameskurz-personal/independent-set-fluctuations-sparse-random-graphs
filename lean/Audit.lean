module

public import UniversalTreeIdentity
public import EdgeScaleAndBackboneCore

/-!
# Complete 100% Axiom and Signature Audit for `UniversalTreeIdentity` and `EdgeScaleAndBackboneCore`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Verifies exact type signatures and axiom footprints for **100% of all public theorem declarations**
across both modules (25 in `UniversalTreeIdentity` + 49 in `EdgeScaleAndBackboneCore` = 74 total;
zero omitted helpers). Every declaration must depend strictly on
`[propext, Classical.choice, Quot.sound]` (or a subset thereof) with zero `sorry`, zero `admit`,
zero `native_decide`, zero `unsafe`, and zero warnings.
-/

-- ============================================================================
-- Module 1: SparseIS.UniversalTreeIdentity (25/25 public theorems audited)
-- ============================================================================

#check @SparseIS.UniversalTreeIdentity.card_le_indepNumOn
#print axioms SparseIS.UniversalTreeIdentity.card_le_indepNumOn
#check @SparseIS.UniversalTreeIdentity.exists_indepSet_card_eq_indepNumOn
#print axioms SparseIS.UniversalTreeIdentity.exists_indepSet_card_eq_indepNumOn
#check @SparseIS.UniversalTreeIdentity.indepNumOn_eq_indepNum_univ
#print axioms SparseIS.UniversalTreeIdentity.indepNumOn_eq_indepNum_univ
#check @SparseIS.UniversalTreeIdentity.indepNumOn_empty
#print axioms SparseIS.UniversalTreeIdentity.indepNumOn_empty
#check @SparseIS.UniversalTreeIdentity.indepNumOn_singleton
#print axioms SparseIS.UniversalTreeIdentity.indepNumOn_singleton
#check @SparseIS.UniversalTreeIdentity.indepNumOn_mono
#print axioms SparseIS.UniversalTreeIdentity.indepNumOn_mono
#check @SparseIS.UniversalTreeIdentity.indepNumOn_insert_le
#print axioms SparseIS.UniversalTreeIdentity.indepNumOn_insert_le
#check @SparseIS.UniversalTreeIdentity.indepNumOn_insert_isolated
#print axioms SparseIS.UniversalTreeIdentity.indepNumOn_insert_isolated
#check @SparseIS.UniversalTreeIdentity.indepNumOn_karp_sipser_leaf
#print axioms SparseIS.UniversalTreeIdentity.indepNumOn_karp_sipser_leaf
#check @SparseIS.UniversalTreeIdentity.indepNumOn_insert_adj_pair
#print axioms SparseIS.UniversalTreeIdentity.indepNumOn_insert_adj_pair
#check @SparseIS.UniversalTreeIdentity.adjacent_second_difference_exact
#print axioms SparseIS.UniversalTreeIdentity.adjacent_second_difference_exact
#check @SparseIS.UniversalTreeIdentity.indepNumOn_union_of_no_cross_edges
#print axioms SparseIS.UniversalTreeIdentity.indepNumOn_union_of_no_cross_edges
#check @SparseIS.UniversalTreeIdentity.altIndepSum_eq_altIndepSumOn_univ
#print axioms SparseIS.UniversalTreeIdentity.altIndepSum_eq_altIndepSumOn_univ
#check @SparseIS.UniversalTreeIdentity.sum_powerset_split
#print axioms SparseIS.UniversalTreeIdentity.sum_powerset_split
#check @SparseIS.UniversalTreeIdentity.sum_powerset_alt_eq_zero
#print axioms SparseIS.UniversalTreeIdentity.sum_powerset_alt_eq_zero
#check @SparseIS.UniversalTreeIdentity.altIndepSumOn_isolated_eq_zero
#print axioms SparseIS.UniversalTreeIdentity.altIndepSumOn_isolated_eq_zero
#check @SparseIS.UniversalTreeIdentity.altIndepSumOn_leaf_recurrence
#print axioms SparseIS.UniversalTreeIdentity.altIndepSumOn_leaf_recurrence
#check @SparseIS.UniversalTreeIdentity.altIndepSumOn_disjoint_union_eq_zero
#print axioms SparseIS.UniversalTreeIdentity.altIndepSumOn_disjoint_union_eq_zero
#check @SparseIS.UniversalTreeIdentity.altIndepSumOn_subset_indicator_cancel
#print axioms SparseIS.UniversalTreeIdentity.altIndepSumOn_subset_indicator_cancel
#check @SparseIS.UniversalTreeIdentity.altIndepSumOn_of_isTree
#print axioms SparseIS.UniversalTreeIdentity.altIndepSumOn_of_isTree
#check @SparseIS.UniversalTreeIdentity.universal_tree_identity
#print axioms SparseIS.UniversalTreeIdentity.universal_tree_identity
#check @SparseIS.UniversalTreeIdentity.altIndepSum_isolated_eq_zero
#print axioms SparseIS.UniversalTreeIdentity.altIndepSum_isolated_eq_zero
#check @SparseIS.UniversalTreeIdentity.altIndepSum_leaf_recurrence
#print axioms SparseIS.UniversalTreeIdentity.altIndepSum_leaf_recurrence
#check @SparseIS.UniversalTreeIdentity.altIndepSum_disconnected_eq_zero
#print axioms SparseIS.UniversalTreeIdentity.altIndepSum_disconnected_eq_zero
#check @SparseIS.UniversalTreeIdentity.forest_altIndepSum_dichotomy
#print axioms SparseIS.UniversalTreeIdentity.forest_altIndepSum_dichotomy

-- ============================================================================
-- Module 2: SparseIS.EdgeScaleAndBackboneCore (49/49 public theorems audited)
-- ============================================================================

#check @SparseIS.EdgeScaleAndBackboneCore.bernoulliWeight_nonneg
#print axioms SparseIS.EdgeScaleAndBackboneCore.bernoulliWeight_nonneg
#check @SparseIS.EdgeScaleAndBackboneCore.powersetExp_insert
#print axioms SparseIS.EdgeScaleAndBackboneCore.powersetExp_insert
#check @SparseIS.EdgeScaleAndBackboneCore.powersetExp_const_one
#print axioms SparseIS.EdgeScaleAndBackboneCore.powersetExp_const_one
#check @SparseIS.EdgeScaleAndBackboneCore.powersetExp_card
#print axioms SparseIS.EdgeScaleAndBackboneCore.powersetExp_card
#check @SparseIS.EdgeScaleAndBackboneCore.powersetExp_card_sq
#print axioms SparseIS.EdgeScaleAndBackboneCore.powersetExp_card_sq
#check @SparseIS.EdgeScaleAndBackboneCore.hasDerivAt_powersetExp
#print axioms SparseIS.EdgeScaleAndBackboneCore.hasDerivAt_powersetExp
#check @SparseIS.EdgeScaleAndBackboneCore.mem_edgePairs_iff
#print axioms SparseIS.EdgeScaleAndBackboneCore.mem_edgePairs_iff
#check @SparseIS.EdgeScaleAndBackboneCore.edgeFinset_subset_edgePairs
#print axioms SparseIS.EdgeScaleAndBackboneCore.edgeFinset_subset_edgePairs
#check @SparseIS.EdgeScaleAndBackboneCore.card_edgePairs
#print axioms SparseIS.EdgeScaleAndBackboneCore.card_edgePairs
#check @SparseIS.EdgeScaleAndBackboneCore.edgeFinset_graphOfFinset
#print axioms SparseIS.EdgeScaleAndBackboneCore.edgeFinset_graphOfFinset
#check @SparseIS.EdgeScaleAndBackboneCore.graphOfFinset_edgeFinset
#print axioms SparseIS.EdgeScaleAndBackboneCore.graphOfFinset_edgeFinset
#check @SparseIS.EdgeScaleAndBackboneCore.sum_simpleGraph_eq_sum_powerset
#print axioms SparseIS.EdgeScaleAndBackboneCore.sum_simpleGraph_eq_sum_powerset
#check @SparseIS.EdgeScaleAndBackboneCore.gnpWeight_nonneg
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpWeight_nonneg
#check @SparseIS.EdgeScaleAndBackboneCore.gnpExp_eq_powersetExp
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpExp_eq_powersetExp
#check @SparseIS.EdgeScaleAndBackboneCore.gnpExp_const_one
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpExp_const_one
#check @SparseIS.EdgeScaleAndBackboneCore.gnpExp_const
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpExp_const
#check @SparseIS.EdgeScaleAndBackboneCore.gnpExp_add
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpExp_add
#check @SparseIS.EdgeScaleAndBackboneCore.gnpExp_const_mul
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpExp_const_mul
#check @SparseIS.EdgeScaleAndBackboneCore.gnpVar_nonneg
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpVar_nonneg
#check @SparseIS.EdgeScaleAndBackboneCore.gnpCov_eq_sub_mul
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpCov_eq_sub_mul
#check @SparseIS.EdgeScaleAndBackboneCore.gnpVar_linear_comb
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpVar_linear_comb
#check @SparseIS.EdgeScaleAndBackboneCore.gnpSD_reverse_triangle
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpSD_reverse_triangle
#check @SparseIS.EdgeScaleAndBackboneCore.gnpExp_edgeCount
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpExp_edgeCount
#check @SparseIS.EdgeScaleAndBackboneCore.gnpVar_edgeCount
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpVar_edgeCount
#check @SparseIS.EdgeScaleAndBackboneCore.hasDerivAt_gnpWeight_mul
#print axioms SparseIS.EdgeScaleAndBackboneCore.hasDerivAt_gnpWeight_mul
#check @SparseIS.EdgeScaleAndBackboneCore.gnpCov_edgeCount_eq_deriv
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpCov_edgeCount_eq_deriv
#check @SparseIS.EdgeScaleAndBackboneCore.not_both_compulsory_of_adj
#print axioms SparseIS.EdgeScaleAndBackboneCore.not_both_compulsory_of_adj
#check @SparseIS.EdgeScaleAndBackboneCore.indepNum_add_edge_eq
#print axioms SparseIS.EdgeScaleAndBackboneCore.indepNum_add_edge_eq
#check @SparseIS.EdgeScaleAndBackboneCore.card_pairBothCompulsory_eq
#print axioms SparseIS.EdgeScaleAndBackboneCore.card_pairBothCompulsory_eq
#check @SparseIS.EdgeScaleAndBackboneCore.one_sub_mul_deriv_gnpExp_indepNum
#print axioms SparseIS.EdgeScaleAndBackboneCore.one_sub_mul_deriv_gnpExp_indepNum
#check @SparseIS.EdgeScaleAndBackboneCore.hasDerivAt_gnpExp_indepNum
#print axioms SparseIS.EdgeScaleAndBackboneCore.hasDerivAt_gnpExp_indepNum
#check @SparseIS.EdgeScaleAndBackboneCore.gnpCov_indepNum_edgeCount
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpCov_indepNum_edgeCount
#check @SparseIS.EdgeScaleAndBackboneCore.gnpCov_indepNum_edgeCount_nonpos
#print axioms SparseIS.EdgeScaleAndBackboneCore.gnpCov_indepNum_edgeCount_nonpos
#check @SparseIS.EdgeScaleAndBackboneCore.backbone_interpolation_integrand_ge_neg_d
#print axioms SparseIS.EdgeScaleAndBackboneCore.backbone_interpolation_integrand_ge_neg_d
#check @SparseIS.EdgeScaleAndBackboneCore.summable_poissonWeight_mul_descFactorial
#print axioms SparseIS.EdgeScaleAndBackboneCore.summable_poissonWeight_mul_descFactorial
#check @SparseIS.EdgeScaleAndBackboneCore.tsum_poissonWeight_mul_descFactorial
#print axioms SparseIS.EdgeScaleAndBackboneCore.tsum_poissonWeight_mul_descFactorial
#check @SparseIS.EdgeScaleAndBackboneCore.poisson_charlier2_mean
#print axioms SparseIS.EdgeScaleAndBackboneCore.poisson_charlier2_mean
#check @SparseIS.EdgeScaleAndBackboneCore.poisson_charlier2_cov_id
#print axioms SparseIS.EdgeScaleAndBackboneCore.poisson_charlier2_cov_id
#check @SparseIS.EdgeScaleAndBackboneCore.poisson_charlier2_var
#print axioms SparseIS.EdgeScaleAndBackboneCore.poisson_charlier2_var
#check @SparseIS.EdgeScaleAndBackboneCore.poisson_etilde_var_exact
#print axioms SparseIS.EdgeScaleAndBackboneCore.poisson_etilde_var_exact
#check @SparseIS.EdgeScaleAndBackboneCore.backbone_var_lower_bound_cauchy_schwarz
#print axioms SparseIS.EdgeScaleAndBackboneCore.backbone_var_lower_bound_cauchy_schwarz
#check @SparseIS.EdgeScaleAndBackboneCore.backbone_var_lower_bound_of_sum_ge
#print axioms SparseIS.EdgeScaleAndBackboneCore.backbone_var_lower_bound_of_sum_ge
#check @SparseIS.EdgeScaleAndBackboneCore.quad_am_upper_bound
#print axioms SparseIS.EdgeScaleAndBackboneCore.quad_am_upper_bound
#check @SparseIS.EdgeScaleAndBackboneCore.strictMonoOn_mul_exp
#print axioms SparseIS.EdgeScaleAndBackboneCore.strictMonoOn_mul_exp
#check @SparseIS.EdgeScaleAndBackboneCore.lambertW_unique
#print axioms SparseIS.EdgeScaleAndBackboneCore.lambertW_unique
#check @SparseIS.EdgeScaleAndBackboneCore.karp_sipser_branch_unique
#print axioms SparseIS.EdgeScaleAndBackboneCore.karp_sipser_branch_unique
#check @SparseIS.EdgeScaleAndBackboneCore.lambert_branch_ode
#print axioms SparseIS.EdgeScaleAndBackboneCore.lambert_branch_ode
#check @SparseIS.EdgeScaleAndBackboneCore.integral_two_log_div_self_exact
#print axioms SparseIS.EdgeScaleAndBackboneCore.integral_two_log_div_self_exact
#check @SparseIS.EdgeScaleAndBackboneCore.eight_log_two_scaling_identity
#print axioms SparseIS.EdgeScaleAndBackboneCore.eight_log_two_scaling_identity
