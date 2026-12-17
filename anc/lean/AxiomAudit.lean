import LaplacianFrustration

/-!
  Run `lake env lean AxiomAudit.lean`.
  Every theorem must report `does not depend on any axioms` or only standard core axioms.
-/

open LaplacianFrustration

#print axioms LaplacianPermanentFrustrationConjecture
#print axioms unit_clique_permanents_n2_to_n6
#print axioms conjecture_n2_exact
#print axioms directed_c3_collapse
#print axioms gap3_sos_identity
#print axioms conjecture_n3_weighted
#print axioms conjecture_n3_eq_iff
#print axioms unicyclic_triangle_matching_bound
#print axioms unicyclic_pentagon_matching_bound
#print axioms gap4_eq_two_P4
#print axioms P4_edge_symmetries
#print axioms P4_shift_identity
#print axioms Q2_nonneg_and_zero_iff
#print axioms Q3_artin_identity
#print axioms Q3_nonneg
#print axioms Q4_artin_identity
#print axioms Q4_nonneg
#print axioms Q4_pos_when_min_zero_and_pos_deg
#print axioms conjecture_n4_weighted
#print axioms conjecture_n4_eq_iff
#print axioms hilbert_dual_nonneg_on_all_parity_blocks
#print axioms hilbert_dual_strictly_neg_on_P4
#print axioms clique_splitting_strict_inequalities
#print axioms frustrationFloor_cube_ge_three_quarters_pow
#print axioms cactus_triangle_inductive_step
#print axioms cactus_pentagon_inductive_step
#print axioms bowtie_weighted_permanent_identities
#print axioms hilbert_dual_n5_nonneg_on_all_parity_blocks
#print axioms hilbert_dual_n5_strictly_neg_on_P5
#print axioms connected_phase_transition_n8_and_n12
