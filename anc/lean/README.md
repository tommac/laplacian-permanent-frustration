# LaplacianFrustration (Lean 4.35.0)

Zero-dependency Lean 4.35.0 formalization accompanying *Laplacian Permanent Frustration and Extremal Clique Partitions of Weighted Graphs* (Tom Maciejewski, 2026).

## Scope and Contents

- `LaplacianFrustration/Basic.lean`:
  1. General `n x n` matrix permanent over `Rat` and `Int`, combinatorial Laplacian `D - W` and signless Laplacian `D + W`, extremal clique-partition floor `f(n)`, formal proposition `LaplacianPermanentFrustrationConjecture`, and kernel-evaluated permanent values for `K_2, K_3, K_4, K_5, K_6` (`unit_clique_permanents_n2_to_n6`).
  2. Exact `n = 2` identity (`conjecture_n2_exact`) and the non-reversible directed `3`-cycle collapse `per(I_3 - C_3) = 0` (`directed_c3_collapse`).
  3. Complete weighted `n = 3` proof (`gap3_sos_identity`, `conjecture_n3_weighted`) and equality characterization (`conjecture_n3_eq_iff`), plus exact unicyclic odd-cycle matching polynomial inequalities (`unicyclic_triangle_matching_bound`, `unicyclic_pentagon_matching_bound`).
  4. Complete weighted `n = 4` proof (`conjecture_n4_weighted`) and equality characterization (`conjecture_n4_eq_iff`) via `S_4` minimum-edge reduction (`P4_edge_symmetries`, `P4_shift_identity`), positive definiteness of `Q_2` (`Q2_nonneg_and_zero_iff`), and Artin rational-denominator binomial sum-of-squares identities (`Q3_artin_identity`, `Q4_artin_identity`, `Q4_pos_when_min_zero_and_pos_deg`).
  5. Exact `S_4`- and `S_5`-invariant support-restricted dual functionals proving (after diagonal zero-elimination) that both the `n = 4` homogeneous octic gap form `P_4(u_1^2, ..., u_6^2)` and the `n = 5` homogeneous decic gap form `P_5(u_1^2, ..., u_10^2)` lie outside the polynomial sum-of-squares cone (`hilbert_dual_nonneg_on_all_parity_blocks`, `hilbert_dual_strictly_neg_on_P4`, `hilbert_dual_n5_nonneg_on_all_parity_blocks`, `hilbert_dual_n5_strictly_neg_on_P5`).
  6. Universal weighted cactus inductive step bounds (`cactus_triangle_inductive_step`, `cactus_pentagon_inductive_step`) and blade-weighted bowtie / `m`-blade windmill `3/4`-invariance identities (`bowtie_weighted_permanent_identities`).
  7. Exact clique-splitting inequalities (`clique_splitting_strict_inequalities`), connected phase-transition and `2 x 2` transfer-matrix / `K_4`-star closed forms at `n = 8` and `n = 12` (`connected_phase_transition_n8_and_n12`), and universal exponential bound `f(n)^3 >= (3/4)^n` for all `n >= 2` (`frustrationFloor_cube_ge_three_quarters_pow`).
- **Scope note:** All Lean theorems verify exact algebraic identities and inequalities over `Int`, `Nat`, and `Rat` (`LaplacianPermanentFrustrationConjecture` is stated over `Rat`); extension to real edge weights by homogeneity/continuity, analytic Gaussian/asymptotic arguments, and exhaustive finite simple-graph censuses (`2 <= n <= 8`) are proved in the manuscript and verified in exact Python integer arithmetic by `anc/verify_laplacian_frustration.py`.
- `AxiomAudit.lean` and `AxiomAudit-output.txt`: `#print axioms` audit of all `30` exported declarations, confirming dependence solely on Lean's standard core axioms (`propext`, `Classical.choice`, `Quot.sound`) or zero axioms.

## Building and Auditing

```bash
cd anc/lean
lake build
lake env lean AxiomAudit.lean
```
