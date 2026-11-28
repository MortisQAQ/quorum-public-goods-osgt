# Lean theorem source index

This index covers 180 explicitly named public theorem and lemma declarations across the 20 project modules imported by the public entry point. Names use their spelling at the declaration site. The kernel audit also traverses generated exported declarations. [Headline audit](../lean/Audit.lean) and [verification log](verification_log.txt).

## Asymptotics

[linear_log2_add_le](../lean/OpenSourceGames/Asymptotics.lean#L47), [log2_mono](../lean/OpenSourceGames/Asymptotics.lean#L60), [log2_le_self](../lean/OpenSourceGames/Asymptotics.lean#L64), [numCost_mono](../lean/OpenSourceGames/Asymptotics.lean#L68).

## BoundedGL

[chain_step](../lean/OpenSourceGames/BoundedGL.lean#L71), [mutual_loeb](../lean/OpenSourceGames/BoundedGL.lean#L112), [bloeb](../lean/OpenSourceGames/BoundedGL.lean#L137), [pblt_bounded](../lean/OpenSourceGames/BoundedGL.lean#L183), [chain_step_uniform](../lean/OpenSourceGames/BoundedGL.lean#L207), [chain_compose](../lean/OpenSourceGames/BoundedGL.lean#L246), [cycle_pblt](../lean/OpenSourceGames/BoundedGL.lean#L279).

## CoreEquivalence

[shieldCascade_no_playC](../lean/OpenSourceGames/CoreEquivalence.lean#L36), [shieldCascade_honest_playsD](../lean/OpenSourceGames/CoreEquivalence.lean#L81), [NPf_conjList_proj](../lean/OpenSourceGames/CoreEquivalence.lean#L124), [NPf_conjList_intro](../lean/OpenSourceGames/CoreEquivalence.lean#L151), [NPf_disjList_intro](../lean/OpenSourceGames/CoreEquivalence.lean#L172), [formula_size_le_syntax](../lean/OpenSourceGames/CoreEquivalence.lean#L200), [standard_bot_size_le](../lean/OpenSourceGames/CoreEquivalence.lean#L262), [shieldCore_completeness](../lean/OpenSourceGames/CoreEquivalence.lean#L315), [theorem1_exact_core_equivalence](../lean/OpenSourceGames/CoreEquivalence.lean#L565).

## Equilibria

[linear_outsiderMonotone](../lean/OpenSourceGames/Equilibria.lean#L13), [threshold_outsiderMonotone](../lean/OpenSourceGames/Equilibria.lean#L24), [monotone_strictBlock](../lean/OpenSourceGames/Equilibria.lean#L41), [monotone_weakBlock](../lean/OpenSourceGames/Equilibria.lean#L46), [monotone_tuBlock](../lean/OpenSourceGames/Equilibria.lean#L52), [linear_tu_iff](../lean/OpenSourceGames/Equilibria.lean#L112), [linear_strict_of_deterrence](../lean/OpenSourceGames/Equilibria.lean#L123), [linear_deterrence_of_nash](../lean/OpenSourceGames/Equilibria.lean#L139), [linear_equilibria_iff](../lean/OpenSourceGames/Equilibria.lean#L149), [linear_weak_iff](../lean/OpenSourceGames/Equilibria.lean#L158), [threshold_coalitions_iff](../lean/OpenSourceGames/Equilibria.lean#L177), [threshold_nash_strict_iff](../lean/OpenSourceGames/Equilibria.lean#L206).

## Extremal

[ShieldCertificate.singleton](../lean/OpenSourceGames/Extremal.lean#L22), [collapse_subset_of_fixed](../lean/OpenSourceGames/Extremal.lean#L31), [dvd_of_uniform_singleton_loss](../lean/OpenSourceGames/Extremal.lean#L43), [singleton_loss_lower_bound](../lean/OpenSourceGames/Extremal.lean#L72), [modularClique_shieldCertificate](../lean/OpenSourceGames/Extremal.lean#L103), [unanimityHub_valid](../lean/OpenSourceGames/Extremal.lean#L126), [unanimityHub_hit](../lean/OpenSourceGames/Extremal.lean#L132), [unanimityHub_shieldCertificate](../lean/OpenSourceGames/Extremal.lean#L155), [unanimityHub_collapse_singleton](../lean/OpenSourceGames/Extremal.lean#L161), [unanimityHub_singleton_upper](../lean/OpenSourceGames/Extremal.lean#L182), [exists_optimal_shield_design](../lean/OpenSourceGames/Extremal.lean#L189), [extremal_singleton_loss](../lean/OpenSourceGames/Extremal.lean#L214), [extremal_singleton_survival](../lean/OpenSourceGames/Extremal.lean#L225), [ShieldCertificate.linear_shield_inequality](../lean/OpenSourceGames/Extremal.lean#L255), [linear_extremal_singleton_loss](../lean/OpenSourceGames/Extremal.lean#L271).

## ExtremalByzantine

[modularClique_fault_isolated](../lean/OpenSourceGames/ExtremalByzantine.lean#L10), [unanimityHub_fault_isolated](../lean/OpenSourceGames/ExtremalByzantine.lean#L20), [exists_isolated_optimal_design](../lean/OpenSourceGames/ExtremalByzantine.lean#L33), [isolated_survives_arbitrary_code](../lean/OpenSourceGames/ExtremalByzantine.lean#L63), [ByzantineSurvivalAtLeast.constant_loss](../lean/OpenSourceGames/ExtremalByzantine.lean#L94), [extremal_byzantine_survival](../lean/OpenSourceGames/ExtremalByzantine.lean#L105).

## ExtremalEquilibria

[singleton_program_loss_iff](../lean/OpenSourceGames/ExtremalEquilibria.lean#L14), [linearCartelTest_of_disjoint_shields](../lean/OpenSourceGames/ExtremalEquilibria.lean#L35), [extremal_program_singleton_loss](../lean/OpenSourceGames/ExtremalEquilibria.lean#L52).

## Hybrid

[coopCount_hybridAction](../lean/OpenSourceGames/Hybrid.lean#L19), [nash_cooperator_participation](../lean/OpenSourceGames/Hybrid.lean#L51), [hybrid_evaluates](../lean/OpenSourceGames/Hybrid.lean#L61), [hybrid_nash_iff](../lean/OpenSourceGames/Hybrid.lean#L127), [below_cutoff_allD](../lean/OpenSourceGames/Hybrid.lean#L180), [constant_defection_nash](../lean/OpenSourceGames/Hybrid.lean#L193), [max_equilibrium_participation](../lean/OpenSourceGames/Hybrid.lean#L221).

## MainResults

[eventual_program_characterizations](../lean/OpenSourceGames/MainResults.lean#L8), [eventual_strict_capped_characterizations](../lean/OpenSourceGames/MainResults.lean#L57).

## Mixed

[four_outcomes](../lean/OpenSourceGames/Mixed.lean#L33), [expected_gain](../lean/OpenSourceGames/Mixed.lean#L51), [pure_strong_and_mixed_improvement](../lean/OpenSourceGames/Mixed.lean#L61).

## ModularTopology

[modularCycleGraph_outDegree](../lean/OpenSourceGames/ModularTopology.lean#L51), [modularCycleGraph_collapse_singleton](../lean/OpenSourceGames/ModularTopology.lean#L81), [modularCycleGraph_survival](../lean/OpenSourceGames/ModularTopology.lean#L126), [modularCycle_fault_outcome](../lean/OpenSourceGames/ModularTopology.lean#L135), [modularCycle_program_equilibria](../lean/OpenSourceGames/ModularTopology.lean#L160).

## NPlayerEngine

[NPf_size_le](../lean/OpenSourceGames/NPlayerEngine.lean#L162), [NPf_mono](../lean/OpenSourceGames/NPlayerEngine.lean#L167), [proofSearch_spec](../lean/OpenSourceGames/NPlayerEngine.lean#L194), [neval_mono](../lean/OpenSourceGames/NPlayerEngine.lean#L217), [nplay_mono](../lean/OpenSourceGames/NPlayerEngine.lean#L248), [nplay_unique](../lean/OpenSourceGames/NPlayerEngine.lean#L253), [neval_total](../lean/OpenSourceGames/NPlayerEngine.lean#L267), [evaluatesTo_exists](../lean/OpenSourceGames/NPlayerEngine.lean#L291), [evaluatesTo_unique](../lean/OpenSourceGames/NPlayerEngine.lean#L295), [NPf_sound](../lean/OpenSourceGames/NPlayerEngine.lean#L315), [npfBoundedGL_sizeExact](../lean/OpenSourceGames/NPlayerEngine.lean#L370), [interp_conjList](../lean/OpenSourceGames/NPlayerEngine.lean#L400), [interp_disjList](../lean/OpenSourceGames/NPlayerEngine.lean#L407), [mentions_conjList_subset](../lean/OpenSourceGames/NPlayerEngine.lean#L414), [mentions_disjList_subset](../lean/OpenSourceGames/NPlayerEngine.lean#L422), [interp_allPlayC](../lean/OpenSourceGames/NPlayerEngine.lean#L434), [quorumBot_isGraphLocal](../lean/OpenSourceGames/NPlayerEngine.lean#L454), [cooperateBot_isGraphLocal](../lean/OpenSourceGames/NPlayerEngine.lean#L470), [defectBot_isGraphLocal](../lean/OpenSourceGames/NPlayerEngine.lean#L474), [interp_quorumGuard_iff](../lean/OpenSourceGames/NPlayerEngine.lean#L480).

## PayoffAlgebra

[afterLoss_eq_C](../lean/OpenSourceGames/PayoffAlgebra.lean#L11), [afterLoss_eq_D](../lean/OpenSourceGames/PayoffAlgebra.lean#L14), [afterLoss_empty](../lean/OpenSourceGames/PayoffAlgebra.lean#L17), [coopCount_afterLoss](../lean/OpenSourceGames/PayoffAlgebra.lean#L21), [linear_payoffChange](../lean/OpenSourceGames/PayoffAlgebra.lean#L40), [threshold_payoffChange](../lean/OpenSourceGames/PayoffAlgebra.lean#L50), [block_sum_iff](../lean/OpenSourceGames/PayoffAlgebra.lean#L59), [linear_tu_block_iff](../lean/OpenSourceGames/PayoffAlgebra.lean#L72), [linear_individual_gain](../lean/OpenSourceGames/PayoffAlgebra.lean#L82), [linear_strict_block_iff](../lean/OpenSourceGames/PayoffAlgebra.lean#L93), [linear_weak_iff_strict](../lean/OpenSourceGames/PayoffAlgebra.lean#L111), [threshold_block_iffs](../lean/OpenSourceGames/PayoffAlgebra.lean#L132).

## Payoffs

[coopCount_allC](../lean/OpenSourceGames/Payoffs.lean#L36), [coopCount_allD](../lean/OpenSourceGames/Payoffs.lean#L39), [linearPGG_allC](../lean/OpenSourceGames/Payoffs.lean#L42), [thresholdPGG_allC](../lean/OpenSourceGames/Payoffs.lean#L56).

## PublicGoods

[tuStrong_implies_strictStrong](../lean/OpenSourceGames/PublicGoods.lean#L64), [strictStrong_implies_nash](../lean/OpenSourceGames/PublicGoods.lean#L73).

## Replacement

[mem_defectSet](../lean/OpenSourceGames/Replacement.lean#L15), [afterLoss_defectSet](../lean/OpenSourceGames/Replacement.lean#L18), [eventually_canonical](../lean/OpenSourceGames/Replacement.lean#L26), [quorum_allC](../lean/OpenSourceGames/Replacement.lean#L39), [canonical_update](../lean/OpenSourceGames/Replacement.lean#L45), [cartel_inter_loss](../lean/OpenSourceGames/Replacement.lean#L54), [constant_replacement](../lean/OpenSourceGames/Replacement.lean#L67), [stable_iff_canonical](../lean/OpenSourceGames/Replacement.lean#L124).

## Rigidity

[mem_tightPredecessors](../lean/OpenSourceGames/Rigidity.lean#L14), [tight_predecessor_firewall](../lean/OpenSourceGames/Rigidity.lean#L19), [tight_predecessors_collapse](../lean/OpenSourceGames/Rigidity.lean#L43), [tu_minimum_tight_indegree](../lean/OpenSourceGames/Rigidity.lean#L54), [tu_minimum_edges](../lean/OpenSourceGames/Rigidity.lean#L69), [tu_optimal_graph_rigidity](../lean/OpenSourceGames/Rigidity.lean#L99), [program_optimal_graph_rigidity](../lean/OpenSourceGames/Rigidity.lean#L159).

## TopologicalEquilibria

[threshold_complete_separation](../lean/OpenSourceGames/TopologicalEquilibria.lean#L64), [threshold_cycle_separation](../lean/OpenSourceGames/TopologicalEquilibria.lean#L73), [linear_cycle_separation](../lean/OpenSourceGames/TopologicalEquilibria.lean#L82), [linear_complete_unanimity](../lean/OpenSourceGames/TopologicalEquilibria.lean#L107), [linear_complete_fault_tolerant](../lean/OpenSourceGames/TopologicalEquilibria.lean#L137).

## TransparencyGraph

[mem_outNeighbors](../lean/OpenSourceGames/TransparencyGraph.lean#L41), [mem_outList](../lean/OpenSourceGames/TransparencyGraph.lean#L44), [mem_outList_iff_outNeighbors](../lean/OpenSourceGames/TransparencyGraph.lean#L47), [outList_nodup](../lean/OpenSourceGames/TransparencyGraph.lean#L50), [exists_sublist_of_subset](../lean/OpenSourceGames/TransparencyGraph.lean#L55), [subset_shieldCollapseStep](../lean/OpenSourceGames/TransparencyGraph.lean#L105), [shieldCollapseStep_mono](../lean/OpenSourceGames/TransparencyGraph.lean#L109), [shieldCollapseIter_mono_step](../lean/OpenSourceGames/TransparencyGraph.lean#L123), [shieldCollapseIter_mono_le](../lean/OpenSourceGames/TransparencyGraph.lean#L127), [subset_shieldCollapse](../lean/OpenSourceGames/TransparencyGraph.lean#L133), [shieldCollapseIter_disjoint_shields](../lean/OpenSourceGames/TransparencyGraph.lean#L136), [shieldCollapse_disjoint_shields](../lean/OpenSourceGames/TransparencyGraph.lean#L149), [shieldCollapseIter_fixed_of_eq](../lean/OpenSourceGames/TransparencyGraph.lean#L154), [shieldCollapse_fixed](../lean/OpenSourceGames/TransparencyGraph.lean#L168), [shieldCore_outDegree_ge](../lean/OpenSourceGames/TransparencyGraph.lean#L204), [card_shieldCollapse_add_shieldCore](../lean/OpenSourceGames/TransparencyGraph.lean#L219), [card_collapse_add_core](../lean/OpenSourceGames/TransparencyGraph.lean#L224), [shieldCollapse_mono](../lean/OpenSourceGames/TransparencyGraph.lean#L229), [collapse_mono](../lean/OpenSourceGames/TransparencyGraph.lean#L238), [subset_shieldCore_of_closed](../lean/OpenSourceGames/TransparencyGraph.lean#L245), [collapse_empty_of_valid](../lean/OpenSourceGames/TransparencyGraph.lean#L273), [core_empty_of_valid](../lean/OpenSourceGames/TransparencyGraph.lean#L285), [shields_subset_shieldCore](../lean/OpenSourceGames/TransparencyGraph.lean#L290), [mem_shieldCollapse_of_step1](../lean/OpenSourceGames/TransparencyGraph.lean#L298), [completeGraph_outNeighbors](../lean/OpenSourceGames/TransparencyGraph.lean#L317), [completeGraph_outDegree](../lean/OpenSourceGames/TransparencyGraph.lean#L322), [completeGraph_unanimity_shieldCollapse](../lean/OpenSourceGames/TransparencyGraph.lean#L329), [completeGraph_unanimity_collapse_singleton](../lean/OpenSourceGames/TransparencyGraph.lean#L354), [completeGraph_ft_collapse_singleton](../lean/OpenSourceGames/TransparencyGraph.lean#L362), [cycleGraph_outNeighbors](../lean/OpenSourceGames/TransparencyGraph.lean#L395), [cycleGraph_outDegree](../lean/OpenSourceGames/TransparencyGraph.lean#L400), [cycleGraph_collapse_singleton](../lean/OpenSourceGames/TransparencyGraph.lean#L405), [cycleGraph_two_player_shield](../lean/OpenSourceGames/TransparencyGraph.lean#L475), [card_clusterOf](../lean/OpenSourceGames/TransparencyGraph.lean#L516), [modularCliqueGraph_outNeighbors](../lean/OpenSourceGames/TransparencyGraph.lean#L548), [modularCliqueGraph_outDegree](../lean/OpenSourceGames/TransparencyGraph.lean#L554), [modularCliqueGraph_collapse_singleton](../lean/OpenSourceGames/TransparencyGraph.lean#L563), [modularCliqueGraph_hit_cluster_collapses](../lean/OpenSourceGames/TransparencyGraph.lean#L608), [modularCycleGraph_two_player_shield](../lean/OpenSourceGames/TransparencyGraph.lean#L629), [card_transparentSet](../lean/OpenSourceGames/TransparencyGraph.lean#L691), [partialTransparency_outNeighbors_O](../lean/OpenSourceGames/TransparencyGraph.lean#L702), [partialTransparency_O_is_core](../lean/OpenSourceGames/TransparencyGraph.lean#L714), [partialTransparency_O_collapses_of_fault](../lean/OpenSourceGames/TransparencyGraph.lean#L729).

## Visibility

[threeCycle_same_view_opposite_actions](../lean/OpenSourceGames/Visibility.lean#L18), [no_oneHop_factorization](../lean/OpenSourceGames/Visibility.lean#L50), [overbudget_search_defaults](../lean/OpenSourceGames/Visibility.lean#L63), [paddedDefector_size](../lean/OpenSourceGames/Visibility.lean#L79), [paddedDefector_eval](../lean/OpenSourceGames/Visibility.lean#L85), [padding_true_quorum_flips_action](../lean/OpenSourceGames/Visibility.lean#L126).
