import OpenSourceGames
import Lean.Util.CollectAxioms

/-! Print each headline's actual dependencies. Also traverse all exported theorems in OSGT
with a shared visited set and fail the check on any axiom outside the standard whitelist. -/
#print axioms OSGT.BoundedGL.cycle_pblt
#print axioms OSGT.NPf_sound
#print axioms OSGT.NPf_size_le
#print axioms OSGT.proofSearch_spec
#print axioms OSGT.evaluatesTo_unique
#print axioms OSGT.quorumBot_isGraphLocal
#print axioms OSGT.evaluatesTo_exists
#print axioms OSGT.shieldCascade_no_playC
#print axioms OSGT.shieldCore_completeness
#print axioms OSGT.theorem1_exact_core_equivalence
#print axioms OSGT.eventually_canonical
#print axioms OSGT.quorum_allC
#print axioms OSGT.constant_replacement
#print axioms OSGT.stable_iff_canonical
#print axioms OSGT.linear_equilibria_iff
#print axioms OSGT.linear_weak_iff
#print axioms OSGT.linear_tu_iff
#print axioms OSGT.threshold_coalitions_iff
#print axioms OSGT.threshold_nash_strict_iff
#print axioms OSGT.eventual_program_characterizations
#print axioms OSGT.eventual_strict_capped_characterizations
#print axioms OSGT.threshold_complete_separation
#print axioms OSGT.threshold_cycle_separation
#print axioms OSGT.linear_cycle_separation
#print axioms OSGT.linear_complete_unanimity
#print axioms OSGT.linear_complete_fault_tolerant
#print axioms OSGT.MixedExample.four_outcomes
#print axioms OSGT.MixedExample.expected_gain
#print axioms OSGT.MixedExample.pure_strong_and_mixed_improvement
#print axioms OSGT.modularCycleGraph_outDegree
#print axioms OSGT.modularCycleGraph_collapse_singleton
#print axioms OSGT.modularCycleGraph_survival
#print axioms OSGT.modularCycle_fault_outcome
#print axioms OSGT.modularCycle_program_equilibria
#print axioms OSGT.modularClique_shieldCertificate
#print axioms OSGT.unanimityHub_shieldCertificate
#print axioms OSGT.dvd_of_uniform_singleton_loss
#print axioms OSGT.extremal_singleton_loss
#print axioms OSGT.extremal_singleton_survival
#print axioms OSGT.linear_extremal_singleton_loss
#print axioms OSGT.singleton_program_loss_iff
#print axioms OSGT.extremal_program_singleton_loss
#print axioms OSGT.isolated_survives_arbitrary_code
#print axioms OSGT.extremal_byzantine_survival
#print axioms OSGT.tight_predecessor_firewall
#print axioms OSGT.tu_minimum_tight_indegree
#print axioms OSGT.tu_minimum_edges
#print axioms OSGT.tu_optimal_graph_rigidity
#print axioms OSGT.program_optimal_graph_rigidity
#print axioms OSGT.threeCycle_same_view_opposite_actions
#print axioms OSGT.no_oneHop_factorization
#print axioms OSGT.overbudget_search_defaults
#print axioms OSGT.padding_true_quorum_flips_action
#print axioms OSGT.hybrid_evaluates
#print axioms OSGT.hybrid_nash_iff
#print axioms OSGT.nash_cooperator_participation
#print axioms OSGT.below_cutoff_allD
#print axioms OSGT.constant_defection_nash
#print axioms OSGT.max_equilibrium_participation

open Lean in
run_cmd
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (name, ci) =>
    if (`OSGT).isPrefixOf name then
      match ci with
      | .thmInfo _ | .axiomInfo _ => some name
      | _ => none
    else none
  let (_, state) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let rejected := state.axioms.filter (fun n => !allowed.contains n)
  unless rejected.isEmpty do
    throwError "Unapproved theorem dependencies: {rejected}"
  logInfo m!"Checked {names.length} exported OSGT theorems/axiom declarations. Dependencies: {state.axioms}."
