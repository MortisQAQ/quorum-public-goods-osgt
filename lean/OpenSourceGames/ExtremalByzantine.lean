import OpenSourceGames.ExtremalEquilibria

/-! Sharp worst-case honesty guarantees for arbitrary single-player code replacements. -/
namespace OSGT

/-- Every graph-theoretic survivor is unable to inspect the faulty source directly. -/
def SingletonFaultIsolated {N : ℕ} (G : DirGraph N) (τ : Fin N → ℕ) : Prop :=
  ∀ v w : Fin N, w ∈ core G τ {v} → v ∉ G.outNeighbors w

theorem modularClique_fault_isolated {b q : ℕ} (hb : 1 ≤ b) (hq : 2 ≤ q) :
    SingletonFaultIsolated (modularCliqueGraph b q) (fun _ => q - 1) := by
  intro v w hw hview
  have hnot := (Finset.mem_sdiff.mp hw).2
  apply hnot
  rw [modularCliqueGraph_collapse_singleton hb hq]
  rw [modularCliqueGraph_outNeighbors] at hview
  have heq : v.val / q = w.val / q := (Finset.mem_filter.mp (Finset.mem_erase.mp hview).2).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩

theorem unanimityHub_fault_isolated {N q : ℕ} :
    SingletonFaultIsolated (unanimityHubGraph N q) (unanimityHubQuorum N q) := by
  intro v w hw hview
  have hnot := (Finset.mem_sdiff.mp hw).2
  apply hnot
  rw [unanimityHub_collapse_singleton]
  apply Finset.mem_insert_of_mem
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [DirGraph.mem_outNeighbors] at hview
  exact (of_decide_eq_true hview).1

/-- The two extremal constructions isolate all graph-theoretic survivors from the faulty source. -/
theorem exists_isolated_optimal_design {N q : ℕ} (hq : 2 ≤ q) (hqN : q ≤ N) :
    ∃ (G : DirGraph N) (τ : Fin N → ℕ), ValidQuorum G τ ∧ ShieldCertificate G τ q ∧
        SingletonLossAtMost G τ (optimalSingletonLoss N q) ∧ SingletonFaultIsolated G τ := by
  by_cases hdiv : q ∣ N
  · obtain ⟨b, hN⟩ := hdiv
    rw [Nat.mul_comm] at hN
    subst N
    have hb : 1 ≤ b := by
      by_contra! h
      have hb0 : b = 0 := by omega
      rw [hb0, Nat.zero_mul] at hqN
      omega
    refine ⟨modularCliqueGraph b q, fun _ => q - 1, ?_, modularClique_shieldCertificate hb hq,
      ?_, modularClique_fault_isolated hb hq⟩
    · intro i; rw [modularCliqueGraph_outDegree]
    · intro v
      rw [modularCliqueGraph_collapse_singleton hb hq,
        card_clusterOf _ (Nat.div_lt_of_lt_mul (v.isLt.trans_eq (Nat.mul_comm b q)))]
      simp [optimalSingletonLoss]
  · refine ⟨unanimityHubGraph N q, unanimityHubQuorum N q, unanimityHub_valid,
      unanimityHub_shieldCertificate hqN, ?_, unanimityHub_fault_isolated⟩
    simpa [optimalSingletonLoss, hdiv] using unanimityHub_singleton_upper hqN

/-- The guaranteed number of cooperators explicitly excludes the player whose code changes,
even when that player happens to output C. -/
def ByzantineSurvivalAtLeast {N : ℕ} (π : Profile N) (s : ℕ) : Prop :=
  ∀ (v : Fin N) (p : NProg N), ∃ a : Fin N → Action,
    EvaluatesTo (updatePlayer π v p) a ∧ s ≤ ((coopSet a).erase v).card

/-- The survival guarantee is uniform over unbounded faulty source lengths for isolated survivors. -/
theorem isolated_survives_arbitrary_code {N : ℕ} {G : DirGraph N} {τ : Fin N → ℕ}
    (hiso : SingletonFaultIsolated G τ) {M : ℕ} (hu : SingletonLossAtMost G τ M) :
    ∃ K, ∀ k ≥ K, ByzantineSurvivalAtLeast (quorumBot G τ k) (N - M) := by
  obtain ⟨K, hK⟩ := shieldCore_completeness G τ
  refine ⟨K, fun k hk v p => ?_⟩
  let π := updatePlayer (quorumBot G τ k) v p
  let T := core G τ {v}
  obtain ⟨a, ha⟩ := evaluatesTo_exists π
  have hvF : v ∈ collapse G τ {v} := subset_shieldCollapse G τ _ ∅ (Finset.mem_singleton_self _)
  have hd (w : Fin N) (hw : w ∈ T) : w ≠ v := fun heq =>
    (Finset.mem_sdiff.mp hw).2 (heq ▸ hvF)
  have hon (w : Fin N) (hw : w ∈ T) : π w = quorumBot G τ k w := by
    simp [π, updatePlayer, hd w hw]
  have hc := hK k hk T ∅ π
    (fun w hw _ => shieldCore_outDegree_ge G τ {v} ∅ hw (by simp))
    (by simp) (fun w hw _ => hon w hw)
    (fun w hw _ j hj => standard_bot_size_le G τ k j (Or.inl (by
      have hn : j ≠ v := fun heq => hiso v w hw (heq ▸ hj)
      simp [π, updatePlayer, hn])))
  have hsub : T ⊆ (coopSet a).erase v := by
    intro w hw
    refine Finset.mem_erase.mpr ⟨hd w hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    obtain ⟨n, hn⟩ := ha w
    exact nplay_unique π hn (hc w hw)
  refine ⟨a, ha, ?_⟩
  have hs := card_collapse_add_core G τ {v}
  have hm := hu v
  exact (show N - M ≤ T.card by change N - M ≤ (core G τ {v}).card; omega).trans
    (Finset.card_le_card hsub)

/-- A uniform survival guarantee specializes to a loss bound for constant defection. -/
theorem ByzantineSurvivalAtLeast.constant_loss {N s : ℕ} {π : Profile N}
    (h : ByzantineSurvivalAtLeast π s) : SingletonProgramLossAtMost π (N - s) := by
  intro v
  obtain ⟨a, he, hs⟩ := h v defectBot
  have hl : coopCount a + (defectSet a).card = N := by
    simpa using coopCount_afterLoss (defectSet a)
  have hcoop : s ≤ coopCount a := hs.trans (Finset.card_le_card (Finset.erase_subset _ _))
  exact ⟨a, he, by omega⟩

/-- Exact maximin survival against all single-player program replacements, including arbitrary
source lengths, with an attaining TU-strong equilibrium. Faults themselves are never counted. -/
theorem extremal_byzantine_survival {N : ℕ} {r c : ℚ} (hr1 : 1 < r) (hrN : r < N) (hc : 0 < c) :
    let s := N - optimalSingletonLoss N ⌈(N : ℚ) / r⌉₊
    IsGreatest {n : ℕ | ∃ (G : DirGraph N) (τ : Fin N → ℕ), ValidQuorum G τ ∧
      ∃ K, ∀ k ≥ K, IsProgramNash (linearPGG N r c) (quorumBot G τ k) (allC N) ∧
        ByzantineSurvivalAtLeast (quorumBot G τ k) n} s ∧
    ∃ (G : DirGraph N) (τ : Fin N → ℕ), ValidQuorum G τ ∧
      ∃ K, ∀ k ≥ K, IsTUStrongProgramEq (linearPGG N r c) (quorumBot G τ k) (allC N) ∧
        ByzantineSurvivalAtLeast (quorumBot G τ k) s := by
  dsimp only
  let q := ⌈(N : ℚ) / r⌉₊
  have hr : 0 < r := by linarith
  have hN : 0 < N := by exact_mod_cast (hr.trans hrN)
  have hq : 2 ≤ q := by
    apply (Nat.add_one_le_ceil_iff (n := 1)).mpr
    exact (lt_div_iff₀ hr).mpr (by simpa using hrN)
  have hqN : q ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hr).mpr (by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hr1.le (show 0 ≤ (N : ℚ) by positivity)))
  obtain ⟨G, τ, hv, hcert, hl, hiso⟩ := exists_isolated_optimal_design hq hqN
  have hNq : (N : ℚ) ≤ r * q := by
    simpa [mul_comm] using (div_le_iff₀ hr).mp (Nat.le_ceil ((N : ℚ) / r))
  have hcart := linearCartelTest_of_disjoint_shields hr.le
    (hcert.linear_shield_inequality hr.le hNq)
  obtain ⟨K₁, hp⟩ := eventually_canonical G τ
  obtain ⟨K₂, hs⟩ := isolated_survives_arbitrary_code hiso hl
  let K := max K₁ K₂
  have hstrong (k : ℕ) (hk : K ≤ k) :
      IsTUStrongProgramEq (linearPGG N r c) (quorumBot G τ k) (allC N) ∧
        ByzantineSurvivalAtLeast (quorumBot G τ k) (N - optimalSingletonLoss N q) :=
    ⟨(linear_tu_iff (hp k ((le_max_left _ _).trans hk)) hv hN hr hc N).mpr hcart,
      hs k ((le_max_right _ _).trans hk)⟩
  refine ⟨⟨⟨G, τ, hv, K, fun k hk =>
    ⟨strictStrong_implies_nash (tuStrong_implies_strictStrong (hstrong k hk).1), (hstrong k hk).2⟩⟩,
    ?_⟩, ⟨G, τ, hv, K, hstrong⟩⟩
  rintro n ⟨G', τ', hv', K', hK'⟩
  have hleast := (extremal_program_singleton_loss hr1 hrN hc).1
  have hlow := hleast.2 (show (N - n) ∈ _ from ⟨G', τ', hv', K', fun k hk =>
    ⟨(hK' k hk).1, (hK' k hk).2.constant_loss⟩⟩)
  obtain ⟨a, _, hcard⟩ := (hK' K' (le_refl _)).2 ⟨0, hN⟩ defectBot
  have hmax : ((coopSet a).erase ⟨0, hN⟩).card ≤ N := by
    simpa using Finset.card_le_univ ((coopSet a).erase ⟨0, hN⟩)
  omega

end OSGT
