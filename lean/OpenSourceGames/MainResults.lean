import OpenSourceGames.Equilibria

namespace OSGT

/-- One budget threshold for all coalitions, rational payoff parameters, and reward thresholds
on a fixed viable quorum graph. The quantifiers over deviations in the equilibrium predicates
range over arbitrary programs in the deterministic source language. -/
theorem eventual_program_characterizations {N : ℕ} (G : DirGraph N) (τ : Fin N → ℕ)
    (hN : 0 < N) (hv : ValidQuorum G τ) :
    ∃ K, ∀ k ≥ K, let π := quorumBot G τ k
      (∀ (r c : ℚ), 0 < r → 0 < c →
        (IsProgramNash (linearPGG N r c) π (allC N) ↔ LinearDeterrence G τ r) ∧
        (IsStrictStrongProgramEq (linearPGG N r c) π (allC N) ↔ LinearDeterrence G τ r) ∧
        (∀ m ≥ 1, IsWeakMStrongProgramEq (linearPGG N r c) m π (allC N) ↔ LinearDeterrence G τ r) ∧
        (∀ m, IsTUMStrongProgramEq (linearPGG N r c) m π (allC N) ↔ LinearCartelTest G τ r m)) ∧
      (∀ (T : ℕ) (B c : ℚ), T ≤ N → 0 < c → c < B →
        (IsProgramNash (thresholdPGG N T B c) π (allC N) ↔ ThresholdDeterrence G τ T) ∧
        (IsStrictStrongProgramEq (thresholdPGG N T B c) π (allC N) ↔ ThresholdDeterrence G τ T) ∧
        (∀ m, IsWeakMStrongProgramEq (thresholdPGG N T B c) m π (allC N) ↔ ThresholdCartelTest G τ T m) ∧
        (∀ m, IsTUMStrongProgramEq (thresholdPGG N T B c) m π (allC N) ↔ ThresholdCartelTest G τ T m)) := by
  obtain ⟨K, hb⟩ := eventually_canonical G τ
  refine ⟨K, fun k hk => ?_⟩
  have H := hb k hk
  constructor
  · intro r c hr hc
    have he := linear_equilibria_iff H hv hN hr hc
    exact ⟨he.1, he.2, fun _ => linear_weak_iff H hv hN hr hc, linear_tu_iff H hv hN hr hc⟩
  · intro T B c hT hc hB
    have he := threshold_nash_strict_iff H hv hT hc hB
    exact ⟨he.1, he.2, fun m => (threshold_coalitions_iff H hv hT hc hB m).1,
      fun m => (threshold_coalitions_iff H hv hT hc hB m).2⟩

private theorem strict_capped_iff {N m : ℕ} {Γ : PayoffGame N} {π : Profile N} {P : Prop}
    (hm : 1 ≤ m)
    (h : (IsProgramNash Γ π (allC N) ↔ P) ∧ (IsStrictStrongProgramEq Γ π (allC N) ↔ P)) :
    StableFor π (fun C => C.Nonempty ∧ C.card ≤ m) (StrictBlock Γ) ↔ P := by
  constructor
  · intro stable
    apply h.1.mp
    refine ⟨stable.1, fun v q a ha => le_of_not_gt ?_⟩
    intro hg
    apply stable.2 {v} ⟨Finset.singleton_nonempty _, by simpa using hm⟩ (fun _ => q) a
    · have he : updateCoalition π {v} (fun _ => q) = updatePlayer π v q := by
        funext i
        by_cases hi : i = v <;> simp [updateCoalition, updatePlayer, hi]
      exact he ▸ ha
    · intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      exact hg
  · intro hP
    obtain ⟨hev, hs⟩ := h.2.mpr hP
    exact ⟨hev, fun C hC p a ha => hs C p a hC.1 ha⟩

/-- For each positive coalition-size cap, blocking by strict gains for every
    member has the same singleton deterrence criterion in both public goods games.
    One budget threshold works for every cap and all payoff parameters below. -/
theorem eventual_strict_capped_characterizations {N : ℕ} (G : DirGraph N) (τ : Fin N → ℕ)
    (hN : 0 < N) (hv : ValidQuorum G τ) :
    ∃ K, ∀ k ≥ K, let π := quorumBot G τ k
      (∀ (r c : ℚ), 0 < r → 0 < c → ∀ m ≥ 1,
        StableFor π (fun C => C.Nonempty ∧ C.card ≤ m) (StrictBlock (linearPGG N r c)) ↔
          LinearDeterrence G τ r) ∧
      (∀ (T : ℕ) (B c : ℚ), T ≤ N → 0 < c → c < B → ∀ m ≥ 1,
        StableFor π (fun C => C.Nonempty ∧ C.card ≤ m) (StrictBlock (thresholdPGG N T B c)) ↔
          ThresholdDeterrence G τ T) := by
  obtain ⟨K, hK⟩ := eventually_canonical G τ
  refine ⟨K, fun k hk => ?_⟩
  exact ⟨fun _ _ hr hc _ hm => strict_capped_iff hm (linear_equilibria_iff (hK k hk) hv hN hr hc),
    fun _ _ _ hT hc hB _ hm => strict_capped_iff hm (threshold_nash_strict_iff (hK k hk) hv hT hc hB)⟩

end OSGT
