import OpenSourceGames.Equilibria
import OpenSourceGames.Extremal

/-! The extremal graph problem stated directly in terms of program Nash equilibrium,
transferable-utility strong equilibrium, and evaluated single-defector deviations. -/
namespace OSGT

/-- Every unilateral replacement by the constant-defector program evaluates, and
at most `M` players defect in the resulting action vector. -/
def SingletonProgramLossAtMost {N : ℕ} (π : Profile N) (M : ℕ) : Prop :=
  ∀ v : Fin N, ∃ a : Fin N → Action,
    EvaluatesTo (updatePlayer π v defectBot) a ∧ (defectSet a).card ≤ M

theorem singleton_program_loss_iff {N k M : ℕ} {G : DirGraph N} {τ : Fin N → ℕ}
    (H : CanonicalAt G τ k) :
    SingletonProgramLossAtMost (quorumBot G τ k) M ↔ SingletonLossAtMost G τ M := by
  have hactual (v : Fin N) :
      EvaluatesTo (updatePlayer (quorumBot G τ k) v defectBot) (afterLoss (collapse G τ {v})) := by
    have hp : updatePlayer (quorumBot G τ k) v defectBot = shieldedProfile G τ k {v} ∅ := by
      funext i
      by_cases hi : i = v <;> simp [updatePlayer, shieldedProfile, hi]
    rw [hp]
    exact H {v} ∅ (by simp)
  have hloss (v : Fin N) : defectSet (afterLoss (collapse G τ {v})) = collapse G τ {v} := by
    ext i
    rw [mem_defectSet, afterLoss_eq_D]
  constructor
  · intro h v
    obtain ⟨a, he, hcard⟩ := h v
    rw [evaluatesTo_unique he (hactual v), hloss v] at hcard
    exact hcard
  · intro h v
    exact ⟨_, hactual v, by simpa [hloss v] using h v⟩

theorem linearCartelTest_of_disjoint_shields {N : ℕ} {G : DirGraph N} {τ : Fin N → ℕ}
    {r : ℚ} (hr : 0 ≤ r) (hcart : ∀ D S : Finset (Fin N), D.Nonempty → Disjoint D S →
      (D.card : ℚ) * N ≤ (D.card + S.card : ℚ) * r * (shieldCollapse G τ D S).card) :
    LinearCartelTest G τ r N := by
  intro C _ _ D hDC
  by_cases hD : D.Nonempty
  · have hsum : (D.card : ℚ) + (C \ D).card = C.card := by
      exact_mod_cast (by simpa [Nat.add_comm] using Finset.card_sdiff_add_card_eq_card hDC :
        D.card + (C \ D).card = C.card)
    simpa only [hsum] using hcart D (C \ D) hD Finset.disjoint_sdiff
  · rw [Finset.not_nonempty_iff_eq_empty.mp hD]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

/-- The exact least uniform loss over all eventually Nash quorum designs is attained
by a design that is eventually TU-strong against all terminating coalition programs.
Fault losses count actual outcomes of unilateral constant defection. -/
theorem extremal_program_singleton_loss {N : ℕ} {r c : ℚ}
    (hr1 : 1 < r) (hrN : r < N) (hc : 0 < c) :
    let Mstar := optimalSingletonLoss N ⌈(N : ℚ) / r⌉₊
    IsLeast {M : ℕ | ∃ (G : DirGraph N) (τ : Fin N → ℕ), ValidQuorum G τ ∧
      ∃ K, ∀ k ≥ K, IsProgramNash (linearPGG N r c) (quorumBot G τ k) (allC N) ∧
        SingletonProgramLossAtMost (quorumBot G τ k) M} Mstar ∧
    ∃ (G : DirGraph N) (τ : Fin N → ℕ), ValidQuorum G τ ∧
      ∃ K, ∀ k ≥ K, IsTUStrongProgramEq (linearPGG N r c) (quorumBot G τ k) (allC N) ∧
        SingletonProgramLossAtMost (quorumBot G τ k) Mstar := by
  dsimp only
  let M := optimalSingletonLoss N ⌈(N : ℚ) / r⌉₊
  have hr : 0 < r := by linarith
  have hN : 0 < N := by exact_mod_cast (hr.trans hrN)
  obtain ⟨hmin, G, τ, hv, hl, hcart⟩ := linear_extremal_singleton_loss hr1 hrN
  have ht := linearCartelTest_of_disjoint_shields hr.le hcart
  obtain ⟨K, hK⟩ := eventually_canonical G τ
  have hstable (k : ℕ) (hk : K ≤ k) :
      IsTUStrongProgramEq (linearPGG N r c) (quorumBot G τ k) (allC N) ∧
      SingletonProgramLossAtMost (quorumBot G τ k) M :=
    ⟨(linear_tu_iff (hK k hk) hv hN hr hc N).mpr ht, (singleton_program_loss_iff (hK k hk)).mpr hl⟩
  refine ⟨⟨⟨G, τ, hv, K, fun k hk =>
    ⟨strictStrong_implies_nash (tuStrong_implies_strictStrong (hstable k hk).1), (hstable k hk).2⟩⟩,
    ?_⟩, ⟨G, τ, hv, K, hstable⟩⟩
  rintro L ⟨G', τ', hv', K', hK'⟩
  obtain ⟨Kc, hKc⟩ := eventually_canonical G' τ'
  let k := max K' Kc
  obtain ⟨hnash, hbound⟩ := hK' k (le_max_left _ _)
  have H := hKc k (le_max_right _ _)
  exact hmin.2 ⟨G', τ', hv', (linear_equilibria_iff H hv' hN hr hc).1.mp hnash,
    (singleton_program_loss_iff H).mp hbound⟩

end OSGT
