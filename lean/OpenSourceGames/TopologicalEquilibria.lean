import OpenSourceGames.Equilibria

namespace OSGT

variable {N k : ℕ}

private theorem complete_valid : ValidQuorum (completeGraph N) (fun _ => N - 1) := by
  intro i
  rw [completeGraph_outDegree]

private theorem cycle_valid (hn : 1 ≤ N) : ValidQuorum (cycleGraph N) (fun _ => 1) := by
  intro i
  rw [cycleGraph_outDegree hn]

private theorem complete_threshold_test {T m : ℕ} (hn : 2 ≤ N) (ht : T < N) :
    ThresholdCartelTest (completeGraph N) (fun _ => N - 1) T m ↔ m ≤ T := by
  constructor
  · intro test
    by_contra! hm
    obtain ⟨C, _, hcard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin N))) (n := T+1) (by simp; omega)
    have hC : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hC
    have hv' : ({v} : Finset _) ⊆ C := Finset.singleton_subset_iff.mpr hv
    have h := test C ⟨v,hv⟩ (by omega) {v} hv' (by simp)
    rw [completeGraph_unanimity_shieldCollapse hn _ _ (by simp) Finset.disjoint_sdiff] at h
    have hd := Finset.card_sdiff_add_card_eq_card hv'
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (C \ {v}))
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at *
    omega
  · intro hm C _ hCm D hd hD
    rw [completeGraph_unanimity_shieldCollapse hn _ _ hD Finset.disjoint_sdiff]
    have hdpos := Finset.card_pos.mpr hD
    have hsum := Finset.card_sdiff_add_card_eq_card hd
    have hall := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (C \ D))
    simp only [Finset.card_univ, Fintype.card_fin] at hall
    omega

private theorem cycle_threshold_test {T m : ℕ} (hn : 2 ≤ N) (hT : 0 < T) (ht : T < N) :
    ThresholdCartelTest (cycleGraph N) (fun _ => 1) T m ↔ m ≤ 1 := by
  constructor
  · intro test
    by_contra! hm
    let v : Fin N := ⟨0,by omega⟩
    let w : Fin N := ⟨N-1,by omega⟩
    have ne : v ≠ w := by intro h; have := congrArg Fin.val h; dsimp [v,w] at this; omega
    have hw : ({v,w} : Finset (Fin N)) \ {v} = {w} := by ext i; simp; grind
    have h := test {v,w} (by simp) (by simp [ne]; omega) {v} (by simp) (by simp)
    rw [hw] at h
    have hshield : shieldCollapse (cycleGraph N) (fun _ => 1) {v} {w} = {v} :=
      cycleGraph_two_player_shield hn
    rw [hshield, Finset.card_singleton] at h
    omega
  · intro hm C hC hCm D hd hD
    have hpos := Finset.card_pos.mpr hC
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (show C.card = 1 by omega)
    have he : D = {v} := Finset.eq_of_subset_of_card_le hd (by simpa using Finset.card_pos.mpr hD)
    subst D
    simp only [Finset.sdiff_self]
    change N < T + (collapse (cycleGraph N) (fun _ => 1) {v}).card
    rw [cycleGraph_collapse_singleton (by omega), Finset.card_univ, Fintype.card_fin]
    omega

theorem threshold_complete_separation {T m : ℕ} (hn : 2 ≤ N) (ht : T < N) {B c : ℚ}
    (hc : 0 < c) (hB : c < B) (H : CanonicalAt (completeGraph N) (fun _ => N-1) k) :
    (IsWeakMStrongProgramEq (thresholdPGG N T B c) m
      (quorumBot (completeGraph N) (fun _ => N-1) k) (allC N) ↔ m ≤ T) ∧
    (IsTUMStrongProgramEq (thresholdPGG N T B c) m
      (quorumBot (completeGraph N) (fun _ => N-1) k) (allC N) ↔ m ≤ T) := by
  obtain ⟨hw,hu⟩ := threshold_coalitions_iff H complete_valid ht.le hc hB m
  exact ⟨hw.trans (complete_threshold_test hn ht),hu.trans (complete_threshold_test hn ht)⟩

theorem threshold_cycle_separation {T m : ℕ} (hn : 2 ≤ N) (hT : 0 < T) (ht : T < N)
    {B c : ℚ} (hc : 0 < c) (hB : c < B) (H : CanonicalAt (cycleGraph N) (fun _ => 1) k) :
    (IsWeakMStrongProgramEq (thresholdPGG N T B c) m
      (quorumBot (cycleGraph N) (fun _ => 1) k) (allC N) ↔ m ≤ 1) ∧
    (IsTUMStrongProgramEq (thresholdPGG N T B c) m
      (quorumBot (cycleGraph N) (fun _ => 1) k) (allC N) ↔ m ≤ 1) := by
  obtain ⟨hw,hu⟩ := threshold_coalitions_iff H (cycle_valid (by omega)) ht.le hc hB m
  exact ⟨hw.trans (cycle_threshold_test hn hT ht),hu.trans (cycle_threshold_test hn hT ht)⟩

theorem linear_cycle_separation (hn : 2 ≤ N) {r c : ℚ} (hr : 1 ≤ r) (hc : 0 < c)
    (h2r : 2*r < N) (H : CanonicalAt (cycleGraph N) (fun _ => 1) k) :
    IsStrictStrongProgramEq (linearPGG N r c) (quorumBot (cycleGraph N) (fun _ => 1) k) (allC N) ∧
    ¬ IsTUMStrongProgramEq (linearPGG N r c) 2 (quorumBot (cycleGraph N) (fun _ => 1) k) (allC N) := by
  have valid := cycle_valid (N := N) (by omega)
  have hr' : 0 < r := by linarith
  constructor
  · apply (linear_equilibria_iff H valid (by omega) hr' hc).2.mpr
    intro v
    rw [cycleGraph_collapse_singleton (by omega), Finset.card_univ, Fintype.card_fin]
    simpa using (mul_le_mul_of_nonneg_right hr (show 0 ≤ (N:ℚ) by positivity))
  · intro h
    have ht := (linear_tu_iff H valid (by omega) hr' hc 2).mp h
    let v : Fin N := ⟨0,by omega⟩
    let w : Fin N := ⟨N-1,by omega⟩
    have ne : v ≠ w := by intro e; have := congrArg Fin.val e; dsimp [v,w] at this; omega
    have hw : ({v,w} : Finset (Fin N)) \ {v} = {w} := by ext i; simp; grind
    have bad := ht {v,w} (by simp) (by simp [ne]) {v} (by simp)
    have hshield : shieldCollapse (cycleGraph N) (fun _ => 1) {v} {w} = {v} :=
      cycleGraph_two_player_shield hn
    rw [hw,hshield] at bad
    simp [ne] at bad
    linarith

/-- Full TU stability of the unanimous complete graph for a linear public good. -/
theorem linear_complete_unanimity {r c : ℚ} (hn : 2 ≤ N) (hr : 1 ≤ r) (hc : 0 < c)
    (H : CanonicalAt (completeGraph N) (fun _ => N-1) k) :
    IsTUStrongProgramEq (linearPGG N r c) (quorumBot (completeGraph N) (fun _ => N-1) k) (allC N) := by
  have hr' : 0 < r := by linarith
  apply (linear_tu_iff H complete_valid (by omega) hr' hc N).mpr
  intro C _ hm D hd
  by_cases hD : D.Nonempty
  · rw [completeGraph_unanimity_shieldCollapse hn _ _ hD Finset.disjoint_sdiff]
    let S := C \ D
    let X := (Finset.univ : Finset (Fin N)) \ S
    have hs : (S.card : ℚ) + D.card = C.card := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hd
    have hx : (X.card : ℚ) + S.card = N := by
      exact_mod_cast (show X.card + S.card = N by simpa [X] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S))
    have hm' : (C.card : ℚ) ≤ N := by exact_mod_cast hm
    have cross := mul_nonneg (show (0 : ℚ) ≤ S.card by positivity) (sub_nonneg.mpr hm')
    change (D.card : ℚ)*N ≤ C.card * r * X.card
    calc
      (D.card : ℚ)*N ≤ C.card * X.card := by
        rw [show (D.card : ℚ) = C.card - S.card by linarith,
          show (X.card : ℚ) = N - S.card by linarith]
        nlinarith only [cross]
      _ ≤ C.card * r * X.card := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using mul_le_mul_of_nonneg_left hr (show (0:ℚ) ≤ C.card by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hD]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

/-- Lowering a uniform complete-graph quorum leaves a single canonical failure
and destroys unilateral stability in the social-dilemma parameter range. -/
theorem linear_complete_fault_tolerant {r c : ℚ} (hn : 3 ≤ N) (hr : 0 < r) (hrN : r < N)
    (hc : 0 < c) (t : ℕ) (ht : t ≤ N-2) (H : CanonicalAt (completeGraph N) (fun _ => t) k) :
    (∀ v, (core (completeGraph N) (fun _ => t) {v}).card = N-1) ∧
    ¬ IsProgramNash (linearPGG N r c) (quorumBot (completeGraph N) (fun _ => t) k) (allC N) := by
  have valid : ValidQuorum (completeGraph N) (fun _ => t) := by
    intro i
    rw [completeGraph_outDegree]
    change t ≤ N-1
    omega
  constructor
  · intro v
    have h := card_collapse_add_core (completeGraph N) (fun _ => t) {v}
    rw [completeGraph_ft_collapse_singleton hn t ht,Finset.card_singleton] at h
    omega
  · intro h
    let v : Fin N := ⟨0,by omega⟩
    have e := (linear_equilibria_iff H valid (by omega) hr hc).1.mp h v
    rw [completeGraph_ft_collapse_singleton hn t ht, Finset.card_singleton] at e
    exact hrN.not_ge (by simpa using e)

end OSGT
