import OpenSourceGames.PublicGoods
import OpenSourceGames.CoreEquivalence

/-! Equilibrium participation on a directed cycle with designated outsiders submitting constant D. -/
namespace OSGT

variable {N t : Nat}

def hybridThreshold (t : Nat) (i : Fin N) : Nat := if i.val < t then 1 else 0

def hybridProfile (N t k : Nat) : Profile N := fun i =>
  if i ∈ transparentSet N t then
    quorumBot (partialTransparencyGraph N t) (hybridThreshold t) k i
  else defectBot

def hybridAction (N t : Nat) : Fin N → Action := fun i =>
  if i ∈ transparentSet N t then .C else .D

theorem coopCount_hybridAction (ht : t ≤ N) : coopCount (hybridAction N t) = t := by
  have he : coopSet (hybridAction N t) = transparentSet N t := by
    ext i
    by_cases hi : i ∈ transparentSet N t <;> simp [coopSet, hybridAction, hi]
  change (coopSet (hybridAction N t)).card = t
  rw [he, card_transparentSet ht]

private theorem action_of_const {π : Profile N} {a : Fin N → Action}
    (ha : EvaluatesTo π a) {i : Fin N} {b : Action} (hi : π i = .const b) : a i = b := by
  obtain ⟨n, hn⟩ := ha i
  exact nplay_unique π hn (show nplay π 1 i = some b by simp [nplay, hi, neval])

private theorem defect_of_ne_coop {x : Action} (h : x ≠ .C) : x = .D := by
  cases x <;> simp_all

private theorem count_le_of_defectors {a : Fin N → Action} {S : Finset (Fin N)}
    (h : ∀ i, i ∉ S → a i = .D) : coopCount a ≤ S.card := by
  apply Finset.card_le_card
  intro i hi
  by_contra hs
  have hc : a i = .C := (Finset.mem_filter.mp hi).2
  rw [h i hs] at hc
  contradiction

private theorem participation_iff (hN : 0 < N) (r : ℚ) {c : ℚ} (hc : 0 < c) (s : Nat) :
    0 ≤ (r*c/N) * (s : ℚ) - c ↔ (N : ℚ) ≤ r * s := by
  have hp : (0 : ℚ) < N := by exact_mod_cast hN
  rw [sub_nonneg, show r*c/N*(s:ℚ) = (r*s)*c/N by ring, le_div_iff₀ hp,
    mul_comm c (N : ℚ), mul_le_mul_iff_left₀ hc]

/-- In any program Nash equilibrium, a cooperator can secure a nonnegative
    payoff by replacing its submitted program with the constant defector. -/
theorem nash_cooperator_participation {π : Profile N} {a : Fin N → Action} {r c : ℚ}
    (hN : 0 < N) (hr : 0 ≤ r) (hc : 0 < c) (hne : IsProgramNash (linearPGG N r c) π a)
    {v : Fin N} (hv : a v = .C) : (N : ℚ) ≤ r * coopCount a := by
  obtain ⟨b, hb⟩ := evaluatesTo_exists (updatePlayer π v defectBot)
  have hd : b v = .D := action_of_const hb (by simp [updatePlayer, defectBot])
  have h := hne.2 v defectBot b hb
  simp only [linearPGG, hv, hd, reduceCtorEq, if_false, if_true, sub_zero] at h
  apply (participation_iff hN r hc _).mp
  exact (show 0 ≤ r * c / N * (coopCount b : ℚ) by positivity).trans h

theorem hybrid_evaluates (ht : 1 ≤ t) (htN : t ≤ N) :
    ∃ K, ∀ k ≥ K, EvaluatesTo (hybridProfile N t k) (hybridAction N t) := by
  let G := partialTransparencyGraph N t
  let τ : Fin N → Nat := hybridThreshold t
  let O := transparentSet N t
  obtain ⟨K, hK⟩ := shieldCore_completeness G τ
  refine ⟨K, fun k hk i => ⟨2, ?_⟩⟩
  by_cases hi : i ∈ O
  · have hT := hK k hk O ∅ (hybridProfile N t k)
        (by
          intro w hw _
          have hw' : w.val < t := (Finset.mem_filter.mp hw).2
          simpa [τ, hybridThreshold, hw'] using partialTransparency_O_is_core ht htN w hw)
        (by simp)
        (by intro w hw _; exact if_pos hw)
        (by
          intro w _ _ j _
          apply standard_bot_size_le
          by_cases hj : j ∈ O
          · exact Or.inl (if_pos hj)
          · exact Or.inr (Or.inr (if_neg hj)))
    simpa [hybridAction, show i ∈ transparentSet N t from hi] using hT i hi
  · have hi' : i ∉ transparentSet N t := hi
    simp [hybridAction, hybridProfile, hi', nplay, neval, defectBot]

private theorem hybrid_defector_outcome (ht : 1 ≤ t) (htN : t ≤ N)
    {k : Nat} {v : Fin N} {q : NProg N} {a : Fin N → Action}
    (hev : EvaluatesTo (updatePlayer (hybridProfile N t k) v q) a)
    (hv : v ∈ transparentSet N t) (hvD : a v = .D) : a = allD N := by
  let G := partialTransparencyGraph N t
  let τ : Fin N → Nat := hybridThreshold t
  let O := transparentSet N t
  let F := insert v (Finset.univ \ O)
  let π := updatePlayer (hybridProfile N t k) v q
  have hFD : ∀ i ∈ F, a i = .D := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hout
    · exact hvD
    · have hO := (Finset.mem_sdiff.mp hout).2
      have hne : i ≠ v := fun h => hO (h ▸ hv)
      exact action_of_const hev (by simp [updatePlayer, hne, hybridProfile, show i ∉ transparentSet N t from hO, defectBot])
  have hno : ∀ i ∈ F, ¬ ∃ n, nplay π n i = some .C := by
    rintro i hi ⟨n, hn⟩
    obtain ⟨m, hm⟩ := hev i
    rw [hFD i hi] at hm
    exact Action.noConfusion (nplay_unique π hn hm)
  have honn : ∀ i, i ∉ F → i ∉ (∅ : Finset (Fin N)) → π i = quorumBot G τ k i := by
    intro i hi _
    have hne : i ≠ v := fun he => hi (he ▸ Finset.mem_insert_self _ _)
    have hO : i ∈ O := by
      by_contra hh
      exact hi (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩))
    simp [π, updatePlayer, hne, hybridProfile, show i ∈ transparentSet N t from hO, G, τ]
  have hdrop := partialTransparency_O_collapses_of_fault ht htN F hv (Finset.mem_insert_self _ _)
  have hnoC := shieldCascade_no_playC G τ k F ∅ π hno honn
  funext i
  change a i = .D
  by_cases hi : i ∈ O
  · apply defect_of_ne_coop
    intro hc
    obtain ⟨n, hn⟩ := hev i
    exact hnoC i (hdrop hi) ⟨n, hc ▸ hn⟩
  · exact hFD i (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩))

/-- The fixed hybrid profile always realizes `t` cooperators at sufficiently large
    budget. Its stability against all unilateral programs changes at `r*t = N`. -/
theorem hybrid_nash_iff (ht : 1 ≤ t) (htN : t ≤ N) {r c : ℚ}
    (hr : 1 < r) (hrN : r < N) (hc : 0 < c) :
    ∃ K, ∀ k ≥ K, IsProgramNash (linearPGG N r c) (hybridProfile N t k) (hybridAction N t) ↔
      (N : ℚ) ≤ r * t := by
  have hN : 0 < N := by omega
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  let d := r*c/N
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdc : d < c := (div_lt_iff₀ hNq).mpr (by nlinarith only [mul_lt_mul_of_pos_right hrN hc])
  obtain ⟨K, hK⟩ := hybrid_evaluates ht htN
  refine ⟨K, fun k hk => ⟨?_, ?_⟩⟩
  · intro hne
    let v : Fin N := ⟨0, hN⟩
    have hv : hybridAction N t v = .C := by
      simp [hybridAction, transparentSet, v, show t ≠ 0 by omega]
    simpa [coopCount_hybridAction htN] using nash_cooperator_participation hN (by linarith) hc hne hv
  · intro hrt
    refine ⟨hK k hk, fun v q a hev => ?_⟩
    let O := transparentSet N t
    have hout (i : Fin N) (hi : i ∉ O) (hne : i ≠ v) : a i = .D :=
      action_of_const hev (by simp [updatePlayer, hne, hybridProfile, show i ∉ transparentSet N t from hi, defectBot])
    change d * (coopCount a : ℚ) - (if a v = .C then c else 0) ≤
      d * (coopCount (hybridAction N t) : ℚ) - (if hybridAction N t v = .C then c else 0)
    rw [coopCount_hybridAction htN]
    by_cases hv : v ∈ O
    · rw [show hybridAction N t v = .C from if_pos hv, if_pos rfl]
      by_cases ha : a v = .C
      · have hs := count_le_of_defectors (S := O) (fun i hi => hout i hi (fun he => hi (he ▸ hv)))
        have hs' : (coopCount a : ℚ) ≤ t := by exact_mod_cast hs.trans_eq (card_transparentSet htN)
        rw [if_pos ha]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left hs' hd) c
      · have hall := hybrid_defector_outcome ht htN hev hv (defect_of_ne_coop ha)
        rw [if_neg ha, hall, coopCount_allD]
        simpa using (participation_iff hN r hc t).mpr hrt
    · rw [show hybridAction N t v = .D from if_neg hv]
      simp only [reduceCtorEq, if_false, sub_zero]
      by_cases ha : a v = .C
      · have hs := count_le_of_defectors (S := insert v O) (fun i hi => hout i
          (fun h => hi (Finset.mem_insert_of_mem h)) (fun he => hi (he ▸ Finset.mem_insert_self _ _)))
        have hcard : (insert v O).card = t + 1 := by rw [Finset.card_insert_of_notMem hv, card_transparentSet htN]
        have hs' : (coopCount a : ℚ) ≤ (t : ℚ) + 1 := by exact_mod_cast hs.trans_eq hcard
        rw [if_pos ha]
        nlinarith only [mul_le_mul_of_nonneg_left hs' hd, hdc]
      · have hs := count_le_of_defectors (S := O) (fun i hi => by
          by_cases h : i = v
          · exact h ▸ defect_of_ne_coop ha
          · exact hout i hi h)
        have hs' : (coopCount a : ℚ) ≤ t := by exact_mod_cast hs.trans_eq (card_transparentSet htN)
        rw [if_neg ha, sub_zero]
        exact mul_le_mul_of_nonneg_left hs' hd

/-- Below the participation cutoff, every Nash outcome with the designated outsiders
    fixed to constant defection has zero contributors. -/
theorem below_cutoff_allD {π : Profile N} {a : Fin N → Action} {r c : ℚ}
    (hN : 0 < N) (htN : t ≤ N) (hr : 0 ≤ r) (hc : 0 < c) (hcut : r * t < N)
    (hop : ∀ i ∉ transparentSet N t, π i = defectBot)
    (hne : IsProgramNash (linearPGG N r c) π a) : a = allD N := by
  have hs := count_le_of_defectors (fun i hi => action_of_const hne.1 (hop i hi))
  have hle : (coopCount a : ℚ) ≤ t := by exact_mod_cast hs.trans_eq (card_transparentSet htN)
  funext i
  apply defect_of_ne_coop
  intro hi
  exact (not_le_of_gt hcut) ((nash_cooperator_participation hN hr hc hne hi).trans
    (mul_le_mul_of_nonneg_left hle hr))

/-- The all-defect program profile supplies an equilibrium on either side of the cutoff. -/
theorem constant_defection_nash {r c : ℚ} (hN : 0 < N) (hr : 0 ≤ r) (hrN : r < N)
    (hc : 0 < c) :
    IsProgramNash (linearPGG N r c) (fun _ => defectBot) (allD N) := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  let d := r*c/N
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdc : d < c := (div_lt_iff₀ hNq).mpr (by nlinarith only [mul_lt_mul_of_pos_right hrN hc])
  refine ⟨fun _ => ⟨1, rfl⟩, fun v q a hev => ?_⟩
  have hout (i : Fin N) (hi : i ≠ v) : a i = .D :=
    action_of_const hev (by simp [updatePlayer, hi, defectBot])
  change d * (coopCount a : ℚ) - (if a v = .C then c else 0) ≤ _
  simp only [linearPGG, coopCount_allD, allD, reduceCtorEq, if_false, sub_zero,
    Nat.cast_zero, mul_zero]
  by_cases ha : a v = .C
  · have hs := count_le_of_defectors (S := {v}) (fun i hi => hout i (by simpa using hi))
    have hs' : (coopCount a : ℚ) ≤ 1 := by exact_mod_cast hs.trans_eq (Finset.card_singleton v)
    rw [if_pos ha]
    nlinarith only [mul_le_mul_of_nonneg_left hs' hd, hdc]
  · have h : a = allD N := by
      funext i
      by_cases he : i = v
      · exact he ▸ defect_of_ne_coop ha
      · exact hout i he
    simp [h, coopCount_allD, allD]

/-- The largest cooperation count attainable in a Nash equilibrium with designated
    outsiders fixed to constant defection. The maximum is attained on both sides
    of the cutoff, including equality at `r*t = N`. -/
theorem max_equilibrium_participation (ht : 1 ≤ t) (htN : t ≤ N) {r c : ℚ}
    (hr : 1 < r) (hrN : r < N) (hc : 0 < c) :
    let M := if (N : ℚ) ≤ r * t then t else 0
    (∃ π a, (∀ i ∉ transparentSet N t, π i = defectBot) ∧
      IsProgramNash (linearPGG N r c) π a ∧ coopCount a = M) ∧
    (∀ π a, (∀ i ∉ transparentSet N t, π i = defectBot) →
      IsProgramNash (linearPGG N r c) π a → coopCount a ≤ M) := by
  have hN : 0 < N := by omega
  have hr' : 0 ≤ r := by linarith
  by_cases h : (N : ℚ) ≤ r * t
  · simp only [if_pos h]
    obtain ⟨K, hK⟩ := hybrid_nash_iff ht htN hr hrN hc
    refine ⟨⟨hybridProfile N t K, hybridAction N t, fun i hi => if_neg hi,
      (hK K le_rfl).mpr h, coopCount_hybridAction htN⟩, ?_⟩
    intro π a hop hne
    have hs := count_le_of_defectors (fun i hi => action_of_const hne.1 (hop i hi))
    exact hs.trans_eq (card_transparentSet htN)
  · simp only [if_neg h]
    refine ⟨⟨fun _ => defectBot, allD N, fun _ _ => rfl, constant_defection_nash hN hr' hrN hc,
      coopCount_allD N⟩, ?_⟩
    intro π a hop hne
    rw [below_cutoff_allD hN htN hr' hc (lt_of_not_ge h) hop hne, coopCount_allD]

end OSGT
