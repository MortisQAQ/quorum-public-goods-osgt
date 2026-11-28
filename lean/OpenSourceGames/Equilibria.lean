import OpenSourceGames.Replacement

/-! Exact pure equilibrium criteria for both public-goods games. Coalition sizes are upper bounds.
All tests quantify over every submitted program of the language. -/
namespace OSGT

variable {N : ℕ} {G : DirGraph N} {τ : Fin N → ℕ} {k : ℕ}

def OutsiderMonotone (Γ : PayoffGame N) :=
  ∀ X Y : Finset (Fin N), Y ⊆ X → ∀ i, (i ∈ Y ↔ i ∈ X) →
    Γ.payoff (afterLoss X) i ≤ Γ.payoff (afterLoss Y) i

theorem linear_outsiderMonotone {r c : ℚ} (hr : 0 < r) (hc : 0 < c) :
    OutsiderMonotone (linearPGG N r c) := by
  intro X Y hsub i hi
  have hx := coopCount_afterLoss X
  have hy := coopCount_afterLoss Y
  have h := Finset.card_le_card hsub
  have h' : (coopCount (afterLoss X) : ℚ) ≤ coopCount (afterLoss Y) := by
    exact_mod_cast (show coopCount (afterLoss X) ≤ coopCount (afterLoss Y) by omega)
  simp only [linearPGG, afterLoss_eq_C, hi]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left h' (by positivity)) _

theorem threshold_outsiderMonotone (T : ℕ) {B c : ℚ} (hB : 0 ≤ B) :
    OutsiderMonotone (thresholdPGG N T B c) := by
  intro X Y hsub i hi
  have hx := coopCount_afterLoss X
  have hy := coopCount_afterLoss Y
  have h := Finset.card_le_card hsub
  simp only [thresholdPGG, afterLoss_eq_C, hi]
  apply sub_le_sub_right
  split_ifs <;> first | omega | exact le_rfl

private theorem member_payoff_le {Γ : PayoffGame N} (hm : OutsiderMonotone Γ)
    {C X Y : Finset (Fin N)} (hs : Y ⊆ X) (he : C ∩ Y = C ∩ X) {i} (hi : i ∈ C) :
    Γ.payoff (afterLoss X) i ≤ Γ.payoff (afterLoss Y) i := by
  apply hm X Y hs i
  have h : i ∈ C ∩ Y ↔ i ∈ C ∩ X := he ▸ Iff.rfl
  simpa [hi] using h

theorem monotone_strictBlock {Γ : PayoffGame N} (hm : OutsiderMonotone Γ) :
    MonotoneBlock (StrictBlock Γ) := by
  intro C X Y hs he h i hi
  exact (h i hi).trans_le (member_payoff_le hm hs he hi)

theorem monotone_weakBlock {Γ : PayoffGame N} (hm : OutsiderMonotone Γ) :
    MonotoneBlock (WeakBlock Γ) := by
  rintro C X Y hs he ⟨hw, i, hi, hg⟩
  exact ⟨fun j hj => (hw j hj).trans (member_payoff_le hm hs he hj),
    i,hi,hg.trans_le (member_payoff_le hm hs he hi)⟩

theorem monotone_tuBlock {Γ : PayoffGame N} (hm : OutsiderMonotone Γ) :
    MonotoneBlock (TUBlock Γ) := by
  intro C X Y hs he h
  exact lt_of_lt_of_le h (Finset.sum_le_sum fun _ hi => member_payoff_le hm hs he hi)

private theorem stable_tu {π : Profile N} {Γ : PayoffGame N} {m : ℕ} :
    IsTUMStrongProgramEq Γ m π (allC N) ↔
      StableFor π (fun C => C.Nonempty ∧ C.card ≤ m) (TUBlock Γ) := by
  constructor
  · exact fun ⟨hb, h⟩ => ⟨hb, fun C ⟨hc, hm⟩ p a ha => not_lt_of_ge (h C p a hc hm ha)⟩
  · exact fun ⟨hb, h⟩ => ⟨hb, fun C p a hc hm ha => le_of_not_gt (h C ⟨hc, hm⟩ p a ha)⟩

private theorem stable_weak {π : Profile N} {Γ : PayoffGame N} {m : ℕ} :
    IsWeakMStrongProgramEq Γ m π (allC N) ↔
      StableFor π (fun C => C.Nonempty ∧ C.card ≤ m) (WeakBlock Γ) := by
  constructor
  · exact fun ⟨hb,h⟩ => ⟨hb,fun C ⟨hc,hm⟩ p a ha => h C p a hc hm ha⟩
  · exact fun ⟨hb,h⟩ => ⟨hb,fun C p a hc hm ha => h C ⟨hc,hm⟩ p a ha⟩

private theorem stable_strict {π : Profile N} {Γ : PayoffGame N} :
    IsStrictStrongProgramEq Γ π (allC N) ↔ StableFor π Finset.Nonempty (StrictBlock Γ) := by
  constructor
  · exact fun ⟨hb,h⟩ => ⟨hb,fun C hc p a ha => h C p a hc ha⟩
  · exact fun ⟨hb,h⟩ => ⟨hb,fun C p a hc ha => h C hc p a ha⟩

private theorem stable_nash {π : Profile N} {Γ : PayoffGame N} :
    IsProgramNash Γ π (allC N) ↔
      StableFor π (fun C => ∃ i, C = {i}) (StrictBlock Γ) := by
  have hupdate (v : Fin N) (p : Profile N) :
      updateCoalition π {v} p = updatePlayer π v (p v) := by
    funext i; by_cases h : i = v <;> simp [updateCoalition, updatePlayer,h]
  constructor
  · rintro ⟨hb,h⟩
    refine ⟨hb, ?_⟩
    rintro _ ⟨v,rfl⟩ p a ha hp
    rw [hupdate] at ha
    exact (not_lt_of_ge (h v _ a ha)) (hp v (by simp))
  · rintro ⟨hb,h⟩
    refine ⟨hb, fun v q a ha => le_of_not_gt ?_⟩
    intro hg
    apply h {v} ⟨v,rfl⟩ (fun _ => q) a
    · simpa only [hupdate] using ha
    · intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      exact hg

def LinearDeterrence (G : DirGraph N) (τ : Fin N → ℕ) (r : ℚ) : Prop :=
  ∀ v : Fin N, (N : ℚ) ≤ r * (collapse G τ {v}).card

def ThresholdDeterrence (G : DirGraph N) (τ : Fin N → ℕ) (T : ℕ) : Prop :=
  ∀ v : Fin N, N < T + (collapse G τ {v}).card

def LinearCartelTest (G : DirGraph N) (τ : Fin N → ℕ) (r : ℚ) (m : ℕ) : Prop :=
  ∀ C : Finset (Fin N), C.Nonempty → C.card ≤ m → ∀ D ⊆ C,
    (D.card : ℚ) * N ≤ C.card * r * (shieldCollapse G τ D (C \ D)).card

def ThresholdCartelTest (G : DirGraph N) (τ : Fin N → ℕ) (T m : ℕ) : Prop :=
  ∀ C : Finset (Fin N), C.Nonempty → C.card ≤ m → ∀ D ⊆ C, D.Nonempty →
    N < T + (shieldCollapse G τ D (C \ D)).card

theorem linear_tu_iff (H : CanonicalAt G τ k) (hv : ValidQuorum G τ) (hN : 0 < N)
    {r c : ℚ} (hr : 0 < r) (hc : 0 < c) (m : ℕ) :
    IsTUMStrongProgramEq (linearPGG N r c) m (quorumBot G τ k) (allC N) ↔
      LinearCartelTest G τ r m := by
  rw [stable_tu, stable_iff_canonical H hv _ _ (monotone_tuBlock (linear_outsiderMonotone hr hc))]
  simp only [linear_tu_block_iff hN r hc, not_lt, LinearCartelTest, and_imp]
  constructor <;> intro h C hC hm D hd <;> simpa [cartel_inter_loss C D hd] using h C hC hm D hd

private theorem singleton_loss (v : Fin N) :
    shieldCollapse G τ {v} ({v} \ {v}) = collapse G τ {v} := by simp [collapse]

theorem linear_strict_of_deterrence (H : CanonicalAt G τ k) (hv : ValidQuorum G τ)
    (hN : 0 < N) {r c : ℚ} (hr : 0 < r) (hc : 0 < c) (h : LinearDeterrence G τ r) :
    IsStrictStrongProgramEq (linearPGG N r c) (quorumBot G τ k) (allC N) := by
  apply stable_strict.mpr
  apply (stable_iff_canonical H hv _ _ (monotone_strictBlock (linear_outsiderMonotone hr hc))).mpr
  intro C hC D hd hb
  obtain ⟨hs, hg⟩ := (linear_strict_block_iff hN hr hc hC).mp hb
  have he := cartel_inter_loss (G := G) (τ := τ) C D hd
  rw [Finset.inter_eq_left.mpr hs] at he
  subst D
  simp only [Finset.sdiff_self] at hg
  obtain ⟨v, hv'⟩ := hC
  have hsub := collapse_mono G τ (Finset.singleton_subset_iff.mpr hv')
  have hle : ((collapse G τ {v}).card : ℚ) ≤ (collapse G τ C).card := by exact_mod_cast Finset.card_le_card hsub
  exact (not_lt_of_ge ((h v).trans (mul_le_mul_of_nonneg_left hle hr.le))) hg

theorem linear_deterrence_of_nash (H : CanonicalAt G τ k) (hv : ValidQuorum G τ)
    (hN : 0 < N) {r c : ℚ} (hr : 0 < r) (hc : 0 < c)
    (h : IsProgramNash (linearPGG N r c) (quorumBot G τ k) (allC N)) :
    LinearDeterrence G τ r := by
  have hn := (stable_iff_canonical H hv _ _ (monotone_strictBlock (linear_outsiderMonotone hr hc))).mp (stable_nash.mp h)
  intro v
  have hnot := hn {v} ⟨v,rfl⟩ {v} (Finset.Subset.refl _)
  rw [singleton_loss, linear_strict_block_iff hN hr hc (Finset.singleton_nonempty v)] at hnot
  exact le_of_not_gt fun hg => hnot ⟨subset_shieldCollapse G τ {v} ∅, hg⟩

theorem linear_equilibria_iff (H : CanonicalAt G τ k) (hv : ValidQuorum G τ) (hN : 0 < N)
    {r c : ℚ} (hr : 0 < r) (hc : 0 < c) :
    (IsProgramNash (linearPGG N r c) (quorumBot G τ k) (allC N) ↔ LinearDeterrence G τ r) ∧
    (IsStrictStrongProgramEq (linearPGG N r c) (quorumBot G τ k) (allC N) ↔ LinearDeterrence G τ r) := by
  have f := linear_strict_of_deterrence H hv hN hr hc
  have g := linear_deterrence_of_nash H hv hN hr hc
  exact ⟨⟨g,fun h => strictStrong_implies_nash (f h)⟩,
         ⟨fun h => g (strictStrong_implies_nash h),f⟩⟩

theorem linear_weak_iff (H : CanonicalAt G τ k) (hv : ValidQuorum G τ) (hN : 0 < N)
    {r c : ℚ} (hr : 0 < r) (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    IsWeakMStrongProgramEq (linearPGG N r c) m (quorumBot G τ k) (allC N) ↔
      LinearDeterrence G τ r := by
  constructor
  · intro hw
    apply linear_deterrence_of_nash H hv hN hr hc
    apply stable_nash.mpr
    refine ⟨hw.1, ?_⟩
    rintro _ ⟨i,rfl⟩ p a ha hs
    exact hw.2 {i} p a (by simp) (by simpa using hm) ha
      ⟨fun j hj => (hs j hj).le,i,by simp,hs i (by simp)⟩
  · intro h
    have hs := linear_strict_of_deterrence H hv hN hr hc h
    refine ⟨hs.1, fun C p a hC _ ha hw => ?_⟩
    apply hs.2 C p a hC ha
    rw [← afterLoss_defectSet a] at hw ⊢
    exact (linear_weak_iff_strict hN hr hc hC).mp hw

theorem threshold_coalitions_iff (H : CanonicalAt G τ k) (hv : ValidQuorum G τ)
    {T : ℕ} (hT : T ≤ N) {B c : ℚ} (hc : 0 < c) (hB : c < B) (m : ℕ) :
    (IsWeakMStrongProgramEq (thresholdPGG N T B c) m (quorumBot G τ k) (allC N) ↔
      ThresholdCartelTest G τ T m) ∧
    (IsTUMStrongProgramEq (thresholdPGG N T B c) m (quorumBot G τ k) (allC N) ↔
      ThresholdCartelTest G τ T m) := by
  have hmon := threshold_outsiderMonotone (N := N) (c := c) T (hc.trans hB).le
  rw [stable_weak, stable_tu,
    stable_iff_canonical H hv _ _ (monotone_weakBlock hmon),
    stable_iff_canonical H hv _ _ (monotone_tuBlock hmon)]
  have transform {P : Finset (Fin N) → (Fin N → Action) → Prop}
      (hp : ∀ (C X : Finset (Fin N)), C.Nonempty → (P C (afterLoss X) ↔
        (C ∩ X).Nonempty ∧ T + X.card ≤ N)) :
      (∀ C : Finset (Fin N), (C.Nonempty ∧ C.card ≤ m) → ∀ D ⊆ C,
        ¬ P C (afterLoss (shieldCollapse G τ D (C \ D)))) ↔ ThresholdCartelTest G τ T m := by
    constructor
    · intro hh C hC hm D hd hD
      apply lt_of_not_ge
      intro ht
      apply hh C ⟨hC, hm⟩ D hd
      apply (hp _ _ hC).mpr
      exact ⟨by rwa [cartel_inter_loss C D hd],ht⟩
    · rintro hh C ⟨hC,hm⟩ D hd hb
      obtain ⟨hD, ht⟩ := (hp _ _ hC).mp hb
      rw [cartel_inter_loss C D hd] at hD
      exact (hh C hC hm D hd hD).not_ge ht
  exact ⟨transform fun _ _ hC => (threshold_block_iffs hT hc hB hC).1,
         transform fun _ _ hC => (threshold_block_iffs hT hc hB hC).2.1⟩

theorem threshold_nash_strict_iff (H : CanonicalAt G τ k) (hv : ValidQuorum G τ)
    {T : ℕ} (hT : T ≤ N) {B c : ℚ} (hc : 0 < c) (hB : c < B) :
    (IsProgramNash (thresholdPGG N T B c) (quorumBot G τ k) (allC N) ↔ ThresholdDeterrence G τ T) ∧
    (IsStrictStrongProgramEq (thresholdPGG N T B c) (quorumBot G τ k) (allC N) ↔ ThresholdDeterrence G τ T) := by
  have hmon := monotone_strictBlock (threshold_outsiderMonotone (N := N) (c := c) T (hc.trans hB).le)
  have f : IsProgramNash (thresholdPGG N T B c) (quorumBot G τ k) (allC N) → ThresholdDeterrence G τ T := by
    intro h v
    have hn := (stable_iff_canonical H hv _ _ hmon).mp (stable_nash.mp h) {v} ⟨v,rfl⟩ {v} (Finset.Subset.refl _)
    rw [singleton_loss, (threshold_block_iffs hT hc hB (Finset.singleton_nonempty v)).2.2] at hn
    exact lt_of_not_ge fun hg => hn ⟨subset_shieldCollapse G τ {v} ∅,hg⟩
  have g : ThresholdDeterrence G τ T → IsStrictStrongProgramEq (thresholdPGG N T B c) (quorumBot G τ k) (allC N) := by
    intro h
    apply stable_strict.mpr
    apply (stable_iff_canonical H hv _ _ hmon).mpr
    intro C hC D hd hb
    obtain ⟨hs, ht⟩ := (threshold_block_iffs hT hc hB hC).2.2.mp hb
    have he := cartel_inter_loss (G := G) (τ := τ) C D hd
    rw [Finset.inter_eq_left.mpr hs] at he
    subst D
    simp only [Finset.sdiff_self] at ht
    obtain ⟨v, hv'⟩ := hC
    have hsub := Finset.card_le_card (collapse_mono G τ (Finset.singleton_subset_iff.mpr hv'))
    have hvv := h v
    change T + (collapse G τ C).card ≤ N at ht
    omega
  exact ⟨⟨f, fun h => strictStrong_implies_nash (g h)⟩, ⟨fun h => f (strictStrong_implies_nash h), g⟩⟩

end OSGT
