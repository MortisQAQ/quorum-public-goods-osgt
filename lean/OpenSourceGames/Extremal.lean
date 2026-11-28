import OpenSourceGames.TransparencyGraph

/-! Sharp worst-case singleton loss among quorum graphs with a deterrence requirement.
Every graph and cardinality here uses the same shielded cascade as the semantic bridge.
The rational corollary uses the public-good multiplier to set the deterrence requirement. -/

namespace OSGT

/-- Every fault costs at least `q` players, including the faulty player. -/
def SingletonDeterrence {N : ℕ} (G : DirGraph N) (τ : Fin N → ℕ) (q : ℕ) : Prop :=
  ∀ v : Fin N, q ≤ (collapse G τ {v}).card

/-- Every single constant-defector fault costs at most `M` players. -/
def SingletonLossAtMost {N : ℕ} (G : DirGraph N) (τ : Fin N → ℕ) (M : ℕ) : Prop :=
  ∀ v : Fin N, (collapse G τ {v}).card ≤ M

/-- Integer certificate for the transferable-utility shield inequality when `N ≤ r*q`. -/
def ShieldCertificate {N : ℕ} (G : DirGraph N) (τ : Fin N → ℕ) (q : ℕ) : Prop :=
  ∀ D S : Finset (Fin N), D.Nonempty → Disjoint D S →
    q * D.card ≤ (D.card + S.card) * (shieldCollapse G τ D S).card

theorem ShieldCertificate.singleton {N q : ℕ} {G : DirGraph N} {τ : Fin N → ℕ}
    (h : ShieldCertificate G τ q) : SingletonDeterrence G τ q := by
  intro v
  simpa [collapse] using h {v} ∅ (Finset.singleton_nonempty v) (by simp)

/-- Minimum possible upper bound on the losses induced by all singleton faults. -/
def optimalSingletonLoss (N q : ℕ) : ℕ := if q ∣ N then q else q + 1

/-- The unshielded cascade stays inside any fixed set that contains the seed. -/
theorem collapse_subset_of_fixed {N : ℕ} (G : DirGraph N) (τ : Fin N → ℕ)
    {F X : Finset (Fin N)} (hFX : F ⊆ X) (hX : shieldCollapseStep G τ ∅ X = X) :
    collapse G τ F ⊆ X := by
  suffices ∀ n, shieldCollapseIter G τ F ∅ n ⊆ X from this N
  intro n
  induction n with
  | zero => exact hFX
  | succ n ih =>
    exact hX ▸ shieldCollapseStep_mono G τ ih (Finset.Subset.refl ∅)

/-- If all principal closures have the same size, they partition the vertices into
equal-size blocks. Counting the fibers gives the divisibility obstruction. -/
theorem dvd_of_uniform_singleton_loss {N q : ℕ} (G : DirGraph N) (τ : Fin N → ℕ)
    (hu : ∀ v : Fin N, (collapse G τ {v}).card = q) : q ∣ N := by
  classical
  let A : Fin N → Finset (Fin N) := fun v => collapse G τ {v}
  have hself (x : Fin N) : x ∈ A x :=
    subset_shieldCollapse G τ {x} ∅ (Finset.mem_singleton_self x)
  have hiff (x v : Fin N) : A x = A v ↔ x ∈ A v := by
    constructor
    · intro h; rw [← h]; exact hself x
    · intro hx
      have hsub : A x ⊆ A v :=
        collapse_subset_of_fixed G τ (Finset.singleton_subset_iff.mpr hx)
          (shieldCollapse_fixed G τ {v} ∅)
      exact Finset.eq_of_subset_of_card_le hsub (by simp [A, hu])
  have hfiber (v : Fin N) : Finset.univ.filter (fun x => A x = A v) = A v := by
    ext x; simp [hiff]
  let blocks := Finset.univ.image A
  have hcount : N = blocks.card * q := calc
    N = (Finset.univ : Finset (Fin N)).card := by simp
    _ = ∑ B ∈ blocks, (Finset.univ.filter (fun x => A x = B)).card :=
      Finset.card_eq_sum_card_image A Finset.univ
    _ = ∑ _B ∈ blocks, q := by
      apply Finset.sum_congr rfl
      intro B hB
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hB
      rw [hfiber]; exact hu v
    _ = blocks.card * q := by simp
  exact ⟨blocks.card, by simpa [Nat.mul_comm] using hcount⟩

theorem singleton_loss_lower_bound {N q M : ℕ} (hN : 0 < N) (G : DirGraph N)
    (τ : Fin N → ℕ) (hd : SingletonDeterrence G τ q) (hu : SingletonLossAtMost G τ M) :
    optimalSingletonLoss N q ≤ M := by
  have hqM := (hd ⟨0, hN⟩).trans (hu _)
  unfold optimalSingletonLoss
  split_ifs with hdiv
  · exact hqM
  · by_contra! h
    exact hdiv (dvd_of_uniform_singleton_loss G τ (fun v =>
      Nat.le_antisymm ((hu v).trans (by omega)) (hd v)))

/-- One hit block with at least `q` vertices suffices, even when the coalition
contains defectors and shields in many different blocks. -/
private theorem certificate_of_hit_block {N q : ℕ} (G : DirGraph N) (τ : Fin N → ℕ)
    (hit : ∀ D S : Finset (Fin N), D.Nonempty → Disjoint D S →
      ∃ H : Finset (Fin N), q ≤ H.card ∧ H \ S ⊆ shieldCollapse G τ D S) :
    ShieldCertificate G τ q := by
  intro D S hD hDS
  obtain ⟨H, hq, hH⟩ := hit D S hD hDS
  let L := (shieldCollapse G τ D S).card
  change q * D.card ≤ (D.card + S.card) * L
  have hd : D.card ≤ L := Finset.card_le_card (subset_shieldCollapse G τ D S)
  have hcover : q ≤ L + S.card :=
    hq.trans (Finset.card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_right (Finset.card_le_card hH) _))
  by_cases hm : q ≤ D.card + S.card
  · exact Nat.mul_le_mul hm hd
  · have h₁ := Nat.mul_le_mul_left (D.card + S.card) hcover
    have h₂ := Nat.mul_le_mul_right S.card (Nat.le_of_not_ge hm)
    nlinarith

theorem modularClique_shieldCertificate {b q : ℕ} (hb : 1 ≤ b) (hq : 2 ≤ q) :
    ShieldCertificate (modularCliqueGraph b q) (fun _ => q - 1) q := by
  apply certificate_of_hit_block
  intro D S hD _
  obtain ⟨v, hv⟩ := hD
  have hc : v.val / q < b := Nat.div_lt_of_lt_mul (v.isLt.trans_eq (Nat.mul_comm b q))
  refine ⟨clusterOf b q (v.val / q), (card_clusterOf _ hc).ge, ?_⟩
  intro u hu
  obtain ⟨hblock, hS⟩ := Finset.mem_sdiff.mp hu
  apply modularCliqueGraph_hit_cluster_collapses hb hq D S hv _ hS
  simpa [clusterOf] using hblock

/-- The first `q` players inspect all other players. The peripheral players inspect nobody. -/
def unanimityHubGraph (N q : ℕ) : DirGraph N where
  adj i j := decide (i.val < q ∧ i ≠ j)

def unanimityHubQuorum (N q : ℕ) (i : Fin N) : ℕ := if i.val < q then N - 1 else 0

private theorem hub_neighborhood {N q : ℕ} {i : Fin N} (hi : i.val < q) :
    (unanimityHubGraph N q).outNeighbors i = Finset.univ.erase i := by
  ext j
  simp [DirGraph.mem_outNeighbors, unanimityHubGraph, hi, ne_comm]

theorem unanimityHub_valid {N q : ℕ} (i : Fin N) :
    unanimityHubQuorum N q i ≤ ((unanimityHubGraph N q).outNeighbors i).card := by
  by_cases hi : i.val < q
  · simp [unanimityHubQuorum, hi, hub_neighborhood hi]
  · simp [unanimityHubQuorum, hi]

theorem unanimityHub_hit {N q : ℕ} (D S : Finset (Fin N)) (hD : D.Nonempty) :
    transparentSet N q \ S ⊆ shieldCollapse (unanimityHubGraph N q) (unanimityHubQuorum N q) D S := by
  obtain ⟨v, hv⟩ := hD
  intro u hu
  obtain ⟨hH, hS⟩ := Finset.mem_sdiff.mp hu
  have hcore : u.val < q := (Finset.mem_filter.mp hH).2
  by_cases hmem : u ∈ D
  · exact subset_shieldCollapse _ _ _ _ hmem
  · have huv : v ≠ u := fun h => hmem (h ▸ hv)
    apply mem_shieldCollapse_of_step1 _ _ (by have := u.isLt; omega) hS
    let K := (unanimityHubGraph N q).outNeighbors u
    have hvK : v ∈ K := by simp [K, hub_neighborhood hcore, huv]
    have hsub : K \ D ⊆ K.erase v := by
      intro j hj
      obtain ⟨hjK, hjD⟩ := Finset.mem_sdiff.mp hj
      exact Finset.mem_erase.mpr ⟨fun h => hjD (h ▸ hv), hjK⟩
    have hle := Finset.card_le_card hsub
    have hlt := Finset.card_erase_lt_of_mem hvK
    have hcard : K.card = N - 1 := by simp [K, hub_neighborhood hcore]
    change (K \ D).card < unanimityHubQuorum N q u
    rw [unanimityHubQuorum, if_pos hcore, ← hcard]
    exact hle.trans_lt hlt

theorem unanimityHub_shieldCertificate {N q : ℕ} (hqN : q ≤ N) :
    ShieldCertificate (unanimityHubGraph N q) (unanimityHubQuorum N q) q :=
  certificate_of_hit_block _ _ (fun D S hD _ =>
    ⟨transparentSet N q, (card_transparentSet hqN).ge, unanimityHub_hit D S hD⟩)

/-- A singleton fault collapses exactly the hub vertices and the fault itself. -/
theorem unanimityHub_collapse_singleton {N q : ℕ} (v : Fin N) :
    collapse (unanimityHubGraph N q) (unanimityHubQuorum N q) {v} =
      insert v (transparentSet N q) := by
  let H := transparentSet N q
  let X := insert v H
  have hfixed : shieldCollapseStep (unanimityHubGraph N q) (unanimityHubQuorum N q) ∅ X = X := by
    apply Finset.Subset.antisymm _ (subset_shieldCollapseStep _ _ _ _)
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact h
    · have hlt := (Finset.mem_filter.mp h).2.2
      by_cases hcore : u.val < q
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcore⟩)
      · simp [unanimityHubQuorum, hcore] at hlt
  refine Finset.Subset.antisymm (collapse_subset_of_fixed _ _
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v H)) hfixed) ?_
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | hH
  · exact subset_shieldCollapse _ _ _ _ (Finset.mem_singleton_self _)
  · exact unanimityHub_hit {v} ∅ (Finset.singleton_nonempty v) (by simpa using hH)

theorem unanimityHub_singleton_upper {N q : ℕ} (hqN : q ≤ N) :
    SingletonLossAtMost (unanimityHubGraph N q) (unanimityHubQuorum N q) (q + 1) := by
  intro v
  rw [unanimityHub_collapse_singleton]
  simpa [card_transparentSet hqN] using Finset.card_insert_le v (transparentSet N q)

/-- A graph attaining the lower bound, with a simultaneously valid shield certificate. -/
theorem exists_optimal_shield_design {N q : ℕ} (hq : 2 ≤ q) (hqN : q ≤ N) :
    ∃ (G : DirGraph N) (τ : Fin N → ℕ),
      (∀ i, τ i ≤ (G.outNeighbors i).card) ∧ ShieldCertificate G τ q ∧
      SingletonLossAtMost G τ (optimalSingletonLoss N q) := by
  by_cases hdiv : q ∣ N
  · obtain ⟨b, hbN⟩ := hdiv
    rw [Nat.mul_comm] at hbN
    subst N
    have hb : 1 ≤ b := by
      by_contra! h
      have hb0 : b = 0 := by omega
      rw [hb0, Nat.zero_mul] at hqN
      omega
    refine ⟨modularCliqueGraph b q, fun _ => q - 1, ?_, modularClique_shieldCertificate hb hq, ?_⟩
    · intro i; rw [modularCliqueGraph_outDegree]
    · intro v
      rw [modularCliqueGraph_collapse_singleton hb hq,
        card_clusterOf _ (Nat.div_lt_of_lt_mul (v.isLt.trans_eq (Nat.mul_comm b q)))]
      simp [optimalSingletonLoss]
  · refine ⟨unanimityHubGraph N q, unanimityHubQuorum N q, unanimityHub_valid, ?_, ?_⟩
    · exact unanimityHub_shieldCertificate hqN
    · simpa [optimalSingletonLoss, hdiv] using unanimityHub_singleton_upper hqN

/-- Exact minimum feasible worst-case loss over all valid deterring designs. The
attainment theorem above gives the stronger coalition certificate at the very same bound. -/
theorem extremal_singleton_loss {N q : ℕ} (hq : 2 ≤ q) (hqN : q ≤ N) :
    IsLeast {M : ℕ | ∃ (G : DirGraph N) (τ : Fin N → ℕ),
      (∀ i, τ i ≤ (G.outNeighbors i).card) ∧ SingletonDeterrence G τ q ∧
      SingletonLossAtMost G τ M} (optimalSingletonLoss N q) := by
  obtain ⟨G, τ, hv, hc, hl⟩ := exists_optimal_shield_design hq hqN
  refine ⟨⟨G, τ, hv, hc.singleton, hl⟩, ?_⟩
  rintro M ⟨G', τ', _, hd', hl'⟩
  exact singleton_loss_lower_bound (by omega) G' τ' hd' hl'

/-- Equivalent maximum guaranteed number of surviving honest cooperators in the
canonical single-defector profile. -/
theorem extremal_singleton_survival {N q : ℕ} (hq : 2 ≤ q) (hqN : q ≤ N) :
    IsGreatest {s : ℕ | ∃ (G : DirGraph N) (τ : Fin N → ℕ),
      (∀ i, τ i ≤ (G.outNeighbors i).card) ∧ SingletonDeterrence G τ q ∧
      ∀ v : Fin N, s ≤ (core G τ {v}).card} (N - optimalSingletonLoss N q) := by
  obtain ⟨G, τ, hvalid, hc, hu⟩ := exists_optimal_shield_design hq hqN
  refine ⟨⟨G, τ, hvalid, hc.singleton, ?_⟩, ?_⟩
  · intro v
    have := hu v
    have := card_collapse_add_core G τ {v}
    omega
  · rintro s ⟨G', τ', _, hd', hs⟩
    have hN : 0 < N := by omega
    have hsN : s ≤ N := by
      let v : Fin N := ⟨0, hN⟩
      have := hs v
      have := card_collapse_add_core G' τ' {v}
      omega
    have hupper : SingletonLossAtMost G' τ' (N - s) := by
      intro v
      have := hs v
      have := card_collapse_add_core G' τ' {v}
      omega
    have := singleton_loss_lower_bound hN G' τ' hd' hupper
    omega

private theorem nat_ceil_deterrence_iff {N n : ℕ} {r : ℚ} (hr : 0 < r) :
    ⌈(N : ℚ) / r⌉₊ ≤ n ↔ (N : ℚ) ≤ r * n := by
  rw [Nat.ceil_le, div_le_iff₀ hr, mul_comm]

/-- Convert the integer certificate into the exact no-positive-cartel-surplus inequality. -/
theorem ShieldCertificate.linear_shield_inequality {N q : ℕ} {r : ℚ} {G : DirGraph N}
    {τ : Fin N → ℕ} (hc : ShieldCertificate G τ q) (hr : 0 ≤ r) (hN : (N : ℚ) ≤ r * q)
    (D S : Finset (Fin N)) (hD : D.Nonempty) (hDS : Disjoint D S) :
    (D.card : ℚ) * N ≤ (D.card + S.card : ℚ) * r * (shieldCollapse G τ D S).card := by
  have hi : (q : ℚ) * D.card ≤ (D.card + S.card : ℚ) * (shieldCollapse G τ D S).card := by
    exact_mod_cast hc D S hD hDS
  have hmult := mul_le_mul_of_nonneg_left hi hr
  have hcost := mul_le_mul_of_nonneg_left hN (show 0 ≤ (D.card : ℚ) by positivity)
  calc
    _ ≤ (D.card : ℚ) * (r * q) := hcost
    _ = r * ((q : ℚ) * D.card) := by ring
    _ ≤ r * ((D.card + S.card : ℚ) * (shieldCollapse G τ D S).card) := hmult
    _ = _ := by ring

/-- Specialization to an LPGG multiplier. Both the minimization and its explicit
attaining design use the rational, unrounded unilateral and cartel inequalities. -/
theorem linear_extremal_singleton_loss {N : ℕ} {r : ℚ} (hr1 : 1 < r) (hrN : r < N) :
    let q := ⌈(N : ℚ) / r⌉₊
    IsLeast {M : ℕ | ∃ (G : DirGraph N) (τ : Fin N → ℕ),
      (∀ i, τ i ≤ (G.outNeighbors i).card) ∧
      (∀ v : Fin N, (N : ℚ) ≤ r * (collapse G τ {v}).card) ∧ SingletonLossAtMost G τ M}
      (optimalSingletonLoss N q) ∧
    ∃ (G : DirGraph N) (τ : Fin N → ℕ),
      (∀ i, τ i ≤ (G.outNeighbors i).card) ∧ SingletonLossAtMost G τ (optimalSingletonLoss N q) ∧
      ∀ D S : Finset (Fin N), D.Nonempty → Disjoint D S →
        (D.card : ℚ) * N ≤ (D.card + S.card : ℚ) * r * (shieldCollapse G τ D S).card := by
  dsimp only
  let q := ⌈(N : ℚ) / r⌉₊
  have hr : 0 < r := by linarith
  have hq : 2 ≤ q := by
    by_contra! h
    have h1 := (nat_ceil_deterrence_iff (N := N) (n := 1) hr).mp (show q ≤ 1 by omega)
    exact (not_le_of_gt hrN) (by simpa using h1)
  have hqN : q ≤ N := (nat_ceil_deterrence_iff hr).mpr (by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hr1.le (show 0 ≤ (N : ℚ) by positivity)))
  obtain ⟨G, τ, hvalid, hc, hu⟩ := exists_optimal_shield_design hq hqN
  constructor
  · refine ⟨⟨G, τ, hvalid, fun v => (nat_ceil_deterrence_iff hr).mp (hc.singleton v), hu⟩, ?_⟩
    rintro M ⟨G', τ', _, hd', hu'⟩
    exact singleton_loss_lower_bound (by omega) G' τ'
      (fun v => (nat_ceil_deterrence_iff hr).mpr (hd' v)) hu'
  · exact ⟨G, τ, hvalid, hu, hc.linear_shield_inequality hr.le
      ((nat_ceil_deterrence_iff hr).mp (le_refl q))⟩

end OSGT
