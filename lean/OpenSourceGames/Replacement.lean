import OpenSourceGames.PublicGoods
import OpenSourceGames.PayoffAlgebra
import OpenSourceGames.CoreEquivalence

/-! A public profile prover accepts local quorum queries. At any canonical budget, a realized
pure deviation has a constant replacement with the same cartel actions and at least as many cooperators
at each outside vertex. No comparison between proofs under distinct profiles is needed. -/
namespace OSGT

variable {N : ℕ}

def defectSet (a : Fin N → Action) : Finset (Fin N) :=
  Finset.univ.filter (fun i => a i = .D)

@[simp] theorem mem_defectSet {a : Fin N → Action} {i : Fin N} :
    i ∈ defectSet a ↔ a i = .D := by simp [defectSet]

@[simp] theorem afterLoss_defectSet (a : Fin N → Action) : afterLoss (defectSet a) = a := by
  funext i
  cases ha : a i <;> simp [afterLoss, ha]

abbrev CanonicalAt (G : DirGraph N) (τ : Fin N → ℕ) (k : ℕ) : Prop :=
  ∀ (D S : Finset (Fin N)), Disjoint D S →
    EvaluatesTo (shieldedProfile G τ k D S) (afterLoss (shieldCollapse G τ D S))

theorem eventually_canonical (G : DirGraph N) (τ : Fin N → ℕ) :
    ∃ K, ∀ k ≥ K, CanonicalAt G τ k := by
  obtain ⟨K, hK⟩ := theorem1_exact_core_equivalence G τ
  refine ⟨K, fun k hk D S hd i => ⟨2, ?_⟩⟩
  obtain ⟨hc, hf⟩ := hK k hk D S hd
  by_cases hi : i ∈ shieldCollapse G τ D S
  · simpa [afterLoss, hi] using hf i hi
  · simpa [afterLoss, hi] using hc i (by simp [shieldCore, hi])

def ValidQuorum (G : DirGraph N) (τ : Fin N → ℕ) := ∀ i, τ i ≤ (G.outNeighbors i).card

variable {G : DirGraph N} {τ : Fin N → ℕ} {k : ℕ}

theorem quorum_allC (H : CanonicalAt G τ k) (hv : ValidQuorum G τ) :
    EvaluatesTo (quorumBot G τ k) (allC N) := by
  have h := H ∅ ∅ (by simp)
  have hc : shieldCollapse G τ ∅ ∅ = ∅ := collapse_empty_of_valid G τ hv
  simpa [shieldedProfile, hc] using h

theorem canonical_update (C D : Finset (Fin N)) (hd : D ⊆ C) :
    updateCoalition (quorumBot G τ k) C (shieldedProfile G τ k D (C \ D)) =
      shieldedProfile G τ k D (C \ D) := by
  funext i
  by_cases hi : i ∈ C
  · simp [updateCoalition, hi]
  · have hdi : i ∉ D := fun h => hi (hd h)
    simp [updateCoalition, shieldedProfile, hi, hdi]

theorem cartel_inter_loss (C D : Finset (Fin N)) (hd : D ⊆ C) :
    C ∩ shieldCollapse G τ D (C \ D) = D := by
  have hds : Disjoint D (C \ D) := by exact Finset.disjoint_sdiff
  have hx := shieldCollapse_disjoint_shields G τ D (C \ D) hds
  ext i
  constructor
  · intro hi
    obtain ⟨hic, hix⟩ := Finset.mem_inter.mp hi
    by_contra hid
    exact Finset.disjoint_left.mp hx hix (Finset.mem_sdiff.mpr ⟨hic,hid⟩)
  · intro hi
    exact Finset.mem_inter.mpr ⟨hd hi, subset_shieldCollapse G τ _ _ hi⟩

theorem constant_replacement (H : CanonicalAt G τ k)
    (C : Finset (Fin N)) (p : Profile N) (a : Fin N → Action)
    (ha : EvaluatesTo (updateCoalition (quorumBot G τ k) C p) a) :
    let D := C ∩ defectSet a
    let S := C \ D
    let L := shieldCollapse G τ D S
    EvaluatesTo (updateCoalition (quorumBot G τ k) C (shieldedProfile G τ k D S)) (afterLoss L) ∧
      L ⊆ defectSet a ∧ (∀ i ∈ C, afterLoss L i = a i) := by
  let D := C ∩ defectSet a
  let S := C \ D
  let π := updateCoalition (quorumBot G τ k) C p
  have hd : D ⊆ C := Finset.inter_subset_left
  have hno : ∀ i ∈ D, ¬ ∃ n, nplay π n i = some .C := by
    intro i hi ⟨n, hn⟩
    obtain ⟨m, hm⟩ := ha i
    have he : a i = .D := mem_defectSet.mp (Finset.mem_inter.mp hi).2
    rw [he] at hm
    exact Action.noConfusion (nplay_unique π hn hm)
  have honn : ∀ i, i ∉ D → i ∉ S → π i = quorumBot G τ k i := by
    intro i hid his
    have hic : i ∉ C := fun hi => his (Finset.mem_sdiff.mpr ⟨hi,hid⟩)
    simp [π, updateCoalition, hic]
  have hnoC := shieldCascade_no_playC G τ k D S π hno honn
  have hsub : shieldCollapse G τ D S ⊆ defectSet a := by
    intro i hi
    apply mem_defectSet.mpr
    cases he : a i with
    | D => rfl
    | C =>
      obtain ⟨n, hn⟩ := ha i
      exact False.elim (hnoC i hi ⟨n, he ▸ hn⟩)
  refine ⟨?_, hsub, ?_⟩
  · rw [canonical_update _ _ hd]
    exact H D S Finset.disjoint_sdiff
  · intro i hic
    have he := cartel_inter_loss (G := G) (τ := τ) C D hd
    cases hai : a i with
    | D =>
      have hd' : i ∈ D := Finset.mem_inter.mpr ⟨hic, mem_defectSet.mpr hai⟩
      exact afterLoss_eq_D.mpr (subset_shieldCollapse G τ D S hd')
    | C =>
      apply afterLoss_eq_C.mpr
      intro hi
      have : a i = .D := mem_defectSet.mp (hsub hi)
      simp_all

/-- Stability for a chosen family of allowed coalitions and blocking predicate. -/
def StableFor (π : Profile N) (allowed : Finset (Fin N) → Prop)
    (blocks : Finset (Fin N) → (Fin N → Action) → Prop) : Prop :=
  EvaluatesTo π (allC N) ∧ ∀ C, allowed C → ∀ p a,
    EvaluatesTo (updateCoalition π C p) a → ¬ blocks C a

/-- A blocking test is preserved when outsiders switch to cooperation and insiders keep their actions. -/
def MonotoneBlock (blocks : Finset (Fin N) → (Fin N → Action) → Prop) :=
  ∀ C X Y : Finset (Fin N), Y ⊆ X → C ∩ Y = C ∩ X →
    blocks C (afterLoss X) → blocks C (afterLoss Y)

theorem stable_iff_canonical (H : CanonicalAt G τ k) (hv : ValidQuorum G τ)
    (allowed : Finset (Fin N) → Prop) (blocks : Finset (Fin N) → (Fin N → Action) → Prop)
    (hm : MonotoneBlock blocks) :
    StableFor (quorumBot G τ k) allowed blocks ↔
      ∀ C, allowed C → ∀ D ⊆ C, ¬ blocks C (afterLoss (shieldCollapse G τ D (C \ D))) := by
  constructor
  · rintro ⟨_,h⟩ C hc D hd
    apply h C hc (shieldedProfile G τ k D (C \ D))
    rw [canonical_update _ _ hd]
    exact H _ _ Finset.disjoint_sdiff
  · intro h
    refine ⟨quorum_allC H hv, fun C hc p a ha hb => ?_⟩
    let D := C ∩ defectSet a
    have hd : D ⊆ C := Finset.inter_subset_left
    obtain ⟨_, hs, _⟩ := constant_replacement H C p a ha
    apply h C hc D hd
    apply hm C (defectSet a) _ hs (cartel_inter_loss C D hd)
    simpa using hb

end OSGT
