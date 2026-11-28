import OpenSourceGames.CoreEquivalence

/-! # Observability and the profile-indexed proof oracle

The view contains an agent's own source and the sources of its direct
out-neighbors. Two profiles with this same view can yield different actions at
that agent. The proof uses the directed three-cycle and the shielded-core bridge.
-/

namespace OSGT

/-- The static information available to a direct reader of neighbor sources. -/
def SameOneHopView {N : Nat} (G : DirGraph N) (i : Fin N) (π ρ : Profile N) : Prop :=
  π i = ρ i ∧ ∀ j ∈ G.outNeighbors i, π j = ρ j

/-- At every sufficiently large budget the two canonical three-cycle profiles give
player 0 the same direct view. Replacing player 2 alone changes player 0's action. -/
theorem threeCycle_same_view_opposite_actions :
    ∃ K, ∀ k ≥ K,
      let G := cycleGraph 3
      let τ : Fin 3 → Nat := fun _ => 1
      let π := shieldedProfile G τ k ∅ ∅
      let ρ := shieldedProfile G τ k {2} ∅
      SameOneHopView G 0 π ρ ∧ nplay π 2 0 = some .C ∧ nplay ρ 2 0 = some .D := by
  let G := cycleGraph 3
  let τ : Fin 3 → Nat := fun _ => 1
  obtain ⟨K, hK⟩ := theorem1_exact_core_equivalence G τ
  refine ⟨K, fun k hk => ?_⟩
  have hn : G.outNeighbors 0 = {(1 : Fin 3)} := cycleGraph_outNeighbors (by decide) 0
  have good : (0 : Fin 3) ∈ shieldCore G τ ∅ ∅ := by
    change (0 : Fin 3) ∈ core G τ ∅
    rw [core_empty_of_valid G τ (fun i => (cycleGraph_outDegree (by decide) i).ge)]
    exact Finset.mem_univ _
  have bad : (0 : Fin 3) ∈ shieldCollapse G τ {2} ∅ := by
    change (0 : Fin 3) ∈ collapse G τ {2}
    rw [cycleGraph_collapse_singleton (by decide) (2 : Fin 3)]
    exact Finset.mem_univ _
  refine ⟨?_, (hK k hk ∅ ∅ (by simp)).1 0 good,
    (hK k hk {2} ∅ (by simp)).2 0 bad⟩
  change SameOneHopView G 0 _ _
  constructor
  · simp [shieldedProfile]
  · intro j hj
    rw [hn, Finset.mem_singleton] at hj
    subst j
    simp [shieldedProfile]

/-- Hence the actual two-fuel action of player 0 does not factor through a
deterministic output function invariant under equality of its one-hop view. -/
theorem no_oneHop_factorization :
    ¬ ∃ f : Profile 3 → Option Action,
      (∀ π ρ, SameOneHopView (cycleGraph 3) 0 π ρ → f π = f ρ) ∧
      (∀ π, f π = nplay π 2 0) := by
  rintro ⟨f, inv, agrees⟩
  obtain ⟨K, hK⟩ := threeCycle_same_view_opposite_actions
  obtain ⟨view, cooperates, defects⟩ := hK K (Nat.le_refl K)
  have h := inv _ _ view
  have impossible : (some Action.C : Option Action) = some Action.D :=
    cooperates.symm.trans ((agrees _).symm.trans (h.trans ((agrees _).trans defects)))
  cases impossible

/-- A guard larger than the budget forces a flat search onto its default branch. -/
theorem overbudget_search_defaults {N : Nat} (π : Profile N) (i : Fin N)
    (k : Nat) (φ : NFormula N) (a b : Action)
    (hp : π i = .search k φ (.const a) (.const b)) (hsize : k < φ.size π) :
    nplay π 2 i = some b := by
  have hfalse : proofSearch π k φ = false := by
    cases h : proofSearch π k φ with
    | false => rfl
    | true => exact False.elim ((Nat.not_le_of_lt hsize)
        (NPf_size_le ((proofSearch_spec π k φ).mp h)))
  simp [nplay, hp, neval, hfalse]

/-- Padding by dead conditional branches. Every such program defects. -/
def paddedDefector {N : Nat} : Nat → NProg N
  | 0 => .const .D
  | n + 1 => .ite (.const .D) .D (.const .D) (paddedDefector n)

theorem paddedDefector_size (N n : Nat) :
    (paddedDefector (N := N) n).size = 3 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [paddedDefector, NProg.size, ih]; omega

theorem paddedDefector_eval {N : Nat} (π : Profile N) (n : Nat) :
    neval π 2 (paddedDefector n) = some .D := by
  cases n <;> rfl

/-- Player 0 observes players 1 and 2 and needs just one cooperator. -/
def paddingGraph : DirGraph 3 where
  adj i j := decide (i = 0 ∧ j ≠ 0)

private abbrev oneOfTwo := quorumGuard paddingGraph (fun _ => 1) 0
private abbrev clause (i : Fin 3) : NFormula 3 := .and (.plays i .C) .top

private theorem oneOfTwo_syntax :
    oneOfTwo = .or (clause 2) (.or (clause 1) .bot) := by rfl

/-- Player 1 always cooperates; `p` is the program of player 2. -/
def paddingProfile (k : Nat) (p : NProg 3) : Profile 3 := fun i =>
  if i = 0 then quorumBot paddingGraph (fun _ => 1) k 0
  else if i = 1 then cooperateBot else p

private theorem plainGuard_certificate (k : Nat) :
    NPf (paddingProfile k defectBot) 64 oneOfTwo := by
  let π := paddingProfile k defectBot
  have h1 : NPf π 4 (.impl .top (.plays 1 .C)) :=
    NPf.constBranch 1 .C .top rfl (by change 4 ≤ 4; decide)
  have ht : NPf π 3 (.impl .top .top) := NPf.implTop .top (by change 3 ≤ 3; decide)
  have hcl : NPf π 13 (.impl .top (clause 1)) :=
    NPf.andIntroImp _ _ _ _ _ h1 ht (by change 4 + 3 + 6 ≤ 13; decide)
  have hone : NPf π 18 (clause 1) :=
    NPf.mp 13 1 .top _ hcl (NPf.topIntro (by change 1 ≤ 1; decide))
      (by change 13 + 1 + 4 ≤ 18; decide)
  have htake : NPf π 11 (.impl (clause 1) (.or (clause 1) .bot)) :=
    NPf.orLeft _ _ (by change 11 ≤ 11; decide)
  have hsub : NPf π 35 (.or (clause 1) .bot) :=
    NPf.mp 11 18 _ _ htake hone (by change 11 + 18 + 6 ≤ 35; decide)
  rw [oneOfTwo_syntax]
  exact NPf.mp 18 35 _ _ (NPf.orRight _ _ (by change 18 ≤ 18; decide)) hsub
    (by change 18 + 35 + 11 ≤ 64; decide)

/-- For each finite budget of at least 64, give the *same* defector a larger source.
The quorum `1 of {1,2}` stays true because player 1 cooperates, yet the observer
switches to defection. The padding is chosen as a function of the budget. -/
theorem padding_true_quorum_flips_action (k : Nat) (hk : 64 ≤ k) :
    let π := paddingProfile k defectBot
    let ρ := paddingProfile k (paddedDefector k)
    nplay π 2 0 = some .C ∧ nplay ρ 2 0 = some .D ∧
      nplay π 2 1 = some .C ∧ nplay ρ 2 1 = some .C ∧
      nplay π 2 2 = some .D ∧ nplay ρ 2 2 = some .D := by
  have hyes := (proofSearch_spec (paddingProfile k defectBot) k oneOfTwo).2
    (NPf_mono (plainGuard_certificate k) hk)
  have hsize : k < oneOfTwo.size (paddingProfile k (paddedDefector k)) := by
    rw [oneOfTwo_syntax]
    simp [NFormula.size, paddingProfile, cooperateBot, NProg.size, paddedDefector_size]
    omega
  refine ⟨?_, overbudget_search_defaults _ 0 k oneOfTwo .C .D rfl hsize,
    rfl, rfl, rfl, ?_⟩
  · change (if proofSearch (paddingProfile k defectBot) k oneOfTwo then some Action.C
            else some Action.D) = some .C
    simp [hyes]
  · exact paddedDefector_eval _ k

end OSGT
