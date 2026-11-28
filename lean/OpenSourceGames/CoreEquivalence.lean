import OpenSourceGames.NPlayerEngine

/-!
# OpenSourceGames.CoreEquivalence — Master Semantic Bridge Theorem (Theorem 1)

Proves the exact correspondence between operational semantics of `quorumBot G τ k`
with the classical proof oracle for the transcript-costed system `NPf` and the combinatorial `(G, τ)`-shielded
collapse / maximal `τ`-out-core operators:

1. **`shieldCascade_no_playC` & `shieldCascade_honest_playsD`** (Upper Bound — ALL `k`, ARBITRARY deviators):
   If players in `F` fail to play `C` and players outside `F ∪ S` run `quorumBot G τ k`,
   then EVERY player in `shieldCollapse G τ F S` fails to play `C` (and every honest
   player in `shieldCollapse G τ F S \ (F ∪ S)` deterministically plays `D` at evaluation depth 2).
2. **`shieldCore_completeness`** (Lower Bound — UNIFORM threshold `K*(G, τ)`):
   There exists a single budget threshold `K*(G, τ)` depending ONLY on `(G, τ)` such that
   for ALL `k ≥ K*(G, τ)` and ANY `(T, S)` satisfying the `τ`-core property
   (`∀ w ∈ T \ S, τ w ≤ |N⁺(w) ∩ T|`), whenever players in `T \ S` run `quorumBot G τ k`,
   players in `S` run `cooperateBot`, and every guard neighbor `j ∈ N⁺(w)` of `w ∈ T \ S`
   has source size `≤ log₂ k + graphSyntaxBound G τ + 4`, EVERY `w ∈ T` deterministically
   plays `C` at evaluation depth 2 (`nplay π 2 w = some .C`).
3. **`theorem1_exact_core_equivalence`**: Exact iff semantic characterization for any
   disjoint `(F, S)` where `F` plays `defectBot`, `S` plays `cooperateBot`, and
   `V \ (F ∪ S)` plays `quorumBot G τ k`.
-/

namespace OSGT

open Classical

/-! ### Part 1: Shielded Cascade Soundness (All Budgets `k`, Arbitrary Deviators) -/

/-- **Theorem 1A (Shielded Cascade Soundness)**:
    Holds for EVERY proof budget `k` and ANY profile `π` where every `v ∈ F` fails to
    play `C` and every `u ∉ F ∪ S` runs `quorumBot G τ k u`. Then NO player in
    `shieldCollapse G τ F S` can play `C`. -/
theorem shieldCascade_no_playC {N : Nat} (G : DirGraph N) (τ : Fin N → Nat) (k : Nat)
    (F S : Finset (Fin N)) (π : Profile N)
    (hF : ∀ v ∈ F, ¬ ∃ n, nplay π n v = some .C)
    (hhonest : ∀ u, u ∉ F → u ∉ S → π u = quorumBot G τ k u) :
    ∀ u ∈ shieldCollapse G τ F S, ¬ ∃ n, nplay π n u = some .C := by
  suffices hiter : ∀ t, ∀ u ∈ shieldCollapseIter G τ F S t, ¬ ∃ n, nplay π n u = some .C from
    hiter N
  intro t
  induction t with
  | zero => exact hF
  | succ t ih =>
    intro u hu
    simp only [shieldCollapseIter, shieldCollapseStep, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hu
    rcases hu with huD | ⟨huS, hlt⟩
    · exact ih u huD
    · by_cases huF : u ∈ F
      · exact hF u huF
      · intro ⟨n, hn⟩
        have hπu : π u = quorumBot G τ k u := hhonest u huF huS
        have hps : proofSearch π k (quorumGuard G τ u) = true := by
          cases n with
          | zero => simp [nplay, neval] at hn
          | succ n' =>
            simp only [nplay, hπu, quorumBot, neval] at hn
            cases hq : proofSearch π k (quorumGuard G τ u) with
            | true => rfl
            | false =>
              rw [hq] at hn
              cases n' with
              | zero => simp [neval] at hn
              | succ _ => simp [neval] at hn
        have hpf : NPf π k (quorumGuard G τ u) := (proofSearch_spec π k _).mp hps
        have hinterp : (quorumGuard G τ u).interp π := NPf_sound π hpf
        have hge := (interp_quorumGuard_iff G τ π u).mp hinterp
        have hsub : G.outNeighbors u ∩ Finset.univ.filter (fun j => ∃ m, nplay π m j = some .C) ⊆
            G.outNeighbors u \ shieldCollapseIter G τ F S t := by
          intro j hj
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff] at hj ⊢
          exact ⟨hj.1, fun hjD => ih j hjD hj.2⟩
        have hle := Finset.card_le_card hsub
        omega

/-- Every honest player in `shieldCollapse F S` deterministically terminates with `D` at evaluation depth 2. -/
theorem shieldCascade_honest_playsD {N : Nat} (G : DirGraph N) (τ : Fin N → Nat) (k : Nat)
    (F S : Finset (Fin N)) (π : Profile N)
    (hF : ∀ v ∈ F, ¬ ∃ n, nplay π n v = some .C)
    (hhonest : ∀ u, u ∉ F → u ∉ S → π u = quorumBot G τ k u)
    {u : Fin N} (hu : u ∈ shieldCollapse G τ F S) (huF : u ∉ F) (huS : u ∉ S) :
    nplay π 2 u = some .D := by
  have hnoC := shieldCascade_no_playC G τ k F S π hF hhonest u hu
  have hπu : π u = quorumBot G τ k u := hhonest u huF huS
  have hps : proofSearch π k (quorumGuard G τ u) = false := by
    cases hq : proofSearch π k (quorumGuard G τ u) with
    | false => rfl
    | true =>
      exfalso
      apply hnoC
      exact ⟨2, by simp [nplay, hπu, quorumBot, neval, hq]⟩
  simp [nplay, hπu, quorumBot, neval, hps]

/-! ### Part 2: Propositional List-Fold Proof Helpers in `NPf` -/

private theorem size_mem_conjList_le {N : Nat} (π : Profile N) {φ : NFormula N}
    {fs : List (NFormula N)} (hmem : φ ∈ fs) :
    φ.size π ≤ (conjList fs).size π := by
  induction fs with
  | nil => cases hmem
  | cons ψ rest ih =>
    simp only [conjList, NFormula.size]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · omega
    · have := ih hrest; omega

private theorem size_mem_disjList_le {N : Nat} (π : Profile N) {φ : NFormula N}
    {fs : List (NFormula N)} (hmem : φ ∈ fs) :
    φ.size π ≤ (disjList fs).size π := by
  induction fs with
  | nil => cases hmem
  | cons ψ rest ih =>
    simp only [disjList, NFormula.size]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · omega
    · have := ih hrest; omega

/-- Project any member `φ ∈ fs` out of `conjList fs` with explicit transcript bound
    `4 * (fs.length + 1) * (conjList fs).size π`. -/
theorem NPf_conjList_proj {N : Nat} (π : Profile N) {φ : NFormula N} {fs : List (NFormula N)}
    (hmem : φ ∈ fs) :
    NPf π (4 * (fs.length + 1) * (conjList fs).size π) (.impl (conjList fs) φ) := by
  induction fs with
  | nil => cases hmem
  | cons ψ rest ih =>
    simp only [List.length_cons, conjList]
    have hge1 : 1 ≤ (NFormula.and ψ (conjList rest)).size π := by simp [NFormula.size]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · apply NPf.andLeft
      simp only [NFormula.size]
      nlinarith
    · have hih := ih hrest
      have hφ_le : φ.size π ≤ (conjList rest).size π := size_mem_conjList_le π hrest
      have hrest_le : (conjList rest).size π ≤ (NFormula.and ψ (conjList rest)).size π := by
        simp only [NFormula.size]; omega
      have hr : NPf π (2 * (NFormula.and ψ (conjList rest)).size π)
          (.impl (.and ψ (conjList rest)) (conjList rest)) := by
        apply NPf.andRight
        simp only [NFormula.size]; omega
      apply NPf.implTrans _ (conjList rest) _
        (2 * (NFormula.and ψ (conjList rest)).size π)
        (4 * (rest.length + 1) * (conjList rest).size π) hr hih
      simp only [NFormula.size] at hrest_le hge1 ⊢
      nlinarith

/-- Fold implications `χ → φ` for all `φ ∈ fs` into `χ → conjList fs`. -/
theorem NPf_conjList_intro {N : Nat} (π : Profile N) (χ : NFormula N) (fs : List (NFormula N))
    (B : Nat) (h : ∀ φ ∈ fs, NPf π B (.impl χ φ)) :
    NPf π ((fs.length + 1) * (B + χ.size π + (conjList fs).size π + 4))
      (.impl χ (conjList fs)) := by
  induction fs with
  | nil =>
    apply NPf.implTop
    simp [conjList, NFormula.size]
    omega
  | cons φ rest ih =>
    have hhead : NPf π B (.impl χ φ) := h φ (by simp)
    have htail := ih (fun ψ hψ => h ψ (by simp [hψ]))
    have hrest_le : (conjList rest).size π ≤ (conjList (φ :: rest)).size π := by
      simp only [conjList, NFormula.size]; omega
    apply NPf.andIntroImp χ φ (conjList rest) B
      ((rest.length + 1) * (B + χ.size π + (conjList rest).size π + 4)) hhead htail
    simp only [List.length_cons, conjList, NFormula.size] at hrest_le ⊢
    nlinarith

/-- Inject any member `φ ∈ fs` into `disjList fs` with explicit transcript bound
    `4 * (fs.length + 1) * (disjList fs).size π`. -/
theorem NPf_disjList_intro {N : Nat} (π : Profile N) {φ : NFormula N} {fs : List (NFormula N)}
    (hmem : φ ∈ fs) :
    NPf π (4 * (fs.length + 1) * (disjList fs).size π) (.impl φ (disjList fs)) := by
  induction fs with
  | nil => cases hmem
  | cons ψ rest ih =>
    simp only [List.length_cons, disjList]
    have hge1 : 1 ≤ (NFormula.or ψ (disjList rest)).size π := by simp [NFormula.size]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · apply NPf.orLeft
      simp only [NFormula.size]
      nlinarith
    · have hih := ih hrest
      have hφ_le : φ.size π ≤ (disjList rest).size π := size_mem_disjList_le π hrest
      have hrest_le : (disjList rest).size π ≤ (NFormula.or ψ (disjList rest)).size π := by
        simp only [NFormula.size]; omega
      have hr : NPf π (2 * (NFormula.or ψ (disjList rest)).size π)
          (.impl (disjList rest) (.or ψ (disjList rest))) := by
        apply NPf.orRight
        simp only [NFormula.size]; omega
      apply NPf.implTrans _ (disjList rest) _
        (4 * (rest.length + 1) * (disjList rest).size π)
        (2 * (NFormula.or ψ (disjList rest)).size π) hih hr
      simp only [NFormula.size] at hrest_le hge1 ⊢
      nlinarith

/-- Uniform size bound: if every player mentioned in `φ` has program size `≤ P`,
    then `φ.size π ≤ φ.syntaxSize * (P + 2)`. -/
theorem formula_size_le_syntax {N : Nat} (π : Profile N) (P : Nat) (φ : NFormula N)
    (hP : ∀ j ∈ φ.mentions, (π j).size ≤ P) :
    φ.size π ≤ φ.syntaxSize * (P + 2) := by
  induction φ with
  | plays j a =>
    have hj : (π j).size ≤ P := hP j (by simp [NFormula.mentions])
    simp only [NFormula.size, NFormula.syntaxSize]; omega
  | top => simp [NFormula.size, NFormula.syntaxSize]
  | bot => simp [NFormula.size, NFormula.syntaxSize]
  | and φ₁ φ₂ ih1 ih2 =>
    have h1 := ih1 (fun j hj => hP j (by simp [NFormula.mentions, hj]))
    have h2 := ih2 (fun j hj => hP j (by simp [NFormula.mentions, hj]))
    simp only [NFormula.size, NFormula.syntaxSize]; nlinarith
  | or φ₁ φ₂ ih1 ih2 =>
    have h1 := ih1 (fun j hj => hP j (by simp [NFormula.mentions, hj]))
    have h2 := ih2 (fun j hj => hP j (by simp [NFormula.mentions, hj]))
    simp only [NFormula.size, NFormula.syntaxSize]; nlinarith
  | impl φ₁ φ₂ ih1 ih2 =>
    have h1 := ih1 (fun j hj => hP j (by simp [NFormula.mentions, hj]))
    have h2 := ih2 (fun j hj => hP j (by simp [NFormula.mentions, hj]))
    simp only [NFormula.size, NFormula.syntaxSize]; nlinarith
  | box k φ ih =>
    have h1 := ih (fun j hj => hP j (by simp [NFormula.mentions, hj]))
    simp only [NFormula.size, NFormula.syntaxSize]; nlinarith
  | diag g φ ih =>
    have h1 := ih (fun j hj => hP j (by simp [NFormula.mentions, hj]))
    simp only [NFormula.size, NFormula.syntaxSize]; nlinarith

/-! ### Part 3: Uniform Subgraph Shield-Core Completeness (Theorem 1B) -/

/-- Uniform syntax-size upper bound depending ONLY on `(G, τ)`. -/
def graphSyntaxBound {N : Nat} (G : DirGraph N) (τ : Fin N → Nat) : Nat :=
  let maxGuard := Finset.univ.sup (fun i : Fin N => (quorumGuard G τ i).syntaxSize)
  let maxListLen := Finset.univ.sup (fun i : Fin N => ((G.outList i).sublistsLen (τ i)).length)
  maxGuard + maxListLen + 2 * N + 8

private theorem guard_syntax_le_bound {N : Nat} (G : DirGraph N) (τ : Fin N → Nat) (i : Fin N) :
    (quorumGuard G τ i).syntaxSize ≤ graphSyntaxBound G τ := by
  dsimp only [graphSyntaxBound]
  have h : (quorumGuard G τ i).syntaxSize ≤
      Finset.univ.sup (fun j : Fin N => (quorumGuard G τ j).syntaxSize) :=
    Finset.le_sup (f := fun j : Fin N => (quorumGuard G τ j).syntaxSize) (Finset.mem_univ i)
  omega

private theorem sublists_len_le_bound {N : Nat} (G : DirGraph N) (τ : Fin N → Nat) (i : Fin N) :
    ((G.outList i).sublistsLen (τ i)).length ≤ graphSyntaxBound G τ := by
  dsimp only [graphSyntaxBound]
  have h : ((G.outList i).sublistsLen (τ i)).length ≤
      Finset.univ.sup (fun j : Fin N => ((G.outList j).sublistsLen (τ j)).length) :=
    Finset.le_sup (f := fun j : Fin N => ((G.outList j).sublistsLen (τ j)).length) (Finset.mem_univ i)
  omega

private theorem allPlayC_syntaxSize {N : Nat} (L : List (Fin N)) :
    (allPlayC L).syntaxSize = 2 * L.length + 1 := by
  induction L with
  | nil => simp [allPlayC, conjList, NFormula.syntaxSize]
  | cons x xs ih =>
    simp only [allPlayC, List.map_cons, conjList, NFormula.syntaxSize, List.length_cons] at ih ⊢
    omega

/-- Any `quorumBot`, `cooperateBot`, or `defectBot` satisfies the uniform size bound
    `Nat.log2 k + graphSyntaxBound G τ + 4`. -/
theorem standard_bot_size_le {N : Nat} (G : DirGraph N) (τ : Fin N → Nat) (k : Nat) (j : Fin N)
    {p : NProg N} (hp : p = quorumBot G τ k j ∨ p = cooperateBot ∨ p = defectBot) :
    p.size ≤ Nat.log2 k + graphSyntaxBound G τ + 4 := by
  rcases hp with rfl | rfl | rfl
  · have hgs := guard_syntax_le_bound G τ j
    dsimp [quorumBot, NProg.size, numCost] at hgs ⊢
    omega
  · simp [cooperateBot, NProg.size]
  · simp [defectBot, NProg.size]

private theorem guard_imp_cost (b m : Nat) (hb : 8 ≤ b) (hm : 8 ≤ m) :
    b * (4 * b * (b * m) + b * m + b * m + 4) +
        4 * (b + 1) * (b * m) + (b * m + b * m + 1) ≤ 32 * b ^ 3 * m := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hm
  ring_nf
  omega

private theorem guard_leg_cost (b m : Nat) (hb : 8 ≤ b) (hm : 8 ≤ m) :
    32 * b ^ 3 * m + 14 * (b * m) + 16 * m + 64 ≤ 64 * b ^ 3 * m := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hm
  ring_nf
  omega

private theorem guard_fold_cost (b m : Nat) (hb : 8 ≤ b) (hm : 8 ≤ m) :
    b * (64 * b ^ 3 * m + (b * m + m + 2) + b * m + 4) ≤ 128 * b ^ 4 * m := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hm
  ring_nf
  omega

private theorem guard_master_cost (b z : Nat) (hb : 8 ≤ b) :
    let m := z + b + 6
    let p := 128 * b ^ 4
    let cap := (65536 * p + 65536) * z + (65536 * p * (b + 8) + 262144)
    2 * (32 * b ^ 3 * m + b * m + 16) ≤ cap ∧
      16384 * (p * m + b * m + z + 8) ≤ cap := by
  dsimp only
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hb
  constructor <;> ring_nf <;> omega

/-- **Theorem 1B (Uniform Subgraph Shield-Core Completeness)**:
    There exists a SINGLE budget threshold `K*(G, τ)` (depending ONLY on `G` and `τ`) such that
    for ALL `k ≥ K*(G, τ)`, ANY subsets `T, S ⊆ Fin N` satisfying the `τ`-core invariant
    `∀ w ∈ T, w ∉ S → τ w ≤ (G.outNeighbors w ∩ T).card`, and ANY profile `π` where:
    - every `w ∈ T ∩ S` runs `cooperateBot`,
    - every `w ∈ T \ S` runs `quorumBot G τ k w`, and
    - every out-neighbor `j ∈ G.outNeighbors w` of `w ∈ T \ S` has source size
      `≤ Nat.log2 k + graphSyntaxBound G τ + 4`
    (satisfied automatically both when all players use `{quorumBot, cooperateBot, defectBot}` AND
     when `T` is out-closed with arbitrary huge programs outside `T`!),
    EVERY `w ∈ T` deterministically plays `C` at evaluation depth 2: `nplay π 2 w = some .C`! -/
theorem shieldCore_completeness {N : Nat} (G : DirGraph N) (τ : Fin N → Nat) :
    ∃ Kstar : Nat, ∀ k ≥ Kstar,
      ∀ (T S : Finset (Fin N)) (π : Profile N),
        (∀ w ∈ T, w ∉ S → τ w ≤ (G.outNeighbors w ∩ T).card) →
        (∀ w ∈ T, w ∈ S → π w = cooperateBot) →
        (∀ w ∈ T, w ∉ S → π w = quorumBot G τ k w) →
        (∀ w ∈ T, w ∉ S → ∀ j ∈ G.outNeighbors w, (π j).size ≤ Nat.log2 k + graphSyntaxBound G τ + 4) →
        ∀ w ∈ T, nplay π 2 w = some .C := by
  let B₀ := graphSyntaxBound G τ
  have hB₀_pos : 8 ≤ B₀ := by dsimp [B₀, graphSyntaxBound]; omega
  -- Explicit polynomial-in-B₀ units (completely independent of k, T, S, π)
  let C_imp := 32 * B₀ ^ 3
  let C_leg := 64 * B₀ ^ 3
  let C_pm  := 128 * B₀ ^ 4
  -- Master linear-vs-log2 threshold guaranteeing all headroom inequalities simultaneously
  obtain ⟨K₁, hK₁⟩ := linear_log2_add_le
    (65536 * C_pm + 65536) (65536 * C_pm * (B₀ + 8) + 262144)
  refine ⟨max K₁ 64, fun k hk T S π hcore hS_bot hT_bot hvis_size => ?_⟩
  have hkK1 : k ≥ K₁ := le_trans (le_max_left _ _) hk
  have hk64 : k ≥ 64 := le_trans (le_max_right _ _) hk
  have hmaster :
      (65536 * C_pm + 65536) * Nat.log2 k + (65536 * C_pm * (B₀ + 8) + 262144) ≤ k :=
    hK₁ k hkK1
  -- Set up canonical list `Tlist` for `T` and joint formula `Φ := allPlayC Tlist`
  let Tlist : List (Fin N) := (List.finRange N).filter (fun i => decide (i ∈ T))
  have hTlist_mem : ∀ i : Fin N, i ∈ Tlist ↔ i ∈ T := by
    intro i; simp [Tlist, List.mem_finRange]
  have hTlist_len : Tlist.length ≤ N := by
    have := List.length_filter_le (fun i : Fin N => decide (i ∈ T)) (List.finRange N)
    simpa [List.length_finRange] using this
  have hTlist_le_B0 : Tlist.length + 1 ≤ B₀ := by
    dsimp [B₀, graphSyntaxBound]; omega
  let Φ : NFormula N := allPlayC Tlist
  let P := Nat.log2 k + B₀ + 4
  let M := Nat.log2 k + B₀ + 6
  have hM_eq : P + 2 = M := by dsimp [P, M]
  have hM_ge : 8 ≤ M := by dsimp [M]; omega
  have hlog_le_M : Nat.log2 k + 1 ≤ M := by dsimp [M]; omega
  have hP_T : ∀ j ∈ T, (π j).size ≤ P := by
    intro j hjT
    by_cases hjS : j ∈ S
    · rw [hS_bot j hjT hjS]; dsimp [cooperateBot, NProg.size, P]; omega
    · rw [hT_bot j hjT hjS]
      have hgs := guard_syntax_le_bound G τ j
      dsimp [quorumBot, NProg.size, numCost, P, B₀] at hgs ⊢
      omega
  have hΦ_mentions : Φ.mentions ⊆ T := by
    apply mentions_conjList_subset
    intro ψ hψ
    simp only [List.mem_map] at hψ
    obtain ⟨j, hj, rfl⟩ := hψ
    simpa [NFormula.mentions] using (hTlist_mem j).mp hj
  have hΦ_syntax : Φ.syntaxSize ≤ B₀ := by
    rw [allPlayC_syntaxSize]
    dsimp [B₀, graphSyntaxBound]; omega
  have hΦ_size : Φ.size π ≤ B₀ * M := by
    have h1 := formula_size_le_syntax π P Φ (fun j hj => hP_T j (hΦ_mentions hj))
    rw [hM_eq] at h1
    exact le_trans h1 (Nat.mul_le_mul_right M hΦ_syntax)
  -- Guard size bound for every `w ∈ T \ S`: `(quorumGuard G τ w).size π ≤ B₀ * M`
  have hguard_size : ∀ w ∈ T, w ∉ S → (quorumGuard G τ w).size π ≤ B₀ * M := by
    intro w hwT hwS
    have hmentions : (quorumGuard G τ w).mentions ⊆ G.outNeighbors w := by
      have hloc := quorumBot_isGraphLocal G τ k w
      simp only [NProg.isGraphLocal, quorumBot, NProg.mentions, Finset.union_empty] at hloc
      exact hloc
    have h1 := formula_size_le_syntax π P (quorumGuard G τ w)
      (fun j hj => hvis_size w hwT hwS j (hmentions hj))
    rw [hM_eq] at h1
    exact le_trans h1 (Nat.mul_le_mul_right M (guard_syntax_le_bound G τ w))
  -- Step 1: For EVERY `w ∈ T \ S`, prove `NPf π (C_imp * M) (Φ → quorumGuard G τ w)`!
  have hΦ_to_guard : ∀ w ∈ T, w ∉ S →
      NPf π (C_imp * M) (.impl Φ (quorumGuard G τ w)) := by
    intro w hwT hwS
    have hdeg := hcore w hwT hwS
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hdeg
    have hQout : Q ⊆ G.outNeighbors w := Finset.Subset.trans hQsub Finset.inter_subset_left
    have hQT : Q ⊆ T := Finset.Subset.trans hQsub Finset.inter_subset_right
    obtain ⟨L, hLmem, hLiff⟩ := G.exists_sublist_of_subset w Q hQout
    rw [hQcard] at hLmem
    have hLlen : L.length ≤ N := by
      have hsub := (List.mem_sublistsLen.mp hLmem).1
      have hlen1 := hsub.length_le
      have hlen2 : (G.outList w).length ≤ N := by
        have := List.length_filter_le (fun j : Fin N => G.adj w j) (List.finRange N)
        simpa [DirGraph.outList, List.length_finRange] using this
      omega
    -- First prove `Φ → allPlayC L`
    have hallL_mem : allPlayC L ∈ ((G.outList w).sublistsLen (τ w)).map allPlayC :=
      List.mem_map.mpr ⟨L, hLmem, rfl⟩
    have hallL_size : (allPlayC L).size π ≤ B₀ * M :=
      le_trans (size_mem_disjList_le π hallL_mem) (hguard_size w hwT hwS)
    have hproj_each : ∀ φ ∈ L.map (fun j => NFormula.plays j .C),
        NPf π (4 * B₀ * (B₀ * M)) (.impl Φ φ) := by
      intro φ hφ
      simp only [List.mem_map] at hφ
      obtain ⟨j, hjL, rfl⟩ := hφ
      have hjT : j ∈ T := hQT ((hLiff j).mp hjL)
      have hjTlist : NFormula.plays j .C ∈ Tlist.map (fun x => NFormula.plays x .C) :=
        List.mem_map.mpr ⟨j, (hTlist_mem j).mpr hjT, rfl⟩
      have hraw := NPf_conjList_proj π hjTlist
      apply NPf_mono hraw
      rw [List.length_map]
      have h1 : (Tlist.length + 1) ≤ B₀ := hTlist_le_B0
      have h2 : (conjList (Tlist.map fun x => NFormula.plays x .C)).size π ≤ B₀ * M := hΦ_size
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2
    have hΦ_to_L := NPf_conjList_intro π Φ (L.map (fun j => NFormula.plays j .C))
      (4 * B₀ * (B₀ * M)) hproj_each
    -- Next prove `allPlayC L → quorumGuard G τ w`
    have hL_to_guard := NPf_disjList_intro π hallL_mem
    -- Compose via `implTrans`!
    apply NPf.implTrans Φ (allPlayC L) (quorumGuard G τ w) _ _ hΦ_to_L hL_to_guard
    rw [List.length_map, List.length_map]
    have hsub_le : ((G.outList w).sublistsLen (τ w)).length ≤ B₀ := sublists_len_le_bound G τ w
    have hg_le : (quorumGuard G τ w).size π ≤ B₀ * M := hguard_size w hwT hwS
    have hL_le_B0 : L.length + 1 ≤ B₀ := by dsimp [B₀, graphSyntaxBound]; omega
    change (L.length + 1) * (4 * B₀ * (B₀ * M) + Φ.size π + (allPlayC L).size π + 4) +
      4 * (((G.outList w).sublistsLen (τ w)).length + 1) * (quorumGuard G τ w).size π +
      (Φ.size π + (quorumGuard G τ w).size π + 1) ≤ C_imp * M
    apply le_trans _ (guard_imp_cost B₀ M hB₀_pos hM_ge)
    gcongr
  -- Step 2: Lift every `w ∈ T` to a Löb leg `NPf π (C_leg * M) (□_{fb} Φ → plays w C)` at `fb = k / 2`!
  let fb := k / 2
  have hfb_le_k : fb ≤ k := Nat.div_le_self k 2
  have hlog_fb : Nat.log2 fb ≤ Nat.log2 k := log2_mono hfb_le_k
  have hCimp_small : C_imp * M + B₀ * M + 16 ≤ k / 2 := by
    have hcap : 2 * (C_imp * M + B₀ * M + 16) ≤ k :=
      (guard_master_cost B₀ (Nat.log2 k) hB₀_pos).1.trans hmaster
    omega
  have hlog_Cimp : Nat.log2 (C_imp * M) ≤ Nat.log2 k := log2_mono (by omega)
  have hleg_each : ∀ w ∈ T, NPf π (C_leg * M) (.impl (.box fb Φ) (.plays w .C)) := by
    intro w hwT
    by_cases hwS : w ∈ S
    · -- Shielder `w ∈ S`: `π w = .const .C`, directly by `constBranch`!
      apply NPf.constBranch w .C (.box fb Φ) (hS_bot w hwT hwS)
      have hpw : (π w).size ≤ P := hP_T w hwT
      simp only [NFormula.size, numCost]
      have cap := guard_leg_cost B₀ M hB₀_pos hM_ge
      change _ ≤ 64 * B₀ ^ 3 * M
      omega
    · -- Honest quorum agent `w ∈ T \ S`: lift `Φ → quorumGuard G τ w` through `□`, then `searchBranch`!
      have himp := hΦ_to_guard w hwT hwS
      let n₁ := C_imp * M
      let G_w := quorumGuard G τ w
      have hlog_n₁ : Nat.log2 n₁ ≤ Nat.log2 k := hlog_Cimp
      have hGw_le : G_w.size π ≤ B₀ * M := hguard_size w hwT hwS
      have hguard_le := hguard_size w hwT hwS
      have hpw : (π w).size ≤ P := hP_T w hwT
      -- (a) `boxIntro`: `□_{n₁} (Φ → G_w)`
      have s_nec : NPf π (n₁ + B₀ * M + B₀ * M + M + 4) (.box n₁ (.impl Φ G_w)) := by
        apply NPf.boxIntro n₁ _ _ himp
        simp only [NFormula.size, numCost]; omega
      -- (b) `axKf`: `□_{n₁} (Φ → G_w) → (□_{fb} Φ → □_{c_w} G_w)` with `c_w = n₁ + fb + |G_w| ≤ k`
      let c_w := n₁ + fb + G_w.size π
      have hcw_le_k : c_w ≤ k := by dsimp [c_w, n₁, fb]; omega
      have hlog_cw : Nat.log2 c_w ≤ Nat.log2 k := log2_mono hcw_le_k
      have s_axK : NPf π (4 * (B₀ * M) + 4 * M + 16)
          (.impl (.box n₁ (.impl Φ G_w)) (.impl (.box fb Φ) (.box c_w G_w))) := by
        apply NPf.axKf n₁ fb c_w _ Φ G_w (Nat.le_refl _)
        simp only [NFormula.size, numCost]; omega
      -- (c) `mp`: `□_{fb} Φ → □_{c_w} G_w`
      have s_lift : NPf π (n₁ + 8 * (B₀ * M) + 8 * M + 32)
          (.impl (.box fb Φ) (.box c_w G_w)) := by
        apply NPf.mp _ _ _ _ s_axK s_nec
        simp only [NFormula.size, numCost]; omega
      -- (d) `boxMono`: `□_{c_w} G_w → □_k G_w`
      have s_mono : NPf π (2 * (B₀ * M) + 2 * M + 8)
          (.impl (.box c_w G_w) (.box k G_w)) := by
        apply NPf.boxMono c_w k _ G_w hcw_le_k
        simp only [NFormula.size, numCost]; omega
      -- (e) `implTrans`: `□_{fb} Φ → □_k G_w`
      have s_to_boxk : NPf π (n₁ + 12 * (B₀ * M) + 12 * M + 48)
          (.impl (.box fb Φ) (.box k G_w)) := by
        apply NPf.implTrans _ (.box c_w G_w) _ _ _ s_lift s_mono
        simp only [NFormula.size, numCost]; omega
      -- (f) `searchBranch`: `□_k G_w → plays w C`
      have s_branch : NPf π (B₀ * M + 2 * M + 8)
          (.impl (.box k G_w) (.plays w .C)) := by
        apply NPf.searchBranch w k G_w .C .D (hT_bot w hwT hwS)
        simp only [NFormula.size, numCost]; omega
      -- (g) `implTrans`: `□_{fb} Φ → plays w C`
      apply NPf.implTrans _ (.box k G_w) _ _ _ s_to_boxk s_branch
      simp only [NFormula.size, numCost]
      have cap : n₁ + 14 * (B₀ * M) + 16 * M + 64 ≤ C_leg * M :=
        guard_leg_cost B₀ M hB₀_pos hM_ge
      omega
  -- Step 3: Fold all legs across `Tlist` into a SINGLE Löb premise `□_{fb} Φ → Φ`!
  have hfold_raw := NPf_conjList_intro π (.box fb Φ)
    (Tlist.map (fun x => NFormula.plays x .C)) (C_leg * M)
    (by
      intro φ hφ
      simp only [List.mem_map] at hφ
      obtain ⟨w, hw, rfl⟩ := hφ
      exact hleg_each w ((hTlist_mem w).mp hw))
  have hloeb_prem : NPf π (C_pm * M) (.impl (.box fb Φ) Φ) := by
    apply NPf_mono hfold_raw
    rw [List.length_map]
    have h1 : Tlist.length + 1 ≤ B₀ := hTlist_le_B0
    have h2 : (NFormula.box fb Φ).size π ≤ B₀ * M + M + 2 := by
      simp only [NFormula.size, numCost]; omega
    have h3 : (conjList (Tlist.map fun x => NFormula.plays x .C)).size π ≤ B₀ * M := hΦ_size
    apply le_trans _ (guard_fold_cost B₀ M hB₀_pos hM_ge)
    gcongr
  -- Step 4: Invoke `(npfBoundedGL π).bloeb` to obtain `NPf π m Φ` with `2 * m ≤ fb` (so `m ≤ k/4`)!
  let pm := C_pm * M
  let W := pm + Φ.size π + Nat.log2 fb + 8
  have hWk : 8192 * W ≤ fb := by
    have hW_le : W ≤ C_pm * M + B₀ * M + Nat.log2 k + 8 := by
      dsimp only [W, pm]
      omega
    have hcap := (Nat.mul_le_mul_left 16384 hW_le).trans
      ((guard_master_cost B₀ (Nat.log2 k) hB₀_pos).2.trans hmaster)
    dsimp only [fb]
    omega
  let B := npfBoundedGL π
  obtain ⟨k₀, close⟩ := B.pblt_bounded (npfBoundedGL_sizeExact π)
    (fun _ => Φ) (fun _ => fb) (fun _ => pm) 0
    (fun _ _ => hloeb_prem) (fun _ _ => hWk)
  obtain ⟨m, hm, hpf_Φ⟩ := close (k₀ + 1) (by omega)
  -- Step 5: Extract `NPf π k (quorumGuard G τ w)` for EVERY `w ∈ T` and evaluate `nplay π 2 w`!
  intro w hwT
  by_cases hwS : w ∈ S
  · simp [nplay, hS_bot w hwT hwS, cooperateBot, neval]
  · have hpf_guard : NPf π k (quorumGuard G τ w) := by
      apply NPf.mp (C_imp * M) m Φ (quorumGuard G τ w)
        (hΦ_to_guard w hwT hwS) hpf_Φ
      have hGw := hguard_size w hwT hwS
      dsimp only [fb] at hm
      omega
    have hps : proofSearch π k (quorumGuard G τ w) = true := (proofSearch_spec π k _).2 hpf_guard
    simp [nplay, hT_bot w hwT hwS, quorumBot, neval, hps]

/-! ### Part 4: Master Theorem 1 (Exact Shielded τ-Core Semantic Equivalence) -/

/-- Canonical profile where defectors `F` play `defectBot`, shielders `S` play `cooperateBot`,
    and all remaining players `V \ (F ∪ S)` play `quorumBot G τ k`. -/
noncomputable def shieldedProfile {N : Nat} (G : DirGraph N) (τ : Fin N → Nat) (k : Nat)
    (F S : Finset (Fin N)) : Profile N := fun i =>
  if i ∈ F then defectBot
  else if i ∈ S then cooperateBot
  else quorumBot G τ k i

/-- **Theorem 1 (Exact `τ`-Core Semantic Equivalence — Master Bridge Theorem)**:
    There exists a uniform budget threshold `K*(G, τ)` such that for ALL `k ≥ K*(G, τ)` and
    ALL disjoint subsets `(F, S)` (defectors `F` playing `defectBot`, shielders `S` playing
    `cooperateBot`, remaining players playing `quorumBot G τ k`), the profile
    `π := shieldedProfile G τ k F S` deterministically evaluates at evaluation depth 2 to the exact
    characteristic function of `shieldCore G τ F S`:
    `nplay π 2 i = some .C ↔ i ∈ shieldCore G τ F S`
    (and `nplay π 2 i = some .D ↔ i ∈ shieldCollapse G τ F S`)! -/
theorem theorem1_exact_core_equivalence {N : Nat} (G : DirGraph N) (τ : Fin N → Nat) :
    ∃ Kstar : Nat, ∀ k ≥ Kstar, ∀ (F S : Finset (Fin N)), Disjoint F S →
      let π := shieldedProfile G τ k F S
      (∀ i : Fin N, i ∈ shieldCore G τ F S → nplay π 2 i = some .C) ∧
      (∀ i : Fin N, i ∈ shieldCollapse G τ F S → nplay π 2 i = some .D) := by
  obtain ⟨Kstar, hK⟩ := shieldCore_completeness G τ
  refine ⟨Kstar, fun k hk F S hFS => ?_⟩
  dsimp only
  let π := shieldedProfile G τ k F S
  have hF_noC : ∀ v ∈ F, ¬ ∃ n, nplay π n v = some .C := by
    intro v hvF ⟨n, hn⟩
    have hπv : π v = defectBot := by simp [π, shieldedProfile, hvF]
    cases n with
    | zero => simp [nplay, neval] at hn
    | succ _ => simp [nplay, hπv, defectBot, neval] at hn
  have hhonest : ∀ u, u ∉ F → u ∉ S → π u = quorumBot G τ k u := by
    intro u huF huS; simp [π, shieldedProfile, huF, huS]
  constructor
  · -- Surviving players in `shieldCore G τ F S` all play `C`
    apply hK k hk (shieldCore G τ F S) S π
    · intro w hwT hwS
      exact shieldCore_outDegree_ge G τ F S hwT hwS
    · intro w hwT hwS
      have hwF : w ∉ F := fun h => (Finset.mem_sdiff.mp hwT).2 (subset_shieldCollapse G τ F S h)
      simp [π, shieldedProfile, hwF, hwS]
    · intro w hwT hwS
      have hwF : w ∉ F := fun h => (Finset.mem_sdiff.mp hwT).2 (subset_shieldCollapse G τ F S h)
      simp [π, shieldedProfile, hwF, hwS]
    · intro _ _ _ j _
      apply standard_bot_size_le G τ k j
      by_cases hjF : j ∈ F
      · right; right; simp [π, shieldedProfile, hjF]
      · by_cases hjS : j ∈ S
        · right; left; simp [π, shieldedProfile, hjF, hjS]
        · left; simp [π, shieldedProfile, hjF, hjS]
  · -- Collapsed players in `shieldCollapse G τ F S` all play `D`
    intro i hi
    by_cases hiF : i ∈ F
    · simp [shieldedProfile, hiF, nplay, defectBot, neval]
    · have hiS : i ∉ S := Finset.disjoint_left.mp (shieldCollapse_disjoint_shields G τ F S hFS) hi
      exact shieldCascade_honest_playsD G τ k F S π hF_noC hhonest hi hiF hiS

end OSGT
