import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Sublists
import Mathlib.Tactic

/-!
# OpenSourceGames.TransparencyGraph — Directed Transparency Graphs, τ-Cores & Shielded Cascades

Defines finite directed transparency graphs `DirGraph N` on `Fin N`, the monotone
shielded collapse operator `shieldCollapse G τ F S` (generalizing both standard
`(G, τ)` bootstrap percolation when `S = ∅` and vertex-cut shielding collusion when
`S ≠ ∅`), the maximal surviving `τ`-out-core `shieldCore G τ F S`, and exact
combinatorial analyses of five graph families:
1. Complete directed graph `completeGraph N` (`K_N`),
2. Global directed cycle `cycleGraph N` (`C_N`),
3. Modular disjoint cycles `modularCycleGraph b s` (`C_s^b`),
4. Modular disjoint cliques `modularCliqueGraph b s` (`K_s^b`),
5. Partial-transparency hybrid graph `partialTransparencyGraph N t`.
-/

namespace OSGT

/-- A directed graph of quorum dependencies. An edge from `i` to `j` allows
    `i`'s guard to mention player `j`. Proof search uses the public profile. -/
structure DirGraph (N : Nat) where
  adj : Fin N → Fin N → Bool

namespace DirGraph

variable {N : Nat} (G : DirGraph N)

/-- Out-neighborhood of player `i` as a `Finset`. -/
def outNeighbors (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => G.adj i j = true)

/-- Canonical duplicate-free list of out-neighbors of player `i`. -/
def outList (i : Fin N) : List (Fin N) :=
  (List.finRange N).filter (fun j => G.adj i j)

theorem mem_outNeighbors (i j : Fin N) : j ∈ G.outNeighbors i ↔ G.adj i j = true := by
  simp [outNeighbors]

theorem mem_outList (i j : Fin N) : j ∈ G.outList i ↔ G.adj i j = true := by
  simp [outList, List.mem_finRange]

theorem mem_outList_iff_outNeighbors (i j : Fin N) : j ∈ G.outList i ↔ j ∈ G.outNeighbors i := by
  rw [mem_outList, mem_outNeighbors]

theorem outList_nodup (i : Fin N) : (G.outList i).Nodup :=
  (List.nodup_finRange N).filter _

/-- Every subset `Q ⊆ G.outNeighbors i` of size `m` is represented by an exact sublist
    in `(G.outList i).sublistsLen m`. -/
theorem exists_sublist_of_subset (i : Fin N) (Q : Finset (Fin N)) (hQ : Q ⊆ G.outNeighbors i) :
    ∃ L ∈ (G.outList i).sublistsLen Q.card, ∀ x, x ∈ L ↔ x ∈ Q := by
  classical
  let L := (G.outList i).filter (fun j => decide (j ∈ Q))
  have hsub : List.Sublist L (G.outList i) := List.filter_sublist
  have hnodup : L.Nodup := (G.outList_nodup i).filter _
  have hmem : ∀ x, x ∈ L ↔ x ∈ Q := by
    intro x
    simp only [L, List.mem_filter, decide_eq_true_eq, G.mem_outList_iff_outNeighbors]
    exact ⟨fun h => h.2, fun hx => ⟨hQ hx, hx⟩⟩
  have htoFinset : L.toFinset = Q := by
    ext x; simp [hmem]
  have hlen : L.length = Q.card := by
    rw [← htoFinset, List.toFinset_card_of_nodup hnodup]
  exact ⟨L, List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, hmem⟩

end DirGraph

/-! ### Monotone Shielded Collapse Cascade and Maximal τ-Out-Core -/

section Cascade

variable {N : Nat} (G : DirGraph N) (τ : Fin N → Nat)

/-- One round of `(G, τ)` collapse with shield set `S`: any non-shielded player whose
    surviving out-neighbors drop below `τ u` joins the collapsed set. -/
def shieldCollapseStep (S D : Finset (Fin N)) : Finset (Fin N) :=
  D ∪ Finset.univ.filter (fun u => u ∉ S ∧ (G.outNeighbors u \ D).card < τ u)

/-- `t`-step iterated shielded collapse starting from initial fault/defector set `F`. -/
def shieldCollapseIter (F S : Finset (Fin N)) : Nat → Finset (Fin N)
  | 0     => F
  | t + 1 => shieldCollapseStep G τ S (shieldCollapseIter F S t)

/-- Least fixed point of shielded collapse (reached within `N` iterations). -/
def shieldCollapse (F S : Finset (Fin N)) : Finset (Fin N) :=
  shieldCollapseIter G τ F S N

/-- Standard (unshielded) `(G, τ)` collapse starting from fault set `F`. -/
def collapse (F : Finset (Fin N)) : Finset (Fin N) :=
  shieldCollapse G τ F ∅

/-- Surviving players under shielded collapse (`V \ shieldCollapse F S`). -/
def shieldCore (F S : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ \ shieldCollapse G τ F S

/-- Maximal surviving `τ`-out-core inside `V \ F`. -/
def core (F : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ \ collapse G τ F

theorem subset_shieldCollapseStep (S D : Finset (Fin N)) :
    D ⊆ shieldCollapseStep G τ S D :=
  Finset.subset_union_left

theorem shieldCollapseStep_mono {S₁ S₂ D₁ D₂ : Finset (Fin N)}
    (hD : D₁ ⊆ D₂) (hS : S₂ ⊆ S₁) :
    shieldCollapseStep G τ S₁ D₁ ⊆ shieldCollapseStep G τ S₂ D₂ := by
  intro u hu
  simp only [shieldCollapseStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and] at hu ⊢
  rcases hu with huD | ⟨huS, hlt⟩
  · exact Or.inl (hD huD)
  · right
    refine ⟨fun h => huS (hS h), ?_⟩
    have hsub : G.outNeighbors u \ D₂ ⊆ G.outNeighbors u \ D₁ :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hD
    exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt

theorem shieldCollapseIter_mono_step (F S : Finset (Fin N)) (t : Nat) :
    shieldCollapseIter G τ F S t ⊆ shieldCollapseIter G τ F S (t + 1) :=
  subset_shieldCollapseStep G τ S _

theorem shieldCollapseIter_mono_le (F S : Finset (Fin N)) {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    shieldCollapseIter G τ F S t₁ ⊆ shieldCollapseIter G τ F S t₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (shieldCollapseIter_mono_step G τ F S _)

theorem subset_shieldCollapse (F S : Finset (Fin N)) : F ⊆ shieldCollapse G τ F S :=
  shieldCollapseIter_mono_le G τ F S (Nat.zero_le N)

theorem shieldCollapseIter_disjoint_shields (F S : Finset (Fin N)) (hFS : Disjoint F S) (t : Nat) :
    Disjoint (shieldCollapseIter G τ F S t) S := by
  induction t with
  | zero => exact hFS
  | succ t ih =>
    rw [Finset.disjoint_left]
    intro u hu huS
    simp only [shieldCollapseIter, shieldCollapseStep, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hu
    rcases hu with huD | ⟨hnotS, _⟩
    · exact Finset.disjoint_left.mp ih huD huS
    · exact hnotS huS

theorem shieldCollapse_disjoint_shields (F S : Finset (Fin N)) (hFS : Disjoint F S) :
    Disjoint (shieldCollapse G τ F S) S :=
  shieldCollapseIter_disjoint_shields G τ F S hFS N

/-- Once `shieldCollapseIter` stabilizes at step `t`, it remains constant forever. -/
theorem shieldCollapseIter_fixed_of_eq (F S : Finset (Fin N)) (t : Nat)
    (heq : shieldCollapseIter G τ F S (t + 1) = shieldCollapseIter G τ F S t) :
    ∀ k, shieldCollapseIter G τ F S (t + k) = shieldCollapseIter G τ F S t := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    change shieldCollapseStep G τ S (shieldCollapseIter G τ F S (t + k)) = _
    rw [ih]
    exact heq

/-- Pigeonhole theorem on `Finset (Fin N)`: `shieldCollapse` reaches its exact fixed point
    by iteration `N`. -/
theorem shieldCollapse_fixed (F S : Finset (Fin N)) :
    shieldCollapseStep G τ S (shieldCollapse G τ F S) = shieldCollapse G τ F S := by
  by_contra hne
  -- If step N were not fixed, then every step t ≤ N strictly increases cardinality!
  have hstrict : ∀ t ≤ N,
      (shieldCollapseIter G τ F S t).card < (shieldCollapseIter G τ F S (t + 1)).card := by
    intro t ht
    have hsub := shieldCollapseIter_mono_step G τ F S t
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, fun heq => hne ?_⟩
    have hconst := shieldCollapseIter_fixed_of_eq G τ F S t heq.symm
    have hN : shieldCollapseIter G τ F S N = shieldCollapseIter G τ F S t := by
      have := hconst (N - t)
      rwa [Nat.add_sub_cancel' ht] at this
    have hN1 : shieldCollapseIter G τ F S (N + 1) = shieldCollapseIter G τ F S t := by
      have := hconst (N - t + 1)
      have hidx : t + (N - t + 1) = N + 1 := by omega
      rwa [hidx] at this
    change shieldCollapseIter G τ F S (N + 1) = shieldCollapseIter G τ F S N
    rw [hN, hN1]
  have hgrow : ∀ t ≤ N + 1, t ≤ (shieldCollapseIter G τ F S t).card := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have h1 := ih (by omega)
      have h2 := hstrict t (by omega)
      omega
  have hleN : (shieldCollapseIter G τ F S (N + 1)).card ≤ N := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (shieldCollapseIter G τ F S (N + 1))
  have hgeN1 := hgrow (N + 1) (Nat.le_refl _)
  omega

/-- Every surviving non-shielded player in `shieldCore F S` has at least `τ w` out-neighbors
    inside `shieldCore F S`. -/
theorem shieldCore_outDegree_ge (F S : Finset (Fin N)) {w : Fin N}
    (hw : w ∈ shieldCore G τ F S) (hwS : w ∉ S) :
    τ w ≤ (G.outNeighbors w ∩ shieldCore G τ F S).card := by
  have hwD : w ∉ shieldCollapse G τ F S := (Finset.mem_sdiff.mp hw).2
  have hfix := shieldCollapse_fixed G τ F S
  have hnot_in_step : w ∉ shieldCollapseStep G τ S (shieldCollapse G τ F S) := by
    rwa [hfix]
  simp only [shieldCollapseStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, not_or, not_and, not_lt] at hnot_in_step
  have hge : τ w ≤ (G.outNeighbors w \ shieldCollapse G τ F S).card := hnot_in_step.2 hwS
  have heq : G.outNeighbors w ∩ shieldCore G τ F S = G.outNeighbors w \ shieldCollapse G τ F S := by
    ext x; simp [shieldCore]
  rwa [heq]

/-- Partition law: `|shieldCollapse F S| + |shieldCore F S| = N`. -/
theorem card_shieldCollapse_add_shieldCore (F S : Finset (Fin N)) :
    (shieldCollapse G τ F S).card + (shieldCore G τ F S).card = N := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (shieldCollapse G τ F S))
  simpa [shieldCore, Fintype.card_fin, Nat.add_comm] using h

theorem card_collapse_add_core (F : Finset (Fin N)) :
    (collapse G τ F).card + (core G τ F).card = N :=
  card_shieldCollapse_add_shieldCore G τ F ∅

/-- Monotonicity of `shieldCollapse`: larger fault sets or smaller shield sets yield larger collapse. -/
theorem shieldCollapse_mono {F₁ F₂ S₁ S₂ : Finset (Fin N)}
    (hF : F₁ ⊆ F₂) (hS : S₂ ⊆ S₁) :
    shieldCollapse G τ F₁ S₁ ⊆ shieldCollapse G τ F₂ S₂ := by
  suffices ∀ t, shieldCollapseIter G τ F₁ S₁ t ⊆ shieldCollapseIter G τ F₂ S₂ t from this N
  intro t
  induction t with
  | zero => exact hF
  | succ t ih => exact shieldCollapseStep_mono G τ ih hS

theorem collapse_mono {F₁ F₂ : Finset (Fin N)} (hF : F₁ ⊆ F₂) :
    collapse G τ F₁ ⊆ collapse G τ F₂ :=
  shieldCollapse_mono G τ hF (Finset.Subset.refl ∅)

/-- Maximality / Core preservation: if `T ⊆ V \ F` and every non-shielded `w ∈ T` has
    at least `τ w` out-neighbors in `T`, then `T` is completely untouched by `shieldCollapse F S`,
    i.e. `T ⊆ shieldCore F S`. -/
theorem subset_shieldCore_of_closed {F S T : Finset (Fin N)}
    (hTF : Disjoint T F)
    (hclosed : ∀ w ∈ T, w ∉ S → τ w ≤ (G.outNeighbors w ∩ T).card) :
    T ⊆ shieldCore G τ F S := by
  have hdisj : ∀ t, Disjoint T (shieldCollapseIter G τ F S t) := by
    intro t
    induction t with
    | zero => exact hTF
    | succ t ih =>
      rw [Finset.disjoint_left]
      intro w hwT hwStep
      simp only [shieldCollapseIter, shieldCollapseStep, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hwStep
      rcases hwStep with hwD | ⟨hwS, hlt⟩
      · exact Finset.disjoint_left.mp ih hwT hwD
      · have hge := hclosed w hwT hwS
        have hsub : G.outNeighbors w ∩ T ⊆ G.outNeighbors w \ shieldCollapseIter G τ F S t := by
          intro x hx
          simp only [Finset.mem_inter, Finset.mem_sdiff] at hx ⊢
          exact ⟨hx.1, Finset.disjoint_left.mp ih hx.2⟩
        have hle := Finset.card_le_card hsub
        omega
  intro w hwT
  simp only [shieldCore, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact Finset.disjoint_left.mp (hdisj N) hwT

/-- Full-cooperation condition: if `∀ i, τ i ≤ (G.outNeighbors i).card`, then `collapse ∅ = ∅`
    and `core ∅ = univ`. -/
theorem collapse_empty_of_valid (hvalid : ∀ i : Fin N, τ i ≤ (G.outNeighbors i).card) :
    collapse G τ ∅ = ∅ := by
  have huniv : (Finset.univ : Finset (Fin N)) ⊆ shieldCore G τ ∅ ∅ := by
    apply subset_shieldCore_of_closed G τ
    · simp
    · intro w _ _
      simpa using hvalid w
  ext x
  simp only [Finset.notMem_empty, iff_false]
  have hx := huniv (Finset.mem_univ x)
  exact (Finset.mem_sdiff.mp hx).2

theorem core_empty_of_valid (hvalid : ∀ i : Fin N, τ i ≤ (G.outNeighbors i).card) :
    core G τ ∅ = Finset.univ := by
  simp [core, collapse_empty_of_valid G τ hvalid]

/-- `S ⊆ shieldCore F S` whenever `Disjoint F S`. -/
theorem shields_subset_shieldCore {F S : Finset (Fin N)} (hFS : Disjoint F S) :
    S ⊆ shieldCore G τ F S := by
  intro w hwS
  simp only [shieldCore, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact Finset.disjoint_right.mp (shieldCollapse_disjoint_shields G τ F S hFS) hwS

/-- Any non-shielded player whose surviving out-neighbors in `V \ F` are already `< τ u`
    collapses in round 1 (hence lies in `shieldCollapse F S`). -/
theorem mem_shieldCollapse_of_step1 {F S : Finset (Fin N)} {u : Fin N}
    (hN : 1 ≤ N) (huS : u ∉ S) (hlt : (G.outNeighbors u \ F).card < τ u) :
    u ∈ shieldCollapse G τ F S := by
  have h1 : u ∈ shieldCollapseIter G τ F S 1 := by
    simp only [shieldCollapseIter, shieldCollapseStep, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Or.inr ⟨huS, hlt⟩
  exact shieldCollapseIter_mono_le G τ F S hN h1

end Cascade

/-! ### Canonical Directed Transparency Graph Families & Exact Collapse Laws -/

section Topologies

/-- Complete loopless directed graph `K_N`. -/
def completeGraph (N : Nat) : DirGraph N where
  adj i j := decide (i ≠ j)

theorem completeGraph_outNeighbors (N : Nat) (i : Fin N) :
    (completeGraph N).outNeighbors i = Finset.univ.erase i := by
  ext j
  simp [completeGraph, DirGraph.outNeighbors, ne_comm]

theorem completeGraph_outDegree (N : Nat) (i : Fin N) :
    ((completeGraph N).outNeighbors i).card = N - 1 := by
  rw [completeGraph_outNeighbors, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

/-- On `K_N` with unanimity (`τ ≡ N - 1`), ANY non-empty defector set `D` collapses EVERY
    non-coalition player `u ∉ D ∪ S` in a single step! -/
theorem completeGraph_unanimity_shieldCollapse {N : Nat} (hN : 2 ≤ N)
    (D S : Finset (Fin N)) (hD : D.Nonempty) (hDS : Disjoint D S) :
    shieldCollapse (completeGraph N) (fun _ => N - 1) D S = Finset.univ \ S := by
  apply Finset.Subset.antisymm
  · intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact Finset.disjoint_left.mp
      (shieldCollapse_disjoint_shields (completeGraph N) (fun _ => N - 1) D S hDS) hu
  · intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu
    by_cases huD : u ∈ D
    · exact subset_shieldCollapse _ _ D S huD
    · obtain ⟨v, hvD⟩ := hD
      have huv : u ≠ v := fun h => huD (h ▸ hvD)
      apply mem_shieldCollapse_of_step1 _ _ (by omega) hu
      have hv_out : v ∈ (completeGraph N).outNeighbors u := by
        simp [completeGraph_outNeighbors, huv.symm]
      have hsub : (completeGraph N).outNeighbors u \ D ⊆ ((completeGraph N).outNeighbors u).erase v := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_erase] at hx ⊢
        exact ⟨fun hxv => hx.2 (hxv ▸ hvD), hx.1⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv_out, completeGraph_outDegree] at hcard_le
      omega

theorem completeGraph_unanimity_collapse_singleton {N : Nat} (hN : 2 ≤ N) (v : Fin N) :
    collapse (completeGraph N) (fun _ => N - 1) {v} = Finset.univ := by
  have h := completeGraph_unanimity_shieldCollapse hN {v} ∅ (Finset.singleton_nonempty v)
    (by simp)
  simpa [collapse] using h

/-- On `K_N` with fault-tolerant quorum `τ ≤ N - 2` (`N ≥ 3`), a single fault `{v}`
    causes ZERO collateral collapse: `collapse {v} = {v}` and survival = `N - 1`. -/
theorem completeGraph_ft_collapse_singleton {N : Nat} (hN : 3 ≤ N) (τ₀ : Nat) (hτ : τ₀ ≤ N - 2)
    (v : Fin N) :
    collapse (completeGraph N) (fun _ => τ₀) {v} = {v} := by
  apply Finset.Subset.antisymm
  · have hT : (Finset.univ.erase v : Finset (Fin N)) ⊆
        shieldCore (completeGraph N) (fun _ => τ₀) {v} ∅ := by
      apply subset_shieldCore_of_closed
      · simp
      · intro w hw _
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hsub : (Finset.univ.erase w).erase v ⊆
            (completeGraph N).outNeighbors w ∩ Finset.univ.erase v := by
          intro x hx
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_inter,
            completeGraph_outNeighbors] at hx ⊢
          exact ⟨hx.2, hx.1⟩
        have hle := Finset.card_le_card hsub
        have hv_in : v ∈ (Finset.univ : Finset (Fin N)).erase w :=
          Finset.mem_erase.mpr ⟨hwv.symm, Finset.mem_univ v⟩
        rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ w),
          Finset.card_univ, Fintype.card_fin] at hle
        omega
    intro u hu
    by_contra huv
    have hu_in : u ∈ Finset.univ.erase v :=
      Finset.mem_erase.mpr ⟨by simpa using huv, Finset.mem_univ u⟩
    exact (Finset.mem_sdiff.mp (hT hu_in)).2 hu
  · exact subset_shieldCollapse _ _ {v} ∅

/-- Directed cycle `C_N`: `i` monitors `(i + 1) mod N`. -/
def cycleGraph (N : Nat) : DirGraph N where
  adj i j := decide (j.val = (i.val + 1) % N)

theorem cycleGraph_outNeighbors {N : Nat} (hN : 1 ≤ N) (i : Fin N) :
    (cycleGraph N).outNeighbors i = {⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩} := by
  ext j
  simp [cycleGraph, DirGraph.outNeighbors, Fin.ext_iff]

theorem cycleGraph_outDegree {N : Nat} (hN : 1 ≤ N) (i : Fin N) :
    ((cycleGraph N).outNeighbors i).card = 1 := by
  rw [cycleGraph_outNeighbors hN, Finset.card_singleton]

/-- On `C_N` with unanimity `τ ≡ 1`, a single unshielded defector `{v}` collapses ALL `N` players! -/
theorem cycleGraph_collapse_singleton {N : Nat} (hN : 1 ≤ N) (v : Fin N) :
    collapse (cycleGraph N) (fun _ => 1) {v} = Finset.univ := by
  apply Finset.eq_univ_of_forall
  -- Show by induction on `d` that the vertex `d` steps backward from `v` lies in `collapse {v}`
  have hback : ∀ d : Nat,
      (⟨(v.val + N - d % N) % N, Nat.mod_lt _ hN⟩ : Fin N) ∈
        collapse (cycleGraph N) (fun _ => 1) {v} := by
    intro d
    induction d with
    | zero =>
      have hv : (⟨(v.val + N - 0 % N) % N, Nat.mod_lt _ hN⟩ : Fin N) = v := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt v.isLt]
      rw [hv]
      exact subset_shieldCollapse _ _ {v} ∅ (Finset.mem_singleton_self v)
    | succ d ih =>
      let u : Fin N := ⟨(v.val + N - (d + 1) % N) % N, Nat.mod_lt _ hN⟩
      let w : Fin N := ⟨(v.val + N - d % N) % N, Nat.mod_lt _ hN⟩
      have hsucc : (u.val + 1) % N = w.val := by
        dsimp [u, w]
        have h1 : (d + 1) % N = (d % N + 1) % N := by rw [Nat.add_mod]; simp
        have hd_lt : d % N < N := Nat.mod_lt d hN
        by_cases hwrap : d % N + 1 = N
        · rw [h1, hwrap, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right,
            Nat.mod_eq_of_lt v.isLt]
          have hsub : v.val + N - d % N = v.val + 1 := by omega
          rw [hsub]
        · have hlt : d % N + 1 < N := by omega
          rw [h1, Nat.mod_eq_of_lt hlt]
          have hsub1 : v.val + N - (d % N + 1) + 1 = v.val + N - d % N := by omega
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsub1]
      have hw_out : (cycleGraph N).outNeighbors u = {w} := by
        rw [cycleGraph_outNeighbors hN]
        congr 1; exact Fin.ext hsucc
      have hfix := shieldCollapse_fixed (cycleGraph N) (fun _ => 1) {v} ∅
      rw [collapse, ← hfix]
      simp only [shieldCollapseStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        Finset.notMem_empty, not_false_eq_true, true_and]
      right
      rw [hw_out]
      have hempty : ({w} : Finset (Fin N)) \ shieldCollapse (cycleGraph N) (fun _ => 1) {v} ∅ = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
        exact ih
      rw [hempty, Finset.card_empty]
      omega
  intro u
  -- Pick d = (v.val + N - u.val) % N so that (v + N - d % N) % N = u
  let d := (v.val + N - u.val) % N
  have hmem := hback d
  have hu_eq : (⟨(v.val + N - d % N) % N, Nat.mod_lt _ hN⟩ : Fin N) = u := by
    apply Fin.ext
    dsimp [d]
    rw [Nat.mod_mod]
    have hu_lt := u.isLt
    have hv_lt := v.isLt
    by_cases hle : u.val ≤ v.val
    · have h1 : (v.val + N - u.val) % N = v.val - u.val := by
        have : v.val + N - u.val = (v.val - u.val) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : v.val + N - (v.val - u.val) = u.val + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
    · have h1 : (v.val + N - u.val) % N = v.val + N - u.val := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : v.val + N - (v.val + N - u.val) = u.val := by omega
      rw [this, Nat.mod_eq_of_lt hu_lt]
  rwa [hu_eq] at hmem

/-- **2-Player Shielding Attack on `C_N`**: On `C_N` (`N ≥ 2`), if player `0` defects (`D = {0}`)
    and its sole monitor `N - 1` shields (`S = {N - 1}`), then ZERO honest players collapse:
    `shieldCollapse {0} {N - 1} = {0}`! -/
theorem cycleGraph_two_player_shield {N : Nat} (hN : 2 ≤ N) :
    let v0 : Fin N := ⟨0, by omega⟩
    let vLast : Fin N := ⟨N - 1, by omega⟩
    shieldCollapse (cycleGraph N) (fun _ => 1) {v0} {vLast} = {v0} := by
  intro v0 vLast
  apply Finset.Subset.antisymm
  · have hT : (Finset.univ.erase v0 : Finset (Fin N)) ⊆
        shieldCore (cycleGraph N) (fun _ => 1) {v0} {vLast} := by
      apply subset_shieldCore_of_closed
      · simp
      · intro w hw hwS
        have hw_ne_last : w ≠ vLast := by simpa using hwS
        have hw_lt : w.val < N - 1 := by
          have := w.isLt
          have hne : w.val ≠ N - 1 := fun h => hw_ne_last (Fin.ext h)
          omega
        let nxt : Fin N := ⟨(w.val + 1) % N, Nat.mod_lt _ (by omega)⟩
        have hnxt_val : nxt.val = w.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hnxt_ne0 : nxt ≠ v0 := by
          intro h; have := congrArg Fin.val h; dsimp [v0] at this; omega
        have hmem : nxt ∈ (cycleGraph N).outNeighbors w ∩ Finset.univ.erase v0 := by
          rw [Finset.mem_inter, cycleGraph_outNeighbors (by omega), Finset.mem_singleton,
            Finset.mem_erase]
          exact ⟨rfl, hnxt_ne0, Finset.mem_univ _⟩
        exact Finset.card_pos.mpr ⟨nxt, hmem⟩
    intro u hu
    by_contra hu0
    have hu_in : u ∈ Finset.univ.erase v0 :=
      Finset.mem_erase.mpr ⟨by simpa using hu0, Finset.mem_univ u⟩
    exact (Finset.mem_sdiff.mp (hT hu_in)).2 hu
  · exact subset_shieldCollapse _ _ {v0} {vLast}

/-- **Modular Disjoint Cycles `C_s^b`** on `N = b * s` players: cluster `i / s` forms a directed
    `s`-cycle (total edges = `N`, out-degree 1). -/
def modularCycleGraph (b s : Nat) : DirGraph (b * s) where
  adj i j := decide (i.val / s = j.val / s ∧ j.val % s = (i.val % s + 1) % s)

/-- Cluster membership of vertex `i` in `b` blocks of size `s`. -/
def clusterOf (b s : Nat) (c : Nat) : Finset (Fin (b * s)) :=
  Finset.univ.filter (fun i => i.val / s = c)

theorem card_clusterOf {b s : Nat} (c : Nat) (hc : c < b) :
    (clusterOf b s c).card = s := by
  by_cases hs : s = 0
  · subst hs; simp [clusterOf]
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    let f : Fin s → Fin (b * s) := fun k => ⟨c * s + k.val, by nlinarith [k.isLt]⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      apply Fin.ext
      have := congrArg Fin.val hxy
      dsimp [f] at this
      omega
    have himg : Finset.univ.image f = clusterOf b s c := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, clusterOf, Finset.mem_filter]
      constructor
      · rintro ⟨k, rfl⟩
        dsimp [f]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt k.isLt, Nat.zero_add]
      · intro hdiv
        refine ⟨⟨i.val % s, Nat.mod_lt _ hs_pos⟩, Fin.ext ?_⟩
        dsimp [f]
        have hdm := Nat.div_add_mod i.val s
        rw [hdiv] at hdm
        linarith
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- **Modular Disjoint Cliques `K_s^b`** on `N = b * s` players: vertices `i` and `j` are
    connected iff `i ≠ j` and they lie in the same block `i / s = j / s` (`τ ≡ s - 1`). -/
def modularCliqueGraph (b s : Nat) : DirGraph (b * s) where
  adj i j := decide (i ≠ j ∧ i.val / s = j.val / s)

theorem modularCliqueGraph_outNeighbors {b s : Nat} (i : Fin (b * s)) :
    (modularCliqueGraph b s).outNeighbors i = (clusterOf b s (i.val / s)).erase i := by
  ext j
  simp [modularCliqueGraph, DirGraph.outNeighbors, clusterOf, ne_comm]
  exact fun _ => eq_comm

theorem modularCliqueGraph_outDegree {b s : Nat} (i : Fin (b * s)) :
    ((modularCliqueGraph b s).outNeighbors i).card = s - 1 := by
  have hc : i.val / s < b := Nat.div_lt_of_lt_mul (by linarith [i.isLt])
  have hi_mem : i ∈ clusterOf b s (i.val / s) := by simp [clusterOf]
  rw [modularCliqueGraph_outNeighbors, Finset.card_erase_of_mem hi_mem, card_clusterOf _ hc]

/-- On Modular Cliques `K_s^b` (`s ≥ 2`, `τ ≡ s - 1`), ANY single fault `{v}` collapses
    EXACTLY `v`'s own clique `clusterOf b s (v / s)` (size `s`), leaving ALL other `b - 1`
    cliques (`N - s` honest players!) completely intact! -/
theorem modularCliqueGraph_collapse_singleton {b s : Nat} (hb : 1 ≤ b) (hs : 2 ≤ s)
    (v : Fin (b * s)) :
    collapse (modularCliqueGraph b s) (fun _ => s - 1) {v} = clusterOf b s (v.val / s) := by
  apply Finset.Subset.antisymm
  · -- Complement of `v`'s clique is a valid `(s-1)`-out-core disjoint from `{v}`!
    let T := Finset.univ \ clusterOf b s (v.val / s)
    have hT : T ⊆ shieldCore (modularCliqueGraph b s) (fun _ => s - 1) {v} ∅ := by
      apply subset_shieldCore_of_closed
      · rw [Finset.disjoint_right]
        intro x hx hxT
        simp only [Finset.mem_singleton] at hx
        subst hx
        simp [T, clusterOf] at hxT
      · intro w hwT _
        have hne_c : w.val / s ≠ v.val / s := by
          simp [T, clusterOf] at hwT; exact hwT
        have hsub : (modularCliqueGraph b s).outNeighbors w ⊆ T := by
          intro x hx
          simp only [modularCliqueGraph_outNeighbors, Finset.mem_erase, clusterOf,
            Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [T, Finset.mem_sdiff, Finset.mem_univ, clusterOf, Finset.mem_filter, true_and]
          omega
        rw [Finset.inter_eq_left.mpr hsub, modularCliqueGraph_outDegree]
    intro u hu
    by_contra huC
    have huT : u ∈ T := by simp [T, huC]
    exact (Finset.mem_sdiff.mp (hT huT)).2 hu
  · intro u huC
    by_cases huv : u = v
    · subst huv; exact subset_shieldCollapse _ _ {u} ∅ (Finset.mem_singleton_self u)
    · apply mem_shieldCollapse_of_step1 _ _ (by nlinarith) (by simp)
      have hdiv : u.val / s = v.val / s := by simpa [clusterOf] using huC
      have hv_out : v ∈ (modularCliqueGraph b s).outNeighbors u := by
        simp [modularCliqueGraph_outNeighbors, clusterOf, Ne.symm huv, hdiv]
      have hsub : (modularCliqueGraph b s).outNeighbors u \ {v} ⊆
          ((modularCliqueGraph b s).outNeighbors u).erase v := by
        intro x hx; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase] at hx ⊢
        exact ⟨hx.2, hx.1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv_out, modularCliqueGraph_outDegree] at hle
      omega

/-- **Shielding-Resistance Lemma on Modular Cliques `K_s^b`**:
    For ANY coalition `C = D ⊔ S` (`D` defectors, `S` shielders), EVERY non-shielded
    player in ANY clique touched by `D` collapses! -/
theorem modularCliqueGraph_hit_cluster_collapses {b s : Nat} (hb : 1 ≤ b) (hs : 2 ≤ s)
    (D S : Finset (Fin (b * s))) {v u : Fin (b * s)}
    (hvD : v ∈ D) (hu_same : u.val / s = v.val / s) (huS : u ∉ S) :
    u ∈ shieldCollapse (modularCliqueGraph b s) (fun _ => s - 1) D S := by
  by_cases huD : u ∈ D
  · exact subset_shieldCollapse _ _ D S huD
  · have huv : u ≠ v := fun h => huD (h ▸ hvD)
    apply mem_shieldCollapse_of_step1 _ _ (by nlinarith) huS
    have hv_out : v ∈ (modularCliqueGraph b s).outNeighbors u := by
      simp [modularCliqueGraph_outNeighbors, clusterOf, huv.symm, hu_same]
    have hsub : (modularCliqueGraph b s).outNeighbors u \ D ⊆
        ((modularCliqueGraph b s).outNeighbors u).erase v := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_erase] at hx ⊢
      exact ⟨fun hxv => hx.2 (hxv ▸ hvD), hx.1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv_out, modularCliqueGraph_outDegree] at hle
    omega

/-- **Modular Disjoint Cycles `C_s^b`**: Single fault `{v}` collapses ONLY its cluster (size `s`),
    YET a 2-player shielding cartel `{0, s-1}` collapses ONLY `{0}` (size 1)! -/
theorem modularCycleGraph_two_player_shield {b s : Nat} (hb : 1 ≤ b) (hs : 2 ≤ s) :
    let v0 : Fin (b * s) := ⟨0, by nlinarith⟩
    let vLast : Fin (b * s) := ⟨s - 1, by have := Nat.le_mul_of_pos_left s hb; omega⟩
    shieldCollapse (modularCycleGraph b s) (fun _ => 1) {v0} {vLast} = {v0} := by
  intro v0 vLast
  apply Finset.Subset.antisymm
  · have hT : (Finset.univ.erase v0 : Finset (Fin (b * s))) ⊆
        shieldCore (modularCycleGraph b s) (fun _ => 1) {v0} {vLast} := by
      apply subset_shieldCore_of_closed
      · simp
      · intro w hw hwS
        have hw_ne_last : w ≠ vLast := by simpa using hwS
        let c := w.val / s
        let r := w.val % s
        have hc : c < b := Nat.div_lt_of_lt_mul (by linarith [w.isLt])
        have hr : r < s := Nat.mod_lt _ (by omega)
        let r' := (r + 1) % s
        have hr' : r' < s := Nat.mod_lt _ (by omega)
        let nxt : Fin (b * s) := ⟨c * s + r', by nlinarith⟩
        have hnxt_div : nxt.val / s = c := by
          dsimp [nxt]
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr', Nat.zero_add]
        have hnxt_mod : nxt.val % s = r' := by
          dsimp [nxt]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
        have hnxt_ne0 : nxt ≠ v0 := by
          intro h
          have hval := congrArg Fin.val h
          dsimp [nxt, v0] at hval
          have hc0 : c = 0 := by nlinarith
          have hr'0 : r' = 0 := by nlinarith
          have hr_eq : r = s - 1 := by
            dsimp [r'] at hr'0
            by_cases hlt : r + 1 < s
            · rw [Nat.mod_eq_of_lt hlt] at hr'0; omega
            · omega
          have hw_eq : w.val = s - 1 := by
            have hd := Nat.div_add_mod w.val s
            dsimp [c, r] at hc0 hr_eq
            simpa [hc0, hr_eq] using hd.symm
          exact hw_ne_last (Fin.ext hw_eq)
        have hmem : nxt ∈ (modularCycleGraph b s).outNeighbors w ∩ Finset.univ.erase v0 := by
          simp only [Finset.mem_inter, DirGraph.mem_outNeighbors, modularCycleGraph,
            decide_eq_true_eq, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨⟨hnxt_div.symm, hnxt_mod⟩, hnxt_ne0⟩
        exact Finset.card_pos.mpr ⟨nxt, hmem⟩
    intro u hu
    by_contra hu0
    have hu_in : u ∈ Finset.univ.erase v0 :=
      Finset.mem_erase.mpr ⟨by simpa using hu0, Finset.mem_univ u⟩
    exact (Finset.mem_sdiff.mp (hT hu_in)).2 hu
  · exact subset_shieldCollapse _ _ {v0} {vLast}

/-- On `N` vertices with `1 ≤ t ≤ N`, the first `t` form a directed cycle (a self-loop at `t = 1`).
    Every other vertex is isolated. This definition specifies dependencies only. -/
def partialTransparencyGraph (N t : Nat) : DirGraph N where
  adj i j := decide (i.val < t ∧ j.val < t ∧ j.val = (i.val + 1) % t)

/-- The transparent subset `O = {i : Fin N | i.val < t}`. -/
def transparentSet (N t : Nat) : Finset (Fin N) :=
  Finset.univ.filter (fun i => i.val < t)

theorem card_transparentSet {N t : Nat} (ht : t ≤ N) :
    (transparentSet N t).card = t := by
  let f : Fin t → Fin N := fun k => ⟨k.val, lt_of_lt_of_le k.isLt ht⟩
  have hf_inj : Function.Injective f := fun x y h =>
    Fin.ext (congrArg (fun i : Fin N => i.val) h)
  have himg : Finset.univ.image f = transparentSet N t := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, transparentSet, Finset.mem_filter]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ k.isLt, fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

theorem partialTransparency_outNeighbors_O {N t : Nat} (ht1 : 1 ≤ t) (htN : t ≤ N)
    {i : Fin N} (hi : i.val < t) :
    (partialTransparencyGraph N t).outNeighbors i =
      {⟨(i.val + 1) % t, lt_of_lt_of_le (Nat.mod_lt _ ht1) htN⟩} := by
  ext j
  simp only [DirGraph.mem_outNeighbors, partialTransparencyGraph, decide_eq_true_eq,
    Finset.mem_singleton, Fin.ext_iff]
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro h; exact ⟨hi, h ▸ Nat.mod_lt _ ht1, h⟩

/-- Each vertex of the designated cycle has at least one out-neighbor within that cycle. -/
theorem partialTransparency_O_is_core {N t : Nat} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    ∀ w ∈ transparentSet N t,
      1 ≤ ((partialTransparencyGraph N t).outNeighbors w ∩ transparentSet N t).card := by
  intro w hw
  have hwt : w.val < t := (Finset.mem_filter.mp hw).2
  let nxt : Fin N := ⟨(w.val + 1) % t, lt_of_lt_of_le (Nat.mod_lt _ ht1) htN⟩
  have hmem : nxt ∈ (partialTransparencyGraph N t).outNeighbors w ∩ transparentSet N t := by
    rw [Finset.mem_inter, partialTransparency_outNeighbors_O ht1 htN hwt, Finset.mem_singleton]
    refine ⟨rfl, ?_⟩
    simp only [transparentSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.mod_lt _ ht1
  exact Finset.card_pos.mpr ⟨nxt, hmem⟩

/-- Any initial failure set meeting the designated cycle causes the whole cycle to enter
    the unshielded collapse at quota one on the cycle and zero elsewhere. -/
theorem partialTransparency_O_collapses_of_fault {N t : Nat} (ht1 : 1 ≤ t) (htN : t ≤ N)
    (F : Finset (Fin N)) {v : Fin N} (hvO : v ∈ transparentSet N t) (hvF : v ∈ F) :
    transparentSet N t ⊆
      collapse (partialTransparencyGraph N t) (fun i => if i.val < t then 1 else 0) F := by
  let τ : Fin N → Nat := fun i => if i.val < t then 1 else 0
  have hvt : v.val < t := (Finset.mem_filter.mp hvO).2
  have hback : ∀ d : Nat,
      (⟨(v.val + t - d % t) % t, lt_of_lt_of_le (Nat.mod_lt _ ht1) htN⟩ : Fin N) ∈
        collapse (partialTransparencyGraph N t) τ F := by
    intro d
    induction d with
    | zero =>
      have hv : (⟨(v.val + t - 0 % t) % t, lt_of_lt_of_le (Nat.mod_lt _ ht1) htN⟩ : Fin N) = v := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt hvt]
      rw [hv]
      exact subset_shieldCollapse _ _ F ∅ hvF
    | succ d ih =>
      let u : Fin N := ⟨(v.val + t - (d + 1) % t) % t, lt_of_lt_of_le (Nat.mod_lt _ ht1) htN⟩
      let w : Fin N := ⟨(v.val + t - d % t) % t, lt_of_lt_of_le (Nat.mod_lt _ ht1) htN⟩
      have hut : u.val < t := Nat.mod_lt _ ht1
      have hsucc : (u.val + 1) % t = w.val := by
        dsimp [u, w]
        have h1 : (d + 1) % t = (d % t + 1) % t := by rw [Nat.add_mod]; simp
        have hd_lt : d % t < t := Nat.mod_lt d ht1
        by_cases hwrap : d % t + 1 = t
        · rw [h1, hwrap, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hvt]
          have hsub : v.val + t - d % t = v.val + 1 := by omega
          rw [hsub]
        · have hlt : d % t + 1 < t := by omega
          rw [h1, Nat.mod_eq_of_lt hlt]
          have hsub1 : v.val + t - (d % t + 1) + 1 = v.val + t - d % t := by omega
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsub1]
      have hw_out : (partialTransparencyGraph N t).outNeighbors u = {w} := by
        rw [partialTransparency_outNeighbors_O ht1 htN hut]
        congr 1; exact Fin.ext hsucc
      have hfix := shieldCollapse_fixed (partialTransparencyGraph N t) τ F ∅
      rw [collapse, ← hfix]
      simp only [shieldCollapseStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        Finset.notMem_empty, not_false_eq_true, true_and]
      right
      rw [hw_out]
      have hempty : ({w} : Finset (Fin N)) \ shieldCollapse (partialTransparencyGraph N t) τ F ∅ = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
        exact ih
      rw [hempty, Finset.card_empty]
      have hmod_lt : (v.val + t - (d + 1) % t) % t < t := Nat.mod_lt _ ht1
      simp [τ, hmod_lt]
  intro u huO
  have hut : u.val < t := (Finset.mem_filter.mp huO).2
  let d := (v.val + t - u.val) % t
  have hmem := hback d
  have hu_eq : (⟨(v.val + t - d % t) % t, lt_of_lt_of_le (Nat.mod_lt _ ht1) htN⟩ : Fin N) = u := by
    apply Fin.ext
    dsimp [d]
    rw [Nat.mod_mod]
    by_cases hle : u.val ≤ v.val
    · have h1 : (v.val + t - u.val) % t = v.val - u.val := by
        have : v.val + t - u.val = (v.val - u.val) + t := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : v.val + t - (v.val - u.val) = u.val + t := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hut]
    · have h1 : (v.val + t - u.val) % t = v.val + t - u.val := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : v.val + t - (v.val + t - u.val) = u.val := by omega
      rw [this, Nat.mod_eq_of_lt hut]
  rwa [hu_eq] at hmem

end Topologies

end OSGT
