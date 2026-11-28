import OpenSourceGames.Equilibria
import OpenSourceGames.Extremal

/-! In a viable design, tight predecessors are exactly the additional vertices removed in one step after a single failure.
Their number is bounded from below by transferable-utility stability. Equality at the
absolute singleton loss bound forces the whole loopless dependency graph. -/
namespace OSGT

variable {N : ℕ} (G : DirGraph N) (τ : Fin N → ℕ)

def tightPredecessors (v : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun u => u ≠ v ∧ v ∈ G.outNeighbors u ∧ τ u = (G.outNeighbors u).card

@[simp] theorem mem_tightPredecessors {u v : Fin N} :
    u ∈ tightPredecessors G τ v ↔
      u ≠ v ∧ v ∈ G.outNeighbors u ∧ τ u = (G.outNeighbors u).card := by
  simp [tightPredecessors]

theorem tight_predecessor_firewall (hv : ValidQuorum G τ) (v : Fin N) :
    shieldCollapse G τ {v} (tightPredecessors G τ v) = {v} := by
  let T : Finset (Fin N) := Finset.univ.erase v
  have hs : T ⊆ shieldCore G τ {v} (tightPredecessors G τ v) := by
    apply subset_shieldCore_of_closed
    · simp [T]
    · intro u hu hP
      have hne : u ≠ v := (Finset.mem_erase.mp hu).1
      have he : G.outNeighbors u ∩ T = (G.outNeighbors u).erase v := by
        ext x; simp [T]; grind
      rw [he]
      by_cases hedge : v ∈ G.outNeighbors u
      · have heq : τ u ≠ (G.outNeighbors u).card := fun h =>
          hP ((mem_tightPredecessors G τ).mpr ⟨hne,hedge,h⟩)
        rw [Finset.card_erase_of_mem hedge]
        have := hv u
        omega
      · simpa [Finset.erase_eq_of_notMem hedge] using hv u
  apply Finset.Subset.antisymm _ (subset_shieldCollapse G τ {v} _)
  intro u hu
  by_contra h
  have ht : u ∈ T := by simpa [T] using (show u ≠ v by simpa using h)
  exact (Finset.mem_sdiff.mp (hs ht)).2 hu

theorem tight_predecessors_collapse (v : Fin N) :
    tightPredecessors G τ v ⊆ collapse G τ {v} := by
  intro u hu
  obtain ⟨_, hedge, heq⟩ := (mem_tightPredecessors G τ).mp hu
  apply mem_shieldCollapse_of_step1 G τ (by have := v.isLt; omega) (by simp)
  have he : G.outNeighbors u \ {v} = (G.outNeighbors u).erase v := by ext; simp; grind
  rw [he, Finset.card_erase_of_mem hedge, heq]
  have := Finset.card_pos.mpr ⟨v,hedge⟩
  omega

/-- Every vertex needs at least ceil(N/r) - 1 *distinct* tight predecessors under TU stability. -/
theorem tu_minimum_tight_indegree {r : ℚ} (hr : 0 < r) (hv : ValidQuorum G τ)
    (hTU : LinearCartelTest G τ r N) (v : Fin N) :
    ⌈(N : ℚ) / r⌉₊ ≤ (tightPredecessors G τ v).card + 1 := by
  let P := tightPredecessors G τ v
  have hvP : v ∉ P := by simp [P]
  let C := insert v P
  have hvC : ({v} : Finset _) ⊆ C := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have he : C \ {v} = P := by ext x; simp [C]; grind
  have h := hTU C ⟨v,Finset.mem_insert_self _ _⟩ (by simpa using Finset.card_le_univ C) {v} hvC
  have hcard : C.card = P.card+1 := Finset.card_insert_of_notMem hvP
  rw [he, tight_predecessor_firewall G τ hv, hcard] at h
  rw [Nat.ceil_le, div_le_iff₀ hr]
  simpa [P, mul_comm] using h

/-- Directed edge lower bound, counting a mutual pair twice. -/
theorem tu_minimum_edges {r : ℚ} (hr : 0 < r) (hv : ValidQuorum G τ)
    (hTU : LinearCartelTest G τ r N) :
    N * (⌈(N : ℚ) / r⌉₊ - 1) ≤ ∑ u, (G.outNeighbors u).card := by
  classical
  let q := ⌈(N : ℚ) / r⌉₊
  have hcard (v : Fin N) : q-1 ≤ (Finset.univ.filter fun u => v ∈ G.outNeighbors u).card := by
    have hq : q ≤ (tightPredecessors G τ v).card + 1 := tu_minimum_tight_indegree G τ hr hv hTU v
    have hs : tightPredecessors G τ v ⊆ Finset.univ.filter (fun u => v ∈ G.outNeighbors u) := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((mem_tightPredecessors G τ).mp hu).2.1⟩
    have := Finset.card_le_card hs
    omega
  calc
    N * (q-1) = ∑ _ : Fin N, (q-1) := by simp
    _ ≤ ∑ v : Fin N, (Finset.univ.filter fun u => v ∈ G.outNeighbors u).card :=
      Finset.sum_le_sum fun v _ => hcard v
    _ = ∑ v : Fin N, ∑ u : Fin N, if v ∈ G.outNeighbors u then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ u : Fin N, ∑ v : Fin N, if v ∈ G.outNeighbors u then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_filter]
      simp

/-- Under full transferable-utility stability, a loopless design attaining the absolute loss bound
consists of complete bidirected unanimity blocks labelled by their singleton closures. -/
theorem tu_optimal_graph_rigidity {r : ℚ} (hr : 0 < r) (hv : ValidQuorum G τ)
    (hTU : LinearCartelTest G τ r N) (hq : 2 ≤ ⌈(N : ℚ) / r⌉₊)
    (hloop : ∀ u, u ∉ G.outNeighbors u)
    (hbound : SingletonLossAtMost G τ ⌈(N : ℚ) / r⌉₊) :
    (∀ u, τ u = (G.outNeighbors u).card) ∧
    (∀ u v, v ∈ G.outNeighbors u ↔ u ≠ v ∧ collapse G τ {u} = collapse G τ {v}) ∧
    (∀ u, (collapse G τ {u}).card = ⌈(N : ℚ) / r⌉₊) ∧
    ⌈(N : ℚ) / r⌉₊ ∣ N := by
  let q := ⌈(N : ℚ) / r⌉₊
  let A := fun v : Fin N => collapse G τ {v}
  let P := tightPredecessors G τ
  have self (v : Fin N) : v ∈ A v := subset_shieldCollapse G τ {v} ∅ (by simp)
  have hsub (v : Fin N) : insert v (P v) ⊆ A v :=
    Finset.insert_subset (self v) (tight_predecessors_collapse G τ v)
  have hsize (v : Fin N) : (insert v (P v)).card = (P v).card + 1 :=
    Finset.card_insert_of_notMem (by simp [P])
  have heq (v : Fin N) : insert v (P v) = A v := by
    apply Finset.eq_of_subset_of_card_le (hsub v)
    rw [hsize]
    exact (hbound v).trans (tu_minimum_tight_indegree G τ hr hv hTU v)
  have hc (v : Fin N) : (A v).card = q := by
    apply Nat.le_antisymm (hbound v)
    change q ≤ (A v).card
    rw [← heq v, hsize]
    exact tu_minimum_tight_indegree G τ hr hv hTU v
  have member (u v : Fin N) : u ∈ A v ↔ A u = A v := by
    constructor
    · intro h
      apply Finset.eq_of_subset_of_card_le
        (collapse_subset_of_fixed G τ (Finset.singleton_subset_iff.mpr h)
          (shieldCollapse_fixed G τ {v} ∅))
      change (A v).card ≤ (A u).card
      rw [hc, hc]
    · intro h; rw [← h]; exact self u
  have tight (u : Fin N) : τ u = (G.outNeighbors u).card := by
    have hne : (P u).Nonempty := by
      apply Finset.card_pos.mp
      have hx : q ≤ (P u).card + 1 := tu_minimum_tight_indegree G τ hr hv hTU u
      change 2 ≤ q at hq
      omega
    obtain ⟨v,hvP⟩ := hne
    have hvu : v ≠ u := ((mem_tightPredecessors G τ).mp hvP).1
    have hvA := (member v u).mp (hsub u (Finset.mem_insert_of_mem hvP))
    have huA := (member u v).mpr hvA.symm
    rw [← heq] at huA
    have huP := (Finset.mem_insert.mp huA).resolve_left hvu.symm
    exact ((mem_tightPredecessors G τ).mp huP).2.2
  refine ⟨tight, ?_,hc,dvd_of_uniform_singleton_loss G τ hc⟩
  intro u v
  constructor
  · intro edge
    have hn : u ≠ v := fun e => hloop u (e ▸ edge)
    have hup : u ∈ P v := (mem_tightPredecessors G τ).mpr ⟨hn, edge, tight u⟩
    exact ⟨hn,(member u v).mp (hsub v (Finset.mem_insert_of_mem hup))⟩
  · rintro ⟨hn, h⟩
    have hu := (member u v).mpr h
    rw [← heq] at hu
    exact ((mem_tightPredecessors G τ).mp ((Finset.mem_insert.mp hu).resolve_left hn)).2.1

/-- At a sufficient budget the optimizer classification applies directly to program equilibrium. -/
theorem program_optimal_graph_rigidity {r c : ℚ} {k : ℕ} (hr : 0 < r) (hrN : r < N)
    (hc : 0 < c) (hv : ValidQuorum G τ) (H : CanonicalAt G τ k)
    (hTU : IsTUStrongProgramEq (linearPGG N r c) (quorumBot G τ k) (allC N))
    (hloop : ∀ u, u ∉ G.outNeighbors u)
    (hbound : SingletonLossAtMost G τ ⌈(N : ℚ) / r⌉₊) :
    (∀ u, τ u = (G.outNeighbors u).card) ∧
    (∀ u v, v ∈ G.outNeighbors u ↔ u ≠ v ∧ collapse G τ {u} = collapse G τ {v}) ∧
    (∀ u, (collapse G τ {u}).card = ⌈(N : ℚ) / r⌉₊) ∧
    ⌈(N : ℚ) / r⌉₊ ∣ N := by
  have hN : 0 < N := by exact_mod_cast hr.trans hrN
  have hq : 2 ≤ ⌈(N : ℚ) / r⌉₊ := by
    apply (Nat.add_one_le_ceil_iff (n := 1)).mpr
    exact (lt_div_iff₀ hr).mpr (by simpa using hrN)
  exact tu_optimal_graph_rigidity G τ hr hv ((linear_tu_iff H hv hN hr hc N).mp hTU) hq hloop hbound

end OSGT
