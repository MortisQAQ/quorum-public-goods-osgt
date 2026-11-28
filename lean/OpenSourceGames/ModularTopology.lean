import OpenSourceGames.Equilibria

/-! Fault propagation and coalition payoffs on disjoint directed cycles. -/
namespace OSGT

variable {b s : ℕ}

private def blockIndex (i : Fin (b*s)) : Fin b :=
  ⟨i.val / s, Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm s b] using i.isLt)⟩

private def blockPosition (hs : 0 < s) (i : Fin (b*s)) : Fin s :=
  ⟨i.val % s, Nat.mod_lt _ hs⟩

private def blockVertex (c : Fin b) (x : Fin s) : Fin (b*s) :=
  ⟨s*c.val + x.val, by
    have h := Nat.mul_le_mul_left s (Nat.succ_le_of_lt c.isLt)
    nlinarith only [h,x.isLt]⟩

private def nextPosition (hs : 0 < s) (x : Fin s) : Fin s :=
  ⟨(x.val + 1) % s, Nat.mod_lt _ hs⟩

private theorem blockVertex_div (hs : 0 < s) (c : Fin b) (x : Fin s) :
    (blockVertex c x).val / s = c.val := by
  change (s*c.val + x.val)/s = c.val
  rw [Nat.mul_comm s, Nat.add_comm, Nat.add_mul_div_right _ _ hs,
    Nat.div_eq_of_lt x.isLt, Nat.zero_add]

private theorem blockVertex_mod (c : Fin b) (x : Fin s) :
    (blockVertex c x).val % s = x.val := by
  change (s*c.val + x.val)%s = x.val
  rw [Nat.mul_comm s, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]

private theorem blockVertex_coords (hs : 0 < s) (i : Fin (b*s)) :
    blockVertex (blockIndex i) (blockPosition hs i) = i :=
  Fin.ext (Nat.div_add_mod i.val s)

private theorem outNeighbors_block (hs : 0 < s) (c : Fin b) (x : Fin s) :
    (modularCycleGraph b s).outNeighbors (blockVertex c x) =
      {blockVertex c (nextPosition hs x)} := by
  ext j
  simp only [DirGraph.mem_outNeighbors, modularCycleGraph, decide_eq_true_eq,
    Finset.mem_singleton, blockVertex_div hs, blockVertex_mod]
  constructor
  · rintro ⟨hd, hm⟩
    apply Fin.ext
    change j.val = s*c.val + (x.val + 1)%s
    rw [hd, ← hm, Nat.div_add_mod]
  · rintro rfl
    exact ⟨(blockVertex_div hs _ _).symm, blockVertex_mod _ _⟩

theorem modularCycleGraph_outDegree (hs : 0 < s) (i : Fin (b*s)) :
    ((modularCycleGraph b s).outNeighbors i).card = 1 := by
  have h := outNeighbors_block hs (blockIndex i) (blockPosition hs i)
  rw [blockVertex_coords] at h
  rw [h, Finset.card_singleton]

/-- Propagate backward around a finite cycle using the canonical cycle collapse theorem. -/
private theorem all_positions_of_backward_closed (hs : 0 < s) (P : Fin s → Prop)
    (z : Fin s) (hz : P z) (hprev : ∀ x, P (nextPosition hs x) → P x) :
    ∀ x, P x := by
  classical
  let T := Finset.univ.filter (fun x => ¬ P x)
  have hcore : T ⊆ shieldCore (cycleGraph s) (fun _ => 1) {z} ∅ := by
    apply subset_shieldCore_of_closed
    · simp [T, hz]
    · intro x hx _
      apply Finset.card_pos.mpr
      refine ⟨nextPosition hs x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · rw [cycleGraph_outNeighbors hs]
        exact Finset.mem_singleton_self _
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun hy => (Finset.mem_filter.mp hx).2 (hprev x hy)⟩
  intro x
  by_contra hx
  have hxt : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  apply (Finset.mem_sdiff.mp (hcore hxt)).2
  change x ∈ collapse (cycleGraph s) (fun _ => 1) {z}
  rw [cycleGraph_collapse_singleton hs]
  exact Finset.mem_univ _

theorem modularCycleGraph_collapse_singleton (hs : 0 < s) (v : Fin (b*s)) :
    collapse (modularCycleGraph b s) (fun _ => 1) {v} = clusterOf b s (v.val / s) := by
  let G := modularCycleGraph b s
  let L := collapse G (fun _ => 1) {v}
  let T := Finset.univ \ clusterOf b s (v.val/s)
  apply Finset.Subset.antisymm
  · have hcore : T ⊆ shieldCore G (fun _ => 1) {v} ∅ := by
      apply subset_shieldCore_of_closed
      · simp [T, clusterOf]
      · intro w hw _
        have hd : w.val/s ≠ v.val/s := by simpa [T, clusterOf] using hw
        let y := blockVertex (blockIndex w) (nextPosition hs (blockPosition hs w))
        have hout := outNeighbors_block hs (blockIndex w) (blockPosition hs w)
        rw [blockVertex_coords] at hout
        apply Finset.card_pos.mpr
        refine ⟨y, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · rw [show G.outNeighbors w = {y} from hout]
          exact Finset.mem_singleton_self _
        · simpa [T, y, clusterOf, blockVertex_div hs, blockIndex] using hd
    intro u hu
    by_contra hcl
    have hut : u ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hcl⟩
    exact (Finset.mem_sdiff.mp (hcore hut)).2 hu
  · let c := blockIndex v
    have hseed : blockVertex c (blockPosition hs v) ∈ L := by
      rw [show blockVertex c (blockPosition hs v) = v from blockVertex_coords hs v]
      exact subset_shieldCollapse G _ {v} ∅ (Finset.mem_singleton_self _)
    have hprev (x : Fin s) (hx : blockVertex c (nextPosition hs x) ∈ L) :
        blockVertex c x ∈ L := by
      by_contra hn
      have hcore : blockVertex c x ∈ shieldCore G (fun _ => 1) {v} ∅ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
      have hd := shieldCore_outDegree_ge G (fun _ => 1) {v} ∅ hcore (by simp)
      obtain ⟨w,hw⟩ := Finset.card_pos.mp hd
      obtain ⟨hout, hsurv⟩ := Finset.mem_inter.mp hw
      rw [show G.outNeighbors (blockVertex c x) = _ from outNeighbors_block hs c x,
        Finset.mem_singleton] at hout
      exact (Finset.mem_sdiff.mp hsurv).2 (hout ▸ hx)
    have hall := all_positions_of_backward_closed hs (fun x => blockVertex c x ∈ L)
      (blockPosition hs v) hseed hprev
    intro u hu
    have hcu : blockIndex u = c := Fin.ext (Finset.mem_filter.mp hu).2
    have hx := hall (blockPosition hs u)
    rwa [← hcu, blockVertex_coords] at hx

theorem modularCycleGraph_survival (hs : 0 < s) (v : Fin (b*s)) :
    (core (modularCycleGraph b s) (fun _ => 1) {v}).card = b*s - s := by
  have h := card_collapse_add_core (modularCycleGraph b s) (fun _ => 1) {v}
  rw [modularCycleGraph_collapse_singleton hs,
    card_clusterOf (b := b) (s := s) (v.val / s) (blockIndex v).isLt] at h
  omega

/-- Replacing one submitted program with the constant defector realizes exactly
    the graph-predicted action profile whenever the canonical bridge holds. -/
theorem modularCycle_fault_outcome {k : Nat} (hs : 0 < s)
    (H : CanonicalAt (modularCycleGraph b s) (fun _ => 1) k) (v : Fin (b*s)) :
    let X := clusterOf b s (v.val / s)
    EvaluatesTo (updatePlayer (quorumBot (modularCycleGraph b s) (fun _ => 1) k) v defectBot)
      (afterLoss X) ∧ coopCount (afterLoss X) = b*s - s := by
  dsimp only
  let G := modularCycleGraph b s
  let τ : Fin (b*s) → Nat := fun _ => 1
  have hp : updatePlayer (quorumBot G τ k) v defectBot = shieldedProfile G τ k {v} ∅ := by
    funext i
    by_cases hi : i = v <;> simp [updatePlayer, shieldedProfile, hi]
  have hX : shieldCollapse G τ {v} ∅ = clusterOf b s (v.val / s) :=
    modularCycleGraph_collapse_singleton hs v
  constructor
  · change EvaluatesTo (updatePlayer (quorumBot G τ k) v defectBot)
      (afterLoss (clusterOf b s (v.val / s)))
    rw [hp, ← hX]
    exact H {v} ∅ (by simp)
  · have h := coopCount_afterLoss (clusterOf b s (v.val / s))
    rw [card_clusterOf (b := b) (s := s) (v.val / s) (blockIndex v).isLt] at h
    omega

/-- Across every sufficiently large proof budget, the block size determines
    unilateral and strict-coalition deterrence. A two-member cartel can still
    profit from shielding when its public-benefit loss is less than one contribution. -/
theorem modularCycle_program_equilibria (hb : 1 ≤ b) (hs : 2 ≤ s) {r c : ℚ}
    (hr : 0 < r) (hc : 0 < c) :
    ∃ K, ∀ k ≥ K, let π := quorumBot (modularCycleGraph b s) (fun _ => 1) k
      (IsProgramNash (linearPGG (b*s) r c) π (allC (b*s)) ↔ (↑(b*s) : ℚ) ≤ r*s) ∧
      (IsStrictStrongProgramEq (linearPGG (b*s) r c) π (allC (b*s)) ↔ (↑(b*s) : ℚ) ≤ r*s) ∧
      (2*r < (↑(b*s) : ℚ) → ¬ IsTUMStrongProgramEq (linearPGG (b*s) r c) 2 π (allC (b*s))) := by
  let G := modularCycleGraph b s
  let τ : Fin (b*s) → Nat := fun _ => 1
  have hn : 0 < b*s := Nat.mul_pos hb (by omega)
  have hs' : 0 < s := by omega
  have valid : ValidQuorum G τ := fun i => (modularCycleGraph_outDegree hs' i).ge
  obtain ⟨K,hK⟩ := eventually_canonical G τ
  refine ⟨K, fun k hk => ?_⟩
  let v : Fin (b*s) := ⟨0, hn⟩
  have hcrit : LinearDeterrence G τ r ↔ (↑(b*s) : ℚ) ≤ r*s := by
    have hsz (w : Fin (b*s)) : (collapse G τ {w}).card = s := by
      rw [show collapse G τ {w} = _ from modularCycleGraph_collapse_singleton hs' w,
        card_clusterOf (b := b) (s := s) (w.val / s) (blockIndex w).isLt]
    exact ⟨fun h => by simpa only [hsz] using h v, fun h w => by simpa only [hsz] using h⟩
  obtain ⟨hnash,hstrong⟩ := linear_equilibria_iff (hK k hk) valid hn hr hc
  refine ⟨hnash.trans hcrit, hstrong.trans hcrit, ?_⟩
  intro h2 ht
  have test := (linear_tu_iff (hK k hk) valid hn hr hc 2).mp ht
  let w : Fin (b*s) := ⟨s-1, by have := Nat.le_mul_of_pos_left s hb; omega⟩
  have hne : v ≠ w := by
    intro h
    have := congrArg Fin.val h
    dsimp [v,w] at this
    omega
  have hsplit : ({v,w} : Finset _) \ {v} = {w} := by ext i; simp; grind
  have hpair := test {v,w} (by simp) (by simp [hne]) {v} (by simp)
  have hshield : shieldCollapse G τ {v} {w} = {v} := modularCycleGraph_two_player_shield hb hs
  rw [hsplit,hshield] at hpair
  exact (not_le_of_gt h2) (by simpa [hne] using hpair)

end OSGT
