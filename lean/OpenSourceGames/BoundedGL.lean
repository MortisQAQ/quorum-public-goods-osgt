import OpenSourceGames.Asymptotics

/-!
# OpenSourceGames.BoundedGL — Abstract Bounded-GL & L-Cycle Bounded Löb (Theorem 0)

This module directly adopts the `BoundedGL` interface (five data fields and ten rule fields) and `SizeExact` mixin
from Duclaux, Formenti, Cobben, Zhang, Schölkopf & Jin (2026),
`ColombanD/open-source-game-theory` (`engine/PrisonersDilemma/Base/BoundedGL.lean`),
and extends it in two directions:

1. **Theorem 0 (`BoundedGL.chain_step`, `BoundedGL.chain_compose`, `BoundedGL.cycle_pblt`)**:
   Generalizes their 2-agent `mutual_loeb` to an **arbitrary directed cycle of length `L ≥ 1`**
   purely inside the unmodified `BoundedGL` interface, with linear-in-`L` budget
   degradation and linear-in-`L` transcript growth.
2. **`BoundedGLConj`**: Extends `BoundedGL` with bounded propositional conjunction and
   disjunction (`top`, `bot`, `and`, `or`) to support conjunctive/quorum multi-agent
   Löb bootstrapping on arbitrary directed transparency graphs.
-/

namespace OSGT

/-- Abstract Bounded-GL interface from Duclaux et al. (2026), `Base/BoundedGL.lean`. -/
structure BoundedGL (Sent : Type) where
  imp : Sent → Sent → Sent
  box : Nat → Sent → Sent
  diag : Nat → Sent → Sent
  size : Sent → Nat
  Proves : Nat → Sent → Prop
  mono : ∀ {k₁ : Nat} {φ : Sent}, Proves k₁ φ → ∀ {k₂ : Nat}, k₁ ≤ k₂ → Proves k₂ φ
  mp : ∀ {k : Nat} (m₁ m₂ : Nat) (φ α : Sent),
    Proves m₁ (imp φ α) → Proves m₂ φ → m₁ + m₂ + size α ≤ k → Proves k α
  implTrans : ∀ {k : Nat} (φ ψ χ : Sent) (a b : Nat),
    Proves a (imp φ ψ) → Proves b (imp ψ χ) → a + b + size (imp φ χ) ≤ k →
    Proves k (imp φ χ)
  impS2 : ∀ (φ ψ χ : Sent) (m₁ m₂ K : Nat),
    Proves m₁ (imp φ (imp ψ χ)) → Proves m₂ (imp φ ψ) → m₁ + m₂ + size (imp φ χ) ≤ K →
    Proves K (imp φ χ)
  boxIntro : ∀ (kIn K : Nat) (φ : Sent),
    Proves kIn φ → kIn + size (box kIn φ) ≤ K → Proves K (box kIn φ)
  axKf : ∀ (a b c K : Nat) (φ α : Sent),
    a + b + size α ≤ c →
    size (imp (box a (imp φ α)) (imp (box b φ) (box c α))) ≤ K →
    Proves K (imp (box a (imp φ α)) (imp (box b φ) (box c α)))
  box4 : ∀ (a b K : Nat) (φ : Sent),
    a + size (box a φ) ≤ b →
    size (imp (box a φ) (box b (box a φ))) ≤ K →
    Proves K (imp (box a φ) (box b (box a φ)))
  boxMono : ∀ (a b K : Nat) (φ : Sent),
    a ≤ b → size (imp (box a φ) (box b φ)) ≤ K → Proves K (imp (box a φ) (box b φ))
  diagF : ∀ (pm fb g K : Nat) (tgt : Sent),
    Proves pm (imp (box fb tgt) tgt) →
    pm + size (imp (diag g tgt) (imp (box g (diag g tgt)) tgt)) ≤ K →
    Proves K (imp (diag g tgt) (imp (box g (diag g tgt)) tgt))
  diagB : ∀ (pm fb g K : Nat) (tgt : Sent),
    Proves pm (imp (box fb tgt) tgt) →
    pm + size (imp (imp (box g (diag g tgt)) tgt) (diag g tgt)) ≤ K →
    Proves K (imp (imp (box g (diag g tgt)) tgt) (diag g tgt))

/-- Exact syntactic size equations for `imp`, `box`, and `diag` (Duclaux et al., 2026). -/
structure BoundedGL.SizeExact {Sent : Type} (B : BoundedGL Sent) : Prop where
  size_imp : ∀ φ ψ, B.size (B.imp φ ψ) = B.size φ + B.size ψ + 1
  size_box : ∀ k φ, B.size (B.box k φ) = numCost k + B.size φ + 1
  size_diag : ∀ g φ, B.size (B.diag g φ) = numCost g + B.size φ + 1

namespace BoundedGL

variable {Sent : Type} (B : BoundedGL Sent)

/-- Generalized chain-composition step (extends `mutual_loeb` from `D = A` to arbitrary `D`).
    From `□_{k₁} A → C` and `□_{k₂} C → D`, derive `□_{fb} A → D` at lowered subscript `fb`. -/
theorem chain_step (A C D : Sent) (k₁ k₂ fb n m c p₁ p₂ : Nat)
    (d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ K : Nat)
    (leg1 : B.Proves p₁ (B.imp (B.box k₁ A) C))
    (leg2 : B.Proves p₂ (B.imp (B.box k₂ C) D))
    (H1 : fb ≤ k₁)
    (H2 : B.size (B.imp (B.box fb A) (B.box k₁ A)) ≤ d₁)
    (H3 : d₁ + p₁ + B.size (B.imp (B.box fb A) C) ≤ d₂)
    (H4 : d₂ ≤ n)
    (H5 : n + B.size (B.box n (B.imp (B.box fb A) C)) ≤ d₃)
    (H6 : n + m + B.size C ≤ c)
    (H7 : B.size (B.imp (B.box n (B.imp (B.box fb A) C))
            (B.imp (B.box m (B.box fb A)) (B.box c C))) ≤ d₄)
    (H8 : d₄ + d₃ + B.size (B.imp (B.box m (B.box fb A)) (B.box c C)) ≤ d₅)
    (H9 : fb + B.size (B.box fb A) ≤ m)
    (H10 : B.size (B.imp (B.box fb A) (B.box m (B.box fb A))) ≤ d₆)
    (H11 : d₆ + d₅ + B.size (B.imp (B.box fb A) (B.box c C)) ≤ d₇)
    (H12 : c ≤ k₂)
    (H13 : B.size (B.imp (B.box c C) (B.box k₂ C)) ≤ d₈)
    (H14 : d₇ + d₈ + B.size (B.imp (B.box fb A) (B.box k₂ C)) ≤ d₉)
    (H15 : d₉ + p₂ + B.size (B.imp (B.box fb A) D) ≤ K) :
    B.Proves K (B.imp (B.box fb A) D) := by
  have s1 : B.Proves d₁ (B.imp (B.box fb A) (B.box k₁ A)) := B.boxMono fb k₁ d₁ A H1 H2
  have s2 : B.Proves d₂ (B.imp (B.box fb A) C) :=
    B.implTrans _ _ _ d₁ p₁ s1 leg1 H3
  have s3 : B.Proves d₃ (B.box n (B.imp (B.box fb A) C)) :=
    B.boxIntro n d₃ _ (B.mono s2 H4) H5
  have s4 : B.Proves d₄ (B.imp (B.box n (B.imp (B.box fb A) C))
      (B.imp (B.box m (B.box fb A)) (B.box c C))) :=
    B.axKf n m c d₄ (B.box fb A) C H6 H7
  have s5 : B.Proves d₅ (B.imp (B.box m (B.box fb A)) (B.box c C)) :=
    B.mp d₄ d₃ _ _ s4 s3 H8
  have s6 : B.Proves d₆ (B.imp (B.box fb A) (B.box m (B.box fb A))) :=
    B.box4 fb m d₆ A H9 H10
  have s7 : B.Proves d₇ (B.imp (B.box fb A) (B.box c C)) :=
    B.implTrans _ _ _ d₆ d₅ s6 s5 H11
  have s8 : B.Proves d₈ (B.imp (B.box c C) (B.box k₂ C)) := B.boxMono c k₂ d₈ C H12 H13
  have s9 : B.Proves d₉ (B.imp (B.box fb A) (B.box k₂ C)) :=
    B.implTrans _ _ _ d₇ d₈ s7 s8 H14
  exact B.implTrans _ _ _ d₉ p₂ s9 leg2 H15

/-- 2-agent mutual bounded Löb premise (Duclaux et al., 2026) as the `D = A` instance of `chain_step`. -/
theorem mutual_loeb (A C : Sent) (kP kD fb n m c pA pB : Nat)
    (d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ K : Nat)
    (legPD : B.Proves pA (B.imp (B.box kP A) C))
    (legDP : B.Proves pB (B.imp (B.box kD C) A))
    (H1 : fb ≤ kP)
    (H2 : B.size (B.imp (B.box fb A) (B.box kP A)) ≤ d₁)
    (H3 : d₁ + pA + B.size (B.imp (B.box fb A) C) ≤ d₂)
    (H4 : d₂ ≤ n)
    (H5 : n + B.size (B.box n (B.imp (B.box fb A) C)) ≤ d₃)
    (H6 : n + m + B.size C ≤ c)
    (H7 : B.size (B.imp (B.box n (B.imp (B.box fb A) C))
            (B.imp (B.box m (B.box fb A)) (B.box c C))) ≤ d₄)
    (H8 : d₄ + d₃ + B.size (B.imp (B.box m (B.box fb A)) (B.box c C)) ≤ d₅)
    (H9 : fb + B.size (B.box fb A) ≤ m)
    (H10 : B.size (B.imp (B.box fb A) (B.box m (B.box fb A))) ≤ d₆)
    (H11 : d₆ + d₅ + B.size (B.imp (B.box fb A) (B.box c C)) ≤ d₇)
    (H12 : c ≤ kD)
    (H13 : B.size (B.imp (B.box c C) (B.box kD C)) ≤ d₈)
    (H14 : d₇ + d₈ + B.size (B.imp (B.box fb A) (B.box kD C)) ≤ d₉)
    (H15 : d₉ + pB + B.size (B.imp (B.box fb A) A) ≤ K) :
    B.Proves K (B.imp (B.box fb A) A) :=
  B.chain_step A C A kP kD fb n m c pA pB d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ K
    legPD legDP H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15

/-- Internalized 14-step bounded Löb derivation (Duclaux et al., 2026). -/
theorem bloeb (φ : Sent) (pm fb g n₁ n₃ n₄ n₅ : Nat)
    (c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ K : Nat)
    (hLoeb : B.Proves pm (B.imp (B.box fb φ) φ))
    (H1 : pm + B.size (B.imp (B.diag g φ) (B.imp (B.box g (B.diag g φ)) φ)) ≤ c₁)
    (H2 : pm + B.size (B.imp (B.imp (B.box g (B.diag g φ)) φ) (B.diag g φ)) ≤ c₂)
    (H3 : c₁ ≤ n₁)
    (H4 : n₁ + B.size (B.box n₁ (B.imp (B.diag g φ) (B.imp (B.box g (B.diag g φ)) φ))) ≤ c₃)
    (H5 : n₁ + g + B.size (B.imp (B.box g (B.diag g φ)) φ) ≤ n₃)
    (H6 : B.size (B.imp (B.box n₁ (B.imp (B.diag g φ) (B.imp (B.box g (B.diag g φ)) φ)))
            (B.imp (B.box g (B.diag g φ)) (B.box n₃ (B.imp (B.box g (B.diag g φ)) φ)))) ≤ c₄)
    (H7 : c₄ + c₃ + B.size (B.imp (B.box g (B.diag g φ))
            (B.box n₃ (B.imp (B.box g (B.diag g φ)) φ))) ≤ c₅)
    (H8 : n₃ + n₄ + B.size φ ≤ n₅)
    (H9 : B.size (B.imp (B.box n₃ (B.imp (B.box g (B.diag g φ)) φ))
            (B.imp (B.box n₄ (B.box g (B.diag g φ))) (B.box n₅ φ))) ≤ c₆)
    (H10 : g + B.size (B.box g (B.diag g φ)) ≤ n₄)
    (H11 : B.size (B.imp (B.box g (B.diag g φ)) (B.box n₄ (B.box g (B.diag g φ)))) ≤ c₇)
    (H12 : c₅ + c₆ + B.size (B.imp (B.box g (B.diag g φ))
            (B.imp (B.box n₄ (B.box g (B.diag g φ))) (B.box n₅ φ))) ≤ c₈)
    (H13 : c₈ + c₇ + B.size (B.imp (B.box g (B.diag g φ)) (B.box n₅ φ)) ≤ c₉)
    (H14 : n₅ ≤ fb)
    (H15 : B.size (B.imp (B.box n₅ φ) (B.box fb φ)) ≤ c₁₀)
    (H16 : c₉ + c₁₀ + B.size (B.imp (B.box g (B.diag g φ)) (B.box fb φ)) ≤ c₁₁)
    (H17 : c₁₁ + pm + B.size (B.imp (B.box g (B.diag g φ)) φ) ≤ c₁₂)
    (H18 : c₂ + c₁₂ + B.size (B.diag g φ) ≤ c₁₃)
    (H19 : c₁₃ ≤ g)
    (H20 : g + B.size (B.box g (B.diag g φ)) ≤ c₁₄)
    (H21 : c₁₂ + c₁₄ + B.size φ ≤ K) :
    B.Proves K φ := by
  have legF := B.diagF pm fb g c₁ φ hLoeb H1
  have legB := B.diagB pm fb g c₂ φ hLoeb H2
  have hnec := B.boxIntro n₁ c₃ _ (B.mono legF H3) H4
  have hK1 := B.axKf n₁ g n₃ c₄ (B.diag g φ) (B.imp (B.box g (B.diag g φ)) φ) H5 H6
  have h2 := B.mp c₄ c₃ _ _ hK1 hnec H7
  have hK2 := B.axKf n₃ n₄ n₅ c₆ (B.box g (B.diag g φ)) φ H8 H9
  have hfour := B.box4 g n₄ c₇ (B.diag g φ) H10 H11
  have h4 := B.implTrans _ _ _ c₅ c₆ h2 hK2 H12
  have h6 := B.impS2 _ _ _ c₈ c₇ c₉ h4 hfour H13
  have hmono := B.boxMono n₅ fb c₁₀ φ H14 H15
  have h6' := B.implTrans _ _ _ c₉ c₁₀ h6 hmono H16
  have hE := B.implTrans _ _ _ c₁₁ pm h6' hLoeb H17
  have hF := B.mp c₂ c₁₂ _ _ legB hE H18
  have hG := B.boxIntro g c₁₄ _ (B.mono hF H19) H20
  exact B.mp c₁₂ c₁₄ _ _ hE hG H21

/-- Budget-carrying Parametric Bounded Löb Theorem (PBLT), adapted from Duclaux et al. (2026). -/
theorem pblt_bounded (hS : B.SizeExact) (φ : Nat → Sent) (f pm : Nat → Nat) (k₁ : Nat)
    (hLoeb : ∀ k, k > k₁ → B.Proves (pm k) (B.imp (B.box (f k) (φ k)) (φ k)))
    (hsz : ∀ k, k > k₁ → 8192 * (pm k + B.size (φ k) + Nat.log2 (f k) + 8) ≤ f k) :
    ∃ k₂, ∀ k, k > k₂ → ∃ m, 2 * m ≤ f k ∧ B.Proves m (φ k) := by
  refine ⟨k₁, fun k hk => ?_⟩
  obtain ⟨W, hW⟩ : ∃ W, W = pm k + B.size (φ k) + Nat.log2 (f k) + 8 := ⟨_, rfl⟩
  have hWk : 8192 * W ≤ f k := hW ▸ hsz k hk
  have hlg : Nat.log2 (1024 * W) ≤ Nat.log2 (f k) := log2_mono (by omega)
  have hl₁ : Nat.log2 (32 * W) ≤ Nat.log2 (f k) := log2_mono (by omega)
  have hl₃ : Nat.log2 (2048 * W) ≤ Nat.log2 (f k) := log2_mono (by omega)
  have hl₅ : Nat.log2 (8192 * W) ≤ Nat.log2 (f k) := log2_mono (by omega)
  refine ⟨4096 * W, by omega, B.bloeb (φ k) (pm k) (f k)
    (1024 * W) (32 * W) (2048 * W) (2048 * W) (8192 * W)
    (16 * W) (16 * W) (64 * W) (32 * W) (128 * W) (32 * W) (16 * W)
    (256 * W) (512 * W) (16 * W) (640 * W) (704 * W) (768 * W) (2048 * W) (4096 * W)
    (hLoeb k hk)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  · (try simp only [numCost, hS.size_imp, hS.size_box, hS.size_diag]); omega

/-! ### Theorem 0: Uniform L-Step Chain Composition & Arbitrary L-Cycle Bounded Löb -/

/-- One uniform composition step with explicit linear budget/transcript bounds.
    Given a fresh leg `□_k A → C` (transcript `≤ M`) and an accumulated leg `□_{fb₂} C → D`
    (transcript `≤ P`), produce `□_{fb₁} A → D` with `fb₁ + 18*M ≤ fb₂` and transcript `≤ P + 84*M`. -/
theorem chain_step_uniform (hS : B.SizeExact) (A C D : Sent) (k fb₁ fb₂ P M : Nat)
    (leg1 : B.Proves M (B.imp (B.box k A) C))
    (leg2 : B.Proves P (B.imp (B.box fb₂ C) D))
    (hM_pos : 4 ≤ M)
    (hA : B.size A ≤ M) (hC : B.size C ≤ M) (hD : B.size D ≤ M)
    (hlog : Nat.log2 k + 1 ≤ M)
    (hfb₂_le : fb₂ ≤ k)
    (hstep : fb₁ + 18 * M ≤ fb₂)
    (h18M : 18 * M ≤ k) :
    B.Proves (P + 84 * M) (B.imp (B.box fb₁ A) D) := by
  have hfb₁_le : fb₁ ≤ k := by omega
  have hlg_fb₁ : Nat.log2 fb₁ ≤ Nat.log2 k := log2_mono hfb₁_le
  have hlg_fb₂ : Nat.log2 fb₂ ≤ Nat.log2 k := log2_mono hfb₂_le
  have hlg_n : Nat.log2 (10 * M) ≤ Nat.log2 k := log2_mono (by omega)
  have hlg_m : Nat.log2 (fb₁ + 3 * M) ≤ Nat.log2 k := log2_mono (by omega)
  have hlg_c : Nat.log2 (fb₁ + 15 * M) ≤ Nat.log2 k := log2_mono (by omega)
  exact B.chain_step A C D k fb₂ fb₁
    (10 * M) (fb₁ + 3 * M) (fb₁ + 15 * M) M P
    (5 * M) (10 * M) (18 * M) (18 * M) (44 * M) (8 * M) (60 * M) (8 * M) (76 * M) (P + 84 * M)
    leg1 leg2
    (by omega)
    (by simp only [numCost, hS.size_imp, hS.size_box]; omega)
    (by simp only [numCost, hS.size_imp, hS.size_box]; omega)
    (by omega)
    (by simp only [numCost, hS.size_imp, hS.size_box]; omega)
    (by omega)
    (by simp only [numCost, hS.size_imp, hS.size_box]; omega)
    (by simp only [numCost, hS.size_imp, hS.size_box]; omega)
    (by simp only [numCost, hS.size_box]; omega)
    (by simp only [numCost, hS.size_imp, hS.size_box]; omega)
    (by simp only [numCost, hS.size_imp, hS.size_box]; omega)
    (by omega)
    (by simp only [numCost, hS.size_imp, hS.size_box]; omega)
    (by simp only [numCost, hS.size_imp, hS.size_box]; omega)
    (by simp only [numCost, hS.size_imp, hS.size_box]; omega)

/-- Inductive composition of `t + 1` uniform modal legs along a chain `seq 0, seq 1, ..., seq (t + 1)`:
    from `∀ j ≤ t, Proves M (□_k (seq (j+1)) → seq j)`, derive a single composed leg
    `Proves ((84*t + 1)*M) (□_{k - 18*t*M} (seq (t+1)) → seq 0)`. -/
theorem chain_compose (hS : B.SizeExact) (seq : Nat → Sent) (t k M : Nat)
    (hlegs : ∀ j, j ≤ t → B.Proves M (B.imp (B.box k (seq (j + 1))) (seq j)))
    (hsz : ∀ j, j ≤ t + 1 → B.size (seq j) ≤ M)
    (hM_pos : 4 ≤ M)
    (hlog : Nat.log2 k + 1 ≤ M)
    (hheadroom : 18 * (t + 1) * M ≤ k) :
    B.Proves ((84 * t + 1) * M) (B.imp (B.box (k - 18 * t * M) (seq (t + 1))) (seq 0)) := by
  induction t with
  | zero =>
    simpa using hlegs 0 (Nat.le_refl 0)
  | succ t ih =>
    have hhead_t : 18 * (t + 1) * M ≤ k := by nlinarith
    have hprev := ih
      (fun j hj => hlegs j (by omega))
      (fun j hj => hsz j (by omega))
      hhead_t
    have hnext := hlegs (t + 1) (Nat.le_refl _)
    have h18M : 18 * M ≤ k := by nlinarith
    have hstep : k - 18 * (t + 1) * M + 18 * M ≤ k - 18 * t * M := by
      have : 18 * (t + 1) * M = 18 * t * M + 18 * M := by ring
      omega
    have hres := B.chain_step_uniform hS (seq (t + 2)) (seq (t + 1)) (seq 0)
      k (k - 18 * (t + 1) * M) (k - 18 * t * M) ((84 * t + 1) * M) M
      hnext hprev hM_pos (hsz (t + 2) (by omega)) (hsz (t + 1) (by omega)) (hsz 0 (by omega))
      hlog (Nat.sub_le _ _) hstep h18M
    have hEq : (84 * t + 1) * M + 84 * M = (84 * (t + 1) + 1) * M := by ring
    rwa [hEq] at hres

/-- **Theorem 0 (Arbitrary `L`-Cycle Parametric Bounded Löb Theorem)**:
    On the unmodified `BoundedGL` interface (plus `SizeExact`), ANY directed cycle
    of `L ≥ 1` bounded-modal agents with `O(log₂ k)`-sized sentences and transparency legs
    `□_k A_{(i+1) mod L} → A_i` simultaneously proves EVERY proposition `A_i` within budget
    `≤ k / 2` for all sufficiently large `k`. -/
theorem cycle_pblt (hS : B.SizeExact) (L : Nat) (hL : 0 < L)
    (A : Nat → Fin L → Sent) (C₀ D₀ : Nat)
    (hsz : ∀ k (i : Fin L), B.size (A k i) ≤ C₀ * Nat.log2 k + D₀)
    (hlegs : ∀ k (i : Fin L),
      B.Proves (C₀ * Nat.log2 k + D₀)
        (B.imp (B.box k (A k ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩)) (A k i))) :
    ∃ K₀, ∀ k ≥ K₀, ∀ i : Fin L, ∃ m, 2 * m ≤ k ∧ B.Proves m (A k i) := by
  let C := C₀ + 1
  let D := D₀ + 4
  let Coef := 8192 * (84 * L + 3) + 32 * (L + 1)
  obtain ⟨K₁, hK₁⟩ := linear_log2_add_le (Coef * C + 8192) (Coef * D + 65536)
  refine ⟨max K₁ 16, fun k hk i => ?_⟩
  have hk_K1 : k ≥ K₁ := le_trans (le_max_left _ _) hk
  have hmaster : (Coef * C + 8192) * Nat.log2 k + (Coef * D + 65536) ≤ k := hK₁ k hk_K1
  let seq : Nat → Sent := fun j => A k ⟨(i.val + j) % L, Nat.mod_lt _ hL⟩
  let M := C * Nat.log2 k + D
  have hCM : Coef * M + 8192 * Nat.log2 k + 65536 ≤ k := by
    have heq : Coef * M + 8192 * Nat.log2 k + 65536 =
        (Coef * C + 8192) * Nat.log2 k + (Coef * D + 65536) := by
      dsimp [M]; ring
    omega
  have hM_ge : C₀ * Nat.log2 k + D₀ ≤ M := by dsimp [M, C, D]; nlinarith
  have hM_pos : 4 ≤ M := by dsimp [M, C, D]; omega
  have hlog : Nat.log2 k + 1 ≤ M := by dsimp [M, C, D]; nlinarith
  have hhead : 18 * L * M ≤ k := by
    have hc : 18 * L ≤ Coef := by dsimp [Coef]; omega
    have hmul : 18 * L * M ≤ Coef * M := Nat.mul_le_mul_right M hc
    omega
  have hseq_legs : ∀ j, j ≤ L - 1 → B.Proves M (B.imp (B.box k (seq (j + 1))) (seq j)) := by
    intro j _
    let idx : Fin L := ⟨(i.val + j) % L, Nat.mod_lt _ hL⟩
    have hmod : ((i.val + j) % L + 1) % L = (i.val + (j + 1)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hleg := hlegs k idx
    have hAeq : A k ⟨(idx.val + 1) % L, Nat.mod_lt _ hL⟩ = seq (j + 1) := by
      dsimp [seq, idx]; congr 1; apply Fin.ext; exact hmod
    rw [hAeq] at hleg
    exact B.mono hleg hM_ge
  have hseq_sz : ∀ j, j ≤ (L - 1) + 1 → B.size (seq j) ≤ M := fun j _ =>
    le_trans (hsz k _) hM_ge
  have hcomp := B.chain_compose hS seq (L - 1) k M hseq_legs hseq_sz hM_pos hlog
    (by rwa [Nat.sub_add_cancel hL])
  have hwrap : seq ((L - 1) + 1) = A k i := by
    rw [Nat.sub_add_cancel hL]
    dsimp [seq]
    congr 1; apply Fin.ext
    change (i.val + L) % L = i.val
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hzero : seq 0 = A k i := by
    dsimp [seq]
    congr 1; apply Fin.ext
    change (i.val + 0) % L = i.val
    simp [Nat.mod_eq_of_lt i.isLt]
  rw [hwrap, hzero] at hcomp
  let fb := k - 18 * (L - 1) * M
  let pm := (84 * (L - 1) + 1) * M
  let W := pm + B.size (A k i) + Nat.log2 fb + 8
  have hfb_le : fb ≤ k := Nat.sub_le _ _
  have hlog_fb : Nat.log2 fb ≤ Nat.log2 k := log2_mono hfb_le
  have hAi_le : B.size (A k i) ≤ M := le_trans (hsz k i) hM_ge
  have hWk : 8192 * W ≤ fb := by
    have hL1 : L - 1 ≤ L := Nat.sub_le L 1
    have hpm_le : pm ≤ (84 * L + 1) * M :=
      Nat.mul_le_mul_right M (by omega)
    have hpm_add : (84 * L + 1) * M + M = (84 * L + 2) * M := by ring
    have hW_le : W ≤ (84 * L + 2) * M + Nat.log2 k + 8 := by
      dsimp [W]; omega
    have h18_le : 18 * (L - 1) * M ≤ 18 * L * M :=
      Nat.mul_le_mul_right M (by omega)
    have hcoef_le : 8192 * (84 * L + 2) + 18 * L ≤ Coef := by dsimp [Coef]; omega
    have hmul_le : (8192 * (84 * L + 2) + 18 * L) * M ≤ Coef * M :=
      Nat.mul_le_mul_right M hcoef_le
    have hdist : 8192 * ((84 * L + 2) * M + Nat.log2 k + 8) + 18 * L * M =
        (8192 * (84 * L + 2) + 18 * L) * M + 8192 * Nat.log2 k + 65536 := by ring
    dsimp [fb]; omega
  have hlg : Nat.log2 (1024 * W) ≤ Nat.log2 fb := log2_mono (by omega)
  have hl₁ : Nat.log2 (32 * W) ≤ Nat.log2 fb := log2_mono (by omega)
  have hl₃ : Nat.log2 (2048 * W) ≤ Nat.log2 fb := log2_mono (by omega)
  have hl₅ : Nat.log2 (8192 * W) ≤ Nat.log2 fb := log2_mono (by omega)
  refine ⟨4096 * W, by omega, B.bloeb (A k i) pm fb
    (1024 * W) (32 * W) (2048 * W) (2048 * W) (8192 * W)
    (16 * W) (16 * W) (64 * W) (32 * W) (128 * W) (32 * W) (16 * W)
    (256 * W) (512 * W) (16 * W) (640 * W) (704 * W) (768 * W) (2048 * W) (4096 * W)
    hcomp
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  · (try simp only [numCost, hS.size_imp, hS.size_box, hS.size_diag]); omega

end BoundedGL

/-- **Conjunctive-Disjunctive Bounded GL (`BoundedGLConj`)**:
    Extends Duclaux et al.'s `BoundedGL` with transcript-costed propositional conjunction
    and disjunction, enabling multi-agent quorum/conjunctive bounded-Löb fixed points
    on arbitrary directed transparency graphs. -/
structure BoundedGLConj (Sent : Type) extends BoundedGL Sent where
  top : Sent
  bot : Sent
  and : Sent → Sent → Sent
  or : Sent → Sent → Sent
  topIntro : ∀ {k : Nat}, size top ≤ k → Proves k top
  implTop : ∀ {k : Nat} (φ : Sent), size (imp φ top) ≤ k → Proves k (imp φ top)
  andIntroImp : ∀ {k : Nat} (χ φ ψ : Sent) (m₁ m₂ : Nat),
    Proves m₁ (imp χ φ) → Proves m₂ (imp χ ψ) →
    m₁ + m₂ + size (imp χ (and φ ψ)) ≤ k →
    Proves k (imp χ (and φ ψ))
  andLeft : ∀ {k : Nat} (φ ψ : Sent), size (imp (and φ ψ) φ) ≤ k → Proves k (imp (and φ ψ) φ)
  andRight : ∀ {k : Nat} (φ ψ : Sent), size (imp (and φ ψ) ψ) ≤ k → Proves k (imp (and φ ψ) ψ)
  orLeft : ∀ {k : Nat} (φ ψ : Sent), size (imp φ (or φ ψ)) ≤ k → Proves k (imp φ (or φ ψ))
  orRight : ∀ {k : Nat} (φ ψ : Sent), size (imp ψ (or φ ψ)) ≤ k → Proves k (imp ψ (or φ ψ))

end OSGT
