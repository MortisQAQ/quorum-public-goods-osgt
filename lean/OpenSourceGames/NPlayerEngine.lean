import OpenSourceGames.BoundedGL
import OpenSourceGames.Payoffs
import OpenSourceGames.TransparencyGraph

/-!
# OpenSourceGames.NPlayerEngine — Concrete N-Player Program Syntax, Transcript-Costed Proof System `NPf`, Soundness & Graph-Local Quorum Bots

Generalizes the 2-player `Prog`/`Pf`/`eval` engine of Duclaux et al. (2026)
(`ColombanD/open-source-game-theory`) to arbitrary `N`-player open-source games:

- `NProg N`: pure agent source code (`const`, `search`, `ite`).
- `NFormula N`: modal/propositional formulas over `N` agents (`plays`, `top`, `bot`,
  `and`, `or`, `impl`, `box`, `diag`).
- `NFormula.size π`: a source-sensitive transcript cost charging `(π j).size` on every
  `.plays j a` atom and `numCost k = log₂ k + 1` on `.box k`/`.diag g`.
- `NPf π k φ` is inductively defined over the public profile with no project axioms.
- `neval`, `nplay`, and `EvaluatesTo` give a deterministic evaluator semantics
  relative to a classical bounded-derivability oracle. Fuel counts syntax depth.
- **`NPf_sound`**: soundness for the specified classical semantics (`NPf π k φ → φ.interp π`).
- `npfBoundedGL` and `npfBoundedGLConj` instantiate this project's copy of the
  bounded-modal engine interface and its conjunctive extension.
- **`quorumBot G τ k i` & `quorumBot_isGraphLocal`**: canonical graph-local quorum bots.
-/

namespace OSGT

open Classical

/-- Ambient modal-propositional logic queried by `N`-player open-source programs. -/
inductive NFormula (N : Nat) : Type where
  | plays : Fin N → Action → NFormula N
  | top   : NFormula N
  | bot   : NFormula N
  | and   : NFormula N → NFormula N → NFormula N
  | or    : NFormula N → NFormula N → NFormula N
  | impl  : NFormula N → NFormula N → NFormula N
  | box   : Nat → NFormula N → NFormula N
  | diag  : Nat → NFormula N → NFormula N

/-- Pure source code of an agent in an `N`-player open-source game. -/
inductive NProg (N : Nat) : Type where
  | const  : Action → NProg N
  | search : Nat → NFormula N → NProg N → NProg N → NProg N
  | ite    : NProg N → Action → NProg N → NProg N → NProg N

/-- A strategy profile assigns a source program to each of the `N` players. -/
abbrev Profile (N : Nat) := Fin N → NProg N

def NFormula.syntaxSize {N : Nat} : NFormula N → Nat
  | .plays _ _ => 1
  | .top       => 1
  | .bot       => 1
  | .and φ ψ   => φ.syntaxSize + ψ.syntaxSize + 1
  | .or φ ψ    => φ.syntaxSize + ψ.syntaxSize + 1
  | .impl φ ψ  => φ.syntaxSize + ψ.syntaxSize + 1
  | .box k φ   => numCost k + φ.syntaxSize + 1
  | .diag g φ  => numCost g + φ.syntaxSize + 1

/-- Pure syntactic size of an `N`-player program, including its search budgets. -/
def NProg.size {N : Nat} : NProg N → Nat
  | .const _        => 1
  | .search k φ p q => numCost k + φ.syntaxSize + p.size + q.size + 1
  | .ite b _ p q    => b.size + p.size + q.size + 1

/-- Each play atom pays for the referenced program's syntax. Budget numerals have
    binary length, while a player identifier occupies one symbol for fixed `N`. -/
def NFormula.size {N : Nat} (π : Profile N) : NFormula N → Nat
  | .plays j _ => (π j).size + 1
  | .top       => 1
  | .bot       => 1
  | .and φ ψ   => φ.size π + ψ.size π + 1
  | .or φ ψ    => φ.size π + ψ.size π + 1
  | .impl φ ψ  => φ.size π + ψ.size π + 1
  | .box k φ   => numCost k + φ.size π + 1
  | .diag g φ  => numCost g + φ.size π + 1

/-- Set of player indices syntactically referenced by a formula (for graph-locality verification). -/
def NFormula.mentions {N : Nat} : NFormula N → Finset (Fin N)
  | .plays j _ => {j}
  | .top       => ∅
  | .bot       => ∅
  | .and φ ψ   => φ.mentions ∪ ψ.mentions
  | .or φ ψ    => φ.mentions ∪ ψ.mentions
  | .impl φ ψ  => φ.mentions ∪ ψ.mentions
  | .box _ φ   => φ.mentions
  | .diag _ φ  => φ.mentions

/-- Set of player indices syntactically referenced by a program. -/
def NProg.mentions {N : Nat} : NProg N → Finset (Fin N)
  | .const _        => ∅
  | .search _ φ p q => φ.mentions ∪ p.mentions ∪ q.mentions
  | .ite b _ p q    => b.mentions ∪ p.mentions ∪ q.mentions

/-- A program `p` is `G`-local for player `i` if it only references players in `G.outNeighbors i`. -/
def NProg.isGraphLocal {N : Nat} (G : DirGraph N) (i : Fin N) (p : NProg N) : Prop :=
  p.mentions ⊆ G.outNeighbors i

/-! ### Transcript costs and inference rules of `NPf` -/

/-- A derivation of `φ` under the public profile `π` with intrinsic cost at most `k`.
    Each constructor charges for its subderivations and conclusion using this
    calculus's syntax-size functions. -/
inductive NPf {N : Nat} (π : Profile N) : Nat → NFormula N → Prop where
  -- A. Propositional core
  | mp {k : Nat} (m₁ m₂ : Nat) (φ α : NFormula N) :
      NPf π m₁ (.impl φ α) → NPf π m₂ φ → m₁ + m₂ + α.size π ≤ k → NPf π k α
  | implTrans {k : Nat} (φ ψ χ : NFormula N) (a b : Nat) :
      NPf π a (.impl φ ψ) → NPf π b (.impl ψ χ) → a + b + (NFormula.impl φ χ).size π ≤ k →
      NPf π k (.impl φ χ)
  | impS2 (φ ψ χ : NFormula N) (m₁ m₂ K : Nat) :
      NPf π m₁ (.impl φ (.impl ψ χ)) → NPf π m₂ (.impl φ ψ) →
      m₁ + m₂ + (NFormula.impl φ χ).size π ≤ K → NPf π K (.impl φ χ)
  | topIntro {k : Nat} :
      (NFormula.top : NFormula N).size π ≤ k → NPf π k .top
  | implTop {k : Nat} (φ : NFormula N) :
      (NFormula.impl φ .top).size π ≤ k → NPf π k (.impl φ .top)
  | andIntroImp {k : Nat} (χ φ ψ : NFormula N) (m₁ m₂ : Nat) :
      NPf π m₁ (.impl χ φ) → NPf π m₂ (.impl χ ψ) →
      m₁ + m₂ + (NFormula.impl χ (.and φ ψ)).size π ≤ k →
      NPf π k (.impl χ (.and φ ψ))
  | andLeft {k : Nat} (φ ψ : NFormula N) :
      (NFormula.impl (.and φ ψ) φ).size π ≤ k → NPf π k (.impl (.and φ ψ) φ)
  | andRight {k : Nat} (φ ψ : NFormula N) :
      (NFormula.impl (.and φ ψ) ψ).size π ≤ k → NPf π k (.impl (.and φ ψ) ψ)
  | orLeft {k : Nat} (φ ψ : NFormula N) :
      (NFormula.impl φ (.or φ ψ)).size π ≤ k → NPf π k (.impl φ (.or φ ψ))
  | orRight {k : Nat} (φ ψ : NFormula N) :
      (NFormula.impl ψ (.or φ ψ)).size π ≤ k → NPf π k (.impl ψ (.or φ ψ))
  -- B. Bounded GL modal core (exact match to Duclaux et al., 2026)
  | boxIntro (kIn K : Nat) (φ : NFormula N) :
      NPf π kIn φ → kIn + (NFormula.box kIn φ).size π ≤ K → NPf π K (.box kIn φ)
  | axKf (a b c K : Nat) (φ α : NFormula N) :
      a + b + α.size π ≤ c →
      (NFormula.impl (.box a (.impl φ α)) (.impl (.box b φ) (.box c α))).size π ≤ K →
      NPf π K (.impl (.box a (.impl φ α)) (.impl (.box b φ) (.box c α)))
  | box4 (a b K : Nat) (φ : NFormula N) :
      a + (NFormula.box a φ).size π ≤ b →
      (NFormula.impl (.box a φ) (.box b (.box a φ))).size π ≤ K →
      NPf π K (.impl (.box a φ) (.box b (.box a φ)))
  | boxMono (a b K : Nat) (φ : NFormula N) :
      a ≤ b → (NFormula.impl (.box a φ) (.box b φ)).size π ≤ K →
      NPf π K (.impl (.box a φ) (.box b φ))
  | diagF (pm fb g K : Nat) (tgt : NFormula N) :
      NPf π pm (.impl (.box fb tgt) tgt) →
      pm + (NFormula.impl (.diag g tgt) (.impl (.box g (.diag g tgt)) tgt)).size π ≤ K →
      NPf π K (.impl (.diag g tgt) (.impl (.box g (.diag g tgt)) tgt))
  | diagB (pm fb g K : Nat) (tgt : NFormula N) :
      NPf π pm (.impl (.box fb tgt) tgt) →
      pm + (NFormula.impl (.impl (.box g (.diag g tgt)) tgt) (.diag g tgt)).size π ≤ K →
      NPf π K (.impl (.impl (.box g (.diag g tgt)) tgt) (.diag g tgt))
  -- C. Source-code transparency reading rules
  | constBranch {k : Nat} (i : Fin N) (a : Action) (φ : NFormula N) :
      π i = .const a →
      (NFormula.impl φ (.plays i a)).size π ≤ k →
      NPf π k (.impl φ (.plays i a))
  | searchBranch {k : Nat} (i : Fin N) (g : Nat) (ψ : NFormula N) (a b : Action) :
      π i = .search g ψ (.const a) (.const b) →
      (NFormula.impl (.box g ψ) (.plays i a)).size π ≤ k →
      NPf π k (.impl (.box g ψ) (.plays i a))

/-- Every transcript pays at least the size of its conclusion. -/
theorem NPf_size_le {N : Nat} {π : Profile N} {k : Nat} {φ : NFormula N}
    (h : NPf π k φ) : φ.size π ≤ k := by
  cases h <;> omega

/-- Budget monotonicity of `NPf` (immediate from every constructor's `… ≤ k` side-condition). -/
theorem NPf_mono {N : Nat} {π : Profile N} {k₁ k₂ : Nat} {φ : NFormula N}
    (h : NPf π k₁ φ) (hle : k₁ ≤ k₂) : NPf π k₂ φ := by
  cases h with
  | mp m₁ m₂ _ _ h1 h2 hb => exact NPf.mp m₁ m₂ _ _ h1 h2 (le_trans hb hle)
  | implTrans φ ψ χ a b h1 h2 hb => exact NPf.implTrans φ ψ χ a b h1 h2 (le_trans hb hle)
  | impS2 φ ψ χ m₁ m₂ K h1 h2 hb => exact NPf.impS2 φ ψ χ m₁ m₂ k₂ h1 h2 (le_trans hb hle)
  | topIntro hb => exact NPf.topIntro (le_trans hb hle)
  | implTop φ hb => exact NPf.implTop φ (le_trans hb hle)
  | andIntroImp χ φ ψ m₁ m₂ h1 h2 hb => exact NPf.andIntroImp χ φ ψ m₁ m₂ h1 h2 (le_trans hb hle)
  | andLeft φ ψ hb => exact NPf.andLeft φ ψ (le_trans hb hle)
  | andRight φ ψ hb => exact NPf.andRight φ ψ (le_trans hb hle)
  | orLeft φ ψ hb => exact NPf.orLeft φ ψ (le_trans hb hle)
  | orRight φ ψ hb => exact NPf.orRight φ ψ (le_trans hb hle)
  | boxIntro kIn K φ h1 hb => exact NPf.boxIntro kIn k₂ φ h1 (le_trans hb hle)
  | axKf a b c K φ α h1 hb => exact NPf.axKf a b c k₂ φ α h1 (le_trans hb hle)
  | box4 a b K φ h1 hb => exact NPf.box4 a b k₂ φ h1 (le_trans hb hle)
  | boxMono a b K φ h1 hb => exact NPf.boxMono a b k₂ φ h1 (le_trans hb hle)
  | diagF pm fb g K tgt h1 hb => exact NPf.diagF pm fb g k₂ tgt h1 (le_trans hb hle)
  | diagB pm fb g K tgt h1 hb => exact NPf.diagB pm fb g k₂ tgt h1 (le_trans hb hle)
  | constBranch i a φ heq hb => exact NPf.constBranch i a φ heq (le_trans hb hle)
  | searchBranch i g ψ a b heq hb => exact NPf.searchBranch i g ψ a b heq (le_trans hb hle)

/-- Classical characteristic function of bounded derivability for the entire profile.
    A search node counts as one unit of evaluation depth. -/
noncomputable def proofSearch {N : Nat} (π : Profile N) (k : Nat) (φ : NFormula N) : Bool :=
  decide (NPf π k φ)

theorem proofSearch_spec {N : Nat} (π : Profile N) (k : Nat) (φ : NFormula N) :
    proofSearch π k φ = true ↔ NPf π k φ := by
  simp [proofSearch]

/-! ### Fuelled Evaluator, Determinism, Denotational Semantics & Unconditional Soundness -/

/-- Fuelled operational semantics for `N`-player open-source programs. -/
noncomputable def neval {N : Nat} (π : Profile N) : Nat → NProg N → Option Action
  | 0,     _                => none
  | _ + 1, .const a         => some a
  | n + 1, .search k φ p q  =>
      if proofSearch π k φ then neval π n p else neval π n q
  | n + 1, .ite b a p q     =>
      match neval π n b with
      | some r => if r == a then neval π n p else neval π n q
      | none   => none

/-- Execute player `i`'s submitted program in profile `π` with `fuel` steps. -/
noncomputable def nplay {N : Nat} (π : Profile N) (fuel : Nat) (i : Fin N) : Option Action :=
  neval π fuel (π i)

/-- Fuel monotonicity of `neval`: once evaluation terminates with `some a`, extra fuel yields
    the exact same action. -/
theorem neval_mono {N : Nat} (π : Profile N) :
    ∀ {n₁ n₂ : Nat} {p : NProg N} {a : Action},
      neval π n₁ p = some a → n₁ ≤ n₂ → neval π n₂ p = some a := by
  intro n₁
  induction n₁ with
  | zero => intro _ _ _ h _; simp [neval] at h
  | succ n₁ ih =>
    intro n₂ p a h hle
    cases n₂ with
    | zero => omega
    | succ n₂ =>
      have hle' : n₁ ≤ n₂ := by omega
      cases p with
      | const act => simpa [neval] using h
      | search k φ p q =>
        simp only [neval] at h ⊢
        split_ifs at h ⊢
        · exact ih h hle'
        · exact ih h hle'
      | ite b act p q =>
        simp only [neval] at h ⊢
        cases hb : neval π n₁ b with
        | none => rw [hb] at h; cases h
        | some r =>
          rw [hb] at h
          rw [ih hb hle']
          dsimp only at h ⊢
          split_ifs at h ⊢
          · exact ih h hle'
          · exact ih h hle'

theorem nplay_mono {N : Nat} (π : Profile N) {n₁ n₂ : Nat} {i : Fin N} {a : Action}
    (h : nplay π n₁ i = some a) (hle : n₁ ≤ n₂) : nplay π n₂ i = some a :=
  neval_mono π h hle

/-- Determinism of `nplay`: no player can evaluate to two different actions at different fuels. -/
theorem nplay_unique {N : Nat} (π : Profile N) {n₁ n₂ : Nat} {i : Fin N} {a₁ a₂ : Action}
    (h1 : nplay π n₁ i = some a₁) (h2 : nplay π n₂ i = some a₂) : a₁ = a₂ := by
  have h1' := nplay_mono π h1 (Nat.le_max_left n₁ n₂)
  have h2' := nplay_mono π h2 (Nat.le_max_right n₁ n₂)
  rw [h1'] at h2'
  exact Option.some.inj h2'

/-- Profile `π` evaluates to action vector `a : Fin N → Action` if every player terminates
    with `a i` at some finite fuel. -/
def EvaluatesTo {N : Nat} (π : Profile N) (a : Fin N → Action) : Prop :=
  ∀ i : Fin N, ∃ n : Nat, nplay π n i = some (a i)

/-- Every finite program returns an action at some finite evaluation depth in
    the classical proof-oracle semantics. -/
theorem neval_total {N : Nat} (π : Profile N) (p : NProg N) :
    ∃ a n, neval π n p = some a := by
  induction p with
  | const a => exact ⟨a, 1, rfl⟩
  | search k φ p q hp hq =>
    cases hs : proofSearch π k φ with
    | false =>
      obtain ⟨a, n, hn⟩ := hq
      exact ⟨a, n + 1, by simpa [neval, hs] using hn⟩
    | true =>
      obtain ⟨a, n, hn⟩ := hp
      exact ⟨a, n + 1, by simpa [neval, hs] using hn⟩
  | ite b a p q hb hp hq =>
    obtain ⟨r, t, ht⟩ := hb
    by_cases hr : r == a
    · obtain ⟨v, n, hn⟩ := hp
      have ht' := neval_mono π ht (Nat.le_max_left t n)
      have hn' := neval_mono π hn (Nat.le_max_right t n)
      exact ⟨v, max t n + 1, by simpa [neval, ht', hr] using hn'⟩
    · obtain ⟨v, n, hn⟩ := hq
      have ht' := neval_mono π ht (Nat.le_max_left t n)
      have hn' := neval_mono π hn (Nat.le_max_right t n)
      exact ⟨v, max t n + 1, by simpa [neval, ht', hr] using hn'⟩

theorem evaluatesTo_exists {N : Nat} (π : Profile N) : ∃ a, EvaluatesTo π a := by
  choose a n hn using fun i => neval_total π (π i)
  exact ⟨a, fun i => ⟨n i, hn i⟩⟩

theorem evaluatesTo_unique {N : Nat} {π : Profile N} {a₁ a₂ : Fin N → Action}
    (h1 : EvaluatesTo π a₁) (h2 : EvaluatesTo π a₂) : a₁ = a₂ := by
  funext i
  obtain ⟨n₁, hn₁⟩ := h1 i
  obtain ⟨n₂, hn₂⟩ := h2 i
  exact nplay_unique π hn₁ hn₂

/-- Denotational truth semantics `⊨ φ` for `N`-player formulas under profile `π`. -/
def NFormula.interp {N : Nat} (π : Profile N) : NFormula N → Prop
  | .plays j a => ∃ n : Nat, nplay π n j = some a
  | .top       => True
  | .bot       => False
  | .and φ ψ   => φ.interp π ∧ ψ.interp π
  | .or φ ψ    => φ.interp π ∨ ψ.interp π
  | .impl φ ψ  => φ.interp π → ψ.interp π
  | .box k φ   => NPf π k φ
  | .diag g φ  => NPf π g (.diag g φ) → φ.interp π

/-- Every derivable formula holds under `NFormula.interp π`. The proof uses
    the standard Lean foundations and introduces no project axioms. -/
theorem NPf_sound {N : Nat} (π : Profile N) {k : Nat} {φ : NFormula N}
    (h : NPf π k φ) : φ.interp π := by
  induction h with
  | mp _ _ _ _ _ _ _ ih1 ih2 => exact ih1 ih2
  | implTrans _ _ _ _ _ _ _ _ ih1 ih2 => exact fun hφ => ih2 (ih1 hφ)
  | impS2 _ _ _ _ _ _ _ _ _ ih1 ih2 => exact fun hφ => ih1 hφ (ih2 hφ)
  | topIntro _ => trivial
  | implTop _ _ => exact fun _ => trivial
  | andIntroImp _ _ _ _ _ _ _ _ ih1 ih2 => exact fun hχ => ⟨ih1 hχ, ih2 hχ⟩
  | andLeft _ _ _ => exact fun h => h.1
  | andRight _ _ _ => exact fun h => h.2
  | orLeft _ _ _ => exact fun h => Or.inl h
  | orRight _ _ _ => exact fun h => Or.inr h
  | boxIntro _ _ _ hp _ => exact hp
  | axKf a b c _ φ α hle _ =>
    intro h1 h2
    exact NPf.mp a b φ α h1 h2 hle
  | box4 a b _ φ hle _ =>
    intro h1
    exact NPf.boxIntro a b φ h1 hle
  | boxMono a b _ φ hle _ =>
    intro h1
    exact NPf_mono h1 hle
  | diagF _ _ _ _ _ _ _ => exact fun h => h
  | diagB _ _ _ _ _ _ _ => exact fun h => h
  | constBranch i a _ hπ _ =>
    intro _
    exact ⟨1, by simp [nplay, hπ, neval]⟩
  | searchBranch i g ψ a b hπ _ =>
    intro hpf
    refine ⟨2, ?_⟩
    have hps : proofSearch π g ψ = true := (proofSearch_spec π g ψ).2 hpf
    simp [nplay, hπ, neval, hps]

/-! ### `NPf π` Instantiates Both `BoundedGL` and `BoundedGLConj` (with `SizeExact` by `rfl`!) -/

/-- The profile calculus instantiates the local copy of the bounded-modal
    interface from Duclaux et al.'s rule engine. -/
def npfBoundedGL {N : Nat} (π : Profile N) : BoundedGL (NFormula N) where
  imp := .impl
  box := .box
  diag := .diag
  size := NFormula.size π
  Proves := NPf π
  mono := fun {_ _} h {_} hle => NPf_mono h hle
  mp := NPf.mp
  implTrans := NPf.implTrans
  impS2 := NPf.impS2
  boxIntro := NPf.boxIntro
  axKf := NPf.axKf
  box4 := NPf.box4
  boxMono := NPf.boxMono
  diagF := NPf.diagF
  diagB := NPf.diagB

theorem npfBoundedGL_sizeExact {N : Nat} (π : Profile N) : (npfBoundedGL π).SizeExact :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- `NPf π` is also an exact model of `BoundedGLConj`. -/
def npfBoundedGLConj {N : Nat} (π : Profile N) : BoundedGLConj (NFormula N) where
  toBoundedGL := npfBoundedGL π
  top := .top
  bot := .bot
  and := .and
  or := .or
  topIntro := NPf.topIntro
  implTop := NPf.implTop
  andIntroImp := NPf.andIntroImp
  andLeft := NPf.andLeft
  andRight := NPf.andRight
  orLeft := NPf.orLeft
  orRight := NPf.orRight

/-! ### Graph-Local Quorum Bots (`quorumGuard` and `quorumBot`) -/

/-- Right-associated conjunction of a list of formulas (empty list → `⊤`). -/
def conjList {N : Nat} : List (NFormula N) → NFormula N
  | []      => .top
  | φ :: fs => .and φ (conjList fs)

/-- Right-associated disjunction of a list of formulas (empty list → `⊥`). -/
def disjList {N : Nat} : List (NFormula N) → NFormula N
  | []      => .bot
  | φ :: fs => .or φ (disjList fs)

theorem interp_conjList {N : Nat} (π : Profile N) (fs : List (NFormula N)) :
    (conjList fs).interp π ↔ ∀ φ ∈ fs, φ.interp π := by
  induction fs with
  | nil => simp [conjList, NFormula.interp]
  | cons φ fs ih =>
    simp [conjList, NFormula.interp, ih]

theorem interp_disjList {N : Nat} (π : Profile N) (fs : List (NFormula N)) :
    (disjList fs).interp π ↔ ∃ φ ∈ fs, φ.interp π := by
  induction fs with
  | nil => simp [disjList, NFormula.interp]
  | cons φ fs ih =>
    simp [disjList, NFormula.interp, ih]

theorem mentions_conjList_subset {N : Nat} {fs : List (NFormula N)} {S : Finset (Fin N)}
    (h : ∀ φ ∈ fs, φ.mentions ⊆ S) : (conjList fs).mentions ⊆ S := by
  induction fs with
  | nil => simp [conjList, NFormula.mentions]
  | cons φ fs ih =>
    simp only [conjList, NFormula.mentions, Finset.union_subset_iff]
    exact ⟨h φ (by simp), ih (fun ψ hψ => h ψ (by simp [hψ]))⟩

theorem mentions_disjList_subset {N : Nat} {fs : List (NFormula N)} {S : Finset (Fin N)}
    (h : ∀ φ ∈ fs, φ.mentions ⊆ S) : (disjList fs).mentions ⊆ S := by
  induction fs with
  | nil => simp [disjList, NFormula.mentions]
  | cons φ fs ih =>
    simp only [disjList, NFormula.mentions, Finset.union_subset_iff]
    exact ⟨h φ (by simp), ih (fun ψ hψ => h ψ (by simp [hψ]))⟩

/-- Conjunction "every player in `L` plays `C`". -/
def allPlayC {N : Nat} (L : List (Fin N)) : NFormula N :=
  conjList (L.map (fun j => NFormula.plays j .C))

theorem interp_allPlayC {N : Nat} (π : Profile N) (L : List (Fin N)) :
    (allPlayC L).interp π ↔ ∀ j ∈ L, ∃ n, nplay π n j = some .C := by
  simp [allPlayC, interp_conjList, NFormula.interp]

/-- Canonical quorum guard for player `i` on `(G, τ)`:
    "there exists a size-`τ i` sublist `L` of `G.outList i` whose members all play `C`." -/
def quorumGuard {N : Nat} (G : DirGraph N) (τ : Fin N → Nat) (i : Fin N) : NFormula N :=
  disjList (((G.outList i).sublistsLen (τ i)).map allPlayC)

/-- **Graph-Local Quorum Open-Source Bot (`quorumBot G τ k i`)**:
    Cooperate iff a proof of `quorumGuard G τ i` of length `≤ k` exists; else Defect. -/
def quorumBot {N : Nat} (G : DirGraph N) (τ : Fin N → Nat) (k : Nat) (i : Fin N) : NProg N :=
  .search k (quorumGuard G τ i) (.const .C) (.const .D)

/-- Constant bots (`CooperateBot` / `DefectBot`). -/
def cooperateBot {N : Nat} : NProg N := .const .C
def defectBot {N : Nat} : NProg N := .const .D

/-- **Syntactic Graph-Locality Theorem**: `quorumBot G τ k i` ONLY references players
    in player `i`'s out-neighborhood `G.outNeighbors i`! -/
theorem quorumBot_isGraphLocal {N : Nat} (G : DirGraph N) (τ : Fin N → Nat) (k : Nat) (i : Fin N) :
    (quorumBot G τ k i).isGraphLocal G i := by
  simp only [NProg.isGraphLocal, quorumBot, NProg.mentions, Finset.union_empty]
  apply mentions_disjList_subset
  intro φ hφ
  simp only [List.mem_map] at hφ
  obtain ⟨L, hL, rfl⟩ := hφ
  apply mentions_conjList_subset
  intro ψ hψ
  simp only [List.mem_map] at hψ
  obtain ⟨j, hjL, rfl⟩ := hψ
  have hsub : List.Sublist L (G.outList i) := (List.mem_sublistsLen.mp hL).1
  have hj_out : j ∈ G.outNeighbors i :=
    (G.mem_outList_iff_outNeighbors i j).mp (hsub.subset hjL)
  simpa [NFormula.mentions] using hj_out

theorem cooperateBot_isGraphLocal {N : Nat} (G : DirGraph N) (i : Fin N) :
    (cooperateBot : NProg N).isGraphLocal G i := by
  simp [NProg.isGraphLocal, cooperateBot, NProg.mentions]

theorem defectBot_isGraphLocal {N : Nat} (G : DirGraph N) (i : Fin N) :
    (defectBot : NProg N).isGraphLocal G i := by
  simp [NProg.isGraphLocal, defectBot, NProg.mentions]

/-- Semantic meaning of `quorumGuard G τ i`: holds iff at least `τ i` out-neighbors of `i`
    actually play `C` under profile `π`. -/
theorem interp_quorumGuard_iff {N : Nat} (G : DirGraph N) (τ : Fin N → Nat)
    (π : Profile N) (i : Fin N) :
    (quorumGuard G τ i).interp π ↔
      τ i ≤ (G.outNeighbors i ∩ Finset.univ.filter (fun j => ∃ n, nplay π n j = some .C)).card := by
  unfold quorumGuard
  rw [interp_disjList]
  constructor
  · rintro ⟨φ, hφ, hinterp⟩
    simp only [List.mem_map] at hφ
    obtain ⟨L, hL, rfl⟩ := hφ
    rw [interp_allPlayC] at hinterp
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hL
    have hnodup : L.Nodup := hsub.nodup (G.outList_nodup i)
    have hLsub : L.toFinset ⊆
        G.outNeighbors i ∩ Finset.univ.filter (fun j => ∃ n, nplay π n j = some .C) := by
      intro x hx
      have hxL : x ∈ L := List.mem_toFinset.mp hx
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(G.mem_outList_iff_outNeighbors i x).mp (hsub.subset hxL), hinterp x hxL⟩
    have hcard := Finset.card_le_card hLsub
    rw [List.toFinset_card_of_nodup hnodup, hlen] at hcard
    exact hcard
  · intro hge
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hge
    have hQout : Q ⊆ G.outNeighbors i :=
      Finset.Subset.trans hQsub Finset.inter_subset_left
    obtain ⟨L, hL, hLmem⟩ := G.exists_sublist_of_subset i Q hQout
    rw [hQcard] at hL
    refine ⟨allPlayC L, List.mem_map.mpr ⟨L, hL, rfl⟩, ?_⟩
    rw [interp_allPlayC]
    intro j hjL
    have hjQ : j ∈ Q := (hLmem j).mp hjL
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hQsub hjQ)).2).2

end OSGT
