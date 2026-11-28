import OpenSourceGames.NPlayerEngine

/-! Deterministic program deviations evaluated under the modified public profile. -/

namespace OSGT

open scoped BigOperators

/-- Update a program profile `π` on a coalition `C` using alternative programs `q`. -/
def updateCoalition {N : Nat} (π : Profile N) (C : Finset (Fin N)) (q : Profile N) : Profile N :=
  fun i => if i ∈ C then q i else π i

/-- Unilateral update of player `v`'s program to `q`. -/
def updatePlayer {N : Nat} (π : Profile N) (v : Fin N) (q : NProg N) : Profile N :=
  fun i => if i = v then q else π i

/-! ### 3. Mechanized Program Equilibrium Concepts -/

/-- **Program Nash Equilibrium**: `π` evaluates to `a`, and NO unilateral deviation `π'`
    (by any player `v` to any program `q : NProg N`) that evaluates to `a'` yields a
    strictly higher payoff for `v`. -/
def IsProgramNash {N : Nat} (Γ : PayoffGame N) (π : Profile N) (a : Fin N → Action) : Prop :=
  EvaluatesTo π a ∧
  ∀ (v : Fin N) (q : NProg N) (a' : Fin N → Action),
    EvaluatesTo (updatePlayer π v q) a' →
    Γ.payoff a' v ≤ Γ.payoff a v

/-- **Strict Strong Program Equilibrium**: `π` evaluates to `a`, and NO non-empty coalition `C`
    can jointly deviate to a terminating profile making EVERY member of `C` strictly better off. -/
def IsStrictStrongProgramEq {N : Nat} (Γ : PayoffGame N) (π : Profile N) (a : Fin N → Action) : Prop :=
  EvaluatesTo π a ∧
  ∀ (C : Finset (Fin N)) (q : Profile N) (a' : Fin N → Action),
    C.Nonempty →
    EvaluatesTo (updateCoalition π C q) a' →
    ¬ (∀ v ∈ C, Γ.payoff a v < Γ.payoff a' v)

/-- **Weak `m`-Strong Program Equilibrium**: NO non-empty coalition `C` of size `|C| ≤ m` can
    jointly deviate to make all members of `C` at least as well off and at least one strictly better off. -/
def IsWeakMStrongProgramEq {N : Nat} (Γ : PayoffGame N) (m : Nat)
    (π : Profile N) (a : Fin N → Action) : Prop :=
  EvaluatesTo π a ∧
  ∀ (C : Finset (Fin N)) (q : Profile N) (a' : Fin N → Action),
    C.Nonempty → C.card ≤ m →
    EvaluatesTo (updateCoalition π C q) a' →
    ¬ ((∀ v ∈ C, Γ.payoff a v ≤ Γ.payoff a' v) ∧ (∃ v ∈ C, Γ.payoff a v < Γ.payoff a' v))

/-- **Transferable-Utility (Side-Payment / Shielding-Proof) `m`-Strong Program Equilibrium**:
    NO non-empty coalition `C` of size `|C| ≤ m` can jointly deviate to strictly increase its
    total coalition payoff `∑ v ∈ C, u_v(a') > ∑ v ∈ C, u_v(a)`. -/
def IsTUMStrongProgramEq {N : Nat} (Γ : PayoffGame N) (m : Nat)
    (π : Profile N) (a : Fin N → Action) : Prop :=
  EvaluatesTo π a ∧
  ∀ (C : Finset (Fin N)) (q : Profile N) (a' : Fin N → Action),
    C.Nonempty → C.card ≤ m →
    EvaluatesTo (updateCoalition π C q) a' →
    ∑ v ∈ C, Γ.payoff a' v ≤ ∑ v ∈ C, Γ.payoff a v

/-- **Full Transferable-Utility (Shielding-Proof) Strong Program Equilibrium** (`m = N`). -/
def IsTUStrongProgramEq {N : Nat} (Γ : PayoffGame N) (π : Profile N) (a : Fin N → Action) : Prop :=
  IsTUMStrongProgramEq Γ N π a

/-- Every TU-Strong Program Equilibrium is a Strict Strong Program Equilibrium, and every
    Strict Strong Program Equilibrium is a Program Nash Equilibrium. -/
theorem tuStrong_implies_strictStrong {N : Nat} {Γ : PayoffGame N} {π : Profile N}
    {a : Fin N → Action} (h : IsTUStrongProgramEq Γ π a) :
    IsStrictStrongProgramEq Γ π a := by
  refine ⟨h.1, fun C q a' hC heval hstrict => ?_⟩
  have hle := h.2 C q a' hC (by simpa [Fintype.card_fin] using Finset.card_le_univ C) heval
  have hlt : ∑ v ∈ C, Γ.payoff a v < ∑ v ∈ C, Γ.payoff a' v :=
    Finset.sum_lt_sum_of_nonempty hC (fun v hv => hstrict v hv)
  linarith

theorem strictStrong_implies_nash {N : Nat} {Γ : PayoffGame N} {π : Profile N}
    {a : Fin N → Action} (h : IsStrictStrongProgramEq Γ π a) :
    IsProgramNash Γ π a := by
  refine ⟨h.1, fun v q a' heval => ?_⟩
  by_contra hlt
  push_neg at hlt
  apply h.2 {v} (fun _ => q) a' (Finset.singleton_nonempty v)
  · convert heval using 1
    funext i; simp [updateCoalition, updatePlayer]
  · intro u hu; simp only [Finset.mem_singleton] at hu; subst hu; exact hlt

end OSGT
