import Mathlib.Tactic
import Mathlib.Data.Rat.Defs

namespace OSGT

open scoped BigOperators

/-- Binary cooperation/defection action space. -/
inductive Action where
  | C
  | D
  deriving DecidableEq, Repr, BEq
/-- Number of cooperating players in an action profile `a : Fin N → Action`. -/
def coopSet {N : Nat} (a : Fin N → Action) : Finset (Fin N) :=
  Finset.univ.filter (fun i => a i = Action.C)

def coopCount {N : Nat} (a : Fin N → Action) : Nat :=
  (coopSet a).card

/-- An `N`-player normal-form payoff structure over `Action` with exact rational payoffs `ℚ`. -/
structure PayoffGame (N : Nat) where
  payoff : (Fin N → Action) → Fin N → ℚ

/-! ### 1. Linear Public Goods Game (LPGG) -/

/-- `N`-player Linear Public Goods Game with synergy multiplier `r` and contribution cost `c`. -/
def linearPGG (N : Nat) (r c : ℚ) : PayoffGame N where
  payoff a i := (r * c / (N : ℚ)) * (coopCount a : ℚ) - (if a i = Action.C then c else 0)

/-- Full cooperation action vector `fun _ => .C`. -/
def allC (N : Nat) : Fin N → Action := fun _ => Action.C

/-- Full defection action vector `fun _ => .D`. -/
def allD (N : Nat) : Fin N → Action := fun _ => Action.D

theorem coopCount_allC (N : Nat) : coopCount (allC N) = N := by
  simp [coopCount, coopSet, allC]

theorem coopCount_allD (N : Nat) : coopCount (allD N) = 0 := by
  simp [coopCount, coopSet, allD]

theorem linearPGG_allC {N : Nat} (hN : 0 < N) (r c : ℚ) (i : Fin N) :
    (linearPGG N r c).payoff (allC N) i = (r - 1) * c := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  simp [linearPGG, coopCount_allC, allC]
  field_simp [hNq]

/-! ### 2. Threshold Public Goods Game (TPGG) -/

/-- `N`-player Threshold Public Goods Game: public reward `B` delivered to everyone iff
    at least `T` players cooperate, minus private cost `c` for cooperators. -/
def thresholdPGG (N T : Nat) (B c : ℚ) : PayoffGame N where
  payoff a i :=
    (if T ≤ coopCount a then B else 0) - (if a i = Action.C then c else 0)

theorem thresholdPGG_allC {N T : Nat} (hTN : T ≤ N) (B c : ℚ) (i : Fin N) :
    (thresholdPGG N T B c).payoff (allC N) i = B - c := by
  simp [thresholdPGG, coopCount_allC, allC, hTN]

end OSGT
