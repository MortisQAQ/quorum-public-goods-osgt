import OpenSourceGames.Equilibria

/-! A product lottery over two constant submissions defeats deterministic strong equilibrium.
The evaluator is deterministic conditional on a submission. Randomization is external. -/
namespace OSGT.MixedExample

def graph : DirGraph 6 where
  adj i j := decide <| if i.val = 0 then j.val = 1 else
    if i.val = 1 then j.val = 0 else if i.val = 2 then j.val < 2 else
      j.val = 2 ∨ (3 ≤ j.val ∧ i ≠ j)

def quorum (i : Fin 6) : ℕ := if i.val < 3 then 1 else 3

def cartel : Finset (Fin 6) := {0,1}

private theorem admitted : ValidQuorum graph quorum := by
  intro i
  fin_cases i <;> decide

private theorem deters : LinearDeterrence graph quorum 2 := by
  intro i
  have hn : 3 ≤ (collapse graph quorum {i}).card := by fin_cases i <;> decide
  have hq : (3 : ℚ) ≤ (collapse graph quorum {i}).card := by exact_mod_cast hn
  change (6 : ℚ) ≤ 2 * (collapse graph quorum {i}).card
  linarith

private theorem noFault : shieldCollapse graph quorum ∅ cartel = ∅ := by decide
private theorem onlyZero : shieldCollapse graph quorum {0} {1} = {0} := by decide
private theorem onlyOne : shieldCollapse graph quorum {1} {0} = {1} := by decide
private theorem bothFault : shieldCollapse graph quorum cartel ∅ = Finset.univ := by decide

/-- The four pure submissions in an independent binary lottery have these certified outcomes. -/
theorem four_outcomes {k : ℕ} (H : CanonicalAt graph quorum k) :
    EvaluatesTo (shieldedProfile graph quorum k ∅ cartel) (allC 6) ∧
    EvaluatesTo (shieldedProfile graph quorum k {0} {1}) (afterLoss {0}) ∧
    EvaluatesTo (shieldedProfile graph quorum k {1} {0}) (afterLoss {1}) ∧
    EvaluatesTo (shieldedProfile graph quorum k cartel ∅) (afterLoss Finset.univ) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [noFault] using H ∅ cartel (by simp)
  · simpa [onlyZero] using H {0} {1} (by decide)
  · simpa [onlyOne] using H {1} {0} (by decide)
  · simpa [bothFault] using H cartel ∅ (by simp)

def expectedPayoff (p c : ℚ) (i : Fin 6) : ℚ :=
  let Γ := linearPGG 6 2 c
  (1-p)^2 * Γ.payoff (allC 6) i +
    p*(1-p) * Γ.payoff (afterLoss {0}) i +
    (1-p)*p * Γ.payoff (afterLoss {1}) i +
    p^2 * Γ.payoff (afterLoss Finset.univ) i

theorem expected_gain (p c : ℚ) {i : Fin 6} (hi : i ∈ cartel) :
    expectedPayoff p c i - (linearPGG 6 2 c).payoff (allC 6) i = c*p*(1-4*p)/3 := by
  have hz := linear_payoffChange (N:=6) (by decide) 2 c {0} i
  have ho := linear_payoffChange (N:=6) (by decide) 2 c {1} i
  have hb := linear_payoffChange (N:=6) (by decide) 2 c Finset.univ i
  dsimp only [expectedPayoff]
  rw [hz,ho,hb, linearPGG_allC (by decide)]
  simp only [cartel, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> norm_num <;> ring

theorem pure_strong_and_mixed_improvement {k : ℕ} (H : CanonicalAt graph quorum k)
    {p c : ℚ} (hc : 0 < c) (hp : 0 < p) (hp' : p < 1/4) :
    IsStrictStrongProgramEq (linearPGG 6 2 c) (quorumBot graph quorum k) (allC 6) ∧
    ∀ i ∈ cartel, (linearPGG 6 2 c).payoff (allC 6) i < expectedPayoff p c i := by
  refine ⟨(linear_equilibria_iff H admitted (by decide) (by decide) hc).2.mpr deters, ?_⟩
  intro i hi
  have hpos : 0 < c*p*(1-4*p)/3 := by
    have : 0 < 1-4*p := by linarith
    positivity
  linarith [expected_gain p c hi]

end OSGT.MixedExample
