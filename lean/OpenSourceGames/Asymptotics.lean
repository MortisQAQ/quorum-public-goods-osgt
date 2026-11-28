import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# OpenSourceGames.Asymptotics — Numeral Cost and Log₂ Headroom Arithmetic

Adapted with attribution from `ColombanD/open-source-game-theory`
(`engine/PrisonersDilemma/Base/Asymptotics.lean`, Duclaux et al., 2026) and Critch (2019,
Appendix B(b)): writing a budget numeral `k` costs `numCost k = Nat.log2 k + 1` characters,
and any linear function `A * Nat.log2 k + B` is eventually dominated by `k`.
-/

namespace OSGT

/-- Character cost of writing the numeral `k` in binary (Critch 2019, Appendix B(b)). -/
def numCost (k : Nat) : Nat := Nat.log2 k + 1

private lemma aux_2m_le_pow (m : Nat) (hm : m ≥ 4) : 2 * m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k ≥ 4
    · have ihk := ih hk
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      linarith
    · have : k = 3 := by omega
      subst this; norm_num

private lemma aux_pow_ge_sq (n : Nat) (hn : n ≥ 4) : n ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m ≥ 4
    · have ihm := ih hm
      have hm2 : 2 * m + 1 ≤ 2 ^ m := aux_2m_le_pow m hm
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [hpow]; nlinarith [sq_nonneg m]
    · have : m = 3 := by omega
      subst this; norm_num

private lemma aux_linear_le_pow (A B n : Nat)
    (hA : 2 * A ≤ n) (hB : 2 * B ≤ n) (h4 : 4 ≤ n) : A * n + B ≤ 2 ^ n := by
  have hpow := aux_pow_ge_sq n h4
  nlinarith [Nat.mul_le_mul_right n hA, sq_nonneg n]

/-- Any `A * Nat.log2 k + B` is eventually dominated by `k`. -/
theorem linear_log2_add_le (A B : Nat) :
    ∃ K : Nat, ∀ k : Nat, k ≥ K → A * Nat.log2 k + B ≤ k := by
  refine ⟨2 ^ (max (2 * A) (max (2 * B) 4)), fun k hk => ?_⟩
  have hk0 : k ≠ 0 := by
    intro heq; subst heq; simp at hk
  have hlog_ge : max (2 * A) (max (2 * B) 4) ≤ Nat.log2 k := (Nat.le_log2 hk0).mpr hk
  have hpow_le : 2 ^ (Nat.log2 k) ≤ k := by
    rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 hk0
  linarith [aux_linear_le_pow A B (Nat.log2 k)
    (le_trans (Nat.le_max_left _ _) hlog_ge)
    (le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hlog_ge)
    (le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hlog_ge)]

theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  simp only [Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

theorem log2_le_self (k : Nat) : Nat.log2 k ≤ k := by
  simp only [Nat.log2_eq_log_two]
  exact Nat.log_le_self 2 k

theorem numCost_mono {a b : Nat} (h : a ≤ b) : numCost a ≤ numCost b := by
  unfold numCost
  have := log2_mono h
  omega

end OSGT
