import OpenSourceGames.Payoffs

/-! Exact payoff comparisons for pure outcomes, represented by their set of defectors. -/
namespace OSGT

variable {N : ℕ}

def afterLoss (X : Finset (Fin N)) (i : Fin N) : Action :=
  if i ∈ X then .D else .C

@[simp] theorem afterLoss_eq_C {X : Finset (Fin N)} {i : Fin N} :
    afterLoss X i = .C ↔ i ∉ X := by by_cases h : i ∈ X <;> simp [afterLoss, h]

@[simp] theorem afterLoss_eq_D {X : Finset (Fin N)} {i : Fin N} :
    afterLoss X i = .D ↔ i ∈ X := by by_cases h : i ∈ X <;> simp [afterLoss, h]

@[simp] theorem afterLoss_empty : afterLoss (∅ : Finset (Fin N)) = allC N := by
  funext i
  simp [afterLoss, allC]

theorem coopCount_afterLoss (X : Finset (Fin N)) : coopCount (afterLoss X) + X.card = N := by
  have he : coopSet (afterLoss X) = Finset.univ \ X := by ext i; simp [coopSet]
  simpa [coopCount, he] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)

def StrictBlock (Γ : PayoffGame N) (C : Finset (Fin N)) (a : Fin N → Action) : Prop :=
  ∀ i ∈ C, Γ.payoff (allC N) i < Γ.payoff a i

def WeakBlock (Γ : PayoffGame N) (C : Finset (Fin N)) (a : Fin N → Action) : Prop :=
  (∀ i ∈ C, Γ.payoff (allC N) i ≤ Γ.payoff a i) ∧
    ∃ i ∈ C, Γ.payoff (allC N) i < Γ.payoff a i

def TUBlock (Γ : PayoffGame N) (C : Finset (Fin N)) (a : Fin N → Action) : Prop :=
  (∑ i ∈ C, Γ.payoff (allC N) i) < ∑ i ∈ C, Γ.payoff a i

/-- Common loss of public benefit and private savings from defection. -/
def PayoffChange (Γ : PayoffGame N) (X : Finset (Fin N)) (cost loss : ℚ) : Prop :=
  ∀ i, Γ.payoff (afterLoss X) i =
    Γ.payoff (allC N) i + (if i ∈ X then cost else 0) - loss

theorem linear_payoffChange (hN : 0 < N) (r c : ℚ) (X : Finset (Fin N)) :
    PayoffChange (linearPGG N r c) X c (r * c / N * X.card) := by
  have hc : (coopCount (afterLoss X) : ℚ) + X.card = N := by exact_mod_cast coopCount_afterLoss X
  intro i
  rw [linearPGG_allC hN]
  change r*c/N * (coopCount (afterLoss X) : ℚ) - (if afterLoss X i = .C then c else 0) = _
  rw [show (coopCount (afterLoss X) : ℚ) = N - X.card by linarith]
  have hn : (N : ℚ) ≠ 0 := by positivity
  by_cases hi : i ∈ X <;> simp [hi] <;> field_simp <;> ring

theorem threshold_payoffChange {T : ℕ} (hT : T ≤ N) (B c : ℚ) (X : Finset (Fin N)) :
    PayoffChange (thresholdPGG N T B c) X c (if T + X.card ≤ N then 0 else B) := by
  intro i
  rw [thresholdPGG_allC hT]
  have hc := coopCount_afterLoss X
  have ht : T ≤ coopCount (afterLoss X) ↔ T + X.card ≤ N := by omega
  simp only [thresholdPGG, ht, afterLoss_eq_C]
  by_cases hi : i ∈ X <;> by_cases h : T + X.card ≤ N <;> simp [hi,h]

theorem block_sum_iff {Γ : PayoffGame N} {X : Finset (Fin N)} {c l : ℚ}
    (h : PayoffChange Γ X c l) (C : Finset (Fin N)) :
    TUBlock Γ C (afterLoss X) ↔ (C.card : ℚ) * l < (C ∩ X).card * c := by
  classical
  have he : C.filter (fun i => i ∈ X) = C ∩ X := by ext; simp
  have hs : (∑ i ∈ C, if i ∈ X then c else 0) = (C ∩ X).card * c := by
    rw [← Finset.sum_filter, he]
    simp
  unfold PayoffChange at h
  simp only [TUBlock, h, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs,
    Finset.sum_const, nsmul_eq_mul]
  constructor <;> intro hl <;> linarith

theorem linear_tu_block_iff (hN : 0 < N) (r : ℚ) {c : ℚ} (hc : 0 < c)
    (C X : Finset (Fin N)) :
    TUBlock (linearPGG N r c) C (afterLoss X) ↔
    (C.card : ℚ) * r * X.card < (C ∩ X).card * N := by
  rw [block_sum_iff (linear_payoffChange hN r c X)]
  have hn : (0 : ℚ) < N := by exact_mod_cast hN
  rw [show (C.card : ℚ) * (r*c/N * X.card) = (C.card*r*X.card)*c/N by ring,
    div_lt_iff₀ hn, show ((C ∩ X).card : ℚ)*c*N = ((C ∩ X).card*N)*c by ring,
    mul_lt_mul_iff_left₀ hc]

theorem linear_individual_gain (hN : 0 < N) (r : ℚ) {c : ℚ} (hc : 0 < c)
    {X : Finset (Fin N)} {i : Fin N} (hi : i ∈ X) :
    (linearPGG N r c).payoff (allC N) i < (linearPGG N r c).payoff (afterLoss X) i ↔
      r * X.card < N := by
  rw [linear_payoffChange hN r c X i, if_pos hi]
  have hn : (0 : ℚ) < N := by exact_mod_cast hN
  have hh : r * c / N * X.card < c ↔ r * X.card < N := by
    rw [show r*c/N*X.card = (r*X.card)*c/N by ring, div_lt_iff₀ hn,
      mul_comm c (N:ℚ), mul_lt_mul_iff_left₀ hc]
  constructor <;> intro hh' <;> [apply hh.mp; have := hh.mpr hh'] <;> linarith

theorem linear_strict_block_iff (hN : 0 < N) {r c : ℚ} (hr : 0 < r) (hc : 0 < c)
    {C X : Finset (Fin N)} (hC : C.Nonempty) :
    StrictBlock (linearPGG N r c) C (afterLoss X) ↔ C ⊆ X ∧ r * X.card < N := by
  have hn : (0 : ℚ) < N := by exact_mod_cast hN
  have hnon : 0 ≤ r*c/N * (X.card : ℚ) := by positivity
  constructor
  · intro h
    have hs : C ⊆ X := by
      intro i hi
      by_contra hx
      have hh := h i hi
      rw [linear_payoffChange hN r c X i, if_neg hx] at hh
      linarith
    obtain ⟨i, hi⟩ := hC
    exact ⟨hs, (linear_individual_gain hN r hc (hs hi)).mp (h i hi)⟩
  · rintro ⟨hs, h⟩ i hi
    exact (linear_individual_gain hN r hc (hs hi)).mpr h

theorem linear_weak_iff_strict (hN : 0 < N) {r c : ℚ} (hr : 0 < r) (hc : 0 < c)
    {C X : Finset (Fin N)} (hC : C.Nonempty) :
    WeakBlock (linearPGG N r c) C (afterLoss X) ↔ StrictBlock (linearPGG N r c) C (afterLoss X) := by
  constructor
  · rintro ⟨hw, i, hi, hs⟩
    by_cases hX : X = ∅
    · simp [hX] at hs
    have hx : (0 : ℚ) < X.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX)
    have hn : (0 : ℚ) < N := by exact_mod_cast hN
    have hpos : 0 < r*c/N * (X.card : ℚ) := by positivity
    have hsub : C ⊆ X := by
      intro j hj
      by_contra hjx
      have h := hw j hj
      rw [linear_payoffChange hN r c X j, if_neg hjx] at h
      linarith
    exact (linear_strict_block_iff hN hr hc hC).mpr ⟨hsub,
      (linear_individual_gain hN r hc (hsub hi)).mp hs⟩
  · intro h
    exact ⟨fun i hi => (h i hi).le, hC.imp (fun i hi => ⟨hi, h i hi⟩)⟩

theorem threshold_block_iffs {T : ℕ} (hT : T ≤ N) {B c : ℚ} (hc : 0 < c) (hB : c < B)
    {C X : Finset (Fin N)} (hC : C.Nonempty) :
    (WeakBlock (thresholdPGG N T B c) C (afterLoss X) ↔
        (C ∩ X).Nonempty ∧ T + X.card ≤ N) ∧
    (TUBlock (thresholdPGG N T B c) C (afterLoss X) ↔
        (C ∩ X).Nonempty ∧ T + X.card ≤ N) ∧
    (StrictBlock (thresholdPGG N T B c) C (afterLoss X) ↔
        C ⊆ X ∧ T + X.card ≤ N) := by
  have hf := threshold_payoffChange hT B c X
  by_cases ht : T + X.card ≤ N
  · simp only [if_pos ht] at hf
    have hgain (i : Fin N) : (thresholdPGG N T B c).payoff (allC N) i <
        (thresholdPGG N T B c).payoff (afterLoss X) i ↔ i ∈ X := by
      rw [hf i]; by_cases hi : i ∈ X <;> simp [hi,hc]
    have hw (i : Fin N) : (thresholdPGG N T B c).payoff (allC N) i ≤
        (thresholdPGG N T B c).payoff (afterLoss X) i := by
      rw [hf i]; by_cases hi : i ∈ X <;> simp [hi,hc.le]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rintro ⟨_, i, hi, hg⟩
        exact ⟨⟨i, Finset.mem_inter.mpr ⟨hi, (hgain i).mp hg⟩⟩, ht⟩
      · rintro ⟨⟨i, hi⟩, _⟩
        exact ⟨fun j _ => hw j, i, (Finset.mem_inter.mp hi).1, (hgain i).mpr (Finset.mem_inter.mp hi).2⟩
    · rw [block_sum_iff hf]
      simp [ht, mul_pos_iff_of_pos_right hc, Finset.card_pos]
    · constructor
      · intro h; exact ⟨fun i hi => (hgain i).mp (h i hi), ht⟩
      · rintro ⟨hs, _⟩ i hi; exact (hgain i).mpr (hs hi)
  · simp only [if_neg ht] at hf
    have hl (i : Fin N) : (thresholdPGG N T B c).payoff (afterLoss X) i <
        (thresholdPGG N T B c).payoff (allC N) i := by
      rw [hf i]; split_ifs <;> linarith
    obtain ⟨i, hi⟩ := hC
    have htus : ¬ TUBlock (thresholdPGG N T B c) C (afterLoss X) :=
      not_lt_of_ge (Finset.sum_le_sum fun j _ => (hl j).le)
    simp only [ht, and_false, iff_false, htus, true_and]
    exact ⟨fun hw => (hl i).not_ge (hw.1 i hi), fun hs => (hl i).asymm (hs i hi)⟩

end OSGT
