import J4A.Basic

/-! The triangular change of basis works for arbitrary signed weights. -/
noncomputable section
namespace J4A
open Polynomial Finset
variable {n : ℕ} {p q : W n}

theorem falling_monic (j : ℕ) :
    (descPochhammer ℝ j).Monic ∧ (descPochhammer ℝ j).natDegree = j :=
  ⟨monic_descPochhammer _ _, descPochhammer_natDegree _ _⟩

theorem falling_triangular (p : W n) (j : ℕ) :
    falling p j = (∑ i ∈ range j, (descPochhammer ℝ j).coeff i * raw p i) + raw p j := by
  let f := descPochhammer ℝ j
  have hd : f.natDegree = j := descPochhammer_natDegree _ _
  have hc : f.coeff j = 1 := hd ▸ (monic_descPochhammer ℝ j).coeff_natDegree
  calc
    _ = ∑ k, p k * f.eval (k.val : ℝ) := by
      rw [falling, binom, mul_sum]
      apply sum_congr rfl
      intro k _
      dsimp [f]
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul]
      ring
    _ = ∑ i ∈ range (j+1), f.coeff i * raw p i := by
      simp only [eval_eq_sum_range' (show f.natDegree < j+1 by omega), raw, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [sum_range_succ, hc, one_mul]

theorem binom_triangular (p : W n) (j : ℕ) :
    binom p j = (1 / (j.factorial : ℝ)) *
      ((∑ i ∈ range j, (descPochhammer ℝ j).coeff i * raw p i) + raw p j) ∧
      1 / (j.factorial : ℝ) ≠ 0 := by
  have h : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [← falling_triangular, falling, ← mul_assoc, one_div, inv_mul_cancel₀ h, one_mul]
  exact ⟨rfl, inv_ne_zero h⟩

theorem top_difference (j : ℕ) (h : ∀ i < j, raw p i = raw q i) :
    raw p j - raw q j = falling p j - falling q j := by
  rw [falling_triangular, falling_triangular q]
  have e : (∑ i ∈ range j, (descPochhammer ℝ j).coeff i * raw p i) =
      ∑ i ∈ range j, (descPochhammer ℝ j).coeff i * raw q i :=
    sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
  rw [e]
  ring

theorem raw_iff_falling (r : ℕ) :
    (∀ j ≤ r, raw p j = raw q j) ↔ (∀ j ≤ r, falling p j = falling q j) := by
  constructor
  · intro h j hj
    apply sub_eq_zero.mp
    rw [← top_difference j (fun i hi => h i (by omega)), h j hj, sub_self]
  · intro h j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      apply sub_eq_zero.mp
      rw [top_difference j (fun i hi => ih i hi (by omega)), h j hj, sub_self]

theorem raw_iff_binom (r : ℕ) :
    (∀ j ≤ r, raw p j = raw q j) ↔ (∀ j ≤ r, binom p j = binom q j) := by
  rw [raw_iff_falling]
  constructor
  · intro h j hj
    exact mul_left_cancel₀ (by positivity : (j.factorial : ℝ) ≠ 0) (h j hj)
  · intro h j hj
    rw [falling, falling, h j hj]

theorem signed_unique (h : ∀ j ≤ n, raw p j = raw q j) : p = q := by
  apply pgf_injective
  rw [pgf_binom, pgf_binom q]
  apply sum_congr rfl
  intro i _
  rw [(raw_iff_binom n).mp h i.val (by omega)]

theorem prob_unique {r : ℕ} (hp : IsProb p) (hq : IsProb q) (hr : n ≤ r)
    (h : ∀ j, 1 ≤ j → j ≤ r → raw p j = raw q j) : p = q := by
  apply signed_unique
  intro j hj
  by_cases hz : j = 0
  · rw [hz, raw_zero, raw_zero, hp.2, hq.2]
  · exact h j (by omega) (by omega)

theorem finite_support (hp : IsProb p) (hq : IsProb q)
    (h : ∀ j, 1 ≤ j → j ≤ n → raw p j = raw q j) : p = q :=
  prob_unique hp hq le_rfl h

end J4A
