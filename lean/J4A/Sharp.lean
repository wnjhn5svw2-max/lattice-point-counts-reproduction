import J4A.Difference

/-! A pair of probability laws on {0,...,n}, not a geometric realization. -/
noncomputable section
namespace J4A
open Polynomial Finset

def splitLaw (n : ℕ) (s : ℝ) : W n := fun k =>
  (1 + s*(-1)^k.val) * (n.choose k.val : ℝ) / 2^n

theorem split_parity {n : ℕ} (hn : 1 ≤ n) (k : Fin (n+1)) :
    splitLaw n 1 k = (if Even k.val then (n.choose k.val : ℝ)/2^(n-1) else 0) ∧
    splitLaw n (-1) k = (if Odd k.val then (n.choose k.val : ℝ)/2^(n-1) else 0) := by
  have e : (2:ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
  unfold splitLaw
  simp only [e, ← Nat.not_even_iff_odd]
  by_cases h : Even k.val
  · simp [h, h.neg_one_pow]
    ring
  · simp [h, (Nat.not_even_iff_odd.mp h).neg_one_pow]
    ring

theorem split_nonneg (n : ℕ) (k : Fin (n+1)) :
    0 ≤ splitLaw n 1 k ∧ 0 ≤ splitLaw n (-1) k := by
  unfold splitLaw
  rcases neg_one_pow_eq_or ℝ k.val with e | e <;> rw [e] <;> norm_num <;> positivity

theorem split_diff (n : ℕ) :
    Diff (splitLaw n 1) (splitLaw n (-1)) n (2*(-1)^n/2^n) := by
  unfold Diff
  ext i
  by_cases h : i < n+1
  · let k : Fin (n+1) := ⟨i,h⟩
    change (pgf _ - pgf _).coeff k.val = _
    rw [coeff_sub, pgf_coeff, pgf_coeff, power_coeff]
    simp only [splitLaw, show i = k.val from rfl]
    rw [← sign_pair n k.val (by omega)]
    ring
  · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pgf_degree _) (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pgf_degree _) (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degree_power _ _) (by omega)), sub_zero]

theorem split_mass (n : ℕ) : mass (splitLaw n 1) + mass (splitLaw n (-1)) = 2 := by
  unfold mass
  rw [← sum_add_distrib]
  calc
    _ = ∑ k : Fin (n+1), (2/2^n : ℝ) * (n.choose k.val : ℝ) := by
      apply sum_congr rfl
      intro k _
      unfold splitLaw
      ring
    _ = 2 := by rw [← mul_sum, choose_total le_rfl, div_mul_cancel₀ _ (by positivity)]

theorem split_probs {n : ℕ} (hn : 1 ≤ n) :
    IsProb (splitLaw n 1) ∧ IsProb (splitLaw n (-1)) := by
  have e := diff_lower (split_diff n) (j := 0) hn
  rw [raw_zero, raw_zero] at e
  exact ⟨⟨fun k => (split_nonneg n k).1, by linarith [split_mass n]⟩,
    ⟨fun k => (split_nonneg n k).2, by linarith [split_mass n]⟩⟩

theorem abstract_sharp (n : ℕ) (hn : 1 ≤ n) :
    ∃ p q : W n, IsProb p ∧ IsProb q ∧ (∀ j < n, raw p j = raw q j) ∧
      raw p n ≠ raw q n ∧ p ≠ q := by
  have h := split_diff n
  have hc : (2*(-1)^n/2^n : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) (by positivity)
  refine ⟨_, _, (split_probs hn).1, (split_probs hn).2, fun _ hj => diff_lower h hj, ?_, diff_ne h hc⟩
  apply sub_ne_zero.mp
  rw [diff_top h]
  exact mul_ne_zero hc (by positivity)

end J4A
