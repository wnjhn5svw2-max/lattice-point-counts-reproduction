import J4A.Moments

/-! Algebraic consequences of a pure power difference. -/
noncomputable section
namespace J4A
open Polynomial Finset
variable {n m : ℕ} {p q : W n} {c : ℝ}

def Diff (p q : W n) (m : ℕ) (c : ℝ) : Prop :=
  pgf p - pgf q = C c * (X-1)^m

theorem power_coeff (c : ℝ) (m k : ℕ) :
    (C c * (X-1)^m).coeff k = c * ((-1 : ℝ)^(m-k) * (m.choose k : ℝ)) := by
  rw [coeff_C_mul, show (X-1 : ℝ[X]) = X + C (-1) by simp [sub_eq_add_neg],
    coeff_X_add_C_pow]

theorem degree_power (c : ℝ) (m : ℕ) :
    (C c * (X-1)^m).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [power_coeff, Nat.choose_eq_zero_of_lt hi]
  simp

theorem diff_coeff (h : Diff p q m c) (k : Fin (n+1)) :
    p k - q k = c * ((-1 : ℝ)^(m-k.val) * (m.choose k.val : ℝ)) := by
  rw [← pgf_coeff p k, ← pgf_coeff q k, ← coeff_sub, h, power_coeff]

theorem diff_above (h : Diff p q m c) (k : Fin (n+1)) (hk : m < k.val) :
    p k - q k = 0 := by simp [diff_coeff h, Nat.choose_eq_zero_of_lt hk]

theorem diff_binom (h : Diff p q m c) (j : ℕ) :
    binom p j - binom q j = if j = m then c else 0 := by
  rw [← taylor_binom, ← taylor_binom, ← coeff_sub, ← map_sub, h, taylor_mul, taylor_C]
  have e : taylor (1 : ℝ) ((X-1)^m) = X^m := by
    simp [taylor_apply, pow_comp, sub_comp]
  rw [e, coeff_C_mul_X_pow]

theorem diff_lower (h : Diff p q m c) {j : ℕ} (hj : j < m) : raw p j = raw q j := by
  apply (raw_iff_binom j).mpr _ j le_rfl
  intro i hi
  apply sub_eq_zero.mp
  rw [diff_binom h, if_neg (show i ≠ m by omega)]

theorem diff_top (h : Diff p q m c) :
    raw p m - raw q m = c * (m.factorial : ℝ) := by
  rw [top_difference m (fun _ hj => diff_lower h hj), falling, falling, ← mul_sub,
      diff_binom h, if_pos rfl, mul_comm]

theorem diff_ne (h : Diff p q m c) (hc : c ≠ 0) : p ≠ q := by
  rintro rfl
  have he := diff_top h
  rw [sub_self] at he
  exact mul_ne_zero hc (by positivity : (m.factorial : ℝ) ≠ 0) he.symm

theorem choose_total (hm : m ≤ n) :
    (∑ k : Fin (n+1), (m.choose k.val : ℝ)) = 2^m := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (m.choose k : ℝ))]
  have e : (∑ k ∈ range (m+1), m.choose k) = ∑ k ∈ range (n+1), m.choose k :=
    sum_subset (range_mono (by omega)) (by
      intro k _ hk
      rw [mem_range] at hk
      exact Nat.choose_eq_zero_of_lt (by omega))
  rw [← Nat.cast_sum, ← e, Nat.sum_range_choose]
  norm_num

theorem diff_tv (h : Diff p q m c) (hm : m ≤ n) :
    tv p q = |c| / 2 * 2^m := by
  have e (k : Fin (n+1)) : |p k - q k| = |c| * (m.choose k.val : ℝ) := by
    rw [diff_coeff h, abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity : 0 ≤ (m.choose k.val : ℝ))]
  simp only [tv, e, ← mul_sum, choose_total hm]
  ring

theorem convex_consequences (_hn : 2 ≤ n) {h ε : ℝ} (hh : 0 < h) (he : 0 < ε)
    (hd : Diff p q n (2*h*ε)) :
    (∀ j < n, raw p j = raw q j) ∧
    raw p n - raw q n = 2*h*ε*(n.factorial : ℝ) ∧
    tv p q = 2^n*h*ε ∧ p (Fin.last n) - q (Fin.last n) = 2*h*ε ∧ p ≠ q := by
  have : 0 < (2*h*ε) := by positivity
  refine ⟨fun _ hj => diff_lower hd hj, diff_top hd, ?_, ?_, diff_ne hd this.ne'⟩
  · rw [diff_tv hd le_rfl, abs_of_pos this]
    ring
  · simp [diff_coeff hd]

theorem sign_pair (m k : ℕ) (hk : k ≤ m) :
    (-1 : ℝ)^m * (-1 : ℝ)^(m-k) = (-1 : ℝ)^k := by
  rw [← pow_add, show m + (m-k) = k + 2*(m-k) by omega, pow_add, pow_mul]
  norm_num

theorem band_coeff (hm : 1 ≤ m) (b : ℝ)
    (hd : Diff p q m ((-1 : ℝ)^(m-1)*b / 2^(m+3))) (k : Fin (n+1)) :
    p k - q k = (-1 : ℝ)^(k.val+1)*b / 2^(m+3) * (m.choose k.val : ℝ) := by
  rw [diff_coeff hd]
  by_cases hk : k.val ≤ m
  · have e : (-1 : ℝ)^(m-1) * (-1 : ℝ)^(m-k.val) = (-1 : ℝ)^(k.val+1) := by
      rw [pow_succ, ← sign_pair m k.val hk, show (-1 : ℝ)^m = (-1)^(m-1)*(-1) by
        rw [← pow_succ, Nat.sub_add_cancel hm]]
      ring
    rw [← e]
    ring
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hk)]

theorem band_consequences (hm : 2 ≤ m) (hmn : m ≤ n) {b : ℝ} (hb : 0 < b)
    (hd : Diff p q m ((-1 : ℝ)^(m-1)*b / 2^(m+3))) :
    (∀ j < m, raw p j = raw q j) ∧ p 0 - q 0 = -b/2^(m+3) ∧ tv p q = b/16 ∧ p ≠ q := by
  refine ⟨fun _ hj => diff_lower hd hj, ?_, ?_, diff_ne hd (by
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hb.ne') (by positivity))⟩
  · simp [band_coeff (by omega : 1 ≤ m) b hd]
  · rw [diff_tv hd hmn, abs_div, abs_mul, abs_neg_one_pow, abs_of_pos hb,
        abs_of_pos (by positivity : (0:ℝ) < 2^(m+3)), pow_add]
    field_simp
    ring
end J4A
