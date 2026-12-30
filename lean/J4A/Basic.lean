import J4A.Imports

/-! Finite real weights, with no implicit positivity or normalization. -/
noncomputable section
namespace J4A
open Polynomial Finset
abbrev W (n : ℕ) := Fin (n+1) → ℝ
variable {n : ℕ}

def mass (p : W n) : ℝ := ∑ k, p k
def IsProb (p : W n) : Prop := (∀ k, 0 ≤ p k) ∧ mass p = 1
def raw (p : W n) (j : ℕ) : ℝ := ∑ k, p k * (k.val : ℝ)^j
def binom (p : W n) (j : ℕ) : ℝ := ∑ k, p k * (k.val.choose j : ℝ)
def falling (p : W n) (j : ℕ) : ℝ := (j.factorial : ℝ) * binom p j
def variance (p : W n) := raw p 2 - raw p 1 ^ 2
def tv (p q : W n) : ℝ := (∑ k, |p k - q k|) / 2
def pgf (p : W n) : ℝ[X] := ∑ k, C (p k) * X^k.val
def hinge (p : W n) (d : ℕ) : ℝ := ∑ k, p k * ((k.val - d : ℕ) : ℝ)
def tail (p : W n) (d : ℕ) : ℝ := ∑ k, if d ≤ k.val then p k else 0

theorem raw_zero (p : W n) : raw p 0 = mass p := by simp [raw, mass]
theorem binom_zero (p : W n) : binom p 0 = mass p := by simp [binom, mass]
theorem binom_zero_prob {p : W n} (hp : IsProb p) : binom p 0 = 1 :=
  (binom_zero p).trans hp.2
theorem binom_one (p : W n) : binom p 1 = raw p 1 := by simp [raw, binom]

theorem binom_above (p : W n) {j : ℕ} (hj : n < j) : binom p j = 0 := by
  apply sum_eq_zero
  intro k _
  simp [Nat.choose_eq_zero_of_lt (show k.val < j by omega)]

theorem falling_above (p : W n) {j : ℕ} (hj : n < j) : falling p j = 0 := by
  simp [falling, binom_above p hj]

theorem pgf_coeff (p : W n) (k : Fin (n+1)) : (pgf p).coeff k.val = p k := by
  simp [pgf, finset_sum_coeff, coeff_C_mul_X_pow, Fin.val_inj]

theorem pgf_degree (p : W n) : (pgf p).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [pgf, finset_sum_coeff]
  apply sum_eq_zero
  intro k _
  rw [coeff_C_mul_X_pow, if_neg (show j ≠ k.val by omega)]

theorem pgf_injective {p q : W n} (h : pgf p = pgf q) : p = q := by
  funext k
  rw [← pgf_coeff p k, ← pgf_coeff q k, h]

theorem reconstruct (f : ℝ[X]) (h : f.natDegree ≤ n) :
    pgf (n := n) (fun k => f.coeff k.val) = f := by
  ext k
  by_cases hk : k < n+1
  · exact pgf_coeff (fun i : Fin (n+1) => f.coeff i.val) ⟨k,hk⟩
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pgf_degree _) (by omega)),
        coeff_eq_zero_of_natDegree_lt (by omega)]

theorem pgf_one (p : W n) : (pgf p).eval 1 = mass p := by
  simp [pgf, mass, eval_finset_sum]

theorem taylor_binom (p : W n) (j : ℕ) :
    (taylor 1 (pgf p)).coeff j = binom p j := by
  simp only [pgf, map_sum, C_mul_X_pow_eq_monomial, taylor_monomial, finset_sum_coeff,
    coeff_C_mul, coeff_X_add_C_pow, one_pow, one_mul, binom]

theorem pgf_binom (p : W n) :
    pgf p = ∑ j : Fin (n+1), C (binom p j.val) * (X-1)^j.val := by
  have h := reconstruct (n := n) (taylor 1 (pgf p)) (by rw [natDegree_taylor]; exact pgf_degree p)
  simp only [taylor_binom] at h
  have e := congrArg (taylor (-1 : ℝ)) h
  rw [taylor_taylor, neg_add_cancel, taylor_zero] at e
  simpa only [pgf, map_sum, C_mul_X_pow_eq_monomial, taylor_monomial, map_neg,
    map_one, ← sub_eq_add_neg, taylor_binom] using e.symm

theorem pgf_derivative (p : W n) : (derivative (pgf p)).eval 1 = raw p 1 := by
  rw [← taylor_coeff_one, taylor_binom, binom_one]

theorem pgf_iterate (p : W n) (j : ℕ) :
    ((derivative^[j]) (pgf p)).eval 1 = falling p j := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul,
    nsmul_eq_mul, ← taylor_coeff, taylor_binom]
  rfl

theorem variance_binom (p : W n) :
    variance p = 2 * binom p 2 + binom p 1 - binom p 1 ^ 2 := by
  have b : raw p 2 = 2 * binom p 2 + raw p 1 := by
    simp only [raw, binom, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have h := descPochhammer_eval_eq_descFactorial ℝ k.val 2
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    norm_num [descPochhammer, Nat.factorial] at h
    linarith only [congrArg (fun x : ℝ => p k * x) h]
  rw [variance, b, binom_one]
end J4A
