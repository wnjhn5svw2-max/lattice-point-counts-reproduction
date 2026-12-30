import J4A.Basic

/-! Hinge formulas are identities of finite sums. No one-row geometry is assumed. -/
noncomputable section
namespace J4A
open Polynomial Finset
variable {n : ℕ}

theorem cast_hinge (k d : ℕ) : ((k - d : ℕ) : ℝ) = max ((k : ℝ) - d) 0 := by
  rcases le_total d k with h|h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

theorem hinge_zero (p : W n) : hinge p 0 = raw p 1 := by simp [hinge, raw]

theorem hinge_end (p : W n) {d : ℕ} (h : n ≤ d) : hinge p d = 0 := by
  apply sum_eq_zero
  intro k _
  simp [Nat.sub_eq_zero_of_le (show k.val ≤ d by omega)]

theorem tail_zero (p : W n) : tail p 0 = mass p := by simp [tail, mass]

theorem tail_hinge (p : W n) (d : ℕ) : tail p (d+1) = hinge p d - hinge p (d+1) := by
  simp only [tail, hinge, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  split_ifs with h
  · rw [show k.val - d = k.val - (d+1) + 1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  · simp [Nat.sub_eq_zero_of_le (show k.val ≤ d by omega),
          Nat.sub_eq_zero_of_le (show k.val ≤ d+1 by omega)]

theorem tail_step (p : W n) (k : Fin (n+1)) :
    tail p k.val - tail p (k.val+1) = p k := by
  rw [tail, tail, ← sum_sub_distrib, sum_eq_single k]
  · simp
  · intro i _ hi
    have : i.val ≠ k.val := fun h => hi (Fin.ext h)
    split_ifs <;> first | omega | exact sub_self _
  · simp

theorem mass_at_zero (p : W n) : p 0 = mass p - hinge p 0 + hinge p 1 := by
  have h := tail_step p 0
  rw [Fin.val_zero, tail_zero, tail_hinge] at h
  rw [← h]
  ring

theorem mass_at_pos (p : W n) (k : Fin (n+1)) (hk : 0 < k.val) :
    p k = hinge p (k.val-1) - 2 * hinge p k.val + hinge p (k.val+1) := by
  have h := tail_hinge p (k.val-1)
  rw [Nat.sub_add_cancel hk] at h
  rw [← tail_step p k, h, tail_hinge]
  ring

theorem telescope (a : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range (m+1), C (a i - a (i+1)) * X^i) =
    C (a 0) + (X-1) * (∑ i ∈ range m, C (a (i+1)) * X^i) - C (a (m+1)) * X^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => C (a (i+1)) * X^i), map_sub, pow_succ]
    ring

theorem pgf_tail (p : W n) :
    pgf p = C (mass p) + (X-1) * ∑ i ∈ range n, C (tail p (i+1)) * X^i := by
  have e : tail p (n+1) = 0 := by rw [tail_hinge, hinge_end p le_rfl, hinge_end p (by omega), sub_self]
  have h := telescope (tail p) n
  rw [tail_zero, e, map_zero, zero_mul, sub_zero, ← Fin.sum_univ_eq_sum_range] at h
  simpa only [tail_step, pgf] using h

def hingePoly (p : W n) : ℝ[X] :=
  ∑ i ∈ range (n-1), C (hinge p (i+1)) * X^i

theorem row_poly (p : W n) :
    pgf p = C (mass p) + (X-1) * C (hinge p 0) + (X-1)^2 * hingePoly p := by
  rw [pgf_tail]
  cases n with
  | zero => simp [hingePoly, hinge_end p le_rfl]
  | succ m =>
    have h := telescope (hinge p) m
    rw [hinge_end p (d := m+1) le_rfl, map_zero, zero_mul, sub_zero] at h
    simp only [tail_hinge, h, hingePoly, Nat.add_sub_cancel]
    ring

theorem row_prob {p : W n} (hp : IsProb p) :
    pgf p = 1 + (X-1) * C (hinge p 0) + (X-1)^2 * hingePoly p := by
  rw [row_poly, hp.2, map_one]

theorem row_difference (p q : W n) (hm : mass p = mass q) (ha : raw p 1 = raw q 1) :
    pgf p - pgf q = (X-1)^2 * (hingePoly p - hingePoly q) := by
  rw [row_poly, row_poly q, hinge_zero, hinge_zero, hm, ha]
  ring

theorem row_scaled {p q : W n} (hp : IsProb p) (hq : IsProb q) (h : ℝ)
    (hs : ∀ d, hinge p d = h * hinge q d) :
    pgf p = 1 + C h * (pgf q - 1) := by
  have e : hingePoly p = C h * hingePoly q := by
    simp only [hingePoly, hs, map_mul, mul_sum, mul_assoc]
  rw [row_prob hp, row_prob hq, e, hs, map_mul]
  ring

end J4A
