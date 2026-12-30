import J4A.Direction
import J4A.Hinge

/-! Explicit interpolation and the conditional interface for the overlap construction. -/
noncomputable section
namespace J4A
open Polynomial Finset
variable {n : ℕ}
def indicatorPoly (k : Fin (n+1)) : ℝ[X] :=
  ∏ i ∈ univ.erase k, C ((k.val : ℝ) - i.val)⁻¹ * (X-C (i.val : ℝ))

theorem denominator_ne (k i : Fin (n+1)) (hi : i ≠ k) :
    (k.val : ℝ) - i.val ≠ 0 :=
  sub_ne_zero.mpr fun h => hi (Fin.ext (Nat.cast_injective h.symm))

theorem indicator_degree (k : Fin (n+1)) : (indicatorPoly k).natDegree ≤ n := by
  unfold indicatorPoly
  apply le_trans (natDegree_prod_le _ _)
  calc
    _ ≤ ∑ _i ∈ (univ.erase k), (1:ℕ) := by
      apply sum_le_sum
      intro i _
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
    _ = n := by simp [card_erase_of_mem]

theorem indicator_eval (k i : Fin (n+1)) :
    (indicatorPoly k).eval (i.val : ℝ) = if i = k then 1 else 0 := by
  rw [indicatorPoly,eval_prod]
  split_ifs with h
  · subst i
    apply prod_eq_one
    intro i hi
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    exact inv_mul_cancel₀ (denominator_ne k i (mem_erase.mp hi).1)
  · apply prod_eq_zero (mem_erase.mpr ⟨h,mem_univ i⟩)
    simp

theorem indicator_mass (p : W n) (k : Fin (n+1)) :
    (∑ i, p i * (indicatorPoly k).eval (i.val : ℝ)) = p k := by
  simp [indicator_eval]

theorem lagrange_recover (p : W n) (k : Fin (n+1)) :
    p k = ∑ j ∈ range (n+1), (indicatorPoly k).coeff j * raw p j := by
  rw [← indicator_mass p k]
  simp only [eval_eq_sum_range' (Nat.lt_succ_of_le (indicator_degree k)), raw, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem variance_central {p : W n} (hp : IsProb p) :
    variance p = ∑ k, p k * ((k.val : ℝ) - raw p 1)^2 := by
  have e (k : Fin (n+1)) : p k * ((k.val : ℝ) - raw p 1)^2 =
      p k * (k.val : ℝ)^2 - (p k * (k.val : ℝ)^1) * (2*raw p 1) + p k * (raw p 1)^2 := by ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul]
  change variance p = raw p 2 - raw p 1 * (2*raw p 1) + mass p * (raw p 1)^2
  rw [hp.2, variance]
  ring

theorem pgf_probability {p : W n} (hp : IsProb p) :
    pgf p = 1 + ∑ j : Fin n, C (binom p (j.val+1)) * (X-1)^(j.val+1) := by
  rw [pgf_binom, Fin.sum_univ_succ]
  simp only [Fin.val_zero, binom_zero_prob hp, map_one, pow_zero, mul_one, Fin.val_succ]

theorem hinge_coordinates {p q : W n} (hn : 2 ≤ n) (hm : mass p = mass q)
    (ha : raw p 1 = raw q 1) (h : ℝ) (u : W (n-2))
    (hs : ∀ i, hinge p (i.val+1) - hinge q (i.val+1) = 2*h*u i) :
    pgf p - pgf q = coord (n:=n) (2*h) u := by
  have e : hingePoly p - hingePoly q = C (2*h) * pgf u := by
    unfold hingePoly
    rw [show n-1 = n-2+1 by omega, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
        ← sum_sub_distrib, pgf, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← sub_mul, ← map_sub, hs i, map_mul, mul_assoc]
  rw [row_difference p q hm ha, e, coord, mul_left_comm]

theorem convex_from_hinges {p q : W n} (hn : 2 ≤ n) (hm : mass p = mass q)
    (ha : raw p 1 = raw q 1) (h δ : ℝ)
    (hs : ∀ i : Fin (n-2+1), hinge p (i.val+1) - hinge q (i.val+1) =
      2*h*direction (n-2) δ i) :
    Diff p q n (2*h*epsilon (n-2) δ) := by
  unfold Diff
  rw [hinge_coordinates hn hm ha h _ hs, threshold_direction hn]
end J4A
