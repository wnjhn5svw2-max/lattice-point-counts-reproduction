import J4A.Examples
import J4A.Sharp

noncomputable section
namespace J4A
open Polynomial Finset

theorem zero_support :
    IsProb (n:=0) ![1] ∧ raw (n:=0) ![1] 0 = 1 ∧ binom (n:=0) ![1] 1 = 0 ∧
    hingePoly (n:=0) ![1] = 0 ∧ pgf (n:=0) ![1] = 1 := by
  norm_num [IsProb, mass, raw, pgf, binom, hingePoly, Fin.sum_univ_succ, Nat.choose]

theorem one_support :
    IsProb (n:=1) ![0,1] ∧ raw (n:=1) ![0,1] 2 = 1 ∧
    binom (n:=1) ![0,1] 2 = 0 ∧ falling (n:=1) ![0,1] 2 = 0 ∧
    hingePoly (n:=1) ![0,1] = 0 ∧ raw (n:=1) ![0,1] 1 = 1 := by
  norm_num [IsProb, mass, raw, falling, binom, hingePoly, Fin.sum_univ_succ, Nat.choose]
  intro k; fin_cases k <;> norm_num

theorem two_support :
    IsProb negA ∧ IsProb negB ∧ Diff negA negB 2 (1/4) ∧
    raw negA 2 - raw negB 2 = 1/2 ∧ binom negA 3 = 0 ∧ direction 0 1 0 = 1 := by
  refine ⟨negative_control.1,negative_control.2.1,?_,?_,binom_above _ (by decide),?_⟩
  · unfold Diff
    ext i
    by_cases h : i < 3
    · let k : Fin (2+1) := ⟨i,h⟩
      change (pgf negA - pgf negB).coeff k.val = (C (1/4 : ℝ)*(X-1)^2).coeff k.val
      rw [coeff_sub, pgf_coeff, pgf_coeff, power_coeff]
      generalize k = j
      fin_cases j <;> norm_num [negA,negB,Nat.choose]
    · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pgf_degree _) (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pgf_degree _) (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degree_power _ _) (by omega)), sub_zero]
  · norm_num [raw,negA,negB,Fin.sum_univ_succ]
  · norm_num [direction,epsilon,peak]

theorem padded_order :
    ∃ p q : W 3, IsProb p ∧ IsProb q ∧ Diff p q 2 (1/2) ∧
       p (Fin.last 3) - q (Fin.last 3) = 0 ∧ tv p q = 1 := by
  let p : W 3 := ![1/2,0,1/2,0]
  let q : W 3 := ![0,1,0,0]
  have e : Diff p q 2 (1/2) := by
    unfold Diff
    ext i
    by_cases h : i < 4
    · let k : Fin (3+1) := ⟨i,h⟩
      change (pgf p - pgf q).coeff k.val = (C (1/2 : ℝ)*(X-1)^2).coeff k.val
      rw [coeff_sub, pgf_coeff, pgf_coeff, power_coeff]
      generalize k = j
      fin_cases j <;> norm_num [p,q,Nat.choose]
    · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pgf_degree _) (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pgf_degree _) (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degree_power _ _) (by omega)), sub_zero]
  refine ⟨p,q,?_,?_,e,diff_above e _ (by decide),?_⟩
  · norm_num [IsProb,p,mass,Fin.sum_univ_succ]; intro i; fin_cases i <;> norm_num
  · norm_num [IsProb,q,mass,Fin.sum_univ_succ]; intro i; fin_cases i <;> norm_num
  · rw [diff_tv e (by decide), abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    norm_num

theorem zero_polynomial :
    (0 : ℝ[X]).natDegree = 0 ∧ (∃! f : ℝ[X], f.natDegree ≤ 0 ∧ 0 = (X-1)^2 * f) := by
  refine ⟨by simp, (double_factor (n:=2) (by decide) 0 (by simp)).mp ?_⟩
  simp

theorem unit_height :
    IsProb (convexY 1) ∧ tv (convexY 1) (convexX 1) = 1/3 := by
  have h := convex_laws (h:=1) (by norm_num) le_rfl
  exact ⟨h.2.1,h.2.2.2.2.2.2.2.2⟩
end J4A
