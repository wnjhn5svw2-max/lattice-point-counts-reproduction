import J4A.Hinge
import J4A.Difference
import J4A.Direction

/-! Arithmetic checks only. No assertion here derives a distribution from a polygon. -/
noncomputable section
namespace J4A
open Polynomial Finset

def bandEven : W 3 := ![38/64,12/64,6/64,8/64]
def bandOdd : W 3 := ![39/64,9/64,9/64,7/64]
def bandHalf : W 3 := ![11/32,5/32,5/32,11/32]
def convexX (h : ℝ) : W 3 := ![1-h/2,0,h/2,0]
def convexY (h : ℝ) : W 3 := ![1-7*h/12,h/4,h/4,h/12]
def negA : W 2 := ![3/4,0,1/4]
def negB : W 2 := ![1/2,1/2,0]

@[simp] theorem at_two (x y z w : ℝ) : ![x,y,z,w] 2 = z := rfl
@[simp] theorem at_three (x y z w : ℝ) : ![x,y,z,w] 3 = w := rfl
@[simp] theorem at_last (x y z : ℝ) : ![x,y,z] 2 = z := rfl

theorem cubic_check (p q : W 3) (c : ℝ) (h0 : p 0 - q 0 = -c)
    (h1 : p 1 - q 1 = 3*c) (h2 : p 2 - q 2 = -(3*c)) (h3 : p 3 - q 3 = c) :
    pgf p - pgf q = C c * (X-1)^3 := by
  have e : pgf p - pgf q = ∑ k, C (p k - q k) * X^k.val := by
    simp only [pgf, map_sub, sub_mul, sum_sub_distrib]
  rw [e, Fin.sum_univ_four, h0, h1, h2, h3]
  rw [show (3 : Fin 4).val = 3 by rfl]
  norm_num [show C (3:ℝ) = 3 by exact map_ofNat _ _]
  ring

theorem band_quarter :
    IsProb bandEven ∧ IsProb bandOdd ∧ raw bandEven 1 = 3/4 ∧ raw bandOdd 1 = 3/4 ∧
    variance bandEven = 9/8 ∧ variance bandOdd = 9/8 ∧
    pgf bandEven - pgf bandOdd = C (1/64 : ℝ) * (X-1)^3 ∧
    tv bandEven bandOdd = 1/16 ∧ bandEven 0 - bandOdd 0 = -(1/64) := by
  have hp : pgf bandEven - pgf bandOdd = C (1/64 : ℝ) * (X-1)^3 := by
    apply cubic_check <;> norm_num [bandEven, bandOdd]
  rw [hp]
  norm_num [IsProb, mass, raw, variance, tv, Fin.sum_univ_succ, bandEven, bandOdd, abs_of_neg]
  refine ⟨?_, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num
  · intro k; fin_cases k <;> norm_num
  · rw [abs_of_pos (by norm_num : 0 < (3:ℝ)/64),abs_of_pos (by norm_num : 0 < (1:ℝ)/64)]
    norm_num

theorem band_half :
    IsProb bandHalf ∧ raw bandHalf 1 = 3/2 ∧ variance bandHalf = 13/8 ∧
    tv bandHalf bandHalf = 0 ∧ bandHalf 3 = 11/32 := by
  norm_num [IsProb, mass, raw, variance, tv, Fin.sum_univ_succ, bandHalf]
  intro k
  fin_cases k <;> norm_num

theorem convex_laws {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    IsProb (convexX h) ∧ IsProb (convexY h) ∧
    raw (convexX h) 1 = h ∧ raw (convexY h) 1 = h ∧
    variance (convexX h) = 2*h-h^2 ∧ variance (convexY h) = 2*h-h^2 ∧
    pgf (convexY h) - pgf (convexX h) = C (h/12) * (X-1)^3 ∧
    raw (convexY h) 3 - raw (convexX h) 3 = h/2 ∧ tv (convexY h) (convexX h) = h/3 := by
  have hx : IsProb (convexX h) := by
    constructor
    · intro i
      fin_cases i <;> norm_num [convexX] <;> linarith
    · norm_num [mass, convexX, Fin.sum_univ_succ]
  have hy : IsProb (convexY h) := by
    constructor
    · intro i
      fin_cases i <;> norm_num [convexY] <;> linarith
    · norm_num [mass, convexY, Fin.sum_univ_succ]
      ring
  refine ⟨hx,hy,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [raw, convexX, Fin.sum_univ_succ]
  · norm_num [raw, convexY, Fin.sum_univ_succ]
    ring
  · norm_num [variance, raw, convexX, Fin.sum_univ_succ]
    ring
  · norm_num [variance, raw, convexY, Fin.sum_univ_succ]
    ring
  · apply cubic_check <;> norm_num [convexY, convexX] <;> ring
  · norm_num [raw, convexY, convexX, Fin.sum_univ_succ]
    ring
  · simp only [tv, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [convexY, convexX]
    rw [abs_of_nonpos (show h/2-7*h/12 ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ h/4 by linarith),
      abs_of_nonpos (show h/4-h/2 ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ h/12 by linarith)]
    ring

theorem different_examples :
    |convexY (1/4) 0 - convexX (1/4) 0| = 1/48 ∧
    |bandEven 0 - bandOdd 0| = 1/64 ∧ convexX (1/2) 3 = 0 ∧ convexY (1/2) 3 = 1/24 := by
  norm_num [convexX, convexY, bandEven, bandOdd]

theorem negative_control :
    IsProb negA ∧ IsProb negB ∧ raw negA 1 = 1/2 ∧ raw negB 1 = 1/2 ∧
    variance negA = 3/4 ∧ variance negB = 1/4 ∧ negA ≠ negB := by
  have h : negA ≠ negB := by
    intro e
    have he := congrFun e 0
    norm_num [negA,negB] at he
  refine ⟨?_,?_,?_,?_,?_,?_,h⟩
  all_goals norm_num [IsProb, mass, variance, raw, negA, negB, Fin.sum_univ_succ]
  all_goals intro i; fin_cases i <;> norm_num

end J4A
