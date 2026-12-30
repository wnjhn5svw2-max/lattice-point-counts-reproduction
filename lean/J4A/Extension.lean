import J4A.Direction

/-! Reflection at a fixed degree is polynomial, including at zero. -/
noncomputable section
namespace J4A
open Polynomial
variable {A B A' B' : ℝ[X]}

theorem separate_groups (h : A+B = A'+B') (g : X*A+B = X*A'+B') :
    A = A' ∧ B = B' := by
  have e : (X-1)*(A-A') = 0 := by
    calc
      _ = (X*A+B - (X*A'+B')) - (A+B - (A'+B')) := by ring
      _ = 0 := by rw [h,g]; ring
  have a := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left x1_ne)
  rw [a] at h
  exact ⟨a,add_left_cancel h⟩

theorem reflect_twice (m : ℕ) (f : ℝ[X]) : reflect m (reflect m f) = f := by
  ext k
  simp

theorem pad_reflect {m : ℕ} (ha : A.natDegree ≤ m) :
    reflect (m+1) (X*A) = reflect m A := by
  rw [Nat.add_comm, reflect_mul X A (F:=1) (by simp) ha, reflect_one_X, one_mul]

theorem reversed_sum {m : ℕ} (ha : A.natDegree ≤ m) (B : ℝ[X]) :
    reflect (m+1) (reflect m A + reflect (m+1) B) = X*A + B := by
  rw [← pad_reflect ha, reflect_add, reflect_twice, reflect_twice]

theorem fixed_band_extension {m : ℕ} (ha : A.natDegree ≤ m) (ha' : A'.natDegree ≤ m)
    (h : A+B = A'+B') (g : reflect m A + reflect (m+1) B = reflect m A' + reflect (m+1) B') :
    A = A' ∧ B = B' ∧ ∀ l : ℕ, X^(l*m)*A + X^(l*(m+1))*B =
                              X^(l*m)*A' + X^(l*(m+1))*B' := by
  have e := congrArg (reflect (m+1)) g
  rw [reversed_sum ha, reversed_sum ha'] at e
  obtain ⟨rfl,rfl⟩ := separate_groups h e
  exact ⟨rfl,rfl,fun _ => rfl⟩

end J4A
