import J4B

/-! The real evaluation formula for separating the two unnormalized groups. -/
noncomputable section
namespace J4C
open Polynomial

theorem mix_eval {m : ℕ} {A B P Q : ℝ[X]} (ha : A.natDegree ≤ m)
    (hb : B.natDegree ≤ m+1) (hp : P = A+B)
    (hq : Q = reflect m A + reflect (m+1) B) {z : ℝ} (hz : z ≠ 0) (hn : z ≠ 1) :
    A.eval z = (z^(m+1)*Q.eval z⁻¹ - P.eval z)/(z-1) ∧
    B.eval z = P.eval z - A.eval z := by
  letI := invertibleOfNonzero hz
  have rev (n : ℕ) (f : ℝ[X]) (hf : f.natDegree ≤ n) :
      (reflect n f).eval z⁻¹ * z^n = f.eval z := by
    rw [← invOf_eq_inv z]
    exact eval₂_reflect_mul_pow (RingHom.id ℝ) z n f hf
  have mix : z^(m+1)*Q.eval z⁻¹ = z*A.eval z + B.eval z := by
    rw [hq, eval_add, mul_comm, add_mul, rev _ _ hb, pow_succ, ← mul_assoc,
      rev _ _ ha, mul_comm]
  rw [hp, eval_add, mix, eq_div_iff (sub_ne_zero.mpr hn)]
  constructor <;> ring

end J4C
