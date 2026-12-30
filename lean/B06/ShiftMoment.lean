import J4D

/-! Unnormalized low moments after adding a constant on the full-column group.
The extra summand is independent of the bit attached to it. -/
noncomputable section
namespace J4D

theorem kernel_moment_shift {p : ℕ} (c m : ℕ) (t h v : ℝ) {j : ℕ} (hj : j < p) :
    (∑ w ∈ J4A.evenWords p, (↑(m + kernelCount c w t h v) : ℝ)^j) -
    (∑ w ∈ J4A.oddWords p, (↑(m + kernelCount c w t h v) : ℝ)^j) = 0 := by
  let idx : Option (Fin p) → Fin p
    | none => ⟨0, by omega⟩
    | some i => i
  let A : Option (Fin p) → Bool → ℝ
    | none, _ => (m:ℝ) + (c:ℝ) * arcR h 0 v
    | some i, b => arcR h (bitStart i b t) v
  have eq (w : J4A.Word p) :
      (∑ i : Option (Fin p), A i (w (idx i))) = (↑(m + kernelCount c w t h v) : ℝ) := by
    rw [Fintype.sum_option, Nat.cast_add, kernel_count_cast, ← add_assoc]
  apply sub_eq_zero.mpr
  simpa only [eq] using J4A.parity_power_sums idx A j hj

end J4D
