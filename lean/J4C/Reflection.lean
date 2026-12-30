import J4C.Groups
import J4C.Complement
import J4C.Rotation

/-! The rotation keeps the horizontal coordinate, hence the group.
Compare the full masses of individual joint events, even for null groups. -/
noncomputable section
namespace J4C
open J4B Set MeasureTheory Polynomial

variable {a h : ℝ} {Y Z : ℝ × ℝ → ℕ}

theorem joint_measurable (a : ℝ) (hY : Measurable Y) (j k : ℕ) :
    MeasurableSet {z | M a z = j ∧ Y z = k} :=
  (group_measurable a j).inter (hY (measurableSet_singleton k))

theorem turn_group (a h : ℝ) (z : ℝ × ℝ) : M a (turn h z) = M a z := rfl

theorem complementary_events (hh : h ∈ Ioo (0:ℝ) 1) (hZ : Measurable Z)
    (hc : ∀ᵐ z ∂μ, Y z + Z (turn h z) = M a z) {j k : ℕ} (hk : k ≤ j) :
    μ.real {z | M a z = j ∧ Z z = k} =
    μ.real {z | M a z = j ∧ Y z = j-k} := by
  rw [← (turn_preserving hh).measureReal_preimage (joint_measurable a hZ j k).nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [hc] with z hz
  apply propext
  change (M a (turn h z) = j ∧ Z (turn h z) = k) ↔ (M a z = j ∧ Y z = j-k)
  rw [turn_group]
  exact and_congr_right fun hj => by omega

theorem reflect_part (hh : h ∈ Ioo (0:ℝ) 1) (hZ : Measurable Z)
    (hc : ∀ᵐ z ∂μ, Y z + Z (turn h z) = M a z) (j : ℕ) :
    part a j Z = reflect j (part a j Y) := by
  ext k
  rw [coeff_reflect]
  by_cases hk : k ≤ j
  · rw [revAt_le hk, part_coeff_le _ _ _ _ hk, part_coeff_le _ _ _ _ (Nat.sub_le j k)]
    exact complementary_events hh hZ hc hk
  · have hlt := lt_of_not_ge hk
    rw [revAt_eq_self_of_lt hlt,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (part_degree a j Y) hlt),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (part_degree a j Z) hlt)]

theorem reflect_band (a : ℝ) (F : ℝ → ℝ) (hc : Continuous F)
    (hh : h ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    part a j (count (band a F hc (1-h))) =
      reflect j (part a j (count (band a F hc h))) :=
  reflect_part hh (count_measurable _) (band_complement a F hc hh) j

end J4C
