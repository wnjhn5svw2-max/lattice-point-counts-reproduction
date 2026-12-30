import J4D

/-! The tent and common vertical phase, before normalization. -/
noncomputable section
namespace J4D
open J4B Set MeasureTheory
open scoped Classical

def boxMeasure : Measure (ℝ × ℝ) := (volume.restrict (Icc (0:ℝ) (1/4))).prod ν

theorem arc_measurable (h : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun z : ℝ × ℝ => J4A.bit (arcBit h (g z.1) z.2)) := by
  have ho : IsOpen {z : ℝ × ℝ | z.2 ∈ phaseArc (g z.1) h} := by
    change IsOpen {z : ℝ × ℝ | ∃ k : ℤ, g z.1 < z.2 + k ∧ z.2 + k < g z.1 + h}
    rw [setOf_exists]
    apply isOpen_iUnion
    intro k
    exact (isOpen_lt (hg.comp continuous_fst) (continuous_snd.add continuous_const)).inter
      (isOpen_lt (continuous_snd.add continuous_const) ((hg.comp continuous_fst).add continuous_const))
  simp only [J4A.bit, arcBit, decide_eq_true_eq]
  exact Measurable.ite ho.measurableSet measurable_const measurable_const

theorem kernel_measurable {p : ℕ} (c : ℕ) (w : J4A.Word p) (h : ℝ) :
    Measurable (fun z : ℝ × ℝ => kernelCount c w z.1 h z.2) := by
  unfold kernelCount
  refine (measurable_const.mul (arc_measurable h (g := fun _ => 0) continuous_const)).add ?_
  apply Finset.measurable_sum
  intro i _
  exact arc_measurable h (g := bitStart i (w i)) (continuous_const.mul continuous_id)

end J4D
