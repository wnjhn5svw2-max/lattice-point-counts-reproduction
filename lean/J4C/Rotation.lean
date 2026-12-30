import J4B

/-! One rotation of the shared vertical coordinate, including the wrap at zero. -/
noncomputable section
namespace J4C
open J4B MeasureTheory Set

def turn (h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1, Int.fract (z.2 - h))

theorem measurable_shift_fract (h : ℝ) : Measurable (fun v : ℝ => Int.fract (v - h)) := by
  have hf : Measurable (Int.floor : ℝ → ℤ) := by
    apply measurable_to_countable
    intro k
    rw [Int.preimage_floor_singleton]
    exact measurableSet_Ico
  have hc : Measurable (fun k : ℤ => (k : ℝ)) := measurable_of_countable _
  exact (measurable_id.sub_const h).sub (hc.comp (hf.comp (measurable_id.sub_const h)))

theorem unit_split {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ν s = volume (s ∩ Ico 0 r) + volume (s ∩ Ico r 1) := by
  rw [ν, Measure.restrict_apply hs, unitI, ← Ico_union_Ico_eq_Ico hr.1 hr.2, inter_union_distrib_left]
  refine measure_union ?_ (hs.inter measurableSet_Ico)
  exact disjoint_left.mpr (fun _ hx hy => (not_lt.mpr hy.2.1) hx.2.2)

theorem shift_fract_preserving {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    MeasurePreserving (fun v : ℝ => Int.fract (v - h)) ν ν := by
  have hm := measurable_shift_fract h
  refine ⟨hm, ?_⟩
  ext s hs
  have first : ((fun v : ℝ => Int.fract (v - h)) ⁻¹' s ∩ Ico 0 h) =
      (fun v : ℝ => v + (1 - h)) ⁻¹' (s ∩ Ico (1-h) 1) := by
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_Ico]
    have iff : 0 ≤ v ∧ v < h ↔ 1 - h ≤ v + (1 - h) ∧ v + (1 - h) < 1 := by
      constructor <;> intro i <;> constructor <;> linarith [i.1,i.2]
    by_cases hv : 0 ≤ v ∧ v < h
    · have he : Int.fract (v - h) = v + (1 - h) := by
        rw [← Int.fract_add_one, Int.fract_eq_self.mpr, show v - h + 1 = v + (1 - h) by ring]
        constructor <;> linarith [hv.1, hv.2, hh.2]
      rw [he, iff]
    · simp only [hv, mt iff.mpr hv, and_false]
  have second : ((fun v : ℝ => Int.fract (v - h)) ⁻¹' s ∩ Ico h 1) =
      (fun v : ℝ => v + -h) ⁻¹' (s ∩ Ico 0 (1-h)) := by
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_Ico]
    have iff : h ≤ v ∧ v < 1 ↔ 0 ≤ v + -h ∧ v + -h < 1 - h := by
      constructor <;> intro i <;> constructor <;> linarith [i.1,i.2]
    by_cases hv : h ≤ v ∧ v < 1
    · have he := (Int.fract_eq_self (a := v-h)).mpr
        (show 0 ≤ v-h ∧ v-h < 1 by constructor <;> linarith [hv.1,hv.2,hh.1])
      rw [he, sub_eq_add_neg v h, iff]
    · simp only [hv, mt iff.mpr hv, and_false]
  have hr : 1-h ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [hh.1,hh.2]
  rw [Measure.map_apply hm hs, unit_split ⟨hh.1.le,hh.2.le⟩ (hm hs), unit_split hr hs,
    first, second, measure_preimage_add_right, measure_preimage_add_right, add_comm]

theorem turn_preserving {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    MeasurePreserving (turn h) μ μ :=
  (MeasurePreserving.id ν).prod (shift_fract_preserving hh)

end J4C
