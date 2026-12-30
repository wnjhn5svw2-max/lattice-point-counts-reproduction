import J4B.Models

/-! Area from vertical sections. No bound on the total vertical span is needed. -/
noncomputable section
namespace J4B
open MeasureTheory Set
open scoped ENNReal

variable {a : ℝ}

/-- Tonelli for the open region. The positive part handles empty or reversed sections. -/
theorem region_volume (S : Strip a) :
    volume (region S) = ∫⁻ x in Ioo 0 a, ENNReal.ofReal (S.hi x - S.lo x) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (region_open S).measurableSet,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Ioo 0 a
  · have e : Prod.mk x ⁻¹' region S = Ioo (S.lo x) (S.hi x) := by
      ext y
      simp only [mem_preimage, region, mem_setOf, hx.1, hx.2, true_and, mem_Ioo]
    rw [e, Real.volume_Ioo, indicator_of_mem hx]
  · have e : Prod.mk x ⁻¹' region S = ∅ := by
      exact eq_empty_of_forall_not_mem (fun _ hy => hx ⟨hy.1,hy.2.1⟩)
    rw [e, measure_empty, indicator_of_not_mem hx]

theorem region_area (S : Strip a) :
    volume.real (region S) = ∫ x in Ioo 0 a, max (S.hi x - S.lo x) 0 := by
  have hcont : Continuous (fun x => max (S.hi x - S.lo x) 0) :=
    (S.chi.sub S.clo).max continuous_const
  rw [measureReal_def, region_volume, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => le_max_right (S.hi x - S.lo x) (0 : ℝ)))
    hcont.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro x
  rcases le_total 0 (S.hi x - S.lo x) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

theorem body_volume_eq_region (K : Strip a) :
    volume (body K) = volume (region K) := by
  rw [region_volume, Measure.restrict_congr_set Ioo_ae_eq_Icc, Measure.volume_eq_prod,
    Measure.prod_apply (body_closed K).measurableSet, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Icc 0 a
  · have e : Prod.mk x ⁻¹' body K = Icc (K.lo x) (K.hi x) := by
      ext y
      simp only [mem_preimage, body, mem_setOf, hx.1, hx.2, true_and, mem_Icc]
    rw [e, Real.volume_Icc, indicator_of_mem hx]
  · have e : Prod.mk x ⁻¹' body K = ∅ := by
      exact eq_empty_of_forall_not_mem (fun _ hy => hx ⟨hy.1,hy.2.1⟩)
    rw [e, measure_empty, indicator_of_not_mem hx]

theorem band_area (ha : 0 < a) (ψ : ℝ → ℝ) (hψ : Continuous ψ) {h : ℝ} (h0 : 0 < h) :
    volume.real (region (band a ψ hψ h)) = a * h := by
  simp_rw [region_area, band_thickness, max_eq_left h0.le]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le ha.le, sub_zero, smul_eq_mul]

/-- The shear cancels in the section length, at positive height of any size. -/
theorem vertical_area (K : Strip a) (s : ℝ) {h : ℝ} (h0 : 0 < h) :
    volume.real (region (vertical K s h)) = h * volume.real (body K) := by
  rw [measureReal_def, measureReal_def, body_volume_eq_region, region_volume, region_volume]
  simp_rw [vertical_thickness, ENNReal.ofReal_mul h0.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0.le]

end J4B
