import J4D.Bridge

/-! The whole tent pushforward, not just a finite set of tested values. -/
noncomputable section
namespace J4D
open Set MeasureTheory
open scoped ENNReal

theorem tent_map {l d : ℝ} (hd : 0 < d) :
    Measure.map (tent l d) (volume.restrict (Icc l (l+d))) =
      ENNReal.ofReal (4*d) • volume.restrict (Icc (0:ℝ) (1/4)) := by
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply (tent_continuous l d).measurable measurableSet_Iic,
    Measure.restrict_apply ((tent_continuous l d).measurable measurableSet_Iic),
    Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  have hpre : (tent l d ⁻¹' Iic y) ∩ Icc l (l+d) =
      {x | x ∈ Icc l (l+d) ∧ tent l d x ≤ y} := by
    ext x
    simp [and_comm]
  rw [hpre]
  by_cases hy : y < 0
  · have e : {x | x ∈ Icc l (l+d) ∧ tent l d x ≤ y} = ∅ := by
      apply Set.eq_empty_of_forall_not_mem
      intro x hx
      exact (not_le_of_gt hy) ((tent_bounds hd).1.trans hx.2)
    have e' : Iic y ∩ Icc (0:ℝ) (1/4) = ∅ := by
      apply Set.eq_empty_of_forall_not_mem
      intro x hx
      exact (not_le_of_gt hy) (hx.2.1.trans hx.1)
    rw [e,e',measure_empty,mul_zero]
  by_cases hy' : 1/4 < y
  · have e : {x | x ∈ Icc l (l+d) ∧ tent l d x ≤ y} = Icc l (l+d) := by
      ext x
      exact and_iff_left ((tent_bounds hd).2.trans hy'.le)
    have e' : Iic y ∩ Icc (0:ℝ) (1/4) = Icc 0 (1/4) := by
      ext x
      exact and_iff_right_of_imp (fun h => h.2.trans hy'.le)
    rw [e,e',Real.volume_Icc,Real.volume_Icc, show l+d-l=d by ring,sub_zero,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*d)]
    congr 1
    ring
  · have hy0 := le_of_not_gt hy
    have hy1 := le_of_not_gt hy'
    have e : Iic y ∩ Icc (0:ℝ) (1/4) = Icc 0 y := by
      ext x
      simp only [mem_inter_iff,mem_Iic,mem_Icc]
      constructor
      · exact fun hx => ⟨hx.2.1,hx.1⟩
      · exact fun hx => ⟨hx.2,hx.1,hx.2.trans hy1⟩
    rw [e,Real.volume_Icc,sub_zero, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*d)]
    have ht : volume {x | x ∈ Icc l (l+d) ∧ tent l d x ≤ y} ≠ ⊤ := by
      apply ne_top_of_le_ne_top (measure_ne_top (volume.restrict (Icc l (l+d))) Set.univ)
      rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
      exact measure_mono (fun _ hx => hx.1)
    apply (ENNReal.toReal_eq_toReal_iff' ht ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact tent_sublevel_length hd hy0 hy1

theorem tent_map_Ico {l d : ℝ} (hd : 0 < d) :
    Measure.map (tent l d) (volume.restrict (Ico l (l+d))) =
      ENNReal.ofReal (4*d) • volume.restrict (Icc (0:ℝ) (1/4)) := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc,tent_map hd]

/-- Independent common V is retained as the second coordinate of a product measure. -/
theorem tent_product_map {l d : ℝ} (hd : 0 < d) :
    Measure.map (fun z : ℝ × ℝ => (tent l d z.1,z.2))
      ((volume.restrict (Ico l (l+d))).prod J4B.ν) =
      (ENNReal.ofReal (4*d) • volume.restrict (Icc (0:ℝ) (1/4))).prod J4B.ν := by
  change Measure.map (Prod.map (tent l d) id) _ = _
  rw [← Measure.map_prod_map _ _ (tent_continuous l d).measurable measurable_id,
    Measure.map_id,tent_map_Ico hd]

end J4D
