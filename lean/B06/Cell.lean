import B06.Basic

/-! Integrate one horizontal code cell, retaining the actual mass and the common vertical phase. -/
noncomputable section
namespace J4D
open Set J4B MeasureTheory

/-- The cell is half open. Its left endpoint at zero is a null event, not a
phase at which the full-column formula is asserted. The factor 4d includes
the entire cell mass d because the tent parameter runs over [0,1/4]. -/
theorem integrated_cell {a d h : ℝ} {p K : ℕ} (ha : 0 < a) (hd : 0 < d)
    (he : (K:ℝ)*d = a-(⌈a⌉₊:ℝ)+1) (hp : p ≤ ⌈a⌉₊)
    (words : Fin K → J4A.Word p) (s : Fin K) (hh : h ≤ 1) (f : ℕ → ℝ) :
    (∫ z, f (N (profileDomain a (encodedProfile p K d (wordTable words)) h) z)
        ∂((volume.restrict (Ico ((s:ℝ)*d) ((s:ℝ)*d+d))).prod ν)) =
      (4*d) * ∫ z, f (kernelCount (⌈a⌉₊-p) (words s) z.1 h z.2) ∂boxMeasure := by
  let l := (s:ℝ)*d
  let m := volume.restrict (Ico l (l+d))
  let T := fun z : ℝ × ℝ => (tent l d z.1,z.2)
  let G := fun z : ℝ × ℝ => f (kernelCount (⌈a⌉₊-p) (words s) z.1 h z.2)
  have hm : Measurable T :=
    ((tent_continuous l d).measurable.comp measurable_fst).prodMk measurable_snd
  have hg : Measurable G := (measurable_of_countable f).comp (kernel_measurable _ _ _)
  have heq : Measure.map T (m.prod ν) = ENNReal.ofReal (4*d) • boxMeasure := by
    refine (tent_product_map (l := l) hd).trans ?_
    unfold boxMeasure
    ext B hB
    rw [Measure.smul_apply, Measure.prod_apply hB, Measure.prod_apply hB,
      lintegral_smul_measure]
  have hK : (K:ℝ)*d ≤ 1 := he.trans_le (last_phase_bounds ha).2
  have lo : 0 ≤ l := mul_nonneg (Nat.cast_nonneg _) hd.le
  have hi : l+d ≤ a-(⌈a⌉₊:ℝ)+1 := by
    have hs : (s:ℝ)+1 ≤ (K:ℝ) := by exact_mod_cast s.isLt
    rw [← he]
    simpa only [l, add_mul, one_mul] using mul_le_mul_of_nonneg_right hs hd.le
  have hcell : ∀ᵐ u ∂m, u ∈ Ico l (l+d) := ae_restrict_mem measurableSet_Ico
  have hz : ∀ᵐ u ∂m, u ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact measure_singleton (0:ℝ)
  calc
    _ = ∫ z, G (T z) ∂m.prod ν := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcell,
        Measure.quasiMeasurePreserving_fst.ae hz] with z hc hn
      exact congrArg f (encoded_kernel_count ha hd.le hK hp words s hh
        ⟨lt_of_le_of_ne' (lo.trans hc.1) hn, hc.2.trans_le hi⟩ ⟨hc.1,hc.2.le⟩)
    _ = ∫ z, G z ∂Measure.map T (m.prod ν) :=
      (integral_map hm.aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by
      rw [heq, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

end J4D
