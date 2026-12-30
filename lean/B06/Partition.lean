import J4D

/-! A disjoint horizontal partition of the original phase square.
The cell integrals have their original masses and use the same vertical phase law. -/
noncomputable section

namespace J4D
open J4B Set MeasureTheory

/-- Integrate on the coded half-open cells, retaining the entire remaining strip.
This partition is exact even when the tail has zero length. -/
theorem phase_partition {K : ℕ} {d : ℝ} (hd : 0 < d) (hle : (K:ℝ)*d ≤ 1)
    (f : ℝ × ℝ → ℝ) (hf : Integrable f μ) :
    (∫ z, f z ∂μ) =
      (∑ s : Fin K, ∫ z, f z ∂((volume.restrict (Ico ((s:ℝ)*d) ((s:ℝ)*d+d))).prod ν)) +
      ∫ z, f z ∂((volume.restrict (Ico ((K:ℝ)*d) 1)).prod ν) := by
  let C (s : Fin K) := Ico ((s:ℝ)*d) ((s:ℝ)*d+d) ×ˢ unitI
  let R := Ico ((K:ℝ)*d) 1 ×ˢ unitI
  let B := ⋃ s ∈ (Finset.univ : Finset (Fin K)), C s
  have cell_sub (s : Fin K) {z : ℝ × ℝ} (hz : z ∈ C s) :
      z.1 ∈ Ico 0 ((K:ℝ)*d) := by
    have hs : (s:ℝ)+1 ≤ (K:ℝ) := by exact_mod_cast s.isLt
    refine ⟨(by positivity : (0:ℝ) ≤ (s:ℝ)*d).trans hz.1.1, hz.1.2.trans_le ?_⟩
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hs hd.le
  have B_sub {z : ℝ × ℝ} (hz : z ∈ B) : z.1 ∈ Ico 0 ((K:ℝ)*d) ∧ z.2 ∈ unitI := by
    obtain ⟨s, _, hs⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨cell_sub s hs, hs.2⟩
  have eq : square = B ∪ R := by
    ext z
    constructor
    · intro hz
      rcases lt_or_ge z.1 ((K:ℝ)*d) with h | h
      · obtain ⟨s,hs⟩ := cell_cover (K := K) hd (u := z.1) ⟨hz.1.1,h⟩
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨s, Finset.mem_univ s, hs, hz.2⟩)
      · exact Or.inr ⟨⟨h,hz.1.2⟩,hz.2⟩
    · rintro (h|h)
      · obtain ⟨hu,hv⟩ := B_sub h
        exact ⟨⟨hu.1,hu.2.trans_le hle⟩,hv⟩
      · exact ⟨⟨(by positivity : (0:ℝ) ≤ (K:ℝ)*d).trans h.1.1,h.1.2⟩,h.2⟩
  have dis : Disjoint B R :=
    Set.disjoint_left.mpr fun _ hx hy => not_le.mpr (B_sub hx).1.2 hy.1.1
  have meas : MeasurableSet unitI := measurableSet_Ico
  rw [mu_restrict, eq] at hf ⊢
  change IntegrableOn f (B ∪ R) volume at hf
  have ib : IntegrableOn f B volume := hf.mono_set subset_union_left
  have ir : IntegrableOn f R volume := hf.mono_set subset_union_right
  have part : (∫ z in B, f z) = ∑ s : Fin K, ∫ z in C s, f z := by
    refine integral_finset_biUnion (s := C) Finset.univ
      (fun _ _ => measurableSet_Ico.prod meas) ?_ ?_
    · intro i _ j _ hij
      exact Set.disjoint_left.mpr fun _ hi hj =>
        Set.disjoint_left.mp (cells_disjoint hd i j hij) hi.1 hj.1
    · intro i hi
      exact ib.mono_set fun _ hz => Set.mem_iUnion₂.mpr ⟨i,hi,hz⟩
  rw [setIntegral_union dis (measurableSet_Ico.prod meas) ib ir, part]
  simp only [ν,Measure.prod_restrict]
  rfl

end J4D
