import J4B.Base

/-! Marginal laws, independence of the two coordinate phases, and fixed-region boundary events. -/
noncomputable section
namespace J4B
open MeasureTheory Set

theorem uniform_fst : μ.map Prod.fst = ν := Measure.fst_prod

theorem uniform_snd : μ.map Prod.snd = ν := Measure.snd_prod

theorem phase_rectangle (s t : Set ℝ) : μ (s ×ˢ t) = ν s * ν t :=
  Measure.prod_prod s t

theorem independent_rectangles (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ ((Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t)) = μ (Prod.fst ⁻¹' s) * μ (Prod.snd ⁻¹' t) := by
  rw [← Measure.map_apply measurable_fst hs, ← Measure.map_apply measurable_snd ht,
      uniform_fst, uniform_snd]
  exact phase_rectangle s t

theorem ae_square : ∀ᵐ z ∂μ, z ∈ square := by
  rw [mu_restrict]
  exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)

theorem phase_avoid (r : ℝ) : ∀ᵐ t ∂ν, t ≠ r := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact measure_singleton r

theorem ae_fst_avoid (r : ℝ) : ∀ᵐ z ∂μ, z.1 ≠ r :=
  Measure.quasiMeasurePreserving_fst.ae (phase_avoid r)

theorem ae_inner : ∀ᵐ z ∂μ, z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ unitI := by
  filter_upwards [ae_square, ae_fst_avoid 0] with z hz hn
  exact ⟨⟨lt_of_le_of_ne' hz.1.1 hn, hz.1.2⟩, hz.2⟩

theorem ae_avoid_graph {f : ℝ → ℝ} (hf : Measurable f) :
    ∀ᵐ z ∂μ, z.2 ≠ f z.1 := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.2 ≠ f z.1} :=
    (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)).compl
  exact (Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all ν fun t => phase_avoid (f t))

theorem ae_avoid_shifted_graph {f : ℝ → ℝ} (hf : Measurable f) (k : ℤ × ℤ) :
    ∀ᵐ z ∂μ, (shift k z).2 ≠ f (shift k z).1 := by
  have h := ae_avoid_graph ((hf.comp (measurable_id.add_const (k.1 : ℝ))).sub_const (k.2 : ℝ))
  exact h.mono fun _ hn he => hn (eq_sub_iff_add_eq.mpr he)

theorem ae_avoid_vertical (r : ℝ) (k : ℤ × ℤ) : ∀ᵐ z ∂μ, (shift k z).1 ≠ r :=
  (ae_fst_avoid (r - (k.1 : ℝ))).mono fun _ hn he => hn (eq_sub_iff_add_eq.mpr he)

variable {a : ℝ}

def closedRegion (S : Strip a) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ a ∧ S.lo z.1 ≤ z.2 ∧ z.2 ≤ S.hi z.1}

theorem closedRegion_closed (S : Strip a) : IsClosed (closedRegion S) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (S.clo.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (S.chi.comp continuous_fst))))

theorem region_subset_closed (S : Strip a) : region S ⊆ closedRegion S :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

/-- The exception may depend on S. Only the lattice indices are combined here. -/
theorem ae_closed_iff_region (S : Strip a) :
    ∀ᵐ z ∂μ, ∀ k : ℤ × ℤ, shift k z ∈ closedRegion S ↔ shift k z ∈ region S := by
  refine ae_all_iff.mpr fun k => ?_
  filter_upwards [ae_avoid_vertical 0 k, ae_avoid_vertical a k,
    ae_avoid_shifted_graph S.clo.measurable k, ae_avoid_shifted_graph S.chi.measurable k]
    with z h0 ha hl hu
  refine ⟨fun h => ?_, fun h => region_subset_closed S h⟩
  exact ⟨lt_of_le_of_ne' h.1 h0, lt_of_le_of_ne h.2.1 ha, lt_of_le_of_ne' h.2.2.1 hl,
    lt_of_le_of_ne h.2.2.2 hu⟩

end J4B
