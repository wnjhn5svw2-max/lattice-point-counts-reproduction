import J4D

/-! R3 §3.3. Conditional probabilities on the full-column horizontal phase.
The cell index labels a whole word. The vertical coordinate remains unchanged. -/
noncomputable section

namespace J4D
open J4B Set MeasureTheory

/-- The conditioning event has mass b, including the case b = 1. -/
theorem full_phase_mass {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    μ.real {z | z.1 ∈ Ioo 0 b} = b := by
  have sub : Ioo (0:ℝ) b ⊆ unitI := fun _ hx => ⟨hx.1.le, hx.2.trans_le hb1⟩
  change (μ (Prod.fst ⁻¹' Ioo 0 b)).toReal = b
  rw [← Measure.map_apply measurable_fst measurableSet_Ioo, uniform_fst, ν,
    Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left sub,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hb.le]

/-- In a specified horizontal cell the joint conditional event has exactly
the uniform cell mass times the uniform tent mass times the original V mass. -/
theorem conditional_cell_tent {K : ℕ} {d b : ℝ} (hK : 0 < K) (hd : 0 < d)
    (he : (K:ℝ)*d = b) (hb : b ≤ 1) (s : Fin K) {S W : Set ℝ}
    (hS : MeasurableSet S) (hW : MeasurableSet W) :
    μ.real {z | z.1 ∈ Ioo 0 b ∧ z.1 ∈ Ico ((s:ℝ)*d) ((s:ℝ)*d+d) ∧
      tent ((s:ℝ)*d) d z.1 ∈ S ∧ z.2 ∈ W} / μ.real {z | z.1 ∈ Ioo 0 b} =
      (1/(K:ℝ)) * (4 * volume.real (S ∩ Icc (0:ℝ) (1/4))) * ν.real W := by
  let l := (s:ℝ)*d
  let T := fun z : ℝ × ℝ => (tent l d z.1, z.2)
  have hm : Measurable T :=
    ((tent_continuous l d).measurable.comp measurable_fst).prodMk measurable_snd
  have lo : 0 ≤ l := mul_nonneg (Nat.cast_nonneg _) hd.le
  have hi : l+d ≤ b := by
    have hs : (s:ℝ)+1 ≤ (K:ℝ) := by exact_mod_cast s.isLt
    rw [← he]
    simpa only [l, add_mul, one_mul] using mul_le_mul_of_nonneg_right hs hd.le
  have hb0 : 0 < b := by rw [← he]; positivity
  have sub : tent l d ⁻¹' S ∩ Ico l (l+d) ⊆ unitI :=
    fun _ hx => ⟨lo.trans hx.2.1, hx.2.2.trans_le (hi.trans hb)⟩
  have mt : MeasurableSet (tent l d ⁻¹' S) := hS.preimage (tent_continuous l d).measurable
  have mass : μ.real {z | z.1 ∈ Ioo 0 b ∧ z.1 ∈ Ico l (l+d) ∧
      tent l d z.1 ∈ S ∧ z.2 ∈ W} =
      μ.real ((tent l d ⁻¹' S ∩ Ico l (l+d)) ×ˢ W) := by
    apply measureReal_congr
    filter_upwards [ae_fst_avoid 0] with z hz
    apply propext
    constructor
    · exact fun hx => ⟨⟨hx.2.2.1,hx.2.1⟩,hx.2.2.2⟩
    · exact fun hx => ⟨⟨lt_of_le_of_ne' (lo.trans hx.1.2.1) hz,hx.1.2.2.trans_le hi⟩,
        hx.1.2,hx.1.1,hx.2⟩
  have restr : ν (tent l d ⁻¹' S ∩ Ico l (l+d)) =
      (volume.restrict (Ico l (l+d))) (tent l d ⁻¹' S) := by
    rw [ν, Measure.restrict_apply (mt.inter measurableSet_Ico), inter_eq_self_of_subset_left sub,
      Measure.restrict_apply mt]
  have rect : μ ((tent l d ⁻¹' S ∩ Ico l (l+d)) ×ˢ W) =
      Measure.map T ((volume.restrict (Ico l (l+d))).prod ν) (S ×ˢ W) := by
    rw [phase_rectangle, restr, Measure.map_apply hm (hS.prod hW)]
    exact (Measure.prod_prod (tent l d ⁻¹' S) W).symm
  rw [mass, full_phase_mass hb0 hb, measureReal_def, rect]
  unfold T
  rw [tent_product_map hd, Measure.prod_prod, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hS, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← he, measureReal_def, measureReal_def]
  field_simp
  ring

/-- For either parity class and any bijective enumeration, specifying fewer
than p positions has the fair-bit mass and leaves both T and V uniform.
The existential quantifier selects the cell containing U, not a new random index. -/
theorem conditional_bits_tent {p K : ℕ} {d b : ℝ} (hK : 0 < K) (hd : 0 < d)
    (he : (K:ℝ)*d = b) (hb : b ≤ 1)
    {A : Finset (J4A.Word p)} (hA : A = J4A.evenWords p ∨ A = J4A.oddWords p)
    (e : Fin K ≃ ↥A) (I : Finset (Fin p)) (hI : I.card < p) (bits : J4A.Word p)
    {S W : Set ℝ} (hS : MeasurableSet S) (hW : MeasurableSet W) :
    μ.real {z | ∃ s : Fin K, (∀ i ∈ I, (e s).val i = bits i) ∧
      z.1 ∈ Ioo 0 b ∧ z.1 ∈ Ico ((s:ℝ)*d) ((s:ℝ)*d+d) ∧
      tent ((s:ℝ)*d) d z.1 ∈ S ∧ z.2 ∈ W} / μ.real {z | z.1 ∈ Ioo 0 b} =
      (1/(2:ℝ)^I.card) * (4 * volume.real (S ∩ Icc (0:ℝ) (1/4))) * ν.real W := by
  classical
  let F := Finset.univ.filter (fun s : Fin K => ∀ i ∈ I, (e s).val i = bits i)
  let E (s : Fin K) := {z : ℝ × ℝ | z.1 ∈ Ioo 0 b ∧
    z.1 ∈ Ico ((s:ℝ)*d) ((s:ℝ)*d+d) ∧ tent ((s:ℝ)*d) d z.1 ∈ S ∧ z.2 ∈ W}
  have card : F.card = (J4A.completions I bits A).card := by
    apply Finset.card_bij (fun s _ => (e s).val)
    · intro s hs
      exact Finset.mem_filter.mpr ⟨(e s).property, (Finset.mem_filter.mp hs).2⟩
    · intro s _ t _ h
      exact e.injective (Subtype.ext h)
    · intro w hw
      obtain ⟨hw, hspec⟩ := Finset.mem_filter.mp hw
      obtain ⟨s,hs⟩ := e.surjective ⟨w,hw⟩
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · rw [hs]
        exact hspec
      · exact congrArg Subtype.val hs
  have frac : (F.card:ℝ) / K = 1 / (2:ℝ)^I.card := by
    have ec : K = A.card := by simpa using Fintype.card_congr e
    rw [card, ec]
    change J4A.marginal I bits A = _
    rcases hA with rfl | rfl
    · exact (J4A.parity_marginals I hI bits).1
    · exact (J4A.parity_marginals I hI bits).2
  have dm : PairwiseDisjoint (↑F : Set (Fin K)) E := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (cells_disjoint hd i j hij) hx.2.1 hy.2.1
  have em (s : Fin K) (_ : s ∈ F) : MeasurableSet (E s) := by
    exact (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ico.preimage measurable_fst).inter
        ((hS.preimage ((tent_continuous _ _).measurable.comp measurable_fst)).inter
          (hW.preimage measurable_snd)))
  have mass (s : Fin K) :
      μ.real (E s) / μ.real {z | z.1 ∈ Ioo 0 b} =
        (1/(K:ℝ)) * (4 * volume.real (S ∩ Icc (0:ℝ) (1/4))) * ν.real W :=
    conditional_cell_tent hK hd he hb s hS hW
  calc
    _ = μ.real (⋃ s ∈ F, E s) / μ.real {z | z.1 ∈ Ioo 0 b} := by
      congr 2
      ext z
      simp only [F, E, mem_setOf_eq, mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_prop]
    _ = _ := by
      rw [measureReal_biUnion_finset dm em, Finset.sum_div]
      simp_rw [mass]
      rw [Finset.sum_const, nsmul_eq_mul, ← frac]
      ring

end J4D
