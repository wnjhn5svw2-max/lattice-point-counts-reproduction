import J4B.Base

/-! Mean count by tiling the plane with translates of the half-open shift square. -/
noncomputable section
namespace J4B
open MeasureTheory Set

def tile (k : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ico (k.1 : ℝ) ((k.1 : ℝ) + 1) ×ˢ Ico (k.2 : ℝ) ((k.2 : ℝ) + 1)

theorem tile_measurable (k : ℤ × ℤ) : MeasurableSet (tile k) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem mem_tile_iff (k : ℤ × ℤ) (z : ℝ × ℝ) :
    z ∈ tile k ↔ (⌊z.1⌋, ⌊z.2⌋) = k := by
  rcases k with ⟨i,j⟩
  simp only [tile, mem_prod, mem_Ico, ← Int.floor_eq_iff, Prod.mk.injEq]

theorem shift_preimage_tile (k : ℤ × ℤ) : shift k ⁻¹' tile k = square := by
  ext z
  rw [mem_preimage, mem_tile_iff]
  change (⌊z.1 + (k.1 : ℝ)⌋, ⌊z.2 + (k.2 : ℝ)⌋) = k ↔ z ∈ square
  rcases k with ⟨i,j⟩
  simp only [Int.floor_add_intCast, Prod.mk.injEq, add_eq_right, Int.floor_eq_zero_iff,
    square, unitI, mem_prod]

theorem tile_measure {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (k : ℤ × ℤ) :
    μ (shift k ⁻¹' D) = volume (D ∩ tile k) := by
  rw [mu_restrict, Measure.restrict_apply (hD.preimage (shift_continuous k).measurable),
    ← shift_preimage_tile k, ← preimage_inter]
  exact measure_preimage_add_right ((volume : Measure ℝ).prod volume)
    ((k.1 : ℝ), (k.2 : ℝ)) (D ∩ tile k)

theorem tile_cover {D : Set (ℝ × ℝ)} (s : Finset (ℤ × ℤ))
    (hc : ∀ z ∈ square, ∀ k : ℤ × ℤ, shift k z ∈ D → k ∈ s) :
    (⋃ k ∈ s, D ∩ tile k) = D := by
  refine Subset.antisymm (iUnion₂_subset fun _ _ => inter_subset_left) ?_
  intro x hx
  let z := (Int.fract x.1, Int.fract x.2)
  have hz : z ∈ square :=
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  let k := (⌊x.1⌋, ⌊x.2⌋)
  have h : shift k z = x := Prod.ext (Int.fract_add_floor _) (Int.fract_add_floor _)
  exact mem_iUnion₂.mpr ⟨k, hc z hz k (h.symm ▸ hx), hx, (mem_tile_iff k x).2 rfl⟩

theorem area_tiling {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (s : Finset (ℤ × ℤ))
    (hc : ∀ z ∈ square, ∀ k : ℤ × ℤ, shift k z ∈ D → k ∈ s) :
    (∫ z, ∑ k ∈ s, D.indicator (fun _ => (1 : ℝ)) (shift k z) ∂μ) = volume.real D := by
  have measurable (k : ℤ × ℤ) : MeasurableSet (shift k ⁻¹' D) :=
    hD.preimage (shift_continuous k).measurable
  have hd : (s : Set (ℤ × ℤ)).PairwiseDisjoint (fun k => D ∩ tile k) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj => hij ?_
    exact ((mem_tile_iff i x).mp hi.2).symm.trans ((mem_tile_iff j x).mp hj.2)
  have hf : ∀ k ∈ s, volume (D ∩ tile k) ≠ ⊤ := fun k _ =>
    (tile_measure hD k) ▸ measure_ne_top μ (shift k ⁻¹' D)
  have hm := measureReal_biUnion_finset hd (fun k _ => hD.inter (tile_measurable k)) hf
  rw [tile_cover s hc] at hm
  have he (k : ℤ × ℤ) (z : ℝ × ℝ) :
      D.indicator (fun _ => (1 : ℝ)) (shift k z) =
        (shift k ⁻¹' D).indicator (fun _ => (1 : ℝ)) z :=
    (indicator_comp_right (s := D) (g := fun _ => (1 : ℝ)) (shift k)).symm
  simp_rw [he]
  rw [integral_finset_sum s (fun k _ => (integrable_const (1 : ℝ)).indicator (measurable k)), hm]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_indicator_const _ (measurable k), smul_eq_mul, mul_one,
    measureReal_def, tile_measure hD, measureReal_def]

end J4B
