import J4B

/-! For a fixed short height the same vertical rotation exchanges the hit
and miss sets in every active column, off the two endpoint graphs. -/

noncomputable section
namespace J4C
open J4B MeasureTheory Set
open scoped Classical

theorem shifted_arc (l v : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Int.fract (v-h) ∈ phaseArc l (1-h) ↔ h < Int.fract (v-l) := by
  have he := phaseArc_periodic l (Int.fract (v-h)) (show 1-h ≤ 1 by linarith) ⌊v-h⌋
  rw [Int.fract_add_floor] at he
  rw [← he]
  constructor
  · rintro ⟨k,hk,hk'⟩
    have hb : 0 ≤ v-l+k ∧ v-l+k < 1 := ⟨by linarith, by linarith⟩
    rw [← Int.fract_add_intCast (v-l) k, Int.fract_eq_self.mpr hb]
    linarith
  · intro hr
    refine ⟨-⌊v-l⌋, ?_, ?_⟩ <;> rw [Int.cast_neg] <;>
      linarith [Int.fract_add_floor (v-l), Int.fract_lt_one (v-l)]

theorem arc_complement (l v : ℝ) {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1)
    (hl : ∀ k : ℤ, v + k ≠ l) (hu : ∀ k : ℤ, v + k ≠ l+h) :
    Int.fract (v-h) ∈ phaseArc l (1-h) ↔ v ∉ phaseArc l h := by
  have h0 : 0 < Int.fract (v-l) := by
    apply lt_of_le_of_ne (Int.fract_nonneg _)
    intro e
    apply hl (-⌊v-l⌋)
    rw [Int.cast_neg]
    linarith [Int.fract_add_floor (v-l)]
  have hd : Int.fract (v-l) ≠ h := by
    intro e
    apply hu (-⌊v-l⌋)
    rw [Int.cast_neg]
    linarith [Int.fract_add_floor (v-l)]
  rw [shifted_arc _ _ hh.1.le, phaseArc_fract _ _ hh.2.le, mem_Ioo, and_iff_right h0, not_lt]
  exact ⟨le_of_lt, fun e => lt_of_le_of_ne e hd.symm⟩

theorem band_hit_arc (a : ℝ) (F : ℝ → ℝ) (hc : Continuous F) (h : ℝ)
    (i : ℕ) (t v : ℝ) :
    i ∈ hits (band a F hc h) (t,v) ↔
    i ∈ columns a t ∧ v ∈ phaseArc (F (t+i)) h := by
  rw [hits, columns, Finset.mem_filter, Finset.mem_filter, hit_arc, band_thickness]
  simp only [band, and_assoc]

theorem band_miss_set (a : ℝ) (F : ℝ → ℝ) (hc : Continuous F) {h : ℝ}
    (hh : h ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ z ∂μ, hits (band a F hc (1-h)) (z.1, Int.fract (z.2-h)) =
      columns a z.1 \ hits (band a F hc h) z := by
  have hl : ∀ᵐ z ∂μ, ∀ k : ℤ × ℤ, (shift k z).2 ≠ F (shift k z).1 :=
    ae_all_iff.mpr (ae_avoid_shifted_graph hc.measurable)
  have hu : ∀ᵐ z ∂μ, ∀ k : ℤ × ℤ, (shift k z).2 ≠ F (shift k z).1 + h :=
    ae_all_iff.mpr (ae_avoid_shifted_graph (hc.measurable.add_const h))
  filter_upwards [hl,hu] with z hlz huz
  rcases z with ⟨t,v⟩
  ext i
  have hw := arc_complement (F (t+i)) v hh
    (fun k => by simpa only [shift, Int.cast_natCast] using hlz (i,k))
    (fun k => by simpa only [shift, Int.cast_natCast] using huz (i,k))
  simp only [Finset.mem_sdiff, band_hit_arc, hw]
  tauto

theorem band_complement (a : ℝ) (F : ℝ → ℝ) (hc : Continuous F) {h : ℝ}
    (hh : h ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ z ∂μ, count (band a F hc h) z +
      count (band a F hc (1-h)) (z.1, Int.fract (z.2-h)) = (columns a z.1).card := by
  filter_upwards [ae_square, band_miss_set a F hc hh] with z hz he
  rw [count_hits (band_thin a F hc hh.2.le) hz.1,
    count_hits (band_thin a F hc (show 1-h ≤ 1 by linarith [hh.1]))
      (z := (z.1, Int.fract (z.2-h))) hz.1, he, Nat.add_comm]
  exact Finset.card_sdiff_add_card_eq_card (hits_subset_columns _ _)

end J4C
