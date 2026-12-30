import J4B.Support
import J4B.ArcsExtra
import J4B.Law
import J4B.SectionArea

/-! Two explicit laws for the actual translated lattice. The pair at height
one quarter tests the insufficiency of the mean alone. It does not have
equal marginal laws throughout the small-height interval. -/

noncomputable section
namespace J4B
open MeasureTheory Set
open scoped Classical

def rectangle (a h : ℝ) : Strip a :=
  band a (fun _ => 0) continuous_const h

theorem rectangle_count {m : ℕ} (hm : 0 < m) {h : ℝ} (h1 : h ≤ 1) :
    ∀ᵐ z ∂μ, count (rectangle m h) z = if z.2 ∈ phaseArc 0 h then m else 0 := by
  filter_upwards [ae_inner] with z hz
  obtain ⟨t,v⟩ := z
  have hw : thin (rectangle m h) := band_thin _ _ _ h1
  rw [count_hits hw ⟨hz.1.1.le,hz.1.2⟩]
  apply Nat.cast_injective (R := ℝ)
  rw [hits_active_arcs, integer_width_columns hm hz.1]
  by_cases hp : v ∈ phaseArc 0 h <;> simp [rectangle,band,hp]

theorem rectangle_law {m : ℕ} (hm : 0 < m) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (k : ℕ) :
    (law (count (rectangle m h))).real {k} =
      if k = m then h else if k = 0 then 1 - h else 0 := by
  have hp : μ.real (Prod.snd ⁻¹' phaseArc 0 h) = h := by
    rw [measureReal_def, ← Measure.map_apply measurable_snd (phaseArc_open _ _).measurableSet,
      uniform_snd, ← measureReal_def, phaseArc_length _ h0 h1]
  have hx := rectangle_count hm h1
  rw [law,measureReal_def,Measure.map_apply (count_measurable _) (measurableSet_singleton _),
    ← measureReal_def]
  split_ifs with hkm hk0
  · conv_rhs => rw [← hp]
    apply measureReal_congr
    filter_upwards [hx] with z hz
    apply propext
    change count _ z = k ↔ z.2 ∈ phaseArc 0 h
    rw [hz,hkm]
    by_cases e : z.2 ∈ phaseArc 0 h <;> simp [e,ne_of_lt hm]
  · conv_rhs => rw [← hp]
    rw [← measureReal_univ_eq_one (μ := μ),
      ← measureReal_compl ((phaseArc_open _ _).measurableSet.preimage measurable_snd)]
    apply measureReal_congr
    filter_upwards [hx] with z hz
    apply propext
    change count _ z = k ↔ z.2 ∉ phaseArc 0 h
    rw [hz,hk0]
    by_cases e : z.2 ∈ phaseArc 0 h <;> simp [e,ne_of_gt hm]
  · rw [← measureReal_empty (μ := μ)]
    apply measureReal_congr
    filter_upwards [hx] with z hz
    apply propext
    change count _ z = k ↔ False
    rw [hz,iff_false]
    split_ifs
    · exact Ne.symm hkm
    · exact Ne.symm hk0

theorem rectangle_quarter : weights 2 (count (rectangle 2 (1/4))) = J4A.negA := by
  have hp := rectangle_law (m:=2) (by decide) (h:=1/4) (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at hp
  funext i
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, weights, hp]
  fin_cases i <;> norm_num [J4A.negA]

def slopingBand (h : ℝ) : Strip 2 :=
  band 2 (fun x => x / 2) (continuous_id.div_const 2) h

theorem sloping_disjoint {h : ℝ} (hh : h ≤ 1/2) (z : ℝ × ℝ) :
    ¬ (hit (slopingBand h) 0 z ∧ hit (slopingBand h) 1 z) := by
  rintro ⟨⟨k,hk⟩,⟨l,hl⟩⟩
  norm_num [shift, region, slopingBand, band] at hk hl
  have hlt : (k : ℝ) < l := by linarith [hk.2.2.2,hl.2.2.1]
  have hgt : (l : ℝ) < k + 1 := by linarith [hk.2.2.1,hl.2.2.2]
  have hkl : k < l := by exact_mod_cast hlt
  have hlk : l < k + 1 := by exact_mod_cast hgt
  omega

theorem sloping_support {h : ℝ} (hh : h ≤ 1/2) :
    ∀ᵐ z ∂μ, count (slopingBand h) z ≤ 1 := by
  have hw : thin (slopingBand h) := band_thin _ _ _ (show h ≤ 1 by linarith)
  filter_upwards [ae_inner] with z hz
  rw [count_hits hw ⟨hz.1.1.le,hz.1.2⟩, Finset.card_le_one]
  intro i hi j hj
  have hsub : hits (slopingBand h) z ⊆ Finset.range 2 := by
    have hc : columns 2 z.1 = Finset.range 2 := by
      simpa using integer_width_columns (m:=2) (by decide) hz.1
    rw [← hc]
    exact hits_subset_columns _ _
  have ih := Finset.mem_range.mp (hsub hi)
  have jh := Finset.mem_range.mp (hsub hj)
  have h0 := (Finset.mem_filter.mp hi).2
  have h1 := (Finset.mem_filter.mp hj).2
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · rfl
  · exact (sloping_disjoint hh z ⟨h0,h1⟩).elim
  · exact (sloping_disjoint hh z ⟨h1,h0⟩).elim
  · rfl

theorem sloping_weights {h : ℝ} (h0 : 0 < h) (hh : h ≤ 1/2) :
    weights 2 (count (slopingBand h)) = ![1 - 2*h,2*h,0] := by
  have hx := count_measurable (slopingBand h)
  have hS := sloping_support hh
  have hb : ∀ᵐ z ∂μ, count (slopingBand h) z ≤ 2 :=
    hS.mono fun _ hz => hz.trans (by decide)
  let p := weights 2 (count (slopingBand h))
  have h2 : p 2 = 0 := by
    unfold p weights
    rw [measureReal_def,law_above hx hS (by decide), ENNReal.toReal_zero]
  have hmass : J4A.mass p = 1 := (weights_prob hx hb).2
  have hmean : J4A.raw p 1 = 2*h := by
    unfold p
    rw [raw_eq hx hb]
    simp only [pow_one, mean_area]
    exact band_area (by norm_num) _ _ h0
  norm_num [J4A.raw,J4A.mass,Fin.sum_univ_succ] at hmean hmass
  change p = _
  funext i
  fin_cases i
  · change p 0 = 1 - 2*h
    linarith
  · change p 1 = 2*h
    linarith
  · exact h2

theorem sloping_quarter : weights 2 (count (slopingBand (1/4))) = J4A.negB := by
  rw [sloping_weights (by norm_num) (by norm_num)]
  norm_num [J4A.negB]

theorem geometric_negative_control :
    let X := count (rectangle 2 (1/4))
    let Y := count (slopingBand (1/4))
    (∫ z, (X z : ℝ) ∂μ) = 1/2 ∧ (∫ z, (Y z : ℝ) ∂μ) = 1/2 ∧
    (∫ z, ((X z : ℝ) - (∫ w, (X w : ℝ) ∂μ))^2 ∂μ) = 3/4 ∧
    (∫ z, ((Y z : ℝ) - (∫ w, (Y w : ℝ) ∂μ))^2 ∂μ) = 1/4 ∧
    law X ≠ law Y := by
  dsimp only
  have hX := count_measurable (rectangle 2 (1/4))
  have hY := count_measurable (slopingBand (1/4))
  have hb : ∀ᵐ z ∂μ, count (rectangle 2 (1/4)) z ≤ 2 := by
    have h := ae_count_bound (S:=rectangle 2 (1/4)) (band_thin _ _ _ (by norm_num))
    simpa using h
  have hc : ∀ᵐ z ∂μ, count (slopingBand (1/4)) z ≤ 2 :=
    (sloping_support (h:=1/4) (by norm_num)).mono (fun _ h => h.trans (by decide))
  have ex := raw_eq hX hb 1
  have ey := raw_eq hY hc 1
  simp only [pow_one] at ex ey
  rw [← variance_eq hX hb, ← variance_eq hY hc, ← ex, ← ey, ne_eq,
    law_eq_iff_weights hX hb hY hc, rectangle_quarter, sloping_quarter]
  exact J4A.negative_control.2.2

end J4B
