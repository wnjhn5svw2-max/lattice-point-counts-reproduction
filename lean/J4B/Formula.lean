import J4B.Threshold

/-! R3 equation (7), with its actual lower endpoints and lengths. -/
noncomputable section
namespace J4B
open MeasureTheory Set
open scoped Classical
variable {a : ℝ}

def intersections (a : ℝ) (l w : ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  ∑ s ∈ (columns a t).powersetCard j, ν.real (⋂ i ∈ s, phaseArc (l (t+i)) (w (t+i)))

def formulaSeven (a : ℝ) (D : Set (ℝ × ℝ)) (l w : ℝ → ℝ) : Prop :=
  (∀ j : ℕ, Measurable (intersections a l w j) ∧ Integrable (intersections a l w j) ν ∧
    J4A.binom (weights ⌈a⌉₊ (N D)) j = (∫ z, ((N D z).choose j : ℝ) ∂μ) ∧
    (∫ z, ((N D z).choose j : ℝ) ∂μ) = ∫ t, intersections a l w j t ∂ν) ∧
  (∀ x : ℝ, (∫ z, x^(N D z) ∂μ) =
    1 + ∑ j : Fin ⌈a⌉₊, (∫ t, intersections a l w (j.val+1) t ∂ν) * (x-1)^(j.val+1))

theorem section_formula {S : Strip a} (hs : thin S) (l w : ℝ → ℝ)
    (hl : EqOn S.lo l (Ioo 0 a))
    (hw : ∀ x ∈ Ioo 0 a, S.hi x - S.lo x = w x) :
    formulaSeven a (region S) l w := by
  have E (j : ℕ) : intersections a l w j =
      intersections a S.lo (fun x => S.hi x - S.lo x) j := by
    funext t
    apply Finset.sum_congr rfl
    intro s h
    apply congrArg (fun A => ν.real A)
    apply iInter_congr
    intro i
    apply iInter_congr
    intro hi
    have hx : t + i ∈ Ioo 0 a :=
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp h).1 hi)).2
    rw [← hw _ hx,← hl hx]
  unfold formulaSeven
  simp only [N_region, E]
  exact ⟨fun j => ⟨active_arcs_measurable S j, active_arcs_integrable S j,
    (distribution_binom hs j).1,binomial_integral hs j⟩,arc_pgf hs⟩

theorem band_formula (ha : 0 < a) {ψ : ℝ → ℝ} (hp : polygonalProfile a ψ)
    {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) :
    formulaSeven a (profileDomain a ψ h) ψ (fun _ => h) := by
  obtain ⟨F,hF,e⟩ := profile_extension ha hp
  have ec : profileDomain a ψ h = region (band a F hF h) := by
    ext z
    simp only [profileDomain,band_region,mem_setOf_eq]
    by_cases hx : z.1 ∈ Ioo 0 a
    · rw [e hx]
    · simp only [mem_Ioo,not_and] at hx
      by_cases h0 : 0 < z.1
      · simp [hx h0]
      · simp [h0]
  rw [ec]
  exact section_formula (band_thin _ _ _ hh.2) _ _ e fun x _ => band_thickness _ _ _ _ x

theorem convex_formula (ha : 0 < a) {P : Set (ℝ × ℝ)} (hp : admissible a P)
    (s : ℝ) {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) :
    formulaSeven a (deformed P s h) (fun x => s*x + h*floorEdge P x)
      (fun x => h * (roofEdge P x - floorEdge P x)) := by
  obtain ⟨hc,hv,hx,hw⟩ := hp
  have hb : ∀ x ∈ Icc 0 a, floorEdge P x ≤ roofEdge P x ∧ roofEdge P x - floorEdge P x ≤ 1 := by
    intro x xh
    obtain ⟨lo,hi⟩ := edge_bounds hc hx xh
    exact ⟨lo.2 hi.1,hw x _ _ lo.1 hi.1⟩
  obtain ⟨K,hK,_,el,eu,e⟩ := section_family ha (floor_continuous hc hv hx)
    (roof_continuous hc hv hx) (fibre_iff hc hv hx) hb
  unfold deformed
  rw [← e s h hh.1]
  apply section_formula (vertical_thin hK s hh.1 hh.2)
  · intro x xh
    simp only [vertical, el (Ioo_subset_Icc_self xh)]
  · intro x xh
    rw [vertical_thickness,el (Ioo_subset_Icc_self xh),eu (Ioo_subset_Icc_self xh)]

end J4B
