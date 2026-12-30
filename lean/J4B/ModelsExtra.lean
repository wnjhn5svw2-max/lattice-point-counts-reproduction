import J4B.Models

/-! Domain conversions. A finite affine cover of the open interval gives
affine tails at both ends, so no endpoint values are presumed. The second
conversion takes only the section data on the closed width interval. -/
noncomputable section
namespace J4B
open Set Filter
open scoped Topology
variable {a : ℝ}

def polygonalProfile (a : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Ioo 0 a) ∧
    ∃ (n : ℕ) (l r m b : Fin n → ℝ),
      (∀ x ∈ Ioo 0 a, ∃ i, x ∈ Icc (l i) (r i)) ∧
      ∀ i, ∀ x ∈ Ioo 0 a, x ∈ Icc (l i) (r i) → ψ x = m i * x + b i

theorem affine_ends (ha : 0 < a) {ψ : ℝ → ℝ} (hψ : polygonalProfile a ψ) :
    ∃ t ∈ Ioo 0 a, ∃ u ∈ Ioo 0 a, ∃ (L R : ℝ → ℝ),
      Continuous L ∧ Continuous R ∧ EqOn ψ L (Ioo 0 t) ∧ EqOn ψ R (Ioo u a) := by
  obtain ⟨_,n,l,r,m,b,hc,hf⟩ := hψ
  have hL : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i, l i ≤ x → l i ≤ 0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases h : l i ≤ 0
    · exact Eventually.of_forall fun _ _ => h
    exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_of_not_ge h))).mono
      fun x hx hh => (not_le.mpr hx.2 hh).elim
  have hR : ∀ᶠ x in 𝓝[<] a, ∀ i, x ≤ r i → a ≤ r i := by
    rw [Filter.eventually_all]
    intro i
    by_cases h : a ≤ r i
    · exact Eventually.of_forall fun _ _ => h
    exact (eventually_mem_set.mpr (Ioo_mem_nhdsLT (lt_of_not_ge h))).mono
      fun x hx hh => (not_le.mpr hx.1 hh).elim
  obtain ⟨t,ht,ht'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)).and hL).exists
  obtain ⟨u,hu,hu'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).and hR).exists
  obtain ⟨i,hi⟩ := hc t ht
  obtain ⟨j,hj⟩ := hc u hu
  refine ⟨t,ht,u,hu,fun x => m i * x + b i,fun x => m j * x + b j,
    (continuous_const.mul continuous_id).add continuous_const,
    (continuous_const.mul continuous_id).add continuous_const,?_,?_⟩
  · intro x hx
    exact hf i x ⟨hx.1,hx.2.trans ht.2⟩ ⟨(ht' i hi.1).trans hx.1.le,hx.2.le.trans hi.2⟩
  · intro x hx
    exact hf j x ⟨hu.1.trans hx.1,hx.2⟩ ⟨hj.1.trans hx.1.le,hx.2.le.trans (hu' j hj.2)⟩

theorem profile_extension (ha : 0 < a) {ψ : ℝ → ℝ} (hψ : polygonalProfile a ψ) :
    ∃ F : ℝ → ℝ, Continuous F ∧ EqOn F ψ (Ioo 0 a) := by
  obtain ⟨t,ht,u,hu,L,R,hL,hR,hlt,hru⟩ := affine_ends ha hψ
  let F : ℝ → ℝ := fun x => if x ≤ 0 then L x else if x < a then ψ x else R x
  have hF : EqOn F ψ (Ioo 0 a) := by
    intro x hx
    simp [F, not_le.mpr hx.1, hx.2]
  refine ⟨F, continuous_iff_continuousAt.mpr ?_, hF⟩
  intro x
  by_cases hx : x ≤ 0
  · apply (hL.continuousAt (x := x)).congr_of_eventuallyEq
    apply mem_of_superset (Iio_mem_nhds (hx.trans_lt ht.1))
    intro y hy
    by_cases hy0 : y ≤ 0
    · exact if_pos hy0
    have e : y ∈ Ioo 0 t := ⟨lt_of_not_ge hy0, hy⟩
    exact (hF ⟨e.1,e.2.trans ht.2⟩).trans (hlt e)
  by_cases hxa : x < a
  · apply (hψ.1.continuousAt (Ioo_mem_nhds (lt_of_not_ge hx) hxa)).congr_of_eventuallyEq
    exact mem_of_superset (Ioo_mem_nhds (lt_of_not_ge hx) hxa) fun _ hy => hF hy
  · apply (hR.continuousAt (x := x)).congr_of_eventuallyEq
    apply mem_of_superset (Ioi_mem_nhds (hu.2.trans_le (le_of_not_gt hxa)))
    intro y hy
    have hy0 : 0 < y := hu.1.trans hy
    by_cases hya : y < a
    · exact (hF ⟨hy0,hya⟩).trans (hru ⟨hy,hya⟩)
    simp [F,not_le.mpr hy0,hya]

theorem polygonal_family (ha : 0 < a) {ψ : ℝ → ℝ} (hψ : polygonalProfile a ψ) :
    ∃ (F : ℝ → ℝ) (hF : Continuous F), ∀ h : ℝ, region (band a F hF h) =
      {z | 0 < z.1 ∧ z.1 < a ∧ ψ z.1 < z.2 ∧ z.2 < ψ z.1 + h} := by
  obtain ⟨F,hF,hEq⟩ := profile_extension ha hψ
  refine ⟨F,hF,fun h => ?_⟩
  rw [band_region]
  ext z
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨hl,hr,H⟩
    rw [hEq ⟨hl,hr⟩] at H
    exact ⟨hl,hr,H⟩
  · rintro ⟨hl,hr,H⟩
    rw [hEq ⟨hl,hr⟩]
    exact ⟨hl,hr,H⟩

def clip (a x : ℝ) : ℝ := min a (max 0 x)

theorem clip_mem (ha : 0 ≤ a) (x : ℝ) : clip a x ∈ Icc 0 a :=
  ⟨le_min ha (le_max_left _ _), min_le_left _ _⟩

theorem clip_fixed {x : ℝ} (hx : x ∈ Icc 0 a) : clip a x = x := by
  rw [clip, max_eq_right hx.1, min_eq_right hx.2]

theorem clip_extension (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 a)) :
    Continuous (f ∘ clip a) ∧ EqOn (f ∘ clip a) f (Icc 0 a) := by
  have hc : Continuous (clip a) := continuous_const.min (continuous_const.max continuous_id)
  refine ⟨hf.comp_continuous hc (clip_mem ha), ?_⟩
  intro x hx
  simp only [Function.comp_apply, clip_fixed hx]

theorem section_family (ha : 0 < a) {P : Set (ℝ × ℝ)} {l u : ℝ → ℝ}
    (hl : ContinuousOn l (Icc 0 a)) (hu : ContinuousOn u (Icc 0 a))
    (hP : ∀ x y, (x,y) ∈ P ↔ x ∈ Icc 0 a ∧ y ∈ Icc (l x) (u x))
    (hw : ∀ x ∈ Icc 0 a, l x ≤ u x ∧ u x - l x ≤ 1) :
    ∃ K : Strip a, normalized K ∧ body K = P ∧ EqOn K.lo l (Icc 0 a) ∧
      EqOn K.hi u (Icc 0 a) ∧ ∀ s h : ℝ, 0 < h →
        region (vertical K s h) = motion s h '' interior P := by
  obtain ⟨cl,el⟩ := clip_extension ha.le hl
  obtain ⟨cu,eu⟩ := clip_extension ha.le hu
  let K : Strip a := ⟨_,_,cl,cu⟩
  have H : body K = P := by
    ext ⟨x,y⟩
    rw [hP x y]
    change (0 ≤ x ∧ x ≤ a ∧ K.lo x ≤ y ∧ y ≤ K.hi x) ↔ _
    constructor
    · rintro ⟨hx,hx',hy⟩
      have e : x ∈ Icc 0 a := ⟨hx,hx'⟩
      refine ⟨e,?_⟩
      rw [← el e, ← eu e]
      exact hy
    · rintro ⟨hx,hy⟩
      rw [← el hx, ← eu hx] at hy
      exact ⟨hx.1,hx.2,hy⟩
  refine ⟨K,?_,H,el,eu,?_⟩
  · intro x hx
    have e := hw x hx
    rw [← el hx, ← eu hx] at e
    exact e
  · intro s h h0
    rw [region_vertical K s h0,H]

end J4B
