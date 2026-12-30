import J4B.Base

/-! Positive-direction open arcs modulo one and the common-phase binomial integral.
The vertical lift is integral. A single phase is used for an entire finite subset. -/

noncomputable section
namespace J4B
open MeasureTheory Set Finset
open scoped Classical

def phaseArc (l h : ℝ) : Set ℝ :=
  {v | ∃ k : ℤ, l < v + k ∧ v + k < l + h}

theorem phaseArc_open (l h : ℝ) : IsOpen (phaseArc l h) := by
  simp only [phaseArc, setOf_exists]
  exact isOpen_iUnion fun _ =>
    (isOpen_lt continuous_const (continuous_id.add continuous_const)).inter
      (isOpen_lt (continuous_id.add continuous_const) continuous_const)

theorem phaseArc_fract (l v : ℝ) {h : ℝ} (hh : h ≤ 1) :
    v ∈ phaseArc l h ↔ Int.fract (v - l) ∈ Ioo 0 h := by
  constructor
  · rintro ⟨k, hk, hk'⟩
    rw [← Int.fract_add_intCast (v-l) k,
      Int.fract_eq_self.mpr (show 0 ≤ v - l + k ∧ v - l + k < 1 from
        ⟨by linarith, by linarith⟩)]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl,hu⟩
    refine ⟨-⌊v-l⌋, ?_, ?_⟩ <;> rw [Int.cast_neg] <;>
      linarith [Int.fract_add_floor (v-l)]

theorem phaseArc_periodic (l v : ℝ) {h : ℝ} (hh : h ≤ 1) (k : ℤ) :
    v + k ∈ phaseArc l h ↔ v ∈ phaseArc l h := by
  rw [phaseArc_fract _ _ hh, phaseArc_fract _ _ hh,
    show v + k - l = v - l + k by ring, Int.fract_add_intCast]

theorem phaseArc_lifts (l : ℝ) {h v : ℝ} (hh : h ≤ 1) (hv : v ∈ unitI) :
    v ∈ phaseArc l h ↔
      (Int.fract l < v ∧ v < Int.fract l + h) ∨
      (Int.fract l < v+1 ∧ v+1 < Int.fract l + h) := by
  have he : v ∈ phaseArc l h ↔ v ∈ phaseArc (Int.fract l) h := by
    rw [phaseArc_fract _ _ hh, phaseArc_fract _ _ hh,
      show v - Int.fract l = v - l + ⌊l⌋ by linarith [Int.fract_add_floor l],
      Int.fract_add_intCast]
  rw [he]
  constructor
  · rintro ⟨k, hk, hk'⟩
    have hk0 : (-1 : ℝ) < k := by linarith [hv.2,Int.fract_nonneg l]
    have hk2 : (k : ℝ) < 2 := by linarith [hv.1,Int.fract_lt_one l]
    have h0 : (-1 : ℤ) < k := by exact_mod_cast hk0
    have h2 : k < 2 := by exact_mod_cast hk2
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · left
      simpa using And.intro hk hk'
    · right
      simpa using And.intro hk hk'
  · rintro (h0|h1)
    · exact ⟨0,by simpa using h0⟩
    · exact ⟨1,by simpa using h1⟩

theorem phaseArc_unit (l : ℝ) {v : ℝ} (hv : v ∈ unitI) :
    v ∈ phaseArc l 1 ↔ v ≠ Int.fract l := by
  rw [phaseArc_lifts l le_rfl hv]
  have h1 : v < Int.fract l + 1 := by linarith [hv.2, Int.fract_nonneg l]
  have h2 : Int.fract l < v + 1 := by linarith [hv.1, Int.fract_lt_one l]
  simp only [h1, h2, and_true, true_and, add_lt_add_iff_right]
  exact (ne_iff_lt_or_gt.symm.trans (ne_comm))

theorem phaseArc_nowrap (l : ℝ) {h : ℝ} (hb : Int.fract l + h ≤ 1) :
    phaseArc l h ∩ unitI = Ioo (Int.fract l) (Int.fract l + h) := by
  ext v
  constructor
  · rintro ⟨hp,hv⟩
    rcases (phaseArc_lifts l (by linarith [Int.fract_nonneg l] : h ≤ 1) hv).mp hp with ht|ht
    · exact ht
    · linarith [hv.1,ht.2]
  · rintro ⟨hl,hu⟩
    have hv : v ∈ unitI := ⟨(Int.fract_nonneg _).trans hl.le,hu.trans_le hb⟩
    exact ⟨(phaseArc_lifts l (by linarith [Int.fract_nonneg l] : h ≤ 1) hv).mpr
      (Or.inl ⟨hl,hu⟩),hv⟩

theorem phaseArc_wrap (l : ℝ) {h : ℝ} (hh : h ≤ 1) (hb : 1 < Int.fract l + h) :
    phaseArc l h ∩ unitI = Ioo (Int.fract l) 1 ∪ Ico 0 (Int.fract l + h - 1) := by
  ext v
  constructor
  · rintro ⟨hp,hv⟩
    rcases (phaseArc_lifts l hh hv).mp hp with ht|ht
    · exact Or.inl ⟨ht.1,hv.2⟩
    · exact Or.inr ⟨hv.1,by linarith [ht.2]⟩
  · rintro (⟨hl,hu⟩ | ⟨hl,hu⟩)
    · have hv : v ∈ unitI := ⟨(Int.fract_nonneg _).trans hl.le,hu⟩
      exact ⟨(phaseArc_lifts l hh hv).mpr (Or.inl ⟨hl,hu.trans hb⟩),hv⟩
    · have hv : v ∈ unitI := ⟨hl,by linarith [Int.fract_lt_one l]⟩
      exact ⟨(phaseArc_lifts l hh hv).mpr
        (Or.inr ⟨by linarith [Int.fract_lt_one l],by linarith⟩),hv⟩

theorem phaseArc_length (l : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ν.real (phaseArc l h) = h := by
  rw [ν, measureReal_restrict_apply (phaseArc_open l h).measurableSet]
  rcases le_or_gt (Int.fract l + h) 1 with hb|hb
  · rw [phaseArc_nowrap l hb, Real.volume_real_Ioo_of_le (by linarith)]
    ring
  · have hd : Disjoint (Ioo (Int.fract l) 1) (Ico 0 (Int.fract l + h - 1)) := by
      rw [Set.disjoint_left]
      intro x hx hy
      linarith [hx.1, hy.2]
    rw [phaseArc_wrap l h1 hb, measureReal_union hd measurableSet_Ico
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top),
      Real.volume_real_Ioo_of_le (Int.fract_lt_one _).le,
      Real.volume_real_Ico_of_le (by linarith)]
    ring

variable {a : ℝ}

theorem hit_arc (S : Strip a) (i : ℕ) (t v : ℝ) :
    hit S i (t,v) ↔ 0 < t + i ∧ t + i < a ∧
      v ∈ phaseArc (S.lo (t+i)) (S.hi (t+i) - S.lo (t+i)) := by
  simp only [hit, region, shift, phaseArc, mem_setOf_eq, Int.cast_natCast,
    add_sub_cancel, exists_and_left]

theorem hit_length (S : Strip a) (i : ℕ) (t : ℝ) (hl : 0 < t + i) (hr : t + i < a)
    (h0 : S.lo (t+i) ≤ S.hi (t+i)) (h1 : thin S) :
    ν.real {v | hit S i (t,v)} = S.hi (t+i) - S.lo (t+i) := by
  simp only [hit_arc, hl, hr, true_and, setOf_mem_eq]
  exact phaseArc_length _ (sub_nonneg.mpr h0) (h1 _ hl hr)

def jointHit (S : Strip a) (s : Finset ℕ) : Set (ℝ × ℝ) :=
  {z | ∀ i ∈ s, hit S i z}

theorem jointHit_measurable (S : Strip a) (s : Finset ℕ) : MeasurableSet (jointHit S s) := by
  simp only [jointHit, setOf_forall]
  exact s.measurableSet_biInter fun i _ => hit_measurable S i

theorem jointHit_section (S : Strip a) (s : Finset ℕ) (t : ℝ) :
    MeasurableSet {v | ∀ i ∈ s, hit S i (t,v)} :=
  (jointHit_measurable S s).preimage
    (show Measurable (fun v : ℝ => (t,v)) from measurable_const.prodMk measurable_id)

theorem jointHit_arcs (S : Strip a) (s : Finset ℕ) (t : ℝ)
    (hs : ∀ i ∈ s, 0 < t + i ∧ t + i < a) :
    {v | ∀ i ∈ s, hit S i (t,v)} =
    ⋂ i ∈ s, phaseArc (S.lo (t+i)) (S.hi (t+i) - S.lo (t+i)) := by
  ext v
  simp only [mem_setOf_eq, mem_iInter]
  exact ⟨fun hv i hi => ((hit_arc _ _ _ _).mp (hv i hi)).2.2,
    fun hv i hi => (hit_arc _ _ _ _).mpr ⟨(hs i hi).1, (hs i hi).2, hv i hi⟩⟩

theorem jointHit_inactive (S : Strip a) (s : Finset ℕ) (t : ℝ)
    (i : ℕ) (hi : i ∈ s) (hx : ¬ (0 < t + i ∧ t + i < a)) :
    {v | ∀ k ∈ s, hit S k (t,v)} = ∅ := by
  ext v
  change (∀ k ∈ s, hit S k (t,v)) ↔ False
  rw [iff_false]
  intro hv
  obtain ⟨hl,hu,_⟩ := (hit_arc S i t v).mp (hv i hi)
  exact hx ⟨hl,hu⟩

theorem jointHit_empty (S : Strip a) (t : ℝ) :
    ν.real {v | ∀ i ∈ (∅ : Finset ℕ), hit S i (t,v)} = 1 := by
  simp [measureReal_univ_eq_one]

theorem jointHit_product (S : Strip a) (s : Finset ℕ) (z : ℝ × ℝ) :
    (jointHit S s).indicator (fun _ => (1:ℝ)) z =
      ∏ i ∈ s, (if hit S i z then (1:ℝ) else 0) := by
  rw [Finset.prod_boole, Set.indicator_apply]
  by_cases hp : ∀ i ∈ s, hit S i z <;> simp [jointHit, hp]

theorem jointHit_integrable (S : Strip a) (s : Finset ℕ) :
    Integrable ((jointHit S s).indicator (fun _ => (1:ℝ))) μ :=
  (integrable_const _).indicator (jointHit_measurable S s)

theorem jointHit_slice_integrable (S : Strip a) (s : Finset ℕ) (t : ℝ) :
    Integrable (fun v => (jointHit S s).indicator (fun _ => (1:ℝ)) (t,v)) ν := by
  have e : (fun v => (jointHit S s).indicator (fun _ => (1:ℝ)) (t,v)) =
      {v | ∀ i ∈ s, hit S i (t,v)}.indicator (fun _ => (1:ℝ)) := by
    funext v
    simp only [jointHit, Set.indicator_apply, mem_setOf_eq]
  rw [e]
  exact (integrable_const _).indicator (jointHit_section S s t)

theorem jointHit_integral (S : Strip a) (s : Finset ℕ) (t : ℝ) :
    (∫ v, (jointHit S s).indicator (fun _ => (1:ℝ)) (t,v) ∂ν) =
      ν.real {v | ∀ i ∈ s, hit S i (t,v)} := by
  rw [← integral_indicator_one (jointHit_section S s t)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  simp only [jointHit, Set.indicator_apply, mem_setOf_eq, Pi.one_apply]

theorem shared_product_integral (S : Strip a) (s : Finset ℕ) (t : ℝ) :
    (∫ v, ∏ i ∈ s, (if hit S i (t,v) then (1:ℝ) else 0) ∂ν) =
      ν.real {v | ∀ i ∈ s, hit S i (t,v)} := by
  simp_rw [← jointHit_product]
  exact jointHit_integral S s t

theorem jointLength_integrable (S : Strip a) (s : Finset ℕ) :
    Integrable (fun t => ν.real {v | ∀ i ∈ s, hit S i (t,v)}) ν := by
  simp_rw [← jointHit_integral]
  exact (jointHit_integrable S s).integral_prod_left

theorem jointLength_measurable (S : Strip a) (s : Finset ℕ) :
    Measurable (fun t => ν.real {v | ∀ i ∈ s, hit S i (t,v)}) := by
  simp_rw [← jointHit_integral]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (measurable_const.indicator (jointHit_measurable S s)).stronglyMeasurable

theorem jointHit_fubini (S : Strip a) (s : Finset ℕ) :
    μ.real (jointHit S s) = ∫ t, ν.real {v | ∀ i ∈ s, hit S i (t,v)} ∂ν := by
  rw [← integral_indicator_one (jointHit_measurable S s)]
  change (∫ z, (jointHit S s).indicator (fun _ => (1:ℝ)) z ∂ν.prod ν) = _
  rw [integral_prod _ (jointHit_integrable S s)]
  simp_rw [jointHit_integral]

theorem hit_subsets (S : Strip a) (z : ℝ × ℝ) (j : ℕ) :
    ((Finset.range ⌈a⌉₊).powersetCard j).filter (fun s => z ∈ jointHit S s) =
      (hits S z).powersetCard j := by
  ext s
  simp only [mem_filter, mem_powersetCard, jointHit, mem_setOf_eq, hits]
  constructor
  · rintro ⟨⟨hs,hc⟩,hp⟩
    exact ⟨fun i hi => mem_filter.mpr ⟨hs hi,hp i hi⟩,hc⟩
  · rintro ⟨hs,hc⟩
    exact ⟨⟨fun i hi => (mem_filter.mp (hs hi)).1,hc⟩,fun i hi => (mem_filter.mp (hs hi)).2⟩

theorem choose_hits_eq (S : Strip a) (j : ℕ) (z : ℝ × ℝ) :
    ((hits S z).card.choose j : ℝ) = ∑ s ∈ (Finset.range ⌈a⌉₊).powersetCard j,
      (jointHit S s).indicator (fun _ => (1:ℝ)) z := by
  simp only [Set.indicator_apply]
  rw [Finset.sum_boole, hit_subsets, Finset.card_powersetCard]

theorem binomial_arcs (S : Strip a) (j : ℕ) :
    (∫ z, ((hits S z).card.choose j : ℝ) ∂μ) =
    ∫ t, ∑ s ∈ (Finset.range ⌈a⌉₊).powersetCard j, ν.real {v | ∀ i ∈ s, hit S i (t,v)} ∂ν := by
  simp_rw [choose_hits_eq]
  rw [integral_finset_sum _ (fun s _ => jointHit_integrable S s),
    integral_finset_sum _ (fun s _ => jointLength_integrable S s)]
  apply Finset.sum_congr rfl
  intro s _
  rw [← jointHit_fubini]
  exact integral_indicator_one (jointHit_measurable S s)

end J4B
