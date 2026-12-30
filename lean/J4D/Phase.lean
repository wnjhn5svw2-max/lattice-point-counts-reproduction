import J4D.Geometry
import J4B.Formula

/-! Horizontal partition, conditional tent distribution, and actual common-phase count. -/
noncomputable section
namespace J4D
open Set Finset MeasureTheory J4B
open scoped Classical

theorem parity_enum (p : ℕ) (hp : 0 < p) :
    Nonempty (Fin (2^(p-1)) ≃ ↥(J4A.evenWords p)) ∧
    Nonempty (Fin (2^(p-1)) ≃ ↥(J4A.oddWords p)) := by
  obtain ⟨he,ho⟩ := J4A.parity_sizes hp
  constructor
  · exact ⟨(Fintype.equivFinOfCardEq (by simpa using he)).symm⟩
  · exact ⟨(Fintype.equivFinOfCardEq (by simpa using ho)).symm⟩

theorem cell_cover {K : ℕ} {d u : ℝ} (hd : 0 < d) (hu : u ∈ Set.Ico 0 ((K:ℝ)*d)) :
    ∃ s : Fin K, u ∈ Set.Ico ((s:ℝ)*d) ((s:ℝ)*d+d) := by
  have hu0 : 0 ≤ u/d := div_nonneg hu.1 hd.le
  have hlt : u/d < (K:ℝ) := (div_lt_iff₀ hd).mpr hu.2
  let k := ⌊u/d⌋₊
  have hk : k < K := by
    have h : (k:ℝ) ≤ u/d := Nat.floor_le hu0
    exact_mod_cast (h.trans_lt hlt)
  refine ⟨⟨k,hk⟩,?_⟩
  constructor
  · exact (le_div_iff₀ hd).mp (Nat.floor_le hu0)
  · have h := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (u/d))
    dsimp [k]
    linarith

theorem cells_disjoint {K : ℕ} {d : ℝ} (hd : 0 < d) (s t : Fin K) (hst : s ≠ t) :
    Disjoint (Set.Ico ((s:ℝ)*d) ((s:ℝ)*d+d))
      (Set.Ico ((t:ℝ)*d) ((t:ℝ)*d+d)) := by
  rw [Set.disjoint_left]
  intro u hs ht
  have hne : (s:ℕ) ≠ (t:ℕ) := fun h => hst (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hh|hh
  · have he : (s:ℝ)+1 ≤ (t:ℝ) := by exact_mod_cast hh
    nlinarith [mul_le_mul_of_nonneg_right he hd.le, hs.2, ht.1]
  · have he : (t:ℝ)+1 ≤ (s:ℝ) := by exact_mod_cast hh
    nlinarith [mul_le_mul_of_nonneg_right he hd.le, ht.2, hs.1]

theorem cell_length {l d : ℝ} (hd : 0 ≤ d) :
    volume.real (Set.Ico l (l+d)) = d := by
  rw [Real.volume_real_Ico_of_le (by linarith)]
  ring

theorem tent_sublevel {l d y : ℝ} (hd : 0 < d) (_hy : 0 ≤ y) (hy' : y ≤ 1/4) :
    {x | x ∈ Set.Icc l (l+d) ∧ tent l d x ≤ y} =
      Set.Icc l (l+2*d*y) ∪ Set.Icc (l+d-2*d*y) (l+d) := by
  have hmid : 2*d*y ≤ d/2 := by nlinarith
  ext x
  simp only [mem_setOf_eq, Set.mem_union, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hxl,hxr⟩, ht⟩
    by_cases hx : x ≤ l+d/2
    · rw [tent_rising hd.le hxl hx, div_le_iff₀ (by positivity : 0 < 2*d)] at ht
      exact Or.inl ⟨hxl,by linarith⟩
    · rw [tent_falling hd.le (le_of_not_ge hx) hxr, div_le_iff₀ (by positivity : 0 < 2*d)] at ht
      exact Or.inr ⟨by linarith,hxr⟩
  · rintro (⟨hxl,hxr⟩|⟨hxl,hxr⟩)
    · have hx : x ≤ l+d/2 := by linarith
      refine ⟨⟨hxl,by linarith⟩,?_⟩
      rw [tent_rising hd.le hxl hx, div_le_iff₀ (by positivity : 0 < 2*d)]
      linarith
    · have hx : l+d/2 ≤ x := by linarith
      refine ⟨⟨by linarith,hxr⟩,?_⟩
      rw [tent_falling hd.le hx hxr, div_le_iff₀ (by positivity : 0 < 2*d)]
      linarith

/-- Under normalized Lebesgue measure on one cell, the tent has uniform CDF.
The half-open cell gives the same CDF, since endpoints have zero measure. -/
theorem tent_sublevel_length {l d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y) (hy' : y ≤ 1/4) :
    volume.real {x | x ∈ Set.Icc l (l+d) ∧ tent l d x ≤ y} = 4*d*y := by
  by_cases h : y = 1/4
  · subst y
    have e : {x | x ∈ Set.Icc l (l+d) ∧ tent l d x ≤ 1/4} = Set.Icc l (l+d) := by
      ext x
      exact and_iff_left (tent_bounds hd).2
    rw [e,Real.volume_real_Icc_of_le (by linarith)]
    ring
  · rw [tent_sublevel hd hy hy']
    have hlt : y < 1/4 := lt_of_le_of_ne hy' h
    have hsep : l+2*d*y < l+d-2*d*y := by
      nlinarith [mul_pos hd (sub_pos.mpr hlt)]
    have dis : Disjoint (Set.Icc l (l+2*d*y)) (Set.Icc (l+d-2*d*y) (l+d)) := by
      rw [Set.disjoint_left]
      intro x h₁ h₂
      linarith [h₁.2,h₂.1]
    rw [measureReal_union dis measurableSet_Icc
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top),
      Real.volume_real_Icc_of_le (by nlinarith),
      Real.volume_real_Icc_of_le (by nlinarith)]
    ring

theorem normalized_tent_cdf {l d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y) (hy' : y ≤ 1/4) :
    volume.real {x | x ∈ Set.Icc l (l+d) ∧ tent l d x ≤ y} / d = 4*y := by
  rw [tent_sublevel_length hd hy hy']
  field_simp
  ring

/-- Actual N, not an independently sampled column table. -/
theorem encoded_count_arcs (a : ℝ) (p K : ℕ) (d h u v : ℝ)
    (A : Fin p → Fin K → ℝ) (hh : h ≤ 1) (hu : u ∈ unitI) :
    (N (profileDomain a (encodedProfile p K d A) h) (u,v) : ℝ) =
      ∑ i ∈ columns a u,
        if v ∈ phaseArc (encodedProfile p K d A (u+i)) h then (1:ℝ) else 0 := by
  let F := encodedProfile p K d A
  let hc := encoded_continuous p K d A
  have eq : profileDomain a F h = region (band a F hc h) := by
    rw [profileDomain,band_region]
  rw [eq,N_region,count_arcs (band_thin _ _ _ hh) u v hu]
  apply Finset.sum_congr rfl
  intro i _
  simp only [band, show F (u+i)+h-F (u+i)=h by ring]
  rfl

/-- The remaining horizontal phase is identical for any two coded tables. -/
theorem encoded_tail_count {a d h u v : ℝ} {p K : ℕ} (hd : 0 ≤ d)
    (hKd : (K:ℝ)*d ≤ 1) (A B : Fin p → Fin K → ℝ) (hh : h ≤ 1)
    (hu : u ∈ Set.Ico ((K:ℝ)*d) 1) :
    N (profileDomain a (encodedProfile p K d A) h) (u,v) =
      N (profileDomain a (encodedProfile p K d B) h) (u,v) := by
  have hu0 : u ∈ unitI := ⟨(by positivity : (0:ℝ) ≤ (K:ℝ)*d).trans hu.1,hu.2⟩
  apply Nat.cast_inj (R := ℝ).mp
  rw [encoded_count_arcs a p K d h u v A hh hu0,
    encoded_count_arcs a p K d h u v B hh hu0]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm u (i:ℝ), encoded_tail hd hKd A ⟨hu.1,hu.2.le⟩,
    encoded_tail hd hKd B ⟨hu.1,hu.2.le⟩]

/-- In the encoded horizontal group the range is exactly n, including every extra column.
The formula uses the same v in every phase arc. -/
theorem encoded_cell_count {a d h u v : ℝ} {p K : ℕ} (ha : 0 < a) (hd : 0 ≤ d)
    (hKd : (K:ℝ)*d ≤ 1) (A : Fin p → Fin K → ℝ) (t : Fin K)
    (hh : h ≤ 1) (hu : u ∈ Set.Ioo 0 (a-(⌈a⌉₊:ℝ)+1))
    (hcell : u ∈ Set.Icc ((t:ℝ)*d) ((t:ℝ)*d+d)) :
    (N (profileDomain a (encodedProfile p K d A) h) (u,v) : ℝ) =
      ∑ i ∈ Finset.range ⌈a⌉₊,
        if v ∈ phaseArc (if hi : i < p then A ⟨i,hi⟩ t * tent ((t:ℝ)*d) d u else 0) h
        then (1:ℝ) else 0 := by
  have hu1 : u < 1 := hu.2.trans_le (last_phase_bounds ha).2
  rw [encoded_count_arcs a p K d h u v A hh ⟨hu.1.le,hu1⟩,
    columns_by_last_phase ha ⟨hu.1,hu1⟩, if_pos hu.2]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i < p
  · rw [dif_pos hi, add_comm u (i:ℝ)]
    have eq := encoded_at_cell hd hKd A (⟨i,hi⟩ : Fin p) t hcell
    simpa using congrArg (fun z => if v ∈ phaseArc z h then (1:ℝ) else 0) eq
  · rw [dif_neg hi, add_comm u (i:ℝ),
      encoded_extra hd hKd A (Nat.le_of_not_gt hi) ⟨hu.1.le,hu1.le⟩]

end J4D
