import J4B.Counting

/-! The second moment counts ordered pairs, including the diagonal.
The displacement is the first index minus the second in both coordinates. -/
noncomputable section
namespace J4B
open MeasureTheory Set
open scoped Classical

theorem volume_ne_top_of_candidates {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (s : Finset (ℤ × ℤ)) (hc : ∀ z ∈ square, ∀ k : ℤ × ℤ, shift k z ∈ D → k ∈ s) :
    volume D ≠ ⊤ := by
  have hu := measure_biUnion_finset_le (μ := volume) s (fun k => D ∩ tile k)
  rw [tile_cover s hc] at hu
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr ?_) hu
  intro k _
  rw [← tile_measure hD k]
  exact measure_ne_top _ _

theorem region_volume_ne_top {a : ℝ} (S : Strip a) : volume (region S) ≠ ⊤ := by
  obtain ⟨s,hc⟩ := uniform_candidates S
  exact volume_ne_top_of_candidates (region_open S).measurableSet s hc

def offsets (s : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  Finset.image₂ (· - ·) s s

def overlap (D : Set (ℝ × ℝ)) (v : ℤ × ℤ) : Set (ℝ × ℝ) :=
  D ∩ (shift (-v) ⁻¹' D)

theorem shift_back (k v : ℤ × ℤ) (z : ℝ × ℝ) :
    shift (-v) (shift k z) = shift (k - v) z := by
  simp only [shift, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add, Int.cast_add,
    Int.cast_neg, Int.cast_sub, sub_eq_add_neg, add_assoc]

theorem overlap_translate (D : Set (ℝ × ℝ)) (v : ℤ × ℤ) :
    overlap D v = D ∩ (shift v '' D) := by
  ext x
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,shift (-v) x,h',?_⟩
    simp [shift]
  · rintro ⟨h,y,hy,rfl⟩
    refine ⟨h,?_⟩
    change shift (-v) (shift v y) ∈ D
    simpa [shift] using hy

theorem overlap_measurable {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (v : ℤ × ℤ) :
    MeasurableSet (overlap D v) :=
  hD.inter (hD.preimage (shift_continuous (-v)).measurable)

theorem overlap_outside {D : Set (ℝ × ℝ)} {s : Finset (ℤ × ℤ)}
    (hc : ∀ z ∈ square, ∀ k : ℤ × ℤ, shift k z ∈ D → k ∈ s)
    {v : ℤ × ℤ} (hv : v ∉ offsets s) : overlap D v = ∅ := by
  refine eq_empty_of_forall_not_mem fun x hx => hv ?_
  let z := (Int.fract x.1, Int.fract x.2)
  have hz : z ∈ square :=
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  let k := (⌊x.1⌋, ⌊x.2⌋)
  have h : shift k z = x := Prod.ext (Int.fract_add_floor _) (Int.fract_add_floor _)
  have hk : shift k z ∈ D := h.symm ▸ hx.1
  have hj : shift (k - v) z ∈ D := by rw [← shift_back, h]; exact hx.2
  exact Finset.mem_image₂.mpr ⟨k, hc z hz k hk, k-v, hc z hz (k-v) hj, sub_sub_cancel k v⟩

theorem sum_by_offset {s : Finset (ℤ × ℤ)} {k : ℤ × ℤ} (hk : k ∈ s)
    (f : ℤ × ℤ → ℝ) (hf : ∀ j ∉ s, f j = 0) :
    (∑ j ∈ s, f j) = ∑ v ∈ offsets s, f (k - v) := by
  have hsub : s.image (k - ·) ⊆ offsets s := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image₂.mpr ⟨k,hk,j,hj,rfl⟩
  calc
    _ = ∑ v ∈ s.image (k - ·), f (k - v) := by
      rw [Finset.sum_image (fun _ _ _ _ he => sub_right_inj.mp he)]
      simp only [sub_sub_cancel]
    _ = _ := by
      refine Finset.sum_subset hsub (fun v _ hn => hf _ ?_)
      intro hj
      exact hn (Finset.mem_image.mpr ⟨k-v,hj,sub_sub_cancel k v⟩)

theorem overlap_indicator (D : Set (ℝ × ℝ)) (v k : ℤ × ℤ) (z : ℝ × ℝ) :
    D.indicator (fun _ => (1 : ℝ)) (shift k z) *
      D.indicator (fun _ => (1 : ℝ)) (shift (k-v) z) =
      (overlap D v).indicator (fun _ => (1 : ℝ)) (shift k z) := by
  by_cases hk : shift k z ∈ D <;> simp [Set.indicator, overlap, hk, shift_back]

variable {a : ℝ}

theorem pair_count (S : Strip a) (z : ℝ × ℝ) (s : Finset (ℤ × ℤ))
    (hc : ∀ k, shift k z ∈ region S → k ∈ s) :
    (count S z : ℝ)^2 =
      ∑ v ∈ offsets s, ∑ k ∈ s,
        (overlap (region S) v).indicator (fun _ => (1 : ℝ)) (shift k z) := by
  let f := fun k => (region S).indicator (fun _ => (1 : ℝ)) (shift k z)
  have hf : ∀ j ∉ s, f j = 0 := fun j hj => indicator_of_not_mem (mt (hc j) hj) _
  have hsum : (count S z : ℝ) = ∑ k ∈ s, f k := by
    rw [count_filter S z s hc]
    simp only [f, indicator, Finset.sum_boole]
  rw [hsum, sq, Finset.sum_mul, Finset.sum_comm (s := offsets s) (t := s)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [sum_by_offset hk f hf, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun v _ => overlap_indicator _ v k z)

theorem second_moment_finite (S : Strip a) (s : Finset (ℤ × ℤ))
    (hc : ∀ z ∈ square, ∀ k : ℤ × ℤ, shift k z ∈ region S → k ∈ s) :
    (∫ z, (count S z : ℝ)^2 ∂μ) =
      ∑ v ∈ offsets s, volume.real (overlap (region S) v) := by
  have hm := overlap_measurable (region_open S).measurableSet
  let F := fun (v k : ℤ × ℤ) (z : ℝ × ℝ) =>
    (overlap (region S) v).indicator (fun _ => (1 : ℝ)) (shift k z)
  have hi (v k : ℤ × ℤ) : Integrable (F v k) μ := by
    have he : F v k = (shift k ⁻¹' overlap (region S) v).indicator (fun _ => (1 : ℝ)) := by
      funext z
      exact (indicator_comp_right (s := overlap (region S) v)
        (g := fun _ => (1 : ℝ)) (shift k)).symm
    rw [he]
    exact (integrable_const _).indicator ((hm v).preimage (shift_continuous k).measurable)
  calc
    _ = ∫ z, ∑ v ∈ offsets s, ∑ k ∈ s, F v k z ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_square] with z hz
      exact pair_count S z s (hc z hz)
    _ = _ := by
      rw [integral_finset_sum (offsets s)
        (fun v _ => integrable_finset_sum s (fun k _ => hi v k))]
      apply Finset.sum_congr rfl
      intro v _
      exact area_tiling (hm v) s (fun z hz k h => hc z hz k h.1)

/-- Only offsets in s-s can contribute, for any uniform candidate set s. -/
theorem second_moment_area (S : Strip a) :
    (∫ z, (count S z : ℝ)^2 ∂μ) =
      ∑' v : ℤ × ℤ, volume.real (region S ∩ (shift v '' region S)) := by
  obtain ⟨s,hc⟩ := uniform_candidates S
  simp_rw [← overlap_translate]
  rw [tsum_eq_sum (s := offsets s) (fun v hv => by
    rw [overlap_outside hc hv, measureReal_empty])]
  exact second_moment_finite S s hc

end J4B
