import J4B.Boundary
import J4B.Area
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! Lattice count for arbitrary translations, and one finite box for the entire shift square. -/
noncomputable section
namespace J4B
open MeasureTheory Set Filter
open scoped Classical

variable {a : ℝ}

def indices (S : Strip a) (z : ℝ × ℝ) : Set (ℤ × ℤ) :=
  {k | shift k z ∈ region S}

def count (S : Strip a) (z : ℝ × ℝ) : ℕ := (indices S z).ncard

def lattice (z : ℝ × ℝ) : Set (ℝ × ℝ) := Set.range (fun k : ℤ × ℤ => shift k z)

theorem shift_inj (z : ℝ × ℝ) : Function.Injective (fun k : ℤ × ℤ => shift k z) := by
  rintro ⟨i,j⟩ ⟨r,s⟩ eq
  simpa [shift] using eq

theorem lattice_inter (S : Strip a) (z : ℝ × ℝ) :
    lattice z ∩ region S = (fun k => shift k z) '' indices S z := by
  ext p
  constructor
  · rintro ⟨⟨k,rfl⟩,h⟩
    exact ⟨k,h,rfl⟩
  · rintro ⟨k,h,rfl⟩
    exact ⟨⟨k,rfl⟩,h⟩

theorem count_lattice (S : Strip a) (z : ℝ × ℝ) :
    count S z = (lattice z ∩ region S).ncard := by
  rw [lattice_inter, ncard_image_of_injective _ (shift_inj z)]
  rfl

theorem strip_bounds (S : Strip a) :
    ∃ L H : ℝ, ∀ p ∈ region S, L < p.2 ∧ p.2 < H := by
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := a)).bddBelow_image S.clo.continuousOn
  obtain ⟨H,hH⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := a)).bddAbove_image S.chi.continuousOn
  refine ⟨L,H,fun p hp => ?_⟩
  have hx : p.1 ∈ Icc 0 a := ⟨hp.1.le,hp.2.1.le⟩
  exact ⟨lt_of_le_of_lt (hL (mem_image_of_mem _ hx)) hp.2.2.1,
    lt_of_lt_of_le hp.2.2.2 (hH (mem_image_of_mem _ hx))⟩

def box (a L H : ℝ) (b c : ℝ × ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc ⌊-c.1⌋ ⌈a-b.1⌉) ×ˢ (Finset.Icc ⌊L-c.2⌋ ⌈H-b.2⌉)

theorem rectangular_bound (S : Strip a) (b c : ℝ × ℝ) :
    ∃ L H : ℝ, ∀ z ∈ Icc b c, ∀ k, shift k z ∈ region S → k ∈ box a L H b c := by
  obtain ⟨L,H,h⟩ := strip_bounds S
  refine ⟨L,H,fun z hz k hk => ?_⟩
  obtain ⟨hl,hh⟩ := h _ hk
  obtain ⟨hx,hy,_⟩ := hk
  have hb : b.1 ≤ z.1 ∧ b.2 ≤ z.2 := hz.1
  have hc : z.1 ≤ c.1 ∧ z.2 ≤ c.2 := hz.2
  simp only [shift] at hx hy hl hh
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · apply (Int.cast_le (R := ℝ)).mp
    linarith [Int.floor_le (-c.1)]
  · apply (Int.cast_le (R := ℝ)).mp
    linarith [Int.le_ceil (a-b.1)]
  · apply (Int.cast_le (R := ℝ)).mp
    linarith [Int.floor_le (L-c.2)]
  · apply (Int.cast_le (R := ℝ)).mp
    linarith [Int.le_ceil (H-b.2)]

theorem indices_finite (S : Strip a) (z : ℝ × ℝ) : (indices S z).Finite := by
  obtain ⟨L,H,h⟩ := rectangular_bound S z z
  exact (box a L H z z).finite_toSet.subset (h z ⟨le_rfl,le_rfl⟩)

theorem lattice_finite (S : Strip a) (z : ℝ × ℝ) : (lattice z ∩ region S).Finite := by
  rw [lattice_inter]
  exact (indices_finite _ _).image _

theorem uniform_candidates (S : Strip a) :
    ∃ s : Finset (ℤ × ℤ), ∀ z ∈ square, ∀ k, shift k z ∈ region S → k ∈ s := by
  obtain ⟨L,H,h⟩ := rectangular_bound S (0,0) (1,1)
  exact ⟨_,fun z hz => h z ⟨⟨hz.1.1,hz.2.1⟩,⟨hz.1.2.le,hz.2.2.le⟩⟩⟩

theorem count_filter (S : Strip a) (z : ℝ × ℝ) (s : Finset (ℤ × ℤ))
    (hc : ∀ k, shift k z ∈ region S → k ∈ s) :
    count S z = (s.filter fun k => shift k z ∈ region S).card := by
  have e : indices S z = ↑(s.filter fun k => shift k z ∈ region S) := by
    ext k
    simp only [indices, mem_setOf_eq, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => ⟨hc k h,h⟩,And.right⟩
  rw [count, e, ncard_coe_Finset]

theorem count_measurable (S : Strip a) : Measurable (count S) := by
  apply measurable_ncard.comp (f := indices S)
  apply measurable_set_iff.mpr
  intro k
  exact measurableSet_setOf.mp ((region_open S).measurableSet.preimage (shift_continuous k).measurable)

theorem ae_box_bound (S : Strip a) : ∃ N : ℕ, ∀ᵐ z ∂μ, count S z ≤ N := by
  obtain ⟨s,h⟩ := uniform_candidates S
  refine ⟨s.card,?_⟩
  filter_upwards [ae_square] with z hz
  rw [count_filter S z s (h z hz)]
  exact Finset.card_filter_le _ _

theorem ae_closed_count (S : Strip a) :
    ∀ᵐ z ∂μ, {k : ℤ × ℤ | shift k z ∈ closedRegion S}.ncard = count S z := by
  filter_upwards [ae_closed_iff_region S] with z hz
  exact congrArg Set.ncard (Set.ext hz)

theorem mean_area (S : Strip a) : (∫ z, (count S z : ℝ) ∂μ) = volume.real (region S) := by
  obtain ⟨s,h⟩ := uniform_candidates S
  rw [← area_tiling (region_open S).measurableSet s h]
  apply integral_congr_ae
  filter_upwards [ae_square] with z hz
  rw [count_filter S z s (h z hz)]
  simp only [indicator, Finset.sum_boole]
end J4B
