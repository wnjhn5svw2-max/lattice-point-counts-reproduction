import J4D

/-! Integer lifts of differences of observables for two fixed codes. -/
noncomputable section
namespace J4D
open J4B J4C Set MeasureTheory

/-- The full-column increment is valid in the difference because the two
counts coincide on the tail. For a single arbitrary profile this replacement
of the random column count by the ceiling of the width is not justified. -/
theorem shift_difference {a h : ℝ} {p K : ℕ} (ha : 0 < a) (hK : 0 < K)
    (A B : Fin p → Fin K → ℝ) (l : ℕ) (hh : h ∈ Icc (0:ℝ) 1) (f : ℕ → ℝ) :
    let ψ := encodedProfile p K (cellWidth a K) A
    let φ := encodedProfile p K (cellWidth a K) B
    (∫ z, f (N (profileDomain a ψ ((l:ℝ)+h)) z) ∂μ) -
      (∫ z, f (N (profileDomain a φ ((l:ℝ)+h)) z) ∂μ) =
    (∫ z, f (l*⌈a⌉₊ + N (profileDomain a ψ h) z) ∂μ) -
      (∫ z, f (l*⌈a⌉₊ + N (profileDomain a φ h) z) ∂μ) := by
  intro ψ φ
  have hψ : polygonalProfile a ψ := encoded_polygonal _ _ _ _ A
  have hφ : polygonalProfile a φ := encoded_polygonal _ _ _ _ B
  have hb (z : ℝ × ℝ) : M a z ≤ ⌈a⌉₊ := by
    unfold M columns
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hsmall {g : ℝ → ℝ} (hg : polygonalProfile a g) :
      ∀ᵐ z ∂μ, sample a g h z ≤ ⌈a⌉₊ := by
    filter_upwards [sample_small ha hg hh.2] with z hz
    exact hz.trans (hb z)
  have hi {g : ℝ → ℝ} (hg : polygonalProfile a g) :
      Integrable (fun z => f (sample a g ((l:ℝ)+h) z)) μ := by
    apply observable_integrable (n := l*⌈a⌉₊+⌈a⌉₊) (sample_measurable ha hg _)
    filter_upwards [sample_add ha hg l hh.1, hsmall hg] with z he hz
    rw [he]
    exact Nat.add_le_add (Nat.mul_le_mul_left l (hb z)) hz
  have hs {g : ℝ → ℝ} (hg : polygonalProfile a g) :
      Integrable (fun z => f (l*⌈a⌉₊ + sample a g h z)) μ :=
    observable_integrable (sample_measurable ha hg _) (hsmall hg) (fun k => f (l*⌈a⌉₊ + k))
  change (∫ z, f (sample a ψ ((l:ℝ)+h) z) ∂μ) - (∫ z, f (sample a φ ((l:ℝ)+h) z) ∂μ) =
    (∫ z, f (l*⌈a⌉₊ + sample a ψ h z) ∂μ) - (∫ z, f (l*⌈a⌉₊ + sample a φ h z) ∂μ)
  rw [← integral_sub (hi hψ) (hi hφ), ← integral_sub (hs hψ) (hs hφ)]
  apply integral_congr_ae
  filter_upwards [ae_inner, sample_add ha hψ l hh.1, sample_add ha hφ l hh.1]
    with z hz eψ eφ
  rw [eψ,eφ]
  by_cases hu : z.1 < a-(⌈a⌉₊:ℝ)+1
  · have hm : M a z = ⌈a⌉₊ := by
      rw [M,columns_by_last_phase ha hz.1,if_pos hu,Finset.card_range]
    rw [hm]
  · have he : sample a ψ h z = sample a φ h z := by
      apply encoded_tail_count (cellWidth_pos ha hK).le (cellWidth_le ha hK) A B hh.2
      rw [cellWidth_mul hK]
      exact ⟨not_lt.mp hu,hz.1.2⟩
    rw [he,sub_self,sub_self]

end J4D
