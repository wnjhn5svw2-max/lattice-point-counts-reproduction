import J4C.Separation

/-! Theorem 1, extension and upper implications only. These are laws at each
height. No independence across columns or common conull set over heights. -/
noncomputable section
namespace J4C
open J4B Set MeasureTheory

def positiveLaws (D E : ℝ → Set (ℝ × ℝ)) : Prop :=
  ∀ t : ℝ, 0 < t → law (N (D t)) = law (N (E t))

variable {a h : ℝ} {ψ φ : ℝ → ℝ}

theorem integer_equal (ha : 0 < a) (hp : polygonalProfile a ψ) (hq : polygonalProfile a φ)
    (l : ℕ) :
    law (N (profileDomain a ψ l)) = law (N (profileDomain a φ l)) :=
  (integer_law ha hp l).trans (integer_law ha hq l).symm

theorem paired_extension (ha : 0 < a) (hp : polygonalProfile a ψ) (hq : polygonalProfile a φ)
    (hh : h ∈ Ioo (0:ℝ) 1)
    (e : law (N (profileDomain a ψ h)) = law (N (profileDomain a φ h)))
    (f : law (N (profileDomain a ψ (1-h))) = law (N (profileDomain a φ (1-h))))
    (l : ℕ) :
    law (N (profileDomain a ψ ((l:ℝ)+h))) = law (N (profileDomain a φ ((l:ℝ)+h))) := by
  have hs : h ∈ Ico (0:ℝ) 1 := ⟨hh.1.le,hh.2⟩
  exact (represents_iff (profile_mixture ha hp l hs) (profile_mixture ha hq l hs)
    (sample_measurable ha hp _) (sample_measurable ha hq _)).mpr
    ((separate ha hp hq hh e f).2.2 l)

theorem half_extension (ha : 0 < a) (hp : polygonalProfile a ψ) (hq : polygonalProfile a φ)
    (e : law (N (profileDomain a ψ (1/2))) = law (N (profileDomain a φ (1/2))))
    (l : ℕ) :
    law (N (profileDomain a ψ ((l:ℝ)+1/2))) =
    law (N (profileDomain a φ ((l:ℝ)+1/2))) := by
  apply paired_extension ha hp hq (by constructor <;> norm_num) e _ l
  norm_num
  exact e

theorem fixed_profile_extension (ha : 0 < a)
    (hp : polygonalProfile a ψ) (hq : polygonalProfile a φ)
    (hm : smallLaws (profileDomain a ψ) (profileDomain a φ)) :
    ∀ t : ℝ, 0 < t → law (N (profileDomain a ψ t)) = law (N (profileDomain a φ t)) := by
  intro t ht
  let l : ℕ := ⌊t⌋₊
  let u : ℝ := t - (l:ℝ)
  have hu : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le ht.le)
  have hu1 : u < 1 := by
    change t - (⌊t⌋₊ : ℝ) < 1
    linarith [Nat.lt_floor_add_one t]
  have et : t = (l:ℝ) + u := (add_sub_cancel _ _).symm
  rw [et]
  rcases hu.eq_or_lt with h0|hp0
  · rw [← h0,add_zero]
    exact integer_equal ha hp hq l
  · have hsmall : u ∈ Ioo (0:ℝ) 1 := ⟨hp0,hu1⟩
    have hother : 1-u ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith
    exact paired_extension ha hp hq hsmall (hm u hsmall) (hm (1-u) hother) l

theorem fixed_profile_iff (ha : 0 < a) (hp : polygonalProfile a ψ) (hq : polygonalProfile a φ) :
    smallLaws (profileDomain a ψ) (profileDomain a φ) ↔
    positiveLaws (profileDomain a ψ) (profileDomain a φ) :=
  ⟨fixed_profile_extension ha hp hq,fun e h hh => e h hh.1⟩

theorem all_height_upper {r : ℕ} (ha : 0 < a)
    (hp : polygonalProfile a ψ) (hq : polygonalProfile a φ) (hr : ⌈a⌉₊ ≤ r)
    (hm : momentCurves r (profileDomain a ψ) (profileDomain a φ)) :
    ∀ t : ℝ, 0 < t → law (N (profileDomain a ψ t)) = law (N (profileDomain a φ t)) :=
  fixed_profile_extension ha hp hq (band_upper ha hp hq hr hm)

theorem narrow_all_heights (ha : 0 < a) (hw : a ≤ 1)
    (hp : polygonalProfile a ψ) (hq : polygonalProfile a φ) :
    ∀ t : ℝ, 0 < t → law (N (profileDomain a ψ t)) = law (N (profileDomain a φ t)) :=
  fixed_profile_extension ha hp hq (fun h hh => narrow_band ha hw hp hq h ⟨hh.1,hh.2.le⟩)

end J4C
