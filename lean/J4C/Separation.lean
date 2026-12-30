import J4C.Profile
import J4C.Inversion

/-! R3 eq:mix. The polynomial argument works unchanged at half height, integer
width, widths below one and when the group with more columns has zero mass. -/
noncomputable section
namespace J4C
open J4B Set MeasureTheory Polynomial

def total (a : ℝ) (ψ : ℝ → ℝ) (h : ℝ) : ℝ[X] :=
  part a ⌊a⌋₊ (sample a ψ h) + part a (⌊a⌋₊+1) (sample a ψ h)

variable {a h : ℝ} {ψ φ : ℝ → ℝ}

theorem total_represents (ha : 0 < a) (hp : polygonalProfile a ψ) (h1 : h ≤ 1) :
    represents (total a ψ h) (sample a ψ h) :=
  split_represents ha (sample_small ha hp h1) (sample_measurable ha hp h)

theorem total_eval (ha : 0 < a) (hp : polygonalProfile a ψ) (h1 : h ≤ 1) (x : ℝ) :
    (total a ψ h).eval x = ∫ z, x ^ N (profileDomain a ψ h) z ∂μ := by
  have hm := sample_measurable ha hp h
  have hb := sample_small ha hp h1
  have hi (j : ℕ) := subPGF_integrable (group_measurable a j) hm (group_bound hb j) x
  rw [total,eval_add,part_eval hm hb,part_eval hm hb,← integral_add (hi _) (hi _)]
  apply integral_congr_ae
  filter_upwards [two_groups ha] with z hz
  rcases hz with he|he <;> simp [group,he,sample]

theorem total_reflect (ha : 0 < a) (hp : polygonalProfile a ψ)
    (hh : h ∈ Ioo (0:ℝ) 1) :
    total a ψ (1-h) =
      reflect ⌊a⌋₊ (part a ⌊a⌋₊ (sample a ψ h)) +
      reflect (⌊a⌋₊+1) (part a (⌊a⌋₊+1) (sample a ψ h)) := by
  rw [total,profile_reflect ha hp hh,profile_reflect ha hp hh]

theorem profile_inversion (ha : 0 < a) (hp : polygonalProfile a ψ)
    (hh : h ∈ Ioo (0:ℝ) 1) {x : ℝ} (hx : x ≠ 0) (hx1 : x ≠ 1) :
    (part a ⌊a⌋₊ (sample a ψ h)).eval x =
      (x^(⌊a⌋₊+1) * (total a ψ (1-h)).eval x⁻¹ - (total a ψ h).eval x)/(x-1) ∧
    (part a (⌊a⌋₊+1) (sample a ψ h)).eval x =
      (total a ψ h).eval x - (part a ⌊a⌋₊ (sample a ψ h)).eval x :=
  mix_eval (part_degree _ _ _) (part_degree _ _ _) rfl (total_reflect ha hp hh) hx hx1

theorem total_of_law (ha : 0 < a) (hp : polygonalProfile a ψ) (hq : polygonalProfile a φ)
    (h1 : h ≤ 1) (he : law (sample a ψ h) = law (sample a φ h)) :
    total a ψ h = total a φ h :=
  (represents_iff (total_represents ha hp h1) (total_represents ha hq h1)
    (sample_measurable ha hp _) (sample_measurable ha hq _)).mp he

theorem separate (ha : 0 < a) (hp : polygonalProfile a ψ) (hq : polygonalProfile a φ)
    (hh : h ∈ Ioo (0:ℝ) 1)
    (e : law (sample a ψ h) = law (sample a φ h))
    (f : law (sample a ψ (1-h)) = law (sample a φ (1-h))) :
    part a ⌊a⌋₊ (sample a ψ h) = part a ⌊a⌋₊ (sample a φ h) ∧
    part a (⌊a⌋₊+1) (sample a ψ h) = part a (⌊a⌋₊+1) (sample a φ h) ∧
    ∀ l : ℕ, mixture a l (sample a ψ h) = mixture a l (sample a φ h) := by
  have hsum := total_of_law ha hp hq hh.2.le e
  have hrev := total_of_law ha hp hq (show 1-h ≤ 1 by linarith [hh.1]) f
  rw [total_reflect ha hp hh,total_reflect ha hq hh] at hrev
  exact J4A.fixed_band_extension (part_degree _ _ _) (part_degree _ _ _) hsum hrev

theorem half_separate (ha : 0 < a) (hp : polygonalProfile a ψ) (hq : polygonalProfile a φ)
    (e : law (sample a ψ (1/2)) = law (sample a φ (1/2))) :
    ∀ l : ℕ, mixture a l (sample a ψ (1/2)) = mixture a l (sample a φ (1/2)) := by
  have h : 1 - (1/2:ℝ) = 1/2 := by norm_num
  exact (separate ha hp hq (by constructor <;> norm_num) e (by rw [h]; exact e)).2.2

end J4C
