import J4C.Mixture
import J4C.Increment

/-! Work on the paper's actual open band. Extend each profile once, before choosing heights. -/
noncomputable section
namespace J4C
open J4B Set MeasureTheory Polynomial

def sample (a : ℝ) (ψ : ℝ → ℝ) (h : ℝ) := N (profileDomain a ψ h)

variable {a h : ℝ} {ψ : ℝ → ℝ}

theorem fixed_profile (ha : 0 < a) (hp : polygonalProfile a ψ) :
    ∃ (F : ℝ → ℝ) (hc : Continuous F), ∀ t : ℝ,
      profileDomain a ψ t = region (band a F hc t) ∧
      sample a ψ t = count (band a F hc t) := by
  obtain ⟨F,hc,e⟩ := polygonal_family ha hp
  refine ⟨F,hc,fun t => ?_⟩
  have eq : profileDomain a ψ t = region (band a F hc t) := (e t).symm
  exact ⟨eq,by rw [sample,eq,N_region]⟩

theorem profile_finite (ha : 0 < a) (hp : polygonalProfile a ψ) (t : ℝ) (z : ℝ × ℝ) :
    (lattice z ∩ profileDomain a ψ t).Finite := by
  obtain ⟨F,hc,e⟩ := fixed_profile ha hp
  rw [(e t).1]
  exact lattice_finite _ _

theorem sample_measurable (ha : 0 < a) (hp : polygonalProfile a ψ) (t : ℝ) :
    Measurable (sample a ψ t) := by
  obtain ⟨F,hc,e⟩ := fixed_profile ha hp
  rw [(e t).2]
  exact count_measurable _

theorem sample_small (ha : 0 < a) (hp : polygonalProfile a ψ) (h1 : h ≤ 1) :
    perColumn a (sample a ψ h) := by
  obtain ⟨F,hc,e⟩ := fixed_profile ha hp
  rw [(e h).2]
  exact thin_perColumn (band_thin _ _ _ h1)

theorem sample_zero (ha : 0 < a) (hp : polygonalProfile a ψ) :
    sample a ψ 0 = fun _ => 0 := by
  obtain ⟨F,hc,e⟩ := fixed_profile ha hp
  exact (e 0).2.trans (band_zero _ _ _)

theorem sample_complement (ha : 0 < a) (hp : polygonalProfile a ψ)
    (hh : h ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ z ∂μ, sample a ψ h z + sample a ψ (1-h) (turn h z) = M a z := by
  obtain ⟨F,hc,e⟩ := fixed_profile ha hp
  rw [(e h).2,(e (1-h)).2]
  exact band_complement a F hc hh

theorem sample_add (ha : 0 < a) (hp : polygonalProfile a ψ)
    (l : ℕ) (hh : 0 ≤ h) :
    ∀ᵐ z ∂μ, sample a ψ ((l:ℝ)+h) z = l*M a z + sample a ψ h z := by
  obtain ⟨F,hc,e⟩ := fixed_profile ha hp
  rw [(e (l+h)).2,(e h).2]
  exact band_add a F hc l hh

theorem sample_integer (ha : 0 < a) (hp : polygonalProfile a ψ) (l : ℕ) :
    ∀ᵐ z ∂μ, sample a ψ (l:ℝ) z = l*M a z := by
  simpa only [add_zero,sample_zero ha hp] using sample_add ha hp l (le_refl (0:ℝ))

theorem integer_law (ha : 0 < a) (hp : polygonalProfile a ψ) (l : ℕ) :
    law (N (profileDomain a ψ (l:ℝ))) = law (fun z => l*M a z) :=
  Measure.map_congr (sample_integer ha hp l)

theorem profile_reflect (ha : 0 < a) (hp : polygonalProfile a ψ)
    (hh : h ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    part a j (sample a ψ (1-h)) = reflect j (part a j (sample a ψ h)) :=
  reflect_part hh (sample_measurable ha hp _) (sample_complement ha hp hh) j

theorem profile_part_eval (ha : 0 < a) (hp : polygonalProfile a ψ)
    (hh : h ∈ Icc (0:ℝ) 1) (j : ℕ) (x : ℝ) :
    (part a j (sample a ψ h)).eval x =
      ∫ z, (group a j).indicator (fun u => x ^ N (profileDomain a ψ h) u) z ∂μ :=
  part_eval (sample_measurable ha hp h) (sample_small ha hp hh.2) j x

theorem profile_shift_eval (ha : 0 < a) (hp : polygonalProfile a ψ)
    (l j : ℕ) (hh : h ∈ Ico (0:ℝ) 1) (x : ℝ) :
    (X^(l*j) * part a j (sample a ψ h)).eval x =
      ∫ z, (group a j).indicator (fun u => x ^ N (profileDomain a ψ ((l:ℝ)+h)) u) z ∂μ :=
  shifted_group_eval (sample_small ha hp hh.2.le)
    (sample_measurable ha hp _) (sample_add ha hp l hh.1) j x

theorem profile_mixture (ha : 0 < a) (hp : polygonalProfile a ψ)
    (l : ℕ) (hh : h ∈ Ico (0:ℝ) 1) :
    represents (mixture a l (sample a ψ h)) (sample a ψ ((l:ℝ)+h)) :=
  mixture_represents ha (sample_small ha hp hh.2.le)
    (sample_measurable ha hp _) (sample_add ha hp l hh.1)

end J4C
