import J4C.Extension

/-! Group probabilities and two degenerate widths. -/
noncomputable section
namespace J4C
open J4B MeasureTheory Set Polynomial

variable {a h : ℝ} {ψ : ℝ → ℝ}

theorem short_masses (ha : 0 < a) (hp : polygonalProfile a ψ) (h1 : h ≤ 1) :
    (part a ⌊a⌋₊ (sample a ψ h)).eval 1 = 1 - (a - (⌊a⌋₊:ℝ)) ∧
    (part a (⌊a⌋₊+1) (sample a ψ h)).eval 1 = a - (⌊a⌋₊:ℝ) := by
  have e := part_mass (sample_measurable ha hp h) (sample_small ha hp h1)
  rw [e,e]
  exact group_masses ha

theorem subunit_total (ha : 0 < a) (hw : a < 1) (hp : polygonalProfile a ψ) (h1 : h ≤ 1) :
    total a ψ h = C (1-a) + part a 1 (sample a ψ h) := by
  simp only [total,Nat.floor_eq_zero.mpr hw,Nat.zero_add,
    zero_group_constant (sample_measurable ha hp h) (sample_small ha hp h1),
    (subunit_mass ha hw).1]

theorem integer_width_total {m : ℕ} (hm : 0 < m) (ψ : ℝ → ℝ) (h : ℝ) :
    total (m:ℝ) ψ h = part (m:ℝ) m (sample (m:ℝ) ψ h) := by
  rw [total,Nat.floor_natCast,integer_null hm,add_zero]

theorem integer_width_height {m : ℕ} (hm : 0 < m) (hp : polygonalProfile (m:ℝ) ψ) (l : ℕ) :
    law (N (profileDomain (m:ℝ) ψ (l:ℝ))) = law (fun _ => l*m) := by
  rw [integer_law (by exact_mod_cast hm) hp l]
  apply Measure.map_congr
  filter_upwards [ae_inner] with z hz
  change l * (columns (m:ℝ) z.1).card = l*m
  rw [integer_width_columns hm hz.1,Finset.card_range]

theorem half_mass_formula (ha : 0 < a) (hp : polygonalProfile a ψ) (j k : ℕ) (hk : k ≤ j) :
    μ.real {z | M a z = j ∧ sample a ψ (1/2) z = k} =
    μ.real {z | M a z = j ∧ sample a ψ (1/2) z = j-k} := by
  have hh : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hv := complementary_events hh (sample_measurable ha hp _) (sample_complement ha hp hh) hk
  rwa [show (1:ℝ) - 1/2 = 1/2 by norm_num] at hv

theorem represented_pgf {p : ℝ[X]} {Z : ℝ × ℝ → ℕ} (he : represents p Z)
    (hm : Measurable Z) {n : ℕ} (hb : ∀ᵐ z ∂μ, Z z ≤ n) :
    p = J4A.pgf (weights n Z) := by
  ext k
  rw [he k]
  by_cases hk : k ≤ n
  · exact (J4A.pgf_coeff (weights n Z) ⟨k,Nat.lt_succ_of_le hk⟩).symm
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (J4A.pgf_degree _) (lt_of_not_ge hk)),
        measureReal_def, law_above hm hb (lt_of_not_ge hk)]
    rfl

theorem mixture_eval (ha : 0 < a) (hp : polygonalProfile a ψ)
    (l : ℕ) (hh : h ∈ Ico (0:ℝ) 1) (x : ℝ) :
    (mixture a l (sample a ψ h)).eval x =
      ∫ z, x ^ N (profileDomain a ψ ((l:ℝ)+h)) z ∂μ := by
  obtain ⟨F,hc,e⟩ := fixed_profile ha hp
  let t := (l:ℝ)+h
  obtain ⟨n,hn⟩ := ae_box_bound (band a F hc t)
  have hb : ∀ᵐ z ∂μ, sample a ψ t z ≤ n := by rw [(e t).2]; exact hn
  have hm := sample_measurable ha hp t
  rw [represented_pgf (profile_mixture ha hp l hh) hm hb]
  exact pgf_eq hm hb x

end J4C
