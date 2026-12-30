import J4B.Support
import J4B.Law
import J4B.ArcsExtra
import J4B.SectionArea

/-! Integrals and the marginal law of the actual lattice count. -/
noncomputable section
namespace J4B
open MeasureTheory Set
open scoped Classical
variable {a : ℝ} {S T : Strip a}

/-- At any fixed height the count has finite range almost surely,
even before using the small-height bound. -/
theorem count_integrable (S : Strip a) (f : ℕ → ℝ) :
    Integrable (fun z => f (count S z)) μ := by
  obtain ⟨N,h⟩ := ae_box_bound S
  exact observable_integrable (count_measurable S) h f

def distribution (S : Strip a) : J4A.W ⌈a⌉₊ := weights ⌈a⌉₊ (count S)

theorem distribution_event (S : Strip a) (k : Fin (⌈a⌉₊+1)) :
    distribution S k = μ.real {z | count S z = k.val} :=
  weights_event (count_measurable S) k

theorem distribution_prob (hs : thin S) : J4A.IsProb (distribution S) :=
  weights_prob (count_measurable S) (ae_count_bound hs)

theorem no_mass_above (hs : thin S) {k : ℕ} (hk : ⌈a⌉₊ < k) :
    law (count S) {k} = 0 :=
  law_above (count_measurable S) (ae_count_bound hs) hk

theorem distribution_law (hs : thin S) (ht : thin T) :
    law (count S) = law (count T) ↔ distribution S = distribution T :=
  law_eq_iff_weights (count_measurable S) (ae_count_bound hs)
    (count_measurable T) (ae_count_bound ht)

theorem distribution_raw (hs : thin S) (j : ℕ) :
    J4A.raw (distribution S) j = ∫ z, (count S z : ℝ)^j ∂μ :=
  raw_eq (count_measurable S) (ae_count_bound hs) j

theorem distribution_falling (hs : thin S) (j : ℕ) :
    J4A.falling (distribution S) j = ∫ z, ((count S z).descFactorial j : ℝ) ∂μ :=
  falling_eq (count_measurable S) (ae_count_bound hs) j

theorem distribution_pgf (hs : thin S) (x : ℝ) :
    (J4A.pgf (distribution S)).eval x = ∫ z, x^(count S z) ∂μ :=
  pgf_eq (count_measurable S) (ae_count_bound hs) x

theorem distribution_variance (hs : thin S) :
    J4A.variance (distribution S) =
      ∫ z, ((count S z : ℝ) - (∫ w, (count S w : ℝ) ∂μ))^2 ∂μ :=
  variance_eq (count_measurable S) (ae_count_bound hs)

theorem distribution_tv (hs : thin S) (ht : thin T) :
    J4A.tv (distribution S) (distribution T) =
      (∑' k : ℕ, |(law (count S)).real {k} - (law (count T)).real {k}|) / 2 ∧
    J4A.tv (distribution S) (distribution T) =
      ⨆ s : Set ℕ, |(law (count S)).real s - (law (count T)).real s| :=
  ⟨tv_tsum (count_measurable S) (ae_count_bound hs) (count_measurable T) (ae_count_bound ht),
   tv_sup (count_measurable S) (ae_count_bound hs) (count_measurable T) (ae_count_bound ht)⟩

theorem count_arcs (hs : thin S) (t v : ℝ) (ht : t ∈ unitI) :
    (count S (t,v) : ℝ) = ∑ i ∈ columns a t,
      if v ∈ phaseArc (S.lo (t+i)) (S.hi (t+i) - S.lo (t+i)) then (1:ℝ) else 0 := by
  rw [count_hits hs (z := (t,v)) ht, hits_active_arcs]

def arcIntegral (S : Strip a) (j : ℕ) : ℝ :=
  ∫ t, ∑ s ∈ (columns a t).powersetCard j,
    ν.real (⋂ i ∈ s, phaseArc (S.lo (t+i)) (S.hi (t+i) - S.lo (t+i))) ∂ν

theorem binomial_integral (hs : thin S) (j : ℕ) :
    (∫ z, ((count S z).choose j : ℝ) ∂μ) = arcIntegral S j := by
  rw [arcIntegral, ← binomial_active_arcs]
  apply integral_congr_ae
  filter_upwards [ae_count_hits hs] with z e
  rw [e]

theorem distribution_binom (hs : thin S) (j : ℕ) :
    J4A.binom (distribution S) j = (∫ z, ((count S z).choose j : ℝ) ∂μ) ∧
    J4A.binom (distribution S) j = arcIntegral S j := by
  have e := binom_eq (count_measurable S) (ae_count_bound hs) j
  exact ⟨e, e.trans (binomial_integral hs j)⟩

theorem arc_pgf (hs : thin S) (x : ℝ) :
    (∫ z, x^(count S z) ∂μ) = 1 +
      ∑ j : Fin ⌈a⌉₊, arcIntegral S (j.val+1) * (x-1)^(j.val+1) := by
  rw [pgf_expansion (count_measurable S) (ae_count_bound hs) x]
  simp_rw [binomial_integral hs]

theorem arc_polynomial (hs : thin S) :
    J4A.pgf (distribution S) = 1 + ∑ j : Fin ⌈a⌉₊,
      Polynomial.C (arcIntegral S (j.val+1)) * (Polynomial.X-1)^(j.val+1) := by
  rw [J4A.pgf_probability (distribution_prob hs)]
  simp_rw [fun j => (distribution_binom hs j).2]

theorem arc_above (hs : thin S) {j : ℕ} (hj : ⌈a⌉₊ < j) : arcIntegral S j = 0 :=
  (distribution_binom hs j).2.symm.trans (J4A.binom_above _ hj)

theorem arc_zero (hs : thin S) : arcIntegral S 0 = 1 :=
  (distribution_binom hs 0).2.symm.trans (J4A.binom_zero_prob (distribution_prob hs))

theorem arc_variance (hs : thin S) :
    (∫ z, ((count S z : ℝ) - (∫ w, (count S w : ℝ) ∂μ))^2 ∂μ) =
      2 * arcIntegral S 2 + arcIntegral S 1 - (arcIntegral S 1)^2 := by
  rw [← distribution_variance hs, J4A.variance_binom, (distribution_binom hs 2).2,
      (distribution_binom hs 1).2]

theorem mean_band (ha : 0 < a) (ψ : ℝ → ℝ) (hψ : Continuous ψ) {h : ℝ} (h0 : 0 < h) :
    (∫ z, (count (band a ψ hψ h) z : ℝ) ∂μ) = a * h :=
  (mean_area _).trans (band_area ha ψ hψ h0)

theorem mean_vertical (K : Strip a) (s : ℝ) {h : ℝ} (h0 : 0 < h) :
    (∫ z, (count (vertical K s h) z : ℝ) ∂μ) = h * volume.real (body K) :=
  (mean_area _).trans (vertical_area K s h0)

theorem recover_count (hs : thin S) (ht : thin T) {r : ℕ} (hr : ⌈a⌉₊ ≤ r)
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      (∫ z, (count S z : ℝ)^j ∂μ) = ∫ z, (count T z : ℝ)^j ∂μ) :
    law (count S) = law (count T) :=
  law_unique (count_measurable S) (ae_count_bound hs) (count_measurable T)
    (ae_count_bound ht) hr hm

end J4B
