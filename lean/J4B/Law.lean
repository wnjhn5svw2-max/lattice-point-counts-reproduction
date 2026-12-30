import J4B.Base

/-! The marginal law at a fixed height. The only support hypothesis here is almost sure. -/
noncomputable section
namespace J4B
open MeasureTheory

def law (X : ℝ × ℝ → ℕ) : Measure ℕ := μ.map X

def weights (n : ℕ) (X : ℝ × ℝ → ℕ) : J4A.W n :=
  fun k => (law X).real {k.val}

variable {X Y : ℝ × ℝ → ℕ} {n r : ℕ}

theorem law_probability (hX : Measurable X) : IsProbabilityMeasure (law X) :=
  isProbabilityMeasure_map hX.aemeasurable

theorem weights_event (hX : Measurable X) (k : Fin (n+1)) :
    weights n X k = μ.real {z | X z = k.val} := by
  rw [weights, measureReal_def, law, Measure.map_apply hX (measurableSet_singleton _)]
  rfl

theorem law_bound (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) :
    ∀ᵐ k ∂law X, k ≤ n :=
  (ae_map_iff hX.aemeasurable (Set.to_countable _).measurableSet).mpr hb

theorem law_above (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) {k : ℕ} (hk : n < k) :
    law X {k} = 0 := by
  apply measure_mono_null _ (ae_iff.mp (law_bound hX hb))
  intro j hj
  exact (show j = k from hj).symm ▸ (not_le.mpr hk)

theorem law_restrict_range (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) :
    (law X).restrict (↑(Finset.range (n+1)) : Set ℕ) = law X := by
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [law_bound hX hb] with k hk
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)

theorem law_integrable (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) (f : ℕ → ℝ) :
    Integrable f (law X) := by
  letI := law_probability hX
  rw [← law_restrict_range hX hb]
  exact IntegrableOn.finset

theorem observable_integrable (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) (f : ℕ → ℝ) :
    Integrable (fun z => f (X z)) μ :=
  (law_integrable hX hb f).comp_measurable hX

theorem law_integral (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) (f : ℕ → ℝ) :
    (∫ k, f k ∂law X) = ∑ k : Fin (n+1), weights n X k * f k.val := by
  letI := law_probability hX
  have e := integral_finset (μ := law X) (Finset.range (n+1)) f IntegrableOn.finset
  rw [law_restrict_range hX hb] at e
  unfold weights
  rw [e, Fin.sum_univ_eq_sum_range (fun k => (law X).real {k} * f k)]
  rfl

theorem expectation_eq (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) (f : ℕ → ℝ) :
    (∫ z, f (X z) ∂μ) = ∑ k : Fin (n+1), weights n X k * f k.val := by
  rw [← integral_map hX.aemeasurable (measurable_of_countable f).aestronglyMeasurable]
  exact law_integral hX hb f

theorem weights_prob (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) :
    J4A.IsProb (weights n X) := by
  refine ⟨fun _ => measureReal_nonneg, ?_⟩
  simpa [J4A.mass, measureReal_def] using (expectation_eq hX hb (fun _ => 1)).symm

theorem raw_eq (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) (j : ℕ) :
    J4A.raw (weights n X) j = ∫ z, (X z : ℝ)^j ∂μ :=
  (expectation_eq hX hb (fun k => (k : ℝ)^j)).symm

theorem binom_eq (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) (j : ℕ) :
    J4A.binom (weights n X) j = ∫ z, ((X z).choose j : ℝ) ∂μ :=
  (expectation_eq hX hb (fun k => (k.choose j : ℝ))).symm

theorem falling_eq (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) (j : ℕ) :
    J4A.falling (weights n X) j = ∫ z, ((X z).descFactorial j : ℝ) ∂μ := by
  simp only [J4A.falling, binom_eq hX hb, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, integral_const_mul]

theorem pgf_eq (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) (t : ℝ) :
    (J4A.pgf (weights n X)).eval t = ∫ z, t^(X z) ∂μ := by
  simp only [J4A.pgf, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact (expectation_eq hX hb (fun k => t^k)).symm

theorem variance_eq (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) :
    J4A.variance (weights n X) =
      ∫ z, ((X z : ℝ) - (∫ w, (X w : ℝ) ∂μ))^2 ∂μ := by
  rw [J4A.variance_central (weights_prob hX hb), raw_eq hX hb]
  simp only [pow_one]
  exact (expectation_eq hX hb (fun k => ((k : ℝ) - (∫ w, (X w : ℝ) ∂μ))^2)).symm

theorem law_eq_iff_weights (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n)
    (hY : Measurable Y) (hc : ∀ᵐ z ∂μ, Y z ≤ n) :
    law X = law Y ↔ weights n X = weights n Y := by
  letI := law_probability hX
  letI := law_probability hY
  constructor
  · intro e
    funext i
    rw [weights, weights, e]
  · intro e
    apply ext_iff_measureReal_singleton.mpr
    intro i
    by_cases h : i ≤ n
    · exact congrFun e ⟨i, Nat.lt_succ_of_le h⟩
    · rw [measureReal_def, measureReal_def, law_above hX hb (lt_of_not_ge h),
        law_above hY hc (lt_of_not_ge h)]

theorem law_unique (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n)
    (hY : Measurable Y) (hc : ∀ᵐ z ∂μ, Y z ≤ n) (hr : n ≤ r)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      (∫ z, (X z : ℝ)^j ∂μ) = ∫ z, (Y z : ℝ)^j ∂μ) : law X = law Y := by
  apply (law_eq_iff_weights hX hb hY hc).mpr
  apply J4A.prob_unique (weights_prob hX hb) (weights_prob hY hc) hr
  intro j hj hle
  rw [raw_eq hX hb, raw_eq hY hc, h j hj hle]

/-! Total variation is both half the ℓ¹ difference of the atoms and the largest event gap. -/

theorem tv_tsum (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n)
    (hY : Measurable Y) (hc : ∀ᵐ z ∂μ, Y z ≤ n) :
    J4A.tv (weights n X) (weights n Y) =
      (∑' k : ℕ, |(law X).real {k} - (law Y).real {k}|) / 2 := by
  have hz (k : ℕ) (hk : k ∉ Finset.range (n+1)) :
      |(law X).real {k} - (law Y).real {k}| = 0 := by
    have hl : n < k := by rw [Finset.mem_range] at hk; omega
    rw [measureReal_def, measureReal_def, law_above hX hb hl, law_above hY hc hl, sub_self, abs_zero]
  unfold J4A.tv weights
  rw [tsum_eq_sum hz, Fin.sum_univ_eq_sum_range (fun k => |(law X).real {k} - (law Y).real {k}|)]

open scoped Classical

theorem law_event (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) (s : Set ℕ) :
    (law X).real s = ∑ k : Fin (n+1), if k.val ∈ s then weights n X k else 0 := by
  rw [← integral_indicator_one (Set.to_countable s).measurableSet, law_integral hX hb]
  simp [Set.indicator_apply]

theorem event_gap (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n)
    (hY : Measurable Y) (hc : ∀ᵐ z ∂μ, Y z ≤ n) (s : Set ℕ) :
    2 * ((law X).real s - (law Y).real s) =
      ∑ k : Fin (n+1), if k.val ∈ s then weights n X k - weights n Y k
        else weights n Y k - weights n X k := by
  have hx : (∑ k, weights n X k) = 1 := (weights_prob hX hb).2
  have hy : (∑ k, weights n Y k) = 1 := (weights_prob hY hc).2
  rw [law_event hX hb, law_event hY hc]
  have e : (∑ k, weights n X k) - (∑ k, weights n Y k) = 0 := by rw [hx, hy, sub_self]
  rw [← sub_zero (2 * _), ← e, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> ring

theorem tv_max_event (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n)
    (hY : Measurable Y) (hc : ∀ᵐ z ∂μ, Y z ≤ n) :
    IsGreatest (Set.range fun s : Set ℕ => |(law X).real s - (law Y).real s|)
      (J4A.tv (weights n X) (weights n Y)) := by
  unfold J4A.tv
  constructor
  · let s : Set ℕ := {k | (law Y).real {k} ≤ (law X).real {k}}
    refine ⟨s, ?_⟩
    have e : 2 * ((law X).real s - (law Y).real s) =
        ∑ k, |weights n X k - weights n Y k| := by
      rw [event_gap hX hb hY hc]
      apply Finset.sum_congr rfl
      intro k _
      change (if weights n Y k ≤ weights n X k then _ else _) = _
      split_ifs with h
      · exact (abs_of_nonneg (sub_nonneg.mpr h)).symm
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    have hn : 0 ≤ (law X).real s - (law Y).real s := by
      have t : 0 ≤ ∑ k, |weights n X k - weights n Y k| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    change |(law X).real s - (law Y).real s| = _
    rw [abs_of_nonneg hn, ← e]
    ring
  · rintro _ ⟨s, rfl⟩
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    change |(law X).real s - (law Y).real s| * 2 ≤ _
    rw [mul_comm, ← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul,
      event_gap hX hb hY hc]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro k _
    split_ifs
    · exact le_rfl
    · exact (abs_sub_comm _ _).le

theorem tv_sup (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n)
    (hY : Measurable Y) (hc : ∀ᵐ z ∂μ, Y z ≤ n) :
    J4A.tv (weights n X) (weights n Y) =
      ⨆ s : Set ℕ, |(law X).real s - (law Y).real s| :=
  (tv_max_event hX hb hY hc).csSup_eq.symm

theorem law_eq_iff_tv_zero (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n)
    (hY : Measurable Y) (hc : ∀ᵐ z ∂μ, Y z ≤ n) :
    law X = law Y ↔ J4A.tv (weights n X) (weights n Y) = 0 := by
  constructor
  · intro e
    simp [tv_tsum hX hb hY hc, e]
  · intro h
    letI := law_probability hX
    letI := law_probability hY
    apply ext_iff_measureReal_singleton.mpr
    intro k
    have hu : |(law X).real {k} - (law Y).real {k}| ≤ J4A.tv (weights n X) (weights n Y) :=
      (tv_max_event hX hb hY hc).2 ⟨{k}, rfl⟩
    rw [h] at hu
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hu)

theorem law_eq_iff_pgf (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n)
    (hY : Measurable Y) (hc : ∀ᵐ z ∂μ, Y z ≤ n) :
    law X = law Y ↔ J4A.pgf (weights n X) = J4A.pgf (weights n Y) := by
  rw [law_eq_iff_weights hX hb hY hc]
  exact ⟨congrArg J4A.pgf, J4A.pgf_injective⟩

theorem law_eq_iff_raw (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n)
    (hY : Measurable Y) (hc : ∀ᵐ z ∂μ, Y z ≤ n) (hr : n ≤ r) :
    law X = law Y ↔ ∀ j : ℕ, 1 ≤ j → j ≤ r →
      (∫ z, (X z : ℝ)^j ∂μ) = ∫ z, (Y z : ℝ)^j ∂μ := by
  refine ⟨?_, law_unique hX hb hY hc hr⟩
  intro e j _ _
  rw [← raw_eq hX hb, ← raw_eq hY hc, (law_eq_iff_weights hX hb hY hc).mp e]

theorem law_eq_iff_binom (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n)
    (hY : Measurable Y) (hc : ∀ᵐ z ∂μ, Y z ≤ n) (hr : n ≤ r) :
    law X = law Y ↔ ∀ j : ℕ, 1 ≤ j → j ≤ r →
      (∫ z, ((X z).choose j : ℝ) ∂μ) = ∫ z, ((Y z).choose j : ℝ) ∂μ := by
  rw [law_eq_iff_weights hX hb hY hc]
  constructor
  · intro e j _ _
    rw [← binom_eq hX hb, ← binom_eq hY hc, e]
  · intro e
    apply J4A.signed_unique
    apply (J4A.raw_iff_binom n).mpr
    intro j hj
    by_cases h : j = 0
    · rw [h, J4A.binom_zero_prob (weights_prob hX hb), J4A.binom_zero_prob (weights_prob hY hc)]
    · rw [binom_eq hX hb, binom_eq hY hc, e j (by omega) (hj.trans hr)]

theorem pgf_expansion (hX : Measurable X) (hb : ∀ᵐ z ∂μ, X z ≤ n) (t : ℝ) :
    (∫ z, t^(X z) ∂μ) = 1 + ∑ j : Fin n,
      (∫ z, ((X z).choose (j.val+1) : ℝ) ∂μ) * (t-1)^(j.val+1) := by
  rw [← pgf_eq hX hb, J4A.pgf_probability (weights_prob hX hb)]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, binom_eq hX hb]

end J4B
