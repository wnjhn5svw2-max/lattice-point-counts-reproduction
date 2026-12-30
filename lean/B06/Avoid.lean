import J4D

/-! For each fixed height the same six exceptional graphs suffice for all words.
The measure on tent values is unnormalized. The vertical phase is shared. -/
noncomputable section
namespace J4D
open J4B MeasureTheory Set

theorem good_tent_phases (h : ℝ) :
    ∀ᵐ z ∂((volume.restrict (Icc (0:ℝ) (1/4))).prod ν),
      z.1 ∈ Icc (0:ℝ) (1/4) ∧ z.2 ∈ unitI ∧
      z.2 ≠ 0 ∧ z.2 ≠ z.1 ∧ z.2 ≠ 2*z.1 ∧
      z.2 ≠ h ∧ z.2 ≠ z.1+h ∧ z.2 ≠ 2*z.1+h := by
  let T := volume.restrict (Icc (0:ℝ) (1/4))
  have ht : ∀ᵐ z ∂(T.prod ν), z.1 ∈ Icc (0:ℝ) (1/4) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hv : ∀ᵐ z ∂(T.prod ν), z.2 ∈ unitI :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)
  have avoid (f : ℝ → ℝ) (hf : Measurable f) : ∀ᵐ z ∂(T.prod ν), z.2 ≠ f z.1 := by
    have hm : MeasurableSet {z : ℝ × ℝ | z.2 ≠ f z.1} :=
      (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)).compl
    exact (Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all T fun t => phase_avoid (f t))
  filter_upwards [ht, hv, avoid (fun _ => 0) measurable_const, avoid id measurable_id,
    avoid (fun t => 2*t) (measurable_const.mul measurable_id),
    avoid (fun _ => h) measurable_const, avoid (fun t => t+h) (measurable_id.add_const h),
    avoid (fun t => 2*t+h) ((measurable_const.mul measurable_id).add_const h)]
    with z h₁ h₂ e0 e1 e2 e3 e4 e5
  exact ⟨h₁,h₂,e0,e1,e2,e3,e4,e5⟩

theorem quarter_ae (k c : ℕ) (x : ℝ) :
    ∀ᵐ z ∂((volume.restrict (Icc (0:ℝ) (1/4))).prod ν),
      (∑ w ∈ J4A.evenWords (k+2), x ^ kernelCount c w z.1 (1/4) z.2) -
      (∑ w ∈ J4A.oddWords (k+2), x ^ kernelCount c w z.1 (1/4) z.2) =
        if (1:ℝ)/4 < z.2 ∧ z.2 < 2*z.1 then (x-1)^(k+2) * (-1:ℝ)^(k+1) else 0 := by
  filter_upwards [good_tent_phases (1/4)] with z hz
  rcases hz with ⟨⟨ht,ht'⟩,hv,e0,e1,e2,e3,e4,e5⟩
  rw [← J4A.signed_split (fun w : J4A.Word (k+2) => x ^ kernelCount c w z.1 (1/4) z.2)]
  exact kernel_overlap_factor k c x ht ht' (by norm_num) (by linarith) hv e0 e1 e2 e3 e4 e5

theorem half_ae (k c : ℕ) (x : ℝ) :
    ∀ᵐ z ∂((volume.restrict (Icc (0:ℝ) (1/4))).prod ν),
      (∑ w ∈ J4A.evenWords (k+2), x ^ kernelCount c w z.1 (1/2) z.2) -
      (∑ w ∈ J4A.oddWords (k+2), x ^ kernelCount c w z.1 (1/2) z.2) = 0 := by
  filter_upwards [good_tent_phases (1/2)] with z hz
  rcases hz with ⟨⟨ht,ht'⟩,hv,e0,e1,e2,e3,e4,e5⟩
  exact sub_eq_zero.mpr (kernel_half_pgf_match k c x ht ht' hv e0 e1 e2 e3 e4 e5)

end J4D
