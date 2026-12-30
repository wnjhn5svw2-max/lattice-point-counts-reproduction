import J4B.Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact overlap at height one quarter. The first measure here is unnormalized. -/
noncomputable section
namespace J4D
open Set J4B MeasureTheory

/-- The vertical section has length max (2t - 1/4) 0. Reflecting the nonempty
part about its midpoint makes the sum of the two lengths constant. -/
theorem triangle_mass (C : ℝ) :
    (∫ z, (if (1:ℝ)/4 < z.2 ∧ z.2 < 2*z.1 then C else 0)
      ∂((volume.restrict (Icc (0:ℝ) (1/4))).prod ν)) = C/64 := by
  let S := {z : ℝ × ℝ | (1:ℝ)/4 < z.2 ∧ z.2 < 2*z.1}
  have hm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst))
  let f : ℝ → ℝ := fun t => (2*t - 1/4)*C
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/4)) :
      (∫ v, S.indicator (fun _ => C) (t,v) ∂ν) = (Ioc (1/8) (1/4)).indicator f t := by
    have hsub : Ioo (1/4) (2*t) ⊆ unitI := by
      intro v hv
      exact ⟨by linarith [hv.1], by linarith [hv.2, ht.2]⟩
    have eq : (fun v => S.indicator (fun _ => C) (t,v)) =
        (Ioo (1/4) (2*t)).indicator (fun _ => C) := by
      funext v
      simp only [S, Set.indicator, mem_setOf_eq, mem_Ioo]
    rw [eq, integral_indicator_const C measurableSet_Ioo, smul_eq_mul]
    have e : ν.real (Ioo (1/4) (2*t)) = volume.real (Ioo (1/4) (2*t)) := by
      rw [measureReal_def, ν, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left hsub, measureReal_def]
    rw [e, Real.volume_real_Ioo]
    by_cases hl : 1/8 < t
    · rw [indicator_of_mem (show t ∈ Ioc (1/8) (1/4) from ⟨hl, ht.2⟩),
        max_eq_left (by linarith)]
    · rw [indicator_of_not_mem (show t ∉ Ioc (1/8) (1/4) from fun h => hl h.1),
        max_eq_right (by linarith), zero_mul]
  have hsub : Ioc (1/8) (1/4) ⊆ Icc (0:ℝ) (1/4) :=
    fun _ h => ⟨by linarith [h.1], h.2⟩
  have hf : Continuous f := ((continuous_const.mul continuous_id).sub continuous_const).mul
    continuous_const
  have hg : Continuous (fun t => f (3/8-t)) := hf.comp (continuous_const.sub continuous_id)
  have hr : (∫ t in ((1:ℝ)/8)..(1/4), f (3/8-t)) = ∫ t in ((1:ℝ)/8)..(1/4), f t := by
    rw [intervalIntegral.integral_comp_sub_left f, show (3:ℝ)/8-1/4=1/8 by norm_num,
      show (3:ℝ)/8-1/8=1/4 by norm_num]
  have hv : (∫ t in ((1:ℝ)/8)..(1/4), f t + f (3/8-t)) = C/32 := by
    have eq : ∀ t : ℝ, f t + f (3/8-t) = C/4 := by intro t; dsimp [f]; ring
    simp_rw [eq]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    hr] at hv
  have hS : (fun z : ℝ × ℝ => if (1:ℝ)/4 < z.2 ∧ z.2 < 2*z.1 then C else 0) =
      S.indicator (fun _ => C) := by
    funext z
    by_cases hz : (1:ℝ)/4 < z.2 ∧ z.2 < 2*z.1
    · exact (if_pos hz).trans (indicator_of_mem (show z ∈ S from hz) (fun _ => C)).symm
    · exact (if_neg hz).trans (indicator_of_not_mem (show z ∉ S from hz) (fun _ => C)).symm
  rw [hS, integral_prod _ ((integrable_const C).indicator hm),
    setIntegral_congr_fun measurableSet_Icc hs, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right hsub,
    ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ)/8 ≤ 1/4)]
  linarith

end J4D
