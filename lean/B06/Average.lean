import B06.Partition
import B06.Cell

/-! Pass from true lattice counts to an integral of a finite parity sum.
The tail is kept in each individual formula and cancels only on subtraction. -/
noncomputable section
namespace J4D
open Set J4B MeasureTheory
open scoped Classical

theorem kernel_bound {p : ℕ} (c : ℕ) (w : J4A.Word p) (t h v : ℝ) :
    kernelCount c w t h v ≤ c+p := by
  have bit_le (b : Bool) : J4A.bit b ≤ 1 := by cases b <;> simp [J4A.bit]
  unfold kernelCount
  apply Nat.add_le_add
  · simpa using Nat.mul_le_mul_left c (bit_le (arcBit h 0 v))
  · refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℕ)) (fun i _ => bit_le _)) ?_
    simp

theorem kernel_integrable {p : ℕ} (c : ℕ) (w : J4A.Word p) (h : ℝ) (f : ℕ → ℝ) :
    Integrable (fun z : ℝ × ℝ => f (kernelCount c w z.1 h z.2)) boxMeasure := by
  letI : IsFiniteMeasure boxMeasure := by unfold boxMeasure; infer_instance
  have hm := (measurable_of_countable f).comp (kernel_measurable c w h)
  refine (integrable_const (∑ i ∈ Finset.range (c+p+1), ‖f i‖)).mono'
    hm.aestronglyMeasurable ?_
  apply ae_of_all
  intro z
  exact Finset.single_le_sum (f := fun i => ‖f i‖) (fun i _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (kernel_bound _ _ _ _ _)))

def coded {p K : ℕ} (a : ℝ) (w : Fin K → J4A.Word p) : ℝ → ℝ :=
  encodedProfile p K (cellWidth a K) (wordTable w)

theorem coded_polygonal {p K : ℕ} (a : ℝ) (w : Fin K → J4A.Word p) :
    polygonalProfile a (coded a w) := encoded_polygonal _ _ _ _ _

theorem coded_continuous {p K : ℕ} (a : ℝ) (w : Fin K → J4A.Word p) :
    Continuous (coded a w) := encoded_continuous _ _ _ _

/-- No normalization of the cell or of the remaining horizontal interval. -/
theorem code_mixture {p K : ℕ} {a h : ℝ} (ha : 0 < a) (hp : p ≤ ⌈a⌉₊)
    (hK : 0 < K) (w : Fin K → J4A.Word p) (hh : h ≤ 1) (f : ℕ → ℝ) :
    (∫ z, f (N (profileDomain a (coded a w) h) z) ∂μ) =
      4*cellWidth a K * (∑ s : Fin K,
        ∫ z, f (kernelCount (⌈a⌉₊-p) (w s) z.1 h z.2) ∂boxMeasure) +
      ∫ z, f (N (profileDomain a (coded a w) h) z)
        ∂((volume.restrict (Ico ((K:ℝ)*cellWidth a K) 1)).prod ν) := by
  have hm := J4C.sample_measurable ha (coded_polygonal a w) h
  have hb : ∀ᵐ z ∂μ, J4C.sample a (coded a w) h z ≤ ⌈a⌉₊ := by
    obtain ⟨F,hc,e⟩ := J4C.fixed_profile ha (coded_polygonal a w)
    rw [(e h).2]
    exact ae_count_bound (band_thin _ _ _ hh)
  refine (phase_partition (cellWidth_pos ha hK) (cellWidth_le ha hK) _
    (observable_integrable hm hb f)).trans ?_
  apply congrArg (· + _)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact integrated_cell ha (cellWidth_pos ha hK) (cellWidth_mul hK) hp w s hh f

theorem sum_enum {p K : ℕ} {S : Finset (J4A.Word p)} (e : Fin K ≃ ↥S)
    (F : J4A.Word p → ℝ) : (∑ s : Fin K, F (e s)) = ∑ w ∈ S, F w :=
  (Equiv.sum_comp e (fun w : ↥S => F w.val)).trans (Finset.sum_coe_sort S F)

theorem parity_integral {p K : ℕ} {a h : ℝ} (ha : 0 < a) (hp : p ≤ ⌈a⌉₊)
    (hK : 0 < K) (e : Fin K ≃ ↥(J4A.evenWords p)) (o : Fin K ≃ ↥(J4A.oddWords p))
    (hh : h ≤ 1) (f : ℕ → ℝ) :
    (∫ z, f (N (profileDomain a (coded a (fun s => (e s).val)) h) z) ∂μ) -
    (∫ z, f (N (profileDomain a (coded a (fun s => (o s).val)) h) z) ∂μ) =
      4*cellWidth a K * ∫ z,
        ((∑ w ∈ J4A.evenWords p, f (kernelCount (⌈a⌉₊-p) w z.1 h z.2)) -
         (∑ w ∈ J4A.oddWords p, f (kernelCount (⌈a⌉₊-p) w z.1 h z.2))) ∂boxMeasure := by
  let T := volume.restrict (Ico ((K:ℝ)*cellWidth a K) 1)
  have tail (u v : Fin K → J4A.Word p) :
      (∫ z, f (N (profileDomain a (coded a u) h) z) ∂T.prod ν) =
      ∫ z, f (N (profileDomain a (coded a v) h) z) ∂T.prod ν := by
    have ht : ∀ᵐ t ∂T, t ∈ Ico ((K:ℝ)*cellWidth a K) 1 :=
      ae_restrict_mem measurableSet_Ico
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with z hz
    exact congrArg f (encoded_tail_count (cellWidth_pos ha hK).le (cellWidth_le ha hK)
      (wordTable u) (wordTable v) hh hz)
  rw [code_mixture ha hp hK _ hh, code_mixture ha hp hK _ hh,
    tail _ (fun s => (o s).val), add_sub_add_right_eq_sub, ← mul_sub]
  let F := fun (w : J4A.Word p) (z : ℝ × ℝ) => f (kernelCount (⌈a⌉₊-p) w z.1 h z.2)
  have hi (w : J4A.Word p) : Integrable (F w) boxMeasure := kernel_integrable _ _ _ _
  have is (S : Finset (J4A.Word p)) :
      Integrable (fun z => ∑ w ∈ S, F w z) boxMeasure :=
    integrable_finset_sum _ (fun w _ => hi w)
  have ev {S : Finset (J4A.Word p)} (i : Fin K ≃ ↥S) :
      (∑ s : Fin K, ∫ z, F (i s) z ∂boxMeasure) =
        (∫ z, ∑ w ∈ S, F w z ∂boxMeasure) := by
    rw [integral_finset_sum _ (fun w _ => hi w)]
    exact sum_enum i (fun w => ∫ z, F w z ∂boxMeasure)
  exact congrArg (4*cellWidth a K * ·) ((congrArg₂ (· - ·) (ev e) (ev o)).trans
    (integral_sub (is _) (is _)).symm)

end J4D
