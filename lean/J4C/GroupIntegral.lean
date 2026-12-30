import J4B

/-! Partial generating polynomials use event masses, including when the event has mass zero. -/
noncomputable section
namespace J4C
open J4B MeasureTheory Set Polynomial

def subPGF (E : Set (ℝ × ℝ)) (j : ℕ) (Y : ℝ × ℝ → ℕ) : ℝ[X] :=
  J4A.pgf (n := j) (fun k => μ.real {z | z ∈ E ∧ Y z = k.val})

variable {E : Set (ℝ × ℝ)} {j : ℕ} {Y : ℝ × ℝ → ℕ}

theorem subPGF_integral (hE : MeasurableSet E) (hY : Measurable Y)
    (hb : ∀ᵐ z ∂μ, z ∈ E → Y z ≤ j) (x : ℝ) :
    Integrable (E.indicator (fun u => x ^ Y u)) μ ∧
    (subPGF E j Y).eval x = ∫ z, E.indicator (fun u => x ^ Y u) z ∂μ := by
  let A := fun k : Fin (j+1) => {z | z ∈ E ∧ Y z = k.val}
  let f := fun k : Fin (j+1) => (A k).indicator (fun _ => x ^ k.val)
  have hA (k : Fin (j+1)) : MeasurableSet (A k) :=
    hE.inter (hY (measurableSet_singleton k.val))
  have hf : ∀ k ∈ Finset.univ, Integrable (f k) μ :=
    fun k _ => (integrable_const _).indicator (hA k)
  have he : (fun z => ∑ k, f k z) =ᵐ[μ] E.indicator (fun u => x ^ Y u) := by
    filter_upwards [hb] with z hz
    by_cases h : z ∈ E
    · let i : Fin (j+1) := ⟨Y z, Nat.lt_succ_of_le (hz h)⟩
      rw [Finset.sum_eq_single i, indicator_of_mem h]
      · exact indicator_of_mem (show z ∈ A i from ⟨h, rfl⟩) _
      · intro k _ hk
        exact indicator_of_not_mem (show z ∉ A k from fun e => hk (Fin.ext e.2.symm)) _
      · simp
    · rw [indicator_of_not_mem h]
      exact Finset.sum_eq_zero fun k _ =>
        indicator_of_not_mem (show z ∉ A k from fun e => h e.1) _
  refine ⟨(integrable_finset_sum _ hf).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_finset_sum _ hf]
  simp only [subPGF, J4A.pgf, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
  apply Finset.sum_congr rfl
  intro k _
  exact (integral_indicator_const (μ := μ) (x ^ k.val) (hA k)).symm

theorem subPGF_integrable (hE : MeasurableSet E) (hY : Measurable Y)
    (hb : ∀ᵐ z ∂μ, z ∈ E → Y z ≤ j) (x : ℝ) :
    Integrable (E.indicator (fun u => x ^ Y u)) μ :=
  (subPGF_integral hE hY hb x).1

theorem subPGF_eval (hE : MeasurableSet E) (hY : Measurable Y)
    (hb : ∀ᵐ z ∂μ, z ∈ E → Y z ≤ j) (x : ℝ) :
    (subPGF E j Y).eval x = ∫ z, E.indicator (fun u => x ^ Y u) z ∂μ :=
  (subPGF_integral hE hY hb x).2

end J4C
