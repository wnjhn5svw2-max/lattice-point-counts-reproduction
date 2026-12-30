import J4B.Arcs
import J4B.Columns
import J4B.Models

/-! Remove all padded columns, including at the horizontal endpoints.
The last two theorems check that the column events can coincide completely. -/
noncomputable section
namespace J4B
open MeasureTheory Set Finset
open scoped Classical
variable {a : ℝ}

theorem hits_active_arcs (S : Strip a) (t v : ℝ) :
    ((hits S (t,v)).card : ℝ) = ∑ i ∈ columns a t,
      (if v ∈ phaseArc (S.lo (t+i)) (S.hi (t+i) - S.lo (t+i)) then (1:ℝ) else 0) := by
  rw [Finset.sum_boole]
  congr 2
  ext i
  simp only [hits, columns, Finset.mem_filter, hit_arc, and_assoc]

theorem active_arcs_sum (S : Strip a) (j : ℕ) (t : ℝ) :
    (∑ s ∈ (columns a t).powersetCard j,
      ν.real (⋂ i ∈ s, phaseArc (S.lo (t+i)) (S.hi (t+i) - S.lo (t+i)))) =
    ∑ s ∈ (Finset.range ⌈a⌉₊).powersetCard j, ν.real {v | ∀ i ∈ s, hit S i (t,v)} := by
  have sub : columns a t ⊆ Finset.range ⌈a⌉₊ := Finset.filter_subset _ _
  trans ∑ s ∈ (columns a t).powersetCard j, ν.real {v | ∀ i ∈ s, hit S i (t,v)}
  · apply Finset.sum_congr rfl
    intro s hs
    have h : ∀ i ∈ s, 0 < t + i ∧ t + i < a :=
      fun _ hi => (Finset.mem_filter.mp ((mem_powersetCard.mp hs).1 hi)).2
    rw [jointHit_arcs S s t h]
  · apply Finset.sum_subset (Finset.powersetCard_mono sub)
    intro s hs hc
    have hx : ¬ ∀ i ∈ s, 0 < t + i ∧ t + i < a := by
      intro h
      exact hc (mem_powersetCard.mpr
        ⟨fun i hi => Finset.mem_filter.mpr ⟨(mem_powersetCard.mp hs).1 hi, h i hi⟩,
          (mem_powersetCard.mp hs).2⟩)
    obtain ⟨i, hi⟩ := not_forall.mp hx
    obtain ⟨his, hin⟩ := not_forall.mp hi
    rw [jointHit_inactive S s t i his hin, measureReal_empty]

theorem active_arcs_measurable (S : Strip a) (j : ℕ) :
    Measurable (fun t => ∑ s ∈ (columns a t).powersetCard j,
      ν.real (⋂ i ∈ s, phaseArc (S.lo (t+i)) (S.hi (t+i) - S.lo (t+i)))) := by
  simp_rw [active_arcs_sum]
  exact Finset.measurable_sum _ (fun s _ => jointLength_measurable S s)

theorem active_arcs_integrable (S : Strip a) (j : ℕ) :
    Integrable (fun t => ∑ s ∈ (columns a t).powersetCard j,
      ν.real (⋂ i ∈ s, phaseArc (S.lo (t+i)) (S.hi (t+i) - S.lo (t+i)))) ν := by
  simp_rw [active_arcs_sum]
  exact integrable_finset_sum _ (fun s _ => jointLength_integrable S s)

theorem binomial_active_arcs (S : Strip a) (j : ℕ) :
    (∫ z, ((hits S z).card.choose j : ℝ) ∂μ) =
    ∫ t, ∑ s ∈ (columns a t).powersetCard j,
      ν.real (⋂ i ∈ s, phaseArc (S.lo (t+i)) (S.hi (t+i) - S.lo (t+i))) ∂ν := by
  simp_rw [active_arcs_sum]
  exact binomial_arcs S j

theorem flat_joint_probability {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (s : Finset ℕ) (hne : s.Nonempty) (hsub : s ⊆ {0,1}) :
    μ.real (jointHit (band 2 (fun _ => 0) continuous_const h) s) = h := by
  rw [jointHit_fubini]
  trans ∫ _ : ℝ, h ∂ν
  · apply integral_congr_ae
    have hunit : ∀ᵐ t ∂ν, t ∈ unitI := ae_restrict_mem measurableSet_Ico
    filter_upwards [hunit, phase_avoid 0] with t ht ht0
    have ht' : 0 < t := lt_of_le_of_ne' ht.1 ht0
    have hv : ∀ i ∈ s, 0 < t + i ∧ t + i < (2:ℝ) := by
      intro i hi
      have hi' := hsub hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with rfl|rfl <;> norm_num <;> constructor <;> linarith [ht.2]
    rw [jointHit_arcs _ _ _ hv]
    have he : (⋂ i ∈ s, phaseArc ((band 2 (fun _ => 0) continuous_const h).lo (t+i))
        ((band 2 (fun _ => 0) continuous_const h).hi (t+i) -
         (band 2 (fun _ => 0) continuous_const h).lo (t+i))) = phaseArc 0 h := by
      ext v
      simp only [mem_iInter, band, zero_add, sub_zero]
      obtain ⟨i,hi⟩ := hne
      exact ⟨fun hv => hv i hi,fun hv _ _ => hv⟩
    rw [he, phaseArc_length _ h0 h1]
  · simp

theorem shared_phase_counterexample :
    let S := band 2 (fun _ => 0) continuous_const (1/2)
    μ.real (jointHit S {0,1}) = 1/2 ∧
    μ.real (jointHit S {0}) * μ.real (jointHit S {1}) = 1/4 ∧
    μ.real (jointHit S {0,1}) ≠ μ.real (jointHit S {0}) * μ.real (jointHit S {1}) := by
  dsimp only
  have p := flat_joint_probability (h:=1/2) (by norm_num) (by norm_num)
  rw [p {0,1} (by simp) (by simp), p {0} (by simp) (by simp), p {1} (by simp) (by simp)]
  norm_num

end J4B
