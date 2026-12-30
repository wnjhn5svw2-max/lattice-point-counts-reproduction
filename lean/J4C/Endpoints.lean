import J4C.Extension

/-! R3 endpoint checks. Even for the flat unit band the exceptional
translation sets for the complementary heights cannot be combined. -/
noncomputable section
namespace J4C
open J4B MeasureTheory Set

theorem at_fractional_width {a : ℝ} (ha : 0 < a) (hp : 0 < a - (⌊a⌋₊ : ℝ)) :
    columns a (a - (⌊a⌋₊ : ℝ)) = Finset.range ⌊a⌋₊ := by
  rw [columns_eq_range ha ⟨hp,by linarith [Nat.lt_floor_add_one a]⟩,
    if_neg (lt_irrefl _), Nat.add_zero]

theorem unit_width_phases {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    M 1 (0,v) = 0 ∧ M 1 (t,v) = 1 := by
  have e := integer_width_columns (m := 1) (by decide) ht
  rw [Nat.cast_one] at e
  constructor
  · simp [M,columns,Finset.filter_singleton]
  · exact congrArg Finset.card e |>.trans (Finset.card_range 1)

theorem flat_endpoint_zero {t v h : ℝ} (ht : t ∈ unitI)
    (hh : h ≤ 1) (hv : v = 0 ∨ v = h) :
    sample 1 (fun _ => 0) h (t,v) = 0 := by
  change N (region (band 1 (fun _ => 0) continuous_const h)) (t,v) = 0
  rw [N_region, count_columns_sum _ _ _ _ (z := (t,v)) ht]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_not_mem
  intro q hq
  obtain ⟨hl,hu⟩ := (columnRows_mem 0 v h q).mp hq
  rcases hv with rfl | rfl
  · have b : (0:ℤ) < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
    have c : q < (1:ℤ) := by exact_mod_cast (show (q:ℝ) < 1 by linarith)
    omega
  · have b : (-1:ℤ) < q := by exact_mod_cast (show (-1:ℝ) < q by linarith)
    have c : q < (0:ℤ) := by exact_mod_cast (show (q:ℝ) < 0 by linarith)
    omega

theorem failure_at_zero_phase :
    sample 1 (fun _ => 0) 1 (1/2,0) ≠ M 1 (1/2,0) ∧
    sample 1 (fun _ => 0) (1/2) (1/2,0) +
      sample 1 (fun _ => 0) (1-1/2) (turn (1/2) (1/2,0)) ≠ M 1 (1/2,0) := by
  have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hu : (1/2:ℝ) ∈ unitI := ⟨ht.1.le,ht.2⟩
  have he : turn (1/2) (1/2,0) = (1/2,1-1/2) := by
    refine Prod.ext ?_ ?_
    · rfl
    change Int.fract ((0:ℝ)-1/2) = 1-1/2
    rw [← Int.fract_add_one, Int.fract_eq_self.mpr]
    · norm_num
    · constructor <;> norm_num
  rw [he, (unit_width_phases ht 0).2,
    flat_endpoint_zero hu le_rfl (Or.inl rfl),
    flat_endpoint_zero hu ht.2.le (Or.inl rfl),
    flat_endpoint_zero hu (show (1-1/2:ℝ) ≤ 1 by norm_num) (Or.inr rfl)]
  decide

theorem varying_exception :
    ∀ᵐ z ∂μ, ∃ h ∈ Ioo (0:ℝ) 1, sample 1 (fun _ => 0) h z +
      sample 1 (fun _ => 0) (1-h) (turn h z) ≠ M 1 z := by
  have hv : ∀ᵐ z ∂μ, z.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (phase_avoid 0)
  filter_upwards [ae_inner,hv] with z hz hn
  rcases z with ⟨t,v⟩
  have hu : t ∈ unitI := ⟨hz.1.1.le,hz.1.2⟩
  have hv0 : 0 < v := lt_of_le_of_ne' hz.2.1 hn
  refine ⟨v, ⟨hv0,hz.2.2⟩, ?_⟩
  rw [show turn v (t,v) = (t,0) by simp [turn], (unit_width_phases hz.1 v).2,
    flat_endpoint_zero hu hz.2.2.le (Or.inr rfl),
    flat_endpoint_zero hu (show 1-v ≤ 1 by linarith) (Or.inl rfl)]
  decide

end J4C
