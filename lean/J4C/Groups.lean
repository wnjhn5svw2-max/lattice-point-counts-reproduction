import J4C.GroupIntegral

/-! The actual random column count and its two events. No conditional normalization. -/
noncomputable section
namespace J4C
open J4B Set MeasureTheory Polynomial

def M (a : ℝ) (z : ℝ × ℝ) : ℕ := (columns a z.1).card

def group (a : ℝ) (j : ℕ) : Set (ℝ × ℝ) := {z | M a z = j}

def part (a : ℝ) (j : ℕ) (Y : ℝ × ℝ → ℕ) : ℝ[X] :=
  subPGF (group a j) j Y

def perColumn (a : ℝ) (Y : ℝ × ℝ → ℕ) : Prop := ∀ᵐ z ∂μ, Y z ≤ M a z

variable {a : ℝ} {Y : ℝ × ℝ → ℕ}

theorem M_measurable (a : ℝ) : Measurable (M a) :=
  (column_card_measurable a).comp measurable_fst

theorem group_measurable (a : ℝ) (j : ℕ) : MeasurableSet (group a j) :=
  M_measurable a (measurableSet_singleton j)

theorem two_groups (ha : 0 < a) :
    ∀ᵐ z ∂μ, M a z = ⌊a⌋₊ ∨ M a z = ⌊a⌋₊ + 1 := by
  filter_upwards [columns_ae ha] with z hz
  unfold M
  rw [hz]
  split_ifs <;> simp

theorem group_masses (ha : 0 < a) :
    μ.real (group a ⌊a⌋₊) = 1 - (a - (⌊a⌋₊ : ℝ)) ∧
    μ.real (group a (⌊a⌋₊ + 1)) = a - (⌊a⌋₊ : ℝ) :=
  column_probabilities ha

theorem thin_perColumn {S : Strip a} (hs : thin S) : perColumn a (count S) := by
  filter_upwards [ae_square] with z hz
  exact count_columns hs hz.1

theorem group_bound (hb : perColumn a Y) (j : ℕ) :
    ∀ᵐ z ∂μ, z ∈ group a j → Y z ≤ j := by
  filter_upwards [hb] with z hz
  intro hj
  exact hz.trans_eq hj

theorem part_degree (a : ℝ) (j : ℕ) (Y : ℝ × ℝ → ℕ) : (part a j Y).natDegree ≤ j :=
  J4A.pgf_degree _

theorem part_eval (hY : Measurable Y) (hb : perColumn a Y) (j : ℕ) (x : ℝ) :
    (part a j Y).eval x = ∫ z, (group a j).indicator (fun u => x ^ Y u) z ∂μ :=
  subPGF_eval (group_measurable a j) hY (group_bound hb j) x

theorem part_mass (hY : Measurable Y) (hb : perColumn a Y) (j : ℕ) :
    (part a j Y).eval 1 = μ.real (group a j) := by
  rw [part_eval hY hb]
  simp only [one_pow]
  rw [integral_indicator_const _ (group_measurable a j), smul_eq_mul, mul_one]

theorem part_coeff_le (a : ℝ) (j k : ℕ) (Y : ℝ × ℝ → ℕ) (hk : k ≤ j) :
    (part a j Y).coeff k = μ.real {z | M a z = j ∧ Y z = k} :=
  J4A.pgf_coeff (n := j) (fun i => μ.real {z | M a z = j ∧ Y z = i.val}) ⟨k, by omega⟩

theorem part_coeff (hb : perColumn a Y) (j k : ℕ) :
    (part a j Y).coeff k = μ.real {z | M a z = j ∧ Y z = k} := by
  by_cases hk : k ≤ j
  · exact part_coeff_le a j k Y hk
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (part_degree a j Y) (lt_of_not_ge hk))]
  rw [← measureReal_empty (μ := μ)]
  apply measureReal_congr
  filter_upwards [hb] with z hz
  apply propext
  change False ↔ M a z = j ∧ Y z = k
  exact iff_of_false id (fun ⟨e,f⟩ => hk (f ▸ e ▸ hz))

theorem null_part {j : ℕ} (hz : μ.real (group a j) = 0) (Y : ℝ × ℝ → ℕ) :
    part a j Y = 0 := by
  ext k
  rw [coeff_zero]
  by_cases hk : k ≤ j
  · rw [part_coeff_le _ _ _ _ hk]
    exact le_antisymm ((measureReal_mono (show {z | M a z = j ∧ Y z = k} ⊆ group a j
      from fun _ h => h.1)).trans_eq hz) measureReal_nonneg
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (part_degree a j Y) (lt_of_not_ge hk))

theorem integer_null {m : ℕ} (hm : 0 < m) (Y : ℝ × ℝ → ℕ) :
    part (m:ℝ) (m+1) Y = 0 := by
  apply null_part
  simpa using (group_masses (show (0:ℝ) < m by exact_mod_cast hm)).2

theorem subunit_mass (ha : 0 < a) (hw : a < 1) :
    μ.real (group a 0) = 1 - a ∧ μ.real (group a 1) = a := by
  simpa [Nat.floor_eq_zero.mpr hw] using group_masses ha

theorem zero_group_constant (hY : Measurable Y) (hb : perColumn a Y) :
    part a 0 Y = C (μ.real (group a 0)) := by
  have h := part_mass hY hb 0
  rw [← h]
  simp [part,subPGF,J4A.pgf]

end J4C
