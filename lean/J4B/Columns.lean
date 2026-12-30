import J4B.Boundary

/-! Open horizontal support and the two probabilities in the column formula. -/
noncomputable section
namespace J4B
open MeasureTheory Set

def columns (a t : ℝ) : Finset ℕ :=
  (Finset.range ⌈a⌉₊).filter (fun i => 0 < t + (i : ℝ) ∧ t + (i : ℝ) < a)

variable {a t : ℝ}

theorem columns_mem (a : ℝ) (ht : 0 < t) (i : ℕ) :
    i ∈ columns a t ↔ t + (i : ℝ) < a := by
  rw [columns, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  refine ⟨fun h => h.2.2, fun h => ?_⟩
  exact ⟨by linarith, add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg _), h⟩

theorem columns_eq_range (ha : 0 < a) (ht : t ∈ Ioo (0 : ℝ) 1) :
    columns a t = Finset.range (⌊a⌋₊ + if t < a - (⌊a⌋₊ : ℝ) then 1 else 0) := by
  ext i
  rw [columns_mem a ht.1, Finset.mem_range]
  by_cases hx : t < a - (⌊a⌋₊ : ℝ)
  · rw [if_pos hx, Nat.lt_succ_iff]
    constructor
    · intro h
      apply Nat.le_floor
      linarith [ht.1]
    · intro h
      have hi : (i : ℝ) ≤ (⌊a⌋₊ : ℝ) := Nat.cast_le.mpr h
      linarith
  · rw [if_neg hx, Nat.add_zero]
    constructor
    · intro h
      apply Nat.cast_lt (α := ℝ) |>.mp
      linarith
    · intro h
      have hi : (i : ℝ) + 1 ≤ (⌊a⌋₊ : ℝ) := by
        rw [← Nat.cast_add_one]
        exact Nat.cast_le.mpr (Nat.add_one_le_iff.mpr h)
      linarith [ht.2, Nat.floor_le ha.le]

theorem columns_ae (ha : 0 < a) :
    ∀ᵐ z ∂μ, (columns a z.1).card = ⌊a⌋₊ + if z.1 < a - (⌊a⌋₊ : ℝ) then 1 else 0 := by
  filter_upwards [ae_inner] with z hz
  rw [columns_eq_range ha hz.1, Finset.card_range]

theorem uniform_first_lt {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1) :
    μ.real (Prod.fst ⁻¹' Iio r) = r := by
  rw [measureReal_def, ← Measure.map_apply measurable_fst measurableSet_Iio, uniform_fst, ν,
    Measure.restrict_apply measurableSet_Iio, unitI, inter_comm, Ico_inter_Iio, min_eq_right h1,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hr]

theorem column_probabilities (ha : 0 < a) :
    μ.real {z | (columns a z.1).card = ⌊a⌋₊} = 1 - (a - (⌊a⌋₊ : ℝ)) ∧
    μ.real {z | (columns a z.1).card = ⌊a⌋₊ + 1} = a - (⌊a⌋₊ : ℝ) := by
  have hα := uniform_first_lt (sub_nonneg.mpr (Nat.floor_le ha.le))
    (by linarith [Nat.lt_floor_add_one a])
  constructor
  · rw [← hα, ← measureReal_univ_eq_one (μ := μ),
        ← measureReal_compl (measurableSet_Iio.preimage measurable_fst)]
    apply measureReal_congr
    filter_upwards [columns_ae ha] with z h
    apply propext
    change (columns a z.1).card = ⌊a⌋₊ ↔ ¬ z.1 < a - (⌊a⌋₊ : ℝ)
    rw [h]
    split_ifs <;> simp_all
  · rw [← hα]
    apply measureReal_congr
    filter_upwards [columns_ae ha] with z h
    apply propext
    change (columns a z.1).card = ⌊a⌋₊ + 1 ↔ z.1 < a - (⌊a⌋₊ : ℝ)
    rw [h]
    split_ifs <;> simp_all

theorem integer_width_columns {m : ℕ} (hm : 0 < m) (ht : t ∈ Ioo (0 : ℝ) 1) :
    columns (m : ℝ) t = Finset.range m := by
  rw [columns_eq_range (by exact_mod_cast hm) ht, Nat.floor_natCast, sub_self,
    if_neg (not_lt.mpr ht.1.le), Nat.add_zero]

theorem subunit_width_columns (ha : 0 < a) (h1 : a < 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (columns a t).card = if t < a then 1 else 0 := by
  rw [columns_eq_range ha ht, Finset.card_range, Nat.floor_eq_zero.mpr h1, Nat.cast_zero,
    sub_zero, Nat.zero_add]

theorem column_card_measurable (a : ℝ) : Measurable fun t => (columns a t).card := by
  simp only [columns, Finset.card_filter]
  apply Finset.measurable_sum
  intro i _
  have h : Measurable fun t : ℝ => t + (i : ℝ) := measurable_id.add_const _
  exact Measurable.ite ((measurableSet_lt measurable_const h).inter
    (measurableSet_lt h measurable_const)) measurable_const measurable_const

theorem columns_integer_index (a : ℝ) (ht : t ∈ unitI) (k : ℤ) :
    (0 < t + (k : ℝ) ∧ t + (k : ℝ) < a) ↔ ∃ i ∈ columns a t, (i : ℤ) = k := by
  constructor
  · rintro ⟨h0, h1⟩
    have hk : 0 ≤ k := by
      by_contra! hn
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [ht.2]
    refine ⟨k.toNat, ?_, Int.toNat_of_nonneg hk⟩
    have he : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk
    rw [columns, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil, he]
    exact ⟨by linarith [ht.1], h0, h1⟩
  · rintro ⟨i, hi, rfl⟩
    rw [Int.cast_natCast]
    exact (Finset.mem_filter.mp hi).2

theorem last_phase_bounds (ha : 0 < a) :
    a - (⌈a⌉₊ : ℝ) + 1 ∈ Ioc (0 : ℝ) 1 :=
  ⟨by linarith [Nat.ceil_lt_add_one ha.le], by linarith [Nat.le_ceil a]⟩

/-- At equality the last column is excluded because the right end is open. -/
theorem columns_by_last_phase (ha : 0 < a) (ht : t ∈ Ioo (0 : ℝ) 1) :
    columns a t = Finset.range (if t < a - (⌈a⌉₊ : ℝ) + 1 then ⌈a⌉₊ else ⌈a⌉₊ - 1) := by
  ext i
  rw [columns_mem a ht.1, Finset.mem_range]
  split_ifs with hx
  · constructor
    · intro h
      exact Nat.lt_ceil.mpr (by linarith [ht.1])
    · intro h
      have hi : (i : ℝ) + 1 ≤ (⌈a⌉₊ : ℝ) := by
        rw [← Nat.cast_add_one]
        exact Nat.cast_le.mpr (Nat.add_one_le_iff.mpr h)
      linarith
  · rw [Nat.lt_sub_iff_add_lt, ← Nat.cast_lt (α := ℝ), Nat.cast_add_one]
    constructor
    · intro h
      linarith
    · intro h
      have hN : i + 1 < ⌈a⌉₊ := by exact_mod_cast h
      have hi : (i : ℝ) + 1 + 1 ≤ (⌈a⌉₊ : ℝ) := by
        exact_mod_cast Nat.add_one_le_iff.mpr hN
      linarith [Nat.ceil_lt_add_one ha.le, ht.2]

end J4B
