import J4C.Reflection

/-! Identify the shifted polynomial coefficient by coefficient, on all natural numbers.
No fixed small-height cutoff is used for the law at a large height. -/
noncomputable section
namespace J4C
open J4B Set MeasureTheory Polynomial

variable {a : ℝ} {Y Z W : ℝ × ℝ → ℕ} {p q : ℝ[X]} {l : ℕ}

def represents (p : ℝ[X]) (Z : ℝ × ℝ → ℕ) : Prop :=
  ∀ k : ℕ, p.coeff k = (law Z).real {k}

def mixture (a : ℝ) (l : ℕ) (Y : ℝ × ℝ → ℕ) : ℝ[X] :=
  X^(l*⌊a⌋₊) * part a ⌊a⌋₊ Y + X^(l*(⌊a⌋₊+1)) * part a (⌊a⌋₊+1) Y

theorem mixture_zero (a : ℝ) (Y : ℝ × ℝ → ℕ) :
    mixture a 0 Y = part a ⌊a⌋₊ Y + part a (⌊a⌋₊+1) Y := by simp [mixture]

theorem represents_iff (hp : represents p Z) (hq : represents q W)
    (hz : Measurable Z) (hw : Measurable W) :
    law Z = law W ↔ p = q := by
  letI := law_probability hz
  letI := law_probability hw
  constructor
  · intro he
    ext k
    rw [hp k,hq k,he]
  · intro he
    apply ext_iff_measureReal_singleton.mpr
    intro k
    rw [← hp k,← hq k,he]

theorem shift_coeff (hb : perColumn a Y) (hl : ∀ᵐ z ∂μ, Z z = l * M a z + Y z)
    (j k : ℕ) :
    (X^(l*j) * part a j Y).coeff k = μ.real {z | M a z = j ∧ Z z = k} := by
  rw [coeff_X_pow_mul']
  split_ifs with hk
  · rw [part_coeff hb]
    apply measureReal_congr
    filter_upwards [hl] with z hz
    apply propext
    change (M a z = j ∧ Y z = k-l*j) ↔ (M a z = j ∧ Z z = k)
    apply and_congr_right
    intro hj
    rw [hz,hj]
    omega
  · rw [← measureReal_empty (μ := μ)]
    apply measureReal_congr
    filter_upwards [hl] with z hz
    apply propext
    change False ↔ M a z = j ∧ Z z = k
    refine iff_of_false id ?_
    rintro ⟨hj,he⟩
    rw [hz,hj] at he
    omega

theorem mixture_represents (ha : 0 < a) (hb : perColumn a Y) (hZ : Measurable Z)
    (hl : ∀ᵐ z ∂μ, Z z = l * M a z + Y z) :
    represents (mixture a l Y) Z := by
  intro k
  let m := ⌊a⌋₊
  let A := fun j => {z | M a z = j ∧ Z z = k}
  have hd : Disjoint (A m) (A (m+1)) := by
    apply disjoint_left.mpr
    intro z hx hy
    have he : m = m+1 := hx.1.symm.trans hy.1
    omega
  rw [mixture, coeff_add, shift_coeff hb hl, shift_coeff hb hl,
    ← measureReal_union hd (joint_measurable a hZ (m+1) k),
    measureReal_def, measureReal_def, law, Measure.map_apply hZ (measurableSet_singleton k)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [two_groups ha] with z hz
  apply propext
  change ((M a z = m ∧ Z z = k) ∨ (M a z = m+1 ∧ Z z = k)) ↔ Z z = k
  rw [← or_and_right]
  exact and_iff_right hz

theorem split_represents (ha : 0 < a) (hb : perColumn a Y) (hY : Measurable Y) :
    represents (part a ⌊a⌋₊ Y + part a (⌊a⌋₊+1) Y) Y := by
  rw [← mixture_zero]
  exact mixture_represents ha hb hY (by simp)

theorem shifted_group_eval (hb : perColumn a Y) (hZ : Measurable Z)
    (hl : ∀ᵐ z ∂μ, Z z = l * M a z + Y z) (j : ℕ) (x : ℝ) :
    (X^(l*j) * part a j Y).eval x =
      ∫ z, (group a j).indicator (fun u => x ^ Z u) z ∂μ := by
  have h : ∀ᵐ z ∂μ, z ∈ group a j → Z z ≤ l*j+j := by
    filter_upwards [hl,group_bound hb j] with z he hg
    intro hj
    rw [he,show M a z = j from hj]
    exact Nat.add_le_add_left (hg hj) _
  have ep : X^(l*j) * part a j Y = subPGF (group a j) (l*j+j) Z := by
    ext k
    rw [shift_coeff hb hl]
    by_cases hk : k ≤ l*j+j
    · exact (J4A.pgf_coeff (n := l*j+j) (fun i => μ.real {z | M a z = j ∧ Z z = i.val})
        ⟨k,by omega⟩).symm
    unfold subPGF
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (J4A.pgf_degree _) (lt_of_not_ge hk))]
    rw [← measureReal_empty (μ := μ)]
    apply measureReal_congr
    filter_upwards [h] with z hz
    apply propext
    change (M a z = j ∧ Z z = k) ↔ False
    exact iff_of_false (fun ⟨he,hk'⟩ => hk (hk' ▸ hz he)) id
  rw [ep]
  exact subPGF_eval (group_measurable a j) hZ h x

end J4C
