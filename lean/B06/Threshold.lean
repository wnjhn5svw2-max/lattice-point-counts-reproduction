import B06.Witness
import B06.Conditional

/-! R3 Theorem 1. The implication is quantified over every pair of profiles.
All equalities of laws are marginal, one height at a time. -/
noncomputable section
namespace J4D
open J4B J4C Set

def determinesSmall (a : ℝ) (r : ℕ) : Prop :=
  ∀ ψ φ : ℝ → ℝ, polygonalProfile a ψ → polygonalProfile a φ →
    momentCurves r (profileDomain a ψ) (profileDomain a φ) →
    smallLaws (profileDomain a ψ) (profileDomain a φ)

def determinesPositive (a : ℝ) (r : ℕ) : Prop :=
  ∀ ψ φ : ℝ → ℝ, polygonalProfile a ψ → polygonalProfile a φ →
    momentCurves r (profileDomain a ψ) (profileDomain a φ) →
    positiveLaws (profileDomain a ψ) (profileDomain a φ)

/-- The only premises are positive width and the convention of positive order. -/
theorem fixed_threshold {a : ℝ} {r : ℕ} (ha : 0 < a) (hr : 1 ≤ r) :
    (determinesSmall a r ↔ ⌈a⌉₊ ≤ r) ∧
    (determinesPositive a r ↔ ⌈a⌉₊ ≤ r) := by
  apply threshold_assembly ha hr
  intro hl
  have har : (r:ℝ) < a := Nat.lt_ceil.mp hl
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact general_witness (hr'.trans_lt har) hr hl

/-- Full statement with the equivalent real comparison and the extension. -/
theorem fixed_profile_theorem {a : ℝ} {r : ℕ} (ha : 0 < a) (hr : 1 ≤ r) :
    ((∀ ψ φ : ℝ → ℝ, polygonalProfile a ψ → polygonalProfile a φ →
       momentCurves r (profileDomain a ψ) (profileDomain a φ) →
       smallLaws (profileDomain a ψ) (profileDomain a φ)) ↔ a ≤ (r:ℝ)) ∧
    ((∀ ψ φ : ℝ → ℝ, polygonalProfile a ψ → polygonalProfile a φ →
       momentCurves r (profileDomain a ψ) (profileDomain a φ) →
       positiveLaws (profileDomain a ψ) (profileDomain a φ)) ↔ a ≤ (r:ℝ)) ∧
    (∀ ψ φ : ℝ → ℝ, polygonalProfile a ψ → polygonalProfile a φ →
       smallLaws (profileDomain a ψ) (profileDomain a φ) →
       positiveLaws (profileDomain a ψ) (profileDomain a φ)) := by
  obtain ⟨s,t⟩ := fixed_threshold ha hr
  exact ⟨s.trans Nat.ceil_le, t.trans Nat.ceil_le,
    fun _ _ hp hq => fixed_profile_extension ha hp hq⟩

theorem minimum_order {a : ℝ} (ha : 0 < a) :
    IsLeast {r : ℕ | 1 ≤ r ∧ determinesSmall a r} ⌈a⌉₊ ∧
    IsLeast {r : ℕ | 1 ≤ r ∧ determinesPositive a r} ⌈a⌉₊ := by
  have hn : 1 ≤ ⌈a⌉₊ := Nat.ceil_pos.mpr ha
  obtain ⟨s,t⟩ := fixed_threshold ha hn
  exact ⟨⟨⟨hn,s.mpr le_rfl⟩,fun _ h => (fixed_threshold ha h.1).1.mp h.2⟩,
    ⟨⟨hn,t.mpr le_rfl⟩,fun _ h => (fixed_threshold ha h.1).2.mp h.2⟩⟩

/-- For narrow bands no observations are needed for equality. Only positive
orders are admitted in the two minimizations. -/
theorem minimum_order_narrow {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) :
    (∀ ψ φ : ℝ → ℝ, polygonalProfile a ψ → polygonalProfile a φ →
      positiveLaws (profileDomain a ψ) (profileDomain a φ)) ∧
    IsLeast {r : ℕ | 1 ≤ r ∧ determinesSmall a r} 1 ∧
    IsLeast {r : ℕ | 1 ≤ r ∧ determinesPositive a r} 1 := by
  have hc : ⌈a⌉₊ = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by simpa using h1)) (Nat.ceil_pos.mpr ha)
  exact ⟨fun _ _ hp hq => narrow_all_heights ha h1 hp hq, hc ▸ minimum_order ha⟩

end J4D
