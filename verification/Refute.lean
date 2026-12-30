import B06
open J4B J4C J4D MeasureTheory Set
-- Four independent negative type probes, separate from the project Reject.lean.
example (a : ℝ) (ha : 0 < a) : IsLeast {r : ℕ | determinesSmall a r} ⌈a⌉₊ :=
  (minimum_order ha).1
example (a : ℝ) (ha : 1 < a) (r : ℕ) (hr : 1 ≤ r) (low : r < ⌈a⌉₊) :
    ∀ f g : ℝ → ℝ, polygonalProfile a f → polygonalProfile a g →
      law (N (profileDomain a f (1/4))) ≠ law (N (profileDomain a g (1/4))) :=
  general_witness ha hr low
example (a : ℝ) (ha : 1 < a) : B06Witness a 0 :=
  general_witness ha (by decide : 1 ≤ 1) (Nat.lt_ceil.mpr (by simpa using ha))
example (a : ℝ) (ha : 0 < a) (r : ℕ) (hr : 1 ≤ r) :
    determinesPositive a r ↔ a < (r:ℝ) :=
  (fixed_profile_theorem ha hr).2.1
