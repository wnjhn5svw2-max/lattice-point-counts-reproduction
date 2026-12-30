import B06
open J4D J4B J4C MeasureTheory Set
example {a : ℝ} (ha : 1 < a) : B06Witness a ⌈a⌉₊ :=
  below_ceiling ha
example {a : ℝ} {r : ℕ} (ha : 1 < a) (hr : 1 ≤ r) : B06Witness a r :=
  general_witness ha hr
example {a : ℝ} {r : ℕ} (ha : 0 < a) (hr : 1 ≤ r) : determinesSmall a r :=
  (fixed_threshold ha hr).1.mpr
example (C : ℝ) :
    (∫ z, (if (1:ℝ)/4 < z.2 ∧ z.2 < 2*z.1 then C else 0)
      ∂((volume.restrict (Icc (0:ℝ) (1/4))).prod ν)) = C/16 :=
  triangle_mass C
