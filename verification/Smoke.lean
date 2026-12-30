import B06
open J4D J4B J4C
example {a : ℝ} (ha : 0 < a) : ¬ B06Witness a ⌈a⌉₊ := by
  rintro ⟨ψ,φ,hp,hq,hm,hn⟩
  exact hn (band_upper ha hp hq le_rfl hm (1/4) (by constructor <;> norm_num))
example : B06Witness 3 2 :=
  general_witness (by norm_num) (by norm_num) (Nat.lt_ceil.mpr (by norm_num))
example : B06Witness (3/2) 1 :=
  general_witness (by norm_num) (by norm_num) (Nat.lt_ceil.mpr (by norm_num))
example : B06Witness (11/4) 1 :=
  general_witness (by norm_num) (by norm_num) (Nat.lt_ceil.mpr (by norm_num))
example {a : ℝ} (ha : 0 < a) (h : a ≤ 1) : determinesPositive a 1 :=
  fun ψ φ hp hq _ => (minimum_order_narrow ha h).1 ψ φ hp hq
