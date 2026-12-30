import J4D.Uniform
import J4C.Extension

/-! B06 target and conditional assembly. The universal existence theorem is NOT asserted.
The remaining link is actual integration over the disjoint coded cells. -/
noncomputable section
namespace J4D
open Set J4B J4C MeasureTheory Polynomial

def B06Witness (a : ℝ) (r : ℕ) : Prop :=
  ∃ ψ φ : ℝ → ℝ, polygonalProfile a ψ ∧ polygonalProfile a φ ∧
    momentCurves r (profileDomain a ψ) (profileDomain a φ) ∧
    law (N (profileDomain a ψ (1/4))) ≠ law (N (profileDomain a φ (1/4)))

/-- If the actual (not conditional-kernel) PGFs have the required nonzero pure
power difference, the chosen geometry separates at the fixed small height. -/
theorem witness_of_actual_difference {a : ℝ} {r : ℕ} {ψ φ : ℝ → ℝ}
    (ha : 1 < a) (_hr : 1 ≤ r) (hp : polygonalProfile a ψ)
    (hq : polygonalProfile a φ)
    (hm : momentCurves r (profileDomain a ψ) (profileDomain a φ))
    (hd : J4A.Diff (weights ⌈a⌉₊ (N (profileDomain a ψ (1/4))))
      (weights ⌈a⌉₊ (N (profileDomain a φ (1/4)))) (r+1)
      ((-1:ℝ)^r * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4))) :
      B06Witness a r := by
  refine ⟨ψ,φ,hp,hq,hm,?_⟩
  have pos : 0 < a-(⌈a⌉₊:ℝ)+1 := (last_phase_bounds (by linarith : 0 < a)).1
  have hn : ((-1:ℝ)^r * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) pos.ne') (by positivity)
  have ne := J4A.diff_ne hd hn
  intro e
  apply ne
  funext k
  unfold weights
  rw [e]

/-- B05 supplies both sufficiency statements. Necessity remains conditional on
the exact B06 witness, whose proof is not yet completed in this project. -/
theorem threshold_assembly {a : ℝ} {r : ℕ} (ha : 0 < a) (_hr : 1 ≤ r)
    (lower : r < ⌈a⌉₊ → B06Witness a r) :
    ((∀ ψ φ : ℝ → ℝ, polygonalProfile a ψ → polygonalProfile a φ →
      momentCurves r (profileDomain a ψ) (profileDomain a φ) →
      smallLaws (profileDomain a ψ) (profileDomain a φ)) ↔ ⌈a⌉₊ ≤ r) ∧
    ((∀ ψ φ : ℝ → ℝ, polygonalProfile a ψ → polygonalProfile a φ →
      momentCurves r (profileDomain a ψ) (profileDomain a φ) →
      positiveLaws (profileDomain a ψ) (profileDomain a φ)) ↔ ⌈a⌉₊ ≤ r) := by
  constructor
  · constructor
    · intro H
      by_contra! h
      obtain ⟨ψ,φ,hp,hq,hm,hn⟩ := lower h
      exact hn (H ψ φ hp hq hm (1/4) (by constructor <;> norm_num))
    · intro h ψ φ hp hq hm
      exact band_upper ha hp hq h hm
  · constructor
    · intro H
      by_contra! h
      obtain ⟨ψ,φ,hp,hq,hm,hn⟩ := lower h
      exact hn (H ψ φ hp hq hm (1/4) (by norm_num))
    · intro h ψ φ hp hq hm
      exact all_height_upper ha hp hq h hm

end J4D
