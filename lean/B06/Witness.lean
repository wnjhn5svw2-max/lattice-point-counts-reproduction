import B06.Pair

/-! The coded pair is fixed before the quantifiers over heights, moments
and events. All estimates below concern the original pushforward laws. -/
noncomputable section
namespace J4D
open J4B J4C MeasureTheory Set

/-- A simultaneous witness for R3 §3.2–3.4. The coefficient at k=0
already distinguishes the laws. The second TV formula attains the maximum. -/
theorem sharp_pair {a : ℝ} {r : ℕ} (ha : 0 < a) (hr : 1 ≤ r) (hrn : r < ⌈a⌉₊) :
    ∃ ψ φ : ℝ → ℝ, polygonalProfile a ψ ∧ polygonalProfile a φ ∧
      Continuous ψ ∧ Continuous φ ∧
      (∀ h : ℝ, 0 < h → ∀ j : ℕ, j ≤ r →
        (∫ z, (N (profileDomain a ψ h) z : ℝ)^j ∂μ) =
          ∫ z, (N (profileDomain a φ h) z : ℝ)^j ∂μ) ∧
      momentCurves r (profileDomain a ψ) (profileDomain a φ) ∧
      law (N (profileDomain a ψ (1/2))) = law (N (profileDomain a φ (1/2))) ∧
      J4A.Diff (weights ⌈a⌉₊ (N (profileDomain a ψ (1/4))))
        (weights ⌈a⌉₊ (N (profileDomain a φ (1/4)))) (r+1)
        ((-1:ℝ)^r * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4)) ∧
      (let P := law (N (profileDomain a ψ (1/4)))
       let Q := law (N (profileDomain a φ (1/4)))
       P ≠ Q ∧
       (∀ k : ℕ, P.real {k} - Q.real {k} =
         (-1:ℝ)^(k+1) * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4) * ((r+1).choose k : ℝ)) ∧
       P.real {0} < Q.real {0} ∧
       (∑' k : ℕ, |P.real {k} - Q.real {k}|) / 2 = (a-(⌈a⌉₊:ℝ)+1)/16 ∧
       IsGreatest (Set.range fun s : Set ℕ => |P.real s - Q.real s|)
         ((a-(⌈a⌉₊:ℝ)+1)/16)) ∧
      (∫ z, (N (profileDomain a ψ (1/4)) z : ℝ)^(r+1) ∂μ) -
        (∫ z, (N (profileDomain a φ (1/4)) z : ℝ)^(r+1) ∂μ) =
        (-1:ℝ)^r * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4) * ((r+1).factorial : ℝ) := by
  cases r with
  | zero => omega
  | succ k =>
    have hp : k+2 ≤ ⌈a⌉₊ := hrn
    obtain ⟨⟨e⟩,⟨o⟩⟩ := parity_enum (k+2) (by omega)
    let ψ := coded a (fun s => (e s).val)
    let φ := coded a (fun s => (o s).val)
    have hψ : polygonalProfile a ψ := coded_polygonal _ _
    have hφ : polygonalProfile a φ := coded_polygonal _ _
    have mom (h : ℝ) (hh : 0 < h) (j : ℕ) (hj : j ≤ k+1) :
        (∫ z, (N (profileDomain a ψ h) z : ℝ)^j ∂μ) =
          ∫ z, (N (profileDomain a φ h) z : ℝ)^j ∂μ :=
      coded_moments ha hp (by positivity) e o h hh.le j (by omega)
    have hd := actual_diff (p := k+2) (c := (-1:ℝ)^(k+1) *
      (a-(⌈a⌉₊:ℝ)+1) / 2^((k+1)+4)) ha hψ hφ (coded_quarter ha hp e o)
    refine ⟨ψ,φ,hψ,hφ,coded_continuous _ _,coded_continuous _ _,mom,
      fun h hh j _ hj => mom h hh.1 j hj, coded_half ha hp (by positivity) e o,
      hd, ?_, actual_top ha hψ hφ hd⟩
    let P := law (N (profileDomain a ψ (1/4)))
    let Q := law (N (profileDomain a φ (1/4)))
    have atoms := actual_atoms ha hrn hψ hφ hd
    have lt : P.real {0} < Q.real {0} := by
      apply sub_neg.mp
      rw [show P.real {0} - Q.real {0} = _ from atoms 0]
      simp only [zero_add, pow_one, neg_one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (last_phase_bounds ha).1) (by positivity)
    exact ⟨fun eq => lt.ne (congrArg (fun m : Measure ℕ => m.real {0}) eq),
      atoms, lt, actual_tv_law ha hr hrn hψ hφ hd⟩

/-- No witness or formula is assumed. -/
theorem general_witness {a : ℝ} {r : ℕ} (ha : 1 < a) (hr : 1 ≤ r)
    (hrn : r < ⌈a⌉₊) : B06Witness a r := by
  obtain ⟨ψ,φ,hψ,hφ,_,_,_,hm,_,hd,_⟩ :=
    sharp_pair (by linarith : 0 < a) hr hrn
  exact witness_of_actual_difference ha hr hψ hφ hm hd

/-- Includes the n−1 case for every real width greater than one. -/
theorem below_ceiling {a : ℝ} (ha : 1 < a) : B06Witness a (⌈a⌉₊-1) := by
  have h : 1 < ⌈a⌉₊ := Nat.lt_ceil.mpr (by simpa using ha)
  exact general_witness ha (by omega) (by omega)

end J4D
