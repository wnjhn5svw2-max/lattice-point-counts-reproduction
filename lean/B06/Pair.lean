import B06.Average
import B06.Avoid
import B06.Mass
import B06.Lift
import B06.ShiftMoment
import B06.Actual

/-! Simultaneous assertions for one fixed pair of parity enumerations. -/
noncomputable section
namespace J4D
open Set J4B MeasureTheory

theorem coded_moments {p K : ℕ} {a : ℝ} (ha : 0 < a) (hp : p ≤ ⌈a⌉₊)
    (hK : 0 < K) (e : Fin K ≃ ↥(J4A.evenWords p)) (o : Fin K ≃ ↥(J4A.oddWords p))
    (H : ℝ) (hH : 0 ≤ H) (j : ℕ) (hj : j < p) :
    (∫ z, (N (profileDomain a (coded a (fun s => (e s).val)) H) z : ℝ)^j ∂μ) =
    ∫ z, (N (profileDomain a (coded a (fun s => (o s).val)) H) z : ℝ)^j ∂μ := by
  let l := ⌊H⌋₊
  let h := H - (l:ℝ)
  have hh : h ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hH), (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one H).le)⟩
  have hsum : H = (l:ℝ)+h := (add_sub_cancel _ _).symm
  rw [hsum]
  apply sub_eq_zero.mp
  refine (shift_difference ha hK (wordTable (fun s => (e s).val))
    (wordTable (fun s => (o s).val)) l hh (fun i => (i:ℝ)^j)).trans ?_
  refine (parity_integral ha hp hK e o hh.2 (fun i => (↑(l*⌈a⌉₊ + i) : ℝ)^j)).trans ?_
  simp_rw [kernel_moment_shift _ _ _ _ _ hj]
  simp

theorem coded_half {k K : ℕ} {a : ℝ} (ha : 0 < a) (hp : k+2 ≤ ⌈a⌉₊)
    (hK : 0 < K) (e : Fin K ≃ ↥(J4A.evenWords (k+2)))
    (o : Fin K ≃ ↥(J4A.oddWords (k+2))) :
    law (N (profileDomain a (coded a (fun s => (e s).val)) (1/2))) =
    law (N (profileDomain a (coded a (fun s => (o s).val)) (1/2))) := by
  refine actual_half ha (coded_polygonal _ _) (coded_polygonal _ _) ?_
  intro x
  refine (parity_integral ha hp hK e o (by norm_num : (1:ℝ)/2 ≤ 1) (fun i => x^i)).trans ?_
  unfold boxMeasure
  rw [integral_congr_ae (half_ae k (⌈a⌉₊-(k+2)) x)]
  simp

theorem coded_quarter {k : ℕ} {a : ℝ} (ha : 0 < a) (hp : k+2 ≤ ⌈a⌉₊)
    (e : Fin (2^(k+1)) ≃ ↥(J4A.evenWords (k+2)))
    (o : Fin (2^(k+1)) ≃ ↥(J4A.oddWords (k+2))) (x : ℝ) :
    (∫ z, x ^ N (profileDomain a (coded a (fun s => (e s).val)) (1/4)) z ∂μ) -
    (∫ z, x ^ N (profileDomain a (coded a (fun s => (o s).val)) (1/4)) z ∂μ) =
      ((-1:ℝ)^(k+1) * (a-(⌈a⌉₊:ℝ)+1) / 2^((k+1)+4)) * (x-1)^(k+2) := by
  refine (parity_integral ha hp (by positivity) e o (by norm_num : (1:ℝ)/4 ≤ 1)
    (fun i => x^i)).trans ?_
  unfold boxMeasure
  rw [integral_congr_ae (quarter_ae k (⌈a⌉₊-(k+2)) x), triangle_mass]
  unfold cellWidth
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add (2:ℝ) (k+1) 4]
  ring

end J4D
