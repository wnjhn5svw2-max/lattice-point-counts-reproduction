import J4D

/-! From actual open-band expectations to polynomial identities and laws.
The degree argument uses no extra imports. The support bound is proved separately
for every profile and height used below. -/
noncomputable section
namespace J4D
open Set J4B MeasureTheory Polynomial

/-- At each step factor out a root at the left endpoint, then consider the
quotient on the smaller half-line starting one unit to its right. -/
theorem zero_on_ray {m : ℕ} (P : ℝ[X]) (d : ℝ) (hd : P.natDegree < m)
    (he : ∀ z : ℝ, d ≤ z → P.eval z = 0) : P = 0 := by
  induction m generalizing P d with
  | zero => omega
  | succ m ih =>
    have hroot : P.IsRoot d := he d le_rfl
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr hroot
    by_cases hQ : Q = 0
    · rw [hQ, mul_zero]
    rw [natDegree_mul (X_sub_C_ne_zero d) hQ, natDegree_X_sub_C] at hd
    have h : Q = 0 := by
      refine ih Q (d+1) (by omega) ?_
      intro z hz
      have hx := he z (by linarith)
      rw [eval_mul, eval_sub, eval_X, eval_C] at hx
      exact (mul_eq_zero.mp hx).resolve_left (by linarith)
    rw [h, mul_zero]

theorem pgf_ext_real {P Q : ℝ[X]} (h : ∀ z : ℝ, P.eval z = Q.eval z) :
    P = Q := by
  apply sub_eq_zero.mp
  refine zero_on_ray (P-Q) 0 (Nat.lt_succ_self _) ?_
  intro z _
  rw [eval_sub, h z, sub_self]

/-- Quarter-height polynomial identity on the true lattice point laws. -/
theorem actual_diff {a : ℝ} {ψ φ : ℝ → ℝ} {p : ℕ} {c : ℝ}
    (ha : 0 < a) (hψ : polygonalProfile a ψ) (hφ : polygonalProfile a φ)
    (e : ∀ z : ℝ, (∫ u, z ^ N (profileDomain a ψ (1/4)) u ∂μ) -
      (∫ u, z ^ N (profileDomain a φ (1/4)) u ∂μ) = c * (z-1)^p) :
    J4A.Diff (weights ⌈a⌉₊ (N (profileDomain a ψ (1/4))))
      (weights ⌈a⌉₊ (N (profileDomain a φ (1/4)))) p c := by
  have hh : (1/4 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  obtain ⟨_, mψ, bψ, _⟩ := small_distribution (profile_sections ha hψ _ hh)
  obtain ⟨_, mφ, bφ, _⟩ := small_distribution (profile_sections ha hφ _ hh)
  apply pgf_ext_real
  intro z
  rw [eval_sub, pgf_eq mψ bψ, pgf_eq mφ bφ, e, eval_mul, eval_C, eval_pow,
    eval_sub, eval_X, eval_one]

/-- Half-height equality of pushforward measures, including the tail of ℕ. -/
theorem actual_half {a : ℝ} {ψ φ : ℝ → ℝ}
    (ha : 0 < a) (hψ : polygonalProfile a ψ) (hφ : polygonalProfile a φ)
    (e : ∀ z : ℝ, (∫ u, z ^ N (profileDomain a ψ (1/2)) u ∂μ) -
      (∫ u, z ^ N (profileDomain a φ (1/2)) u ∂μ) = 0) :
    law (N (profileDomain a ψ (1/2))) = law (N (profileDomain a φ (1/2))) := by
  have hh : (1/2 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  obtain ⟨_, mψ, bψ, _⟩ := small_distribution (profile_sections ha hψ _ hh)
  obtain ⟨_, mφ, bφ, _⟩ := small_distribution (profile_sections ha hφ _ hh)
  apply (law_eq_iff_pgf mψ bψ mφ bφ).mpr
  apply pgf_ext_real
  intro z
  rw [pgf_eq mψ bψ, pgf_eq mφ bφ]
  exact sub_eq_zero.mp (e z)

theorem actual_tv {a : ℝ} {r : ℕ} {ψ φ : ℝ → ℝ}
    (ha : 0 < a) (hr : 1 ≤ r) (hrn : r < ⌈a⌉₊)
    (_hψ : polygonalProfile a ψ) (_hφ : polygonalProfile a φ)
    (hd : J4A.Diff (weights ⌈a⌉₊ (N (profileDomain a ψ (1/4))))
      (weights ⌈a⌉₊ (N (profileDomain a φ (1/4)))) (r+1)
      ((-1:ℝ)^r * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4))) :
    J4A.tv (weights ⌈a⌉₊ (N (profileDomain a ψ (1/4))))
      (weights ⌈a⌉₊ (N (profileDomain a φ (1/4)))) = (a-(⌈a⌉₊:ℝ)+1)/16 :=
  (J4A.band_consequences (m := r+1) (by omega) hrn (last_phase_bounds ha).1 hd).2.2.1

/-- Two intrinsic forms of total variation on the full pushforward laws. -/
theorem actual_tv_law {a : ℝ} {r : ℕ} {ψ φ : ℝ → ℝ}
    (ha : 0 < a) (hr : 1 ≤ r) (hrn : r < ⌈a⌉₊)
    (hψ : polygonalProfile a ψ) (hφ : polygonalProfile a φ)
    (hd : J4A.Diff (weights ⌈a⌉₊ (N (profileDomain a ψ (1/4))))
      (weights ⌈a⌉₊ (N (profileDomain a φ (1/4)))) (r+1)
      ((-1:ℝ)^r * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4))) :
    (∑' k : ℕ, |(law (N (profileDomain a ψ (1/4)))).real {k} -
      (law (N (profileDomain a φ (1/4)))).real {k}|) / 2 = (a-(⌈a⌉₊:ℝ)+1)/16 ∧
    IsGreatest (Set.range fun s : Set ℕ => |(law (N (profileDomain a ψ (1/4)))).real s -
      (law (N (profileDomain a φ (1/4)))).real s|) ((a-(⌈a⌉₊:ℝ)+1)/16) := by
  have hh : (1/4 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  obtain ⟨_, mψ, bψ, _⟩ := small_distribution (profile_sections ha hψ _ hh)
  obtain ⟨_, mφ, bφ, _⟩ := small_distribution (profile_sections ha hφ _ hh)
  rw [← actual_tv ha hr hrn hψ hφ hd]
  exact ⟨(tv_tsum mψ bψ mφ bφ).symm, tv_max_event mψ bψ mφ bφ⟩

/-- R3 §3.4, including the zero coefficients between the exponent and the
support cutoff, and the zero mass beyond that cutoff. -/
theorem actual_atoms {a : ℝ} {r : ℕ} {ψ φ : ℝ → ℝ}
    (ha : 0 < a) (hrn : r < ⌈a⌉₊)
    (hψ : polygonalProfile a ψ) (hφ : polygonalProfile a φ)
    (hd : J4A.Diff (weights ⌈a⌉₊ (N (profileDomain a ψ (1/4))))
      (weights ⌈a⌉₊ (N (profileDomain a φ (1/4)))) (r+1)
      ((-1:ℝ)^r * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4))) (k : ℕ) :
    (law (N (profileDomain a ψ (1/4)))).real {k} -
      (law (N (profileDomain a φ (1/4)))).real {k} =
      (-1:ℝ)^(k+1) * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4) * ((r+1).choose k : ℝ) := by
  by_cases hk : k ≤ ⌈a⌉₊
  · exact J4A.band_coeff (m := r+1) (by omega) (a-(⌈a⌉₊:ℝ)+1) hd
      ⟨k,Nat.lt_succ_of_le hk⟩
  · have hh : (1/4 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
    obtain ⟨_, _, _, _, hX, _⟩ := small_distribution (profile_sections ha hψ _ hh)
    obtain ⟨_, _, _, _, hY, _⟩ := small_distribution (profile_sections ha hφ _ hh)
    rw [measureReal_def, measureReal_def, hX k (not_le.mp hk), hY k (not_le.mp hk),
      Nat.choose_eq_zero_of_lt (show r+1 < k by omega), Nat.cast_zero, mul_zero, sub_self]

/-- The first moment above the prescribed cutoff has the exact factorial gap. -/
theorem actual_top {a : ℝ} {r : ℕ} {ψ φ : ℝ → ℝ}
    (ha : 0 < a) (hψ : polygonalProfile a ψ) (hφ : polygonalProfile a φ)
    (hd : J4A.Diff (weights ⌈a⌉₊ (N (profileDomain a ψ (1/4))))
      (weights ⌈a⌉₊ (N (profileDomain a φ (1/4)))) (r+1)
      ((-1:ℝ)^r * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4))) :
    (∫ z, (N (profileDomain a ψ (1/4)) z : ℝ)^(r+1) ∂μ) -
      (∫ z, (N (profileDomain a φ (1/4)) z : ℝ)^(r+1) ∂μ) =
      (-1:ℝ)^r * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4) * ((r+1).factorial : ℝ) := by
  have hh : (1/4 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  obtain ⟨_, _, _, _, _, hX⟩ := small_distribution (profile_sections ha hψ _ hh)
  obtain ⟨_, _, _, _, _, hY⟩ := small_distribution (profile_sections ha hφ _ hh)
  rw [← hX, ← hY]
  exact J4A.diff_top hd

end J4D
