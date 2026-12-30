import J4A.Difference

/-! Coordinates are zero-based: i in Fin ((n-2)+1) corresponds to d = i+1. -/
noncomputable section
namespace J4A
open Polynomial Finset

theorem x1_ne : (X-1 : ℝ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:ℝ)

theorem factor_at_one (q : ℝ[X]) : q.eval 1 = 0 ↔ (X-1) ∣ q := by
  simpa [IsRoot] using (dvd_iff_isRoot (p := q) (a := (1:ℝ))).symm

theorem derivative_factor (f : ℝ[X]) :
    (derivative ((X-1)*f)).eval 1 = f.eval 1 := by
  simp [derivative_mul, derivative_sub]

theorem double_factor {n : ℕ} (_hn : 2 ≤ n) (q : ℝ[X]) (hd : q.natDegree ≤ n) :
    (q.eval 1 = 0 ∧ (derivative q).eval 1 = 0) ↔
    ∃! f : ℝ[X], f.natDegree ≤ n-2 ∧ q = (X-1)^2 * f := by
  constructor
  · rintro ⟨h0,h1⟩
    obtain ⟨g,hg⟩ := (factor_at_one q).mp h0
    rw [hg, derivative_factor] at h1
    obtain ⟨f,hf⟩ := (factor_at_one g).mp h1
    have e : q = (X-1)^2*f := by rw [hg, hf, sq, mul_assoc]
    refine ⟨f, ⟨?_,e⟩, ?_⟩
    · by_cases h : f = 0
      · simp [h]
      · rw [e, natDegree_mul (pow_ne_zero _ x1_ne) h, natDegree_pow,
            show (X-1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1:ℝ)] at hd
        omega
    · intro y hy
      exact mul_left_cancel₀ (pow_ne_zero _ x1_ne) (hy.2.symm.trans e)
  · rintro ⟨f, ⟨_,e⟩,_⟩
    rw [e, sq, mul_assoc, derivative_factor]
    simp

def coord {n : ℕ} (a : ℝ) (u : W (n-2)) : ℝ[X] :=
  C a * ((X-1)^2 * pgf u)

theorem coord_sum (n : ℕ) (a : ℝ) (u : W (n-2)) :
    coord (n:=n) a u =
      ∑ i, C (u i) * (C a * ((X-1)^2 * X^i.val)) := by
  simp only [coord, pgf, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem coord_inj (n : ℕ) {a : ℝ} (ha : a ≠ 0) :
    Function.Injective (coord (n:=n) a) := by
  intro u v h
  exact pgf_injective (mul_left_cancel₀ (pow_ne_zero _ x1_ne)
    (mul_left_cancel₀ (show C a ≠ 0 by simpa using ha) h))

theorem coord_space {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ≠ 0) (q : ℝ[X]) :
    (q.natDegree ≤ n ∧ q.eval 1 = 0 ∧ (derivative q).eval 1 = 0) ↔
      ∃! u : W (n-2), q = coord (n:=n) a u := by
  constructor
  · rintro ⟨hd,h⟩
    obtain ⟨f,⟨hf,eq⟩,_⟩ := (double_factor hn q hd).mp h
    let t := C a⁻¹ * f
    have ht : t.natDegree ≤ n-2 := le_trans (natDegree_C_mul_le _ _) hf
    let u : W (n-2) := fun i => t.coeff i.val
    have hu : pgf u = t := reconstruct t ht
    have e : q = coord (n:=n) a u := by
      rw [coord, hu, eq, mul_left_comm]
      unfold t
      rw [← mul_assoc (C a), ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
    exact ⟨u, e, fun v hv => coord_inj n ha (hv.symm.trans e)⟩
  · rintro ⟨u,rfl,_⟩
    rw [coord, mul_left_comm]
    constructor
    · apply le_trans natDegree_mul_le
      have h : (C a * pgf u).natDegree ≤ n-2 :=
        le_trans (natDegree_C_mul_le _ _) (pgf_degree u)
      rw [natDegree_pow, show (X-1 : ℝ[X]).natDegree = 1 by
        simpa using natDegree_X_sub_C (1:ℝ)]
      omega
    · rw [sq, mul_assoc, derivative_factor]
      simp

theorem unscaled_basis {n : ℕ} (hn : 2 ≤ n) (q : ℝ[X]) :
    (q.natDegree ≤ n ∧ q.eval 1 = 0 ∧ (derivative q).eval 1 = 0) ↔
    ∃! u : W (n-2), q = (X-1)^2 * pgf u := by
  simpa [coord] using coord_space hn (a := 1) one_ne_zero q

theorem scaled_basis {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h) (q : ℝ[X]) :
    (q.natDegree ≤ n ∧ q.eval 1 = 0 ∧ (derivative q).eval 1 = 0) ↔
    ∃! u : W (n-2), q = coord (n:=n) (2*h) u :=
  coord_space hn (by positivity) q

def peak (m : ℕ) : ℝ := (m.choose (m/2) : ℝ)
def epsilon (m : ℕ) (δ : ℝ) := δ / peak m
def direction (m : ℕ) (δ : ℝ) : W m := fun i =>
  epsilon m δ * ((-1 : ℝ)^(m-i.val) * (m.choose i.val : ℝ))

theorem peak_spec (m : ℕ) :
    0 < peak m ∧ IsGreatest (Set.range (fun i : Fin (m+1) => (m.choose i.val : ℝ))) (peak m) := by
  refine ⟨?_, ⟨⟨⟨m/2, by omega⟩, rfl⟩, ?_⟩⟩
  · unfold peak
    exact_mod_cast Nat.choose_pos (show m/2 ≤ m by omega)
  · rintro x ⟨i,rfl⟩
    unfold peak
    change (m.choose i.val : ℝ) ≤ _
    exact_mod_cast Nat.choose_le_middle i.val m

theorem epsilon_pos (m : ℕ) {δ : ℝ} (hd : 0 < δ) : 0 < epsilon m δ :=
  div_pos hd (peak_spec m).1

theorem direction_bound (m : ℕ) {δ : ℝ} (hd : 0 < δ) (i : Fin (m+1)) :
    |direction m δ i| ≤ δ := by
  have a := (peak_spec m).1
  have b : (m.choose i.val : ℝ) ≤ peak m := (peak_spec m).2.2 ⟨i,rfl⟩
  rw [direction, abs_mul, abs_of_pos (epsilon_pos m hd), abs_mul, abs_neg_one_pow,
    one_mul, abs_of_nonneg (by positivity : 0 ≤ (m.choose i.val : ℝ))]
  exact le_trans (mul_le_mul_of_nonneg_left b (epsilon_pos m hd).le)
    (le_of_eq (div_mul_cancel₀ δ a.ne'))

theorem direction_two (δ : ℝ) : direction 0 δ 0 = epsilon 0 δ := by simp [direction]

theorem direction_pgf (m : ℕ) (δ : ℝ) :
    pgf (direction m δ) = C (epsilon m δ) * (X-1)^m := by
  have e := reconstruct _ (degree_power (epsilon m δ) m)
  simpa only [power_coeff, direction] using e

theorem threshold_direction {n : ℕ} (hn : 2 ≤ n) (δ h : ℝ) :
    coord (n:=n) (2*h) (direction (n-2) δ) =
    C (2*h*epsilon (n-2) δ) * (X-1)^n := by
  rw [coord, direction_pgf, map_mul (C : ℝ →+* ℝ[X]) (2*h) (epsilon (n-2) δ), show (X-1 : ℝ[X])^n = (X-1)^2 * (X-1)^(n-2) by
    rw [← pow_add, Nat.add_sub_of_le hn]]
  ring

end J4A
