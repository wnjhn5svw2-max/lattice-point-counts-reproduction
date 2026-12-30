import J4A.Parity

/-! The bit, or a constant, feeding each column may be repeated. All other
parameters are fixed. This module asserts no independence between columns. -/
noncomputable section
namespace J4A
open Finset
variable {p : ℕ}
def flipAt (i : Fin p) (w : Word p) := Function.update w i (!(w i))

theorem flip_twice (i : Fin p) (w : Word p) : flipAt i (flipAt i w) = w := by
  simp [flipAt]

theorem flip_sign (i : Fin p) (w : Word p) :
    (-1 : ℝ)^weight (flipAt i w) = -((-1 : ℝ)^weight w) := by
  let f (u : Word p) (j : Fin p) := (-1 : ℝ)^(bit (u j))
  have e (u : Word p) : (-1 : ℝ)^weight u =
      f u i * ∏ j ∈ univ.erase i, f u j := by
    rw [mul_prod_erase _ _ (mem_univ i)]
    simp only [f, prod_pow_eq_pow_sum, weight]
  have r : (∏ j ∈ univ.erase i, f (flipAt i w) j) = ∏ j ∈ univ.erase i, f w j := by
    apply prod_congr rfl
    intro j hj
    simp [f,flipAt,Function.update_of_ne (mem_erase.mp hj).1]
  have s : f (flipAt i w) i = -f w i := by
    simp only [f,flipAt,Function.update_self]
    cases w i <;> simp [bit]
  rw [e, e w, r, s, neg_mul]

theorem cancel_free (i : Fin p) (f : Word p → ℝ) (h : ∀ w, f (flipAt i w) = f w) :
    ∑ w, (-1 : ℝ)^weight w * f w = 0 := by
  let e : Word p ≃ Word p := ⟨flipAt i,flipAt i,flip_twice i,flip_twice i⟩
  let g (w : Word p) := (-1 : ℝ)^weight w * f w
  have a : (∑ w, g w) = ∑ w, -g w := by
    apply Fintype.sum_equiv e
    intro w
    change g w = -g (flipAt i w)
    simp only [g,flip_sign,h,neg_mul,neg_neg]
  rw [sum_neg_distrib] at a
  change ∑ w, g w = 0
  linarith

theorem parity_power_sums {ι : Type*} [Fintype ι] (idx : ι → Fin p) (A : ι → Bool → ℝ)
    (j : ℕ) (hj : j < p) :
    (∑ w ∈ evenWords p, (∑ k, A k (w (idx k)))^j) =
    (∑ w ∈ oddWords p, (∑ k, A k (w (idx k)))^j) := by
  classical
  apply sub_eq_zero.mp
  rw [← signed_split (fun w : Word p => (∑ k, A k (w (idx k)))^j)]
  simp only [Fintype.sum_pow, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro t _
  let used := univ.image (fun r : Fin j => idx (t r))
  have hc : used.card < p := by
    have h : used.card ≤ (univ : Finset (Fin j)).card := card_image_le
    simpa using lt_of_le_of_lt h (by simpa using hj)
  obtain ⟨i,hi⟩ := free_bit used hc
  apply cancel_free i (fun w : Word p => ∏ r, A (t r) (w (idx (t r))))
  intro w
  apply prod_congr rfl
  intro r _
  have he : idx (t r) ≠ i := fun e => hi (mem_image.mpr ⟨r,mem_univ _,e⟩)
  simp [flipAt,Function.update_of_ne he]

theorem parity_average {ι : Type*} [Fintype ι] (idx : ι → Fin p) (A : ι → Bool → ℝ)
    (j : ℕ) (hj : j < p) :
    (∑ w ∈ evenWords p, (∑ k, A k (w (idx k)))^j) / (evenWords p).card =
    (∑ w ∈ oddWords p, (∑ k, A k (w (idx k)))^j) / (oddWords p).card := by
  obtain ⟨e,o⟩ := parity_sizes (p:=p) (by omega)
  rw [e,o,parity_power_sums idx A j hj]
end J4A
