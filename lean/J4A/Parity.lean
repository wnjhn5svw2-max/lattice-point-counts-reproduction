import J4A.Imports

/-! Arbitrary coordinate specifications, with bit positions indexed by Fin p. -/
noncomputable section
namespace J4A
open Finset Polynomial

abbrev Word (p : ℕ) := Fin p → Bool
variable {p : ℕ}
def bit (b : Bool) : ℕ := if b then 1 else 0
def weight (w : Word p) : ℕ := ∑ i, bit (w i)
def evenWords (p : ℕ) := univ.filter (fun w : Word p => Even (weight w))
def oddWords (p : ℕ) := univ.filter (fun w : Word p => ¬ Even (weight w))

theorem alternating {R : Type*} [CommRing R] (A : Fin p → Bool → R) :
    (∑ w : Word p, (-1 : R)^(weight w) * ∏ i, A i (w i)) =
      ∏ i, (A i false - A i true) := by
  let B (i : Fin p) (b : Bool) := (-1 : R)^(bit b) * A i b
  have e (i : Fin p) : (∑ b, B i b) = A i false - A i true := by
    simp [Fintype.sum_bool, B, bit]
    ring
  simp_rw [← e]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  simp only [B, prod_mul_distrib, prod_pow_eq_pow_sum, weight]

theorem bit_power {R : Type*} [CommRing R] (z : R) (b : Bool) :
    z^(bit b) = 1 + (z-1)*(bit b : R) := by
  cases b <;> simp [bit]

theorem indicator_factor {R : Type*} [CommRing R] (z : R) (I : Fin p → Bool → Bool) :
    (∑ w : Word p, (-1 : R)^(weight w) * ∏ i, z^(bit (I i (w i)))) =
      (z-1)^p * ∏ i, ((bit (I i false) : R) - bit (I i true)) := by
  rw [alternating (fun i b => z^(bit (I i b)))]
  have e (i : Fin p) : z^(bit (I i false)) - z^(bit (I i true)) =
      (z-1)*((bit (I i false) : R) - bit (I i true)) := by
    rw [bit_power, bit_power]
    ring
  simp_rw [e]
  simp [prod_mul_distrib]

theorem signed_split (f : Word p → ℝ) :
    (∑ w, (-1 : ℝ)^weight w * f w) =
      (∑ w ∈ evenWords p, f w) - ∑ w ∈ oddWords p, f w := by
  rw [evenWords, oddWords, sum_filter, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  by_cases h : Even (weight w)
  · simp [h, h.neg_one_pow]
  · simp [h, (Nat.not_even_iff_odd.mp h).neg_one_pow]

def completions (s : Finset (Fin p)) (a : Word p) (S : Finset (Word p)) :=
  S.filter (fun w => ∀ i ∈ s, w i = a i)
def constraint (s : Finset (Fin p)) (a : Word p) (i : Fin p) (b : Bool) : ℝ :=
  if (i ∈ s → b = a i) then 1 else 0

theorem count_filter (s : Finset (Fin p)) (a : Word p) (S : Finset (Word p)) :
    (∑ w ∈ S, ∏ i, constraint s a i (w i)) = ((completions s a S).card : ℝ) := by
  simp only [constraint, prod_boole, mem_univ, forall_true_left, sum_boole, completions]

theorem count_all (s : Finset (Fin p)) (a : Word p) :
    ((completions s a univ).card : ℝ) = 2^(p-s.card) := by
  rw [← count_filter, ← Fintype.prod_sum (constraint s a)]
  have h (i : Fin p) : (∑ b, constraint s a i b) = if i ∈ sᶜ then 2 else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ s <;> cases e : a i <;> norm_num [constraint, hi, e]
  simp_rw [h]
  rw [prod_ite_mem univ sᶜ (fun _ => (2:ℝ)), univ_inter, prod_const, card_compl, Fintype.card_fin]

theorem free_bit (s : Finset (Fin p)) (hs : s.card < p) : ∃ i, i ∉ s := by
  have h : 0 < sᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨i,hi⟩ := card_pos.mp h
  exact ⟨i,mem_compl.mp hi⟩

theorem completion_counts (s : Finset (Fin p)) (hs : s.card < p) (a : Word p) :
    (completions s a (evenWords p)).card = 2^(p-s.card-1) ∧
    (completions s a (oddWords p)).card = 2^(p-s.card-1) := by
  obtain ⟨i,hi⟩ := free_bit s hs
  have e := alternating (constraint s a)
  rw [prod_eq_zero (mem_univ i) (by simp [constraint, hi]), signed_split,
    count_filter, count_filter] at e
  have t := sum_filter_add_sum_filter_not univ (fun w : Word p => Even (weight w))
      (fun w => ∏ i, constraint s a i (w i))
  rw [count_filter, count_filter, count_filter, count_all] at t
  change ((completions s a (evenWords p)).card : ℝ) + (completions s a (oddWords p)).card = 2^(p-s.card) at t
  rw [show (2:ℝ)^(p-s.card) = 2^(p-s.card-1)*2 by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at t
  constructor
  · have : ((completions s a (evenWords p)).card : ℝ) = 2^(p-s.card-1) := by linarith
    exact_mod_cast this
  · have : ((completions s a (oddWords p)).card : ℝ) = 2^(p-s.card-1) := by linarith
    exact_mod_cast this

theorem parity_sizes (hp : 0 < p) :
    (evenWords p).card = 2^(p-1) ∧ (oddWords p).card = 2^(p-1) := by
  simpa [completions] using completion_counts (p:=p) ∅ (by simpa using hp) (fun _ => false)

def marginal (s : Finset (Fin p)) (a : Word p) (S : Finset (Word p)) : ℝ :=
  ((completions s a S).card : ℝ) / S.card

theorem parity_marginals (s : Finset (Fin p)) (hs : s.card < p) (a : Word p) :
    marginal s a (evenWords p) = 1 / 2^s.card ∧ marginal s a (oddWords p) = 1 / 2^s.card := by
  obtain ⟨u,v⟩ := completion_counts s hs a
  obtain ⟨x,y⟩ := parity_sizes (show 0 < p by omega)
  simp only [marginal, u, v, x, y, Nat.cast_pow, Nat.cast_ofNat, and_self]
  rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, one_mul]
  congr 1
  omega

end J4A
