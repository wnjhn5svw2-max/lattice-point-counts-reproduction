import J4D.Kernel

/-! Connection of the fixed coded graph and the common-phase kernel. -/
noncomputable section
namespace J4D
open Finset Set J4B
open scoped Classical

theorem kernel_moment_match {p : ℕ} (c : ℕ) (t h v : ℝ) {j : ℕ} (hj : j < p) :
    (∑ w ∈ J4A.evenWords p, (kernelCount c w t h v : ℝ)^j) /
      (J4A.evenWords p).card =
    (∑ w ∈ J4A.oddWords p, (kernelCount c w t h v : ℝ)^j) /
      (J4A.oddWords p).card := by
  let C := (c:ℝ)*arcR h 0 v
  let A := fun (i : Fin p) (b : Bool) => arcR h (bitStart i b t) v + C/(p:ℝ)
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have eq (w : J4A.Word p) : (∑ i : Fin p, A i (w i)) = (kernelCount c w t h v : ℝ) := by
    simp only [A,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,kernel_count_cast]
    have e : (p:ℝ)*(C/(p:ℝ))=C := by field_simp
    rw [e]
    unfold C
    ring
  have H := J4A.parity_average (fun i : Fin p => i) A j hj
  simpa only [eq] using H

theorem kernel_overlap_factor (k c : ℕ) {h t v : ℝ} (z : ℝ) (ht : 0 ≤ t) (hth : t ≤ h)
    (hpos : 0 < h) (hb : 2*t+h ≤ 1) (hv : v ∈ unitI)
    (e0 : v ≠ 0) (e1 : v ≠ t) (e2 : v ≠ 2*t)
    (e3 : v ≠ h) (e4 : v ≠ t+h) (e5 : v ≠ 2*t+h) :
    (∑ w : J4A.Word (k+2), (-1:ℝ)^(J4A.weight w) * z^(kernelCount c w t h v)) =
      if h < v ∧ v < 2*t then (z-1)^(k+2) * (-1:ℝ)^(k+1) else 0 := by
  rw [kernel_signed_factor,overlap_pointwise k ht hth hpos hb hv e0 e1 e2 e3 e4 e5]
  by_cases H : h < v ∧ v < 2*t
  · rw [if_pos H,if_pos H,no_extra_on_overlap ht hpos hb hv H,mul_zero,pow_zero,one_mul]
  · rw [if_neg H,if_neg H,mul_zero]

theorem kernel_half_pgf_match (k c : ℕ) {t v : ℝ} (z : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hv : v ∈ unitI)
    (e0 : v ≠ 0) (e1 : v ≠ t) (e2 : v ≠ 2*t)
    (e3 : v ≠ 1/2) (e4 : v ≠ t+1/2) (e5 : v ≠ 2*t+1/2) :
    (∑ w ∈ J4A.evenWords (k+2), z^(kernelCount c w t (1/2) v)) =
      ∑ w ∈ J4A.oddWords (k+2), z^(kernelCount c w t (1/2) v) := by
  apply sub_eq_zero.mp
  rw [← J4A.signed_split (fun w : J4A.Word (k+2) => z^(kernelCount c w t (1/2) v))]
  rw [kernel_overlap_factor k c z ht (by linarith) (by norm_num) (by linarith) hv e0 e1 e2 e3 e4 e5]
  rw [if_neg (by rintro ⟨h1,h2⟩; linarith)]

/-- Cell-by-cell identity with the actual lattice point count, including c extra columns. -/
theorem encoded_kernel_count {a d h u v : ℝ} {p K : ℕ} (ha : 0 < a) (hd : 0 ≤ d)
    (hKd : (K:ℝ)*d ≤ 1) (hp : p ≤ ⌈a⌉₊) (words : Fin K → J4A.Word p)
    (s : Fin K) (hh : h ≤ 1) (hu : u ∈ Set.Ioo 0 (a-(⌈a⌉₊:ℝ)+1))
    (hc : u ∈ Set.Icc ((s:ℝ)*d) ((s:ℝ)*d+d)) :
    N (profileDomain a (encodedProfile p K d (wordTable words)) h) (u,v) =
      kernelCount (⌈a⌉₊-p) (words s) (tent ((s:ℝ)*d) d u) h v := by
  apply Nat.cast_inj (R := ℝ).mp
  rw [encoded_cell_count ha hd hKd (wordTable words) s hh hu hc,kernel_count_cast]
  simp_rw [← arcR_ite]
  let f := fun i : ℕ => arcR h (if hi : i < p then
    wordTable words ⟨i,hi⟩ s * tent ((s:ℝ)*d) d u else 0) v
  change ∑ i ∈ Finset.range ⌈a⌉₊, f i = _
  nth_rw 1 [show ⌈a⌉₊ = p+(⌈a⌉₊-p) by omega]
  rw [Finset.sum_range_add]
  have hf : (∑ x ∈ Finset.range (⌈a⌉₊-p), f (p+x)) =
      (↑(⌈a⌉₊-p):ℝ)*arcR h 0 v := by
    calc
      _ = ∑ _x ∈ Finset.range (⌈a⌉₊-p), arcR h 0 v := by
        apply Finset.sum_congr rfl
        intro i _
        simp [f, show ¬ p+i < p by omega]
      _ = _ := by simp
  rw [hf, ← Fin.sum_univ_eq_sum_range]
  have H : (∑ i : Fin p, f i.val) =
      ∑ i : Fin p, arcR h (bitStart i (words s i) (tent ((s:ℝ)*d) d u)) v := by
    apply Finset.sum_congr rfl
    intro i _
    simp [f,i.isLt,wordTable,multiplier,bitStart]
  rw [H]
  ring

end J4D
