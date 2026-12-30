import J4C
import J4B.Formula
import J4A.Matching

/-! B06: fixed continuous tents on the original horizontal coordinate.
No random phases or independent vertical coordinates are introduced here. -/
noncomputable section
namespace J4D
open Set Finset J4B
open scoped Classical

def hinge (l x : ℝ) : ℝ := max 0 (x-l)

def tent (l d x : ℝ) : ℝ :=
  (hinge l x - 2 * hinge (l+d/2) x + hinge (l+d) x) / (2*d)

theorem hinge_continuous (l : ℝ) : Continuous (hinge l) :=
  continuous_const.max (continuous_id.sub continuous_const)

theorem tent_continuous (l d : ℝ) : Continuous (tent l d) := by
  unfold tent
  exact (((hinge_continuous l).sub (continuous_const.mul (hinge_continuous _))).add
    (hinge_continuous _)).div_const _

theorem tent_left {l d x : ℝ} (hd : 0 ≤ d) (hx : x ≤ l) : tent l d x = 0 := by
  unfold tent hinge
  rw [max_eq_left (by linarith : x-l ≤ 0),
    max_eq_left (by linarith : x-(l+d/2) ≤ 0),
    max_eq_left (by linarith : x-(l+d) ≤ 0)]
  ring

theorem tent_right {l d x : ℝ} (hd : 0 ≤ d) (hx : l+d ≤ x) : tent l d x = 0 := by
  unfold tent hinge
  rw [max_eq_right (by linarith : 0 ≤ x-l),
    max_eq_right (by linarith : 0 ≤ x-(l+d/2)),
    max_eq_right (by linarith : 0 ≤ x-(l+d))]
  have e : x-l-2*(x-(l+d/2))+(x-(l+d))=0 := by ring
  rw [e, zero_div]

theorem tent_rising {l d x : ℝ} (hd : 0 ≤ d) (hx : l ≤ x) (hx' : x ≤ l+d/2) :
    tent l d x = (x-l)/(2*d) := by
  unfold tent hinge
  rw [max_eq_right (by linarith : 0 ≤ x-l),
    max_eq_left (by linarith : x-(l+d/2) ≤ 0),
    max_eq_left (by linarith : x-(l+d) ≤ 0)]
  ring

theorem tent_falling {l d x : ℝ} (hd : 0 ≤ d) (hx : l+d/2 ≤ x) (hx' : x ≤ l+d) :
    tent l d x = (l+d-x)/(2*d) := by
  unfold tent hinge
  rw [max_eq_right (by linarith : 0 ≤ x-l),
    max_eq_right (by linarith : 0 ≤ x-(l+d/2)),
    max_eq_left (by linarith : x-(l+d) ≤ 0)]
  congr 1
  ring

theorem tent_peak {l d : ℝ} (hd : 0 < d) : tent l d (l+d/2) = 1/4 := by
  rw [tent_rising hd.le (by linarith) le_rfl]
  field_simp
  ring

theorem tent_bounds {l d x : ℝ} (hd : 0 < d) : 0 ≤ tent l d x ∧ tent l d x ≤ 1/4 := by
  by_cases h0 : x ≤ l
  · rw [tent_left hd.le h0]; norm_num
  by_cases h1 : l+d ≤ x
  · rw [tent_right hd.le h1]; norm_num
  by_cases hm : x ≤ l+d/2
  · rw [tent_rising hd.le (le_of_not_ge h0) hm]
    constructor
    · apply div_nonneg (by linarith) (by positivity)
    · rw [div_le_iff₀ (by positivity : 0 < 2*d)]; linarith
  · rw [tent_falling hd.le (le_of_not_ge hm) (le_of_not_ge h1)]
    constructor
    · apply div_nonneg (by linarith) (by positivity)
    · rw [div_le_iff₀ (by positivity : 0 < 2*d)]; linarith

theorem pl_affine (a m c : ℝ) : polygonalProfile a (fun x => m*x+c) := by
  refine ⟨((continuous_const.mul continuous_id).add continuous_const).continuousOn,
    1, fun _ => 0, fun _ => a, fun _ => m, fun _ => c, ?_, ?_⟩
  · intro x hx; exact ⟨0, hx.1.le, hx.2.le⟩
  · intros; rfl

theorem pl_hinge (a l : ℝ) : polygonalProfile a (hinge l) := by
  refine ⟨(hinge_continuous l).continuousOn, 2,
    fun i => if i = 0 then min 0 l else l,
    fun i => if i = 0 then l else max a l,
    fun i => if i = 0 then 0 else 1,
    fun i => if i = 0 then 0 else -l, ?_, ?_⟩
  · intro x hx
    by_cases h : x ≤ l
    · exact ⟨0, by simp; exact ⟨Or.inl hx.1.le, h⟩⟩
    · refine ⟨1, ?_⟩
      simp only [show (1 : Fin 2) ≠ 0 by decide, if_false, Set.mem_Icc]
      exact ⟨(le_of_not_ge h), hx.2.le.trans (le_max_left _ _)⟩
  · intro i x _ hx
    by_cases hi : i = 0
    · simp only [hi, if_true, Set.mem_Icc] at hx ⊢
      rw [hinge, max_eq_left (by linarith [hx.2])]
      ring
    · simp only [hi, if_false, Set.mem_Icc] at hx ⊢
      rw [hinge, max_eq_right (by linarith [hx.1])]
      ring

theorem pl_scale {a : ℝ} {f : ℝ → ℝ} (hf : polygonalProfile a f) (c : ℝ) :
    polygonalProfile a (fun x => c * f x) := by
  obtain ⟨hc,n,l,r,m,b,hcov,hlin⟩ := hf
  refine ⟨continuousOn_const.mul hc,n,l,r,fun i => c*m i,fun i => c*b i,hcov,?_⟩
  intro i x hx hi
  dsimp only
  rw [hlin i x hx hi]
  ring

theorem pl_add {a : ℝ} {f g : ℝ → ℝ} (hf : polygonalProfile a f)
    (hg : polygonalProfile a g) : polygonalProfile a (fun x => f x + g x) := by
  obtain ⟨hc,n,l,r,m,b,hcov,hlin⟩ := hf
  obtain ⟨hd,N,L,R,M,B,hCov,hLin⟩ := hg
  let e : Fin (n*N) ≃ Fin n × Fin N := finProdFinEquiv.symm
  refine ⟨hc.add hd,n*N,fun k => max (l (e k).1) (L (e k).2),
    fun k => min (r (e k).1) (R (e k).2),
    fun k => m (e k).1+M (e k).2,fun k => b (e k).1+B (e k).2,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hcov x hx
    obtain ⟨j,hj⟩ := hCov x hx
    refine ⟨e.symm (i,j),?_⟩
    simp only [Equiv.apply_symm_apply, Set.mem_Icc, max_le_iff, le_min_iff]
    exact ⟨⟨hi.1,hj.1⟩,⟨hi.2,hj.2⟩⟩
  · intro k x hx h
    simp only [Set.mem_Icc, max_le_iff, le_min_iff] at h
    dsimp only
    rw [hlin _ _ hx ⟨h.1.1,h.2.1⟩,hLin _ _ hx ⟨h.1.2,h.2.2⟩]
    ring

theorem pl_sum {ι : Type*} {a : ℝ} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, polygonalProfile a (f i)) :
    polygonalProfile a (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using pl_affine a 0 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact pl_add (h i (mem_insert_self _ _)) (ih (fun k hk => h k (mem_insert_of_mem hk)))

theorem pl_tent (a l d : ℝ) : polygonalProfile a (tent l d) := by
  have h1 := pl_hinge a l
  have h2 := pl_scale (pl_hinge a (l+d/2)) (-2)
  have h3 := pl_hinge a (l+d)
  have H := pl_scale (pl_add (pl_add h1 h2) h3) ((2*d)⁻¹)
  convert H using 1
  funext x
  unfold tent
  rw [div_eq_mul_inv]
  ring

/-- Cell length. The horizontal tail is not rescaled. -/
def cellWidth (a : ℝ) (K : ℕ) : ℝ := (a - (⌈a⌉₊ : ℝ) + 1) / K

def encodedProfile (p K : ℕ) (d : ℝ) (A : Fin p → Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin p, ∑ s : Fin K, A i s * tent ((i : ℝ) + (s : ℝ)*d) d x

theorem encoded_polygonal (a : ℝ) (p K : ℕ) (d : ℝ) (A : Fin p → Fin K → ℝ) :
    polygonalProfile a (encodedProfile p K d A) := by
  unfold encodedProfile
  apply pl_sum
  intro i _
  apply pl_sum
  intro s _
  exact pl_scale (pl_tent a _ _) _

theorem encoded_continuous (p K : ℕ) (d : ℝ) (A : Fin p → Fin K → ℝ) :
    Continuous (encodedProfile p K d A) := by
  unfold encodedProfile
  exact continuous_finset_sum _ (fun i _ =>
    continuous_finset_sum _ (fun s _ => continuous_const.mul (tent_continuous _ _)))

theorem cellWidth_pos {a : ℝ} {K : ℕ} (ha : 0 < a) (hK : 0 < K) :
    0 < cellWidth a K := by
  unfold cellWidth
  exact div_pos (last_phase_bounds ha).1 (by exact_mod_cast hK)

theorem cellWidth_mul {a : ℝ} {K : ℕ} (hK : 0 < K) :
    (K : ℝ) * cellWidth a K = a - (⌈a⌉₊ : ℝ) + 1 := by
  unfold cellWidth
  field_simp

theorem cellWidth_le {a : ℝ} {K : ℕ} (ha : 0 < a) (hK : 0 < K) :
    (K : ℝ) * cellWidth a K ≤ 1 := by
  rw [cellWidth_mul hK]
  exact (last_phase_bounds ha).2

theorem cell_end_le {K : ℕ} {d : ℝ} (hd : 0 ≤ d) (hKd : (K:ℝ)*d ≤ 1)
    (s : Fin K) : (s:ℝ)*d+d ≤ 1 := by
  have hs : (s:ℝ)+1 ≤ (K:ℝ) := by exact_mod_cast s.isLt
  nlinarith [mul_le_mul_of_nonneg_right hs hd]

theorem tent_other_column {p K j : ℕ} {d u : ℝ} (hd : 0 ≤ d)
    (hKd : (K:ℝ)*d ≤ 1) (hu : u ∈ Set.Icc 0 1) (i : Fin p) (s : Fin K)
    (hij : (i:ℕ) ≠ j) :
    tent ((i:ℝ)+(s:ℝ)*d) d ((j:ℝ)+u) = 0 := by
  rcases lt_or_gt_of_ne hij with h|h
  · apply tent_right hd
    have hi : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
    linarith [cell_end_le hd hKd s, hu.1]
  · apply tent_left hd
    have hi : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast h
    have hs : 0 ≤ (s:ℝ)*d := by positivity
    linarith [hu.2]

theorem tent_other_cell {K : ℕ} {d x u : ℝ} (hd : 0 ≤ d)
    (s t : Fin K) (hst : s ≠ t) (hu : u ∈ Set.Icc ((t:ℝ)*d) ((t:ℝ)*d+d)) :
    tent (x+(s:ℝ)*d) d (x+u) = 0 := by
  have hst' : (s:ℕ) ≠ (t:ℕ) := fun e => hst (Fin.ext e)
  rcases lt_or_gt_of_ne hst' with h|h
  · apply tent_right hd
    have hs : (s:ℝ)+1 ≤ (t:ℝ) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hs hd, hu.1]
  · apply tent_left hd
    have hs : (t:ℝ)+1 ≤ (s:ℝ) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hs hd, hu.2]

theorem tent_translate (x l d u : ℝ) : tent (x+l) d (x+u) = tent l d u := by
  unfold tent hinge
  rw [show x+u-(x+l)=u-l by ring,
    show x+u-(x+l+d/2)=u-(l+d/2) by ring,
    show x+u-(x+l+d)=u-(l+d) by ring]

theorem encoded_at_cell {p K : ℕ} {d u : ℝ} (hd : 0 ≤ d)
    (hKd : (K:ℝ)*d ≤ 1) (A : Fin p → Fin K → ℝ) (j : Fin p) (t : Fin K)
    (hu : u ∈ Set.Icc ((t:ℝ)*d) ((t:ℝ)*d+d)) :
    encodedProfile p K d A ((j:ℝ)+u) = A j t * tent ((t:ℝ)*d) d u := by
  have hu' : u ∈ Set.Icc 0 1 := ⟨(by positivity : (0:ℝ) ≤ (t:ℝ)*d).trans hu.1,
    hu.2.trans (cell_end_le hd hKd t)⟩
  unfold encodedProfile
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single t]
    · rw [tent_translate]
    · intro s _ hs
      rw [tent_other_cell hd s t hs hu, mul_zero]
    · simp
  · intro i _ hi
    have hij : (i:ℕ) ≠ (j:ℕ) := fun e => hi (Fin.ext e)
    apply Finset.sum_eq_zero
    intro s _
    rw [tent_other_column hd hKd hu' i s hij, mul_zero]
  · simp

theorem encoded_extra {p K j : ℕ} {d u : ℝ} (hd : 0 ≤ d)
    (hKd : (K:ℝ)*d ≤ 1) (A : Fin p → Fin K → ℝ) (hj : p ≤ j)
    (hu : u ∈ Set.Icc 0 1) :
    encodedProfile p K d A ((j:ℝ)+u) = 0 := by
  unfold encodedProfile
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro s _
  rw [tent_other_column hd hKd hu i s (by omega),mul_zero]

theorem encoded_tail {p K j : ℕ} {d u : ℝ} (hd : 0 ≤ d)
    (hKd : (K:ℝ)*d ≤ 1) (A : Fin p → Fin K → ℝ)
    (hu : u ∈ Set.Icc ((K:ℝ)*d) 1) :
    encodedProfile p K d A ((j:ℝ)+u) = 0 := by
  have hu' : u ∈ Set.Icc 0 1 := ⟨(by positivity : (0:ℝ) ≤ (K:ℝ)*d).trans hu.1,hu.2⟩
  unfold encodedProfile
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro s _
  by_cases hi : (i:ℕ) = j
  · have h : (i:ℝ) = (j:ℝ) := by exact_mod_cast hi
    rw [h, tent_translate, tent_right hd, mul_zero]
    have hs : (s:ℝ)+1 ≤ (K:ℝ) := by exact_mod_cast s.isLt
    nlinarith [mul_le_mul_of_nonneg_right hs hd, hu.1]
  · rw [tent_other_column hd hKd hu' i s hi,mul_zero]

theorem encoded_zero_at_integer {p K j : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hKd : (K:ℝ)*d ≤ 1) (A : Fin p → Fin K → ℝ) :
    encodedProfile p K d A (j:ℝ) = 0 := by
  rw [← add_zero (j:ℝ)]
  unfold encodedProfile
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro s _
  by_cases hi : (i:ℕ) = j
  · have h : (i:ℝ) = (j:ℝ) := by exact_mod_cast hi
    rw [h, tent_translate, tent_left hd (by positivity), mul_zero]
  · rw [tent_other_column hd hKd (by constructor <;> norm_num : (0:ℝ) ∈ Set.Icc 0 1) i s hi,mul_zero]

/-- Concrete R3 coefficients; one common tent value for all encoded columns. -/
def multiplier {p : ℕ} (w : J4A.Word p) (i : Fin p) : ℝ :=
  (J4A.bit (w i) : ℝ) + if i.val+1 = p then 1 else 0

def wordTable {p K : ℕ} (words : Fin K → J4A.Word p) : Fin p → Fin K → ℝ :=
  fun i s => multiplier (words s) i

theorem integer_width_b {n : ℕ} :
    (n:ℝ) - (⌈(n:ℝ)⌉₊ : ℝ) + 1 = 1 := by simp

end J4D
