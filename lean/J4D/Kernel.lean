import J4D.Phase
import J4A.Matching
import J4A.Difference

/-! R3 signed conditional generating-function kernel. All indicators use one v.
The pointwise overlap is proved for the actual periodic arcs in the non-wrap range. -/
noncomputable section
namespace J4D
open Finset Set J4B
open scoped Classical

def arcBit (h x v : ℝ) : Bool := decide (v ∈ phaseArc x h)
def arcR (h x v : ℝ) : ℝ := J4A.bit (arcBit h x v)

theorem arcR_ite (h x v : ℝ) :
    arcR h x v = if v ∈ phaseArc x h then 1 else 0 := by
  unfold arcR arcBit J4A.bit
  split_ifs <;> simp_all

theorem arcR_nowrap {h x v : ℝ} (hx : x ∈ Set.Ico 0 1) (hb : x+h ≤ 1) (hv : v ∈ unitI) :
    arcR h x v = if x < v ∧ v < x+h then 1 else 0 := by
  have e := phaseArc_nowrap x (by rwa [Int.fract_eq_self.mpr hx])
  rw [Int.fract_eq_self.mpr hx] at e
  have iff : v ∈ phaseArc x h ↔ v ∈ Set.Ioo x (x+h) := by
    rw [← e]
    exact ⟨fun ha => ⟨ha,hv⟩,fun ha => ha.1⟩
  rw [arcR_ite]
  simp only [iff,Set.mem_Ioo]

def bitStart {p : ℕ} (i : Fin p) (b : Bool) (t : ℝ) : ℝ :=
  ((J4A.bit b : ℝ) + if i.val+1 = p then 1 else 0) * t

def kernelCount {p : ℕ} (c : ℕ) (w : J4A.Word p) (t h v : ℝ) : ℕ :=
  c * J4A.bit (arcBit h 0 v) + ∑ i : Fin p, J4A.bit (arcBit h (bitStart i (w i) t) v)

theorem kernel_count_cast {p : ℕ} (c : ℕ) (w : J4A.Word p) (t h v : ℝ) :
    (kernelCount c w t h v : ℝ) =
      (c:ℝ) * arcR h 0 v + ∑ i : Fin p, arcR h (bitStart i (w i) t) v := by
  simp only [kernelCount,arcR,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]

theorem kernel_pow_factor {p : ℕ} (c : ℕ) (t h v z : ℝ) :
    (∑ w : J4A.Word p, (-1:ℝ)^(J4A.weight w) * z^(kernelCount c w t h v)) =
      z^(c * J4A.bit (arcBit h 0 v)) * (z-1)^p *
        ∏ i : Fin p, (arcR h (bitStart i false t) v - arcR h (bitStart i true t) v) := by
  simp only [kernelCount,pow_add, ← Finset.prod_pow_eq_pow_sum]
  calc
    _ = z^(c * J4A.bit (arcBit h 0 v)) *
        ∑ w : J4A.Word p, (-1:ℝ)^(J4A.weight w) *
          ∏ i : Fin p, z^(J4A.bit (arcBit h (bitStart i (w i) t) v)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          ring
    _ = _ := by
      rw [J4A.indicator_factor z (fun i b => arcBit h (bitStart i b t) v)]
      simp only [arcR]
      ring

theorem kernel_last_product (k : ℕ) (t h v : ℝ) :
    (∏ i : Fin (k+2), (arcR h (bitStart i false t) v - arcR h (bitStart i true t) v)) =
      (arcR h 0 v - arcR h t v)^(k+1) * (arcR h t v - arcR h (2*t) v) := by
  rw [Fin.prod_univ_castSucc]
  have e (i : Fin (k+1)) : i.val ≠ k+1 := by exact ne_of_lt i.isLt
  have a (i : Fin (k+1)) : bitStart i.castSucc false t = 0 := by simp [bitStart,J4A.bit,e i]
  have b (i : Fin (k+1)) : bitStart i.castSucc true t = t := by simp [bitStart,J4A.bit,e i]
  simp_rw [a,b]
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have ef : bitStart (Fin.last (k+1)) false t = t := by simp [bitStart,J4A.bit]
  have et : bitStart (Fin.last (k+1)) true t = 2*t := by norm_num [bitStart,J4A.bit]
  rw [ef,et]

theorem kernel_signed_factor (k c : ℕ) (t h v z : ℝ) :
    (∑ w : J4A.Word (k+2), (-1:ℝ)^(J4A.weight w) * z^(kernelCount c w t h v)) =
      z^(c * J4A.bit (arcBit h 0 v)) * (z-1)^(k+2) *
      ((arcR h 0 v - arcR h t v)^(k+1) * (arcR h t v - arcR h (2*t) v)) := by
  rw [kernel_pow_factor,kernel_last_product]

/-- Exact common-phase overlap away from the finite endpoints; no assumption
of independent column hits. This applies at h=1/4 and h=1/2. -/
theorem overlap_pointwise (k : ℕ) {h t v : ℝ} (ht : 0 ≤ t) (hth : t ≤ h)
    (hpos : 0 < h) (hb : 2*t+h ≤ 1) (hv : v ∈ unitI)
    (_e0 : v ≠ 0) (_e1 : v ≠ t) (e2 : v ≠ 2*t)
    (e3 : v ≠ h) (_e4 : v ≠ t+h) (_e5 : v ≠ 2*t+h) :
    (arcR h 0 v - arcR h t v)^(k+1) * (arcR h t v - arcR h (2*t) v) =
      if h < v ∧ v < 2*t then (-1:ℝ)^(k+1) else 0 := by
  rw [arcR_nowrap (by constructor <;> linarith : (0:ℝ) ∈ Set.Ico 0 1) (by linarith) hv,
    arcR_nowrap (by constructor <;> linarith : t ∈ Set.Ico 0 1) (by linarith) hv,
    arcR_nowrap (by constructor <;> linarith : 2*t ∈ Set.Ico 0 1) hb hv]
  simp only [zero_add]
  by_cases D : h < v ∧ v < 2*t
  · have A : ¬ (0 < v ∧ v < h) := by rintro ⟨_,x⟩; linarith [D.1]
    have B : t < v ∧ v < t+h := ⟨by linarith [D.1],by linarith [D.2]⟩
    have C : ¬ (2*t < v ∧ v < 2*t+h) := by rintro ⟨x,_⟩; linarith [D.2]
    simp [A,B,C,D]
  · by_cases A : 0 < v ∧ v < h
    · by_cases B : t < v ∧ v < t+h
      · simp [A,B,D,zero_pow (Nat.succ_ne_zero k)]
      · have C : ¬ (2*t < v ∧ v < 2*t+h) := by
          rintro ⟨x,_⟩
          exact B ⟨by linarith,by linarith [A.2]⟩
        simp [A,B,C,D]
    · by_cases B : t < v ∧ v < t+h
      · have v0 : 0 < v := lt_of_le_of_lt ht B.1
        have vh : h ≤ v := le_of_not_gt (fun q => A ⟨v0,q⟩)
        have vh' : h < v := lt_of_le_of_ne vh e3.symm
        have vt : 2*t ≤ v := le_of_not_gt (fun q => D ⟨vh',q⟩)
        have vt' : 2*t < v := lt_of_le_of_ne vt e2.symm
        have C : 2*t < v ∧ v < 2*t+h := ⟨vt', by linarith [B.2]⟩
        simp [A,B,C,D]
      · simp [A,B,D,zero_pow (Nat.succ_ne_zero k)]

theorem half_overlap_zero (k : ℕ) {t v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (hv : v ∈ unitI) (e0 : v ≠ 0) (e1 : v ≠ t) (e2 : v ≠ 2*t)
    (e3 : v ≠ 1/2) (e4 : v ≠ t+1/2) (e5 : v ≠ 2*t+1/2) :
    (arcR (1/2) 0 v - arcR (1/2) t v)^(k+1) *
      (arcR (1/2) t v - arcR (1/2) (2*t) v) = 0 := by
  rw [overlap_pointwise k ht (by linarith) (by norm_num) (by linarith) hv e0 e1 e2 e3 e4 e5]
  rw [if_neg (by rintro ⟨a,b⟩; linarith)]

/-- On the sole possible overlap extra columns have no hit. -/
theorem no_extra_on_overlap {h t v : ℝ} (_ht : 0 ≤ t) (hpos : 0 < h)
    (hb : 2*t+h ≤ 1) (hv : v ∈ unitI) (hwin : h < v ∧ v < 2*t) :
    J4A.bit (arcBit h 0 v) = 0 := by
  have e : arcR h 0 v = 0 := by
    rw [arcR_nowrap (by constructor <;> linarith : (0:ℝ) ∈ Set.Ico 0 1) (by linarith) hv]
    simp [not_lt.mpr hwin.1.le]
  unfold arcR at e
  exact_mod_cast e

end J4D
