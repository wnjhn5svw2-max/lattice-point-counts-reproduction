import J4B.Counting
import J4B.Columns

/-! The support estimate uses one point per column, without any one-row hypothesis. -/
noncomputable section
namespace J4B
open MeasureTheory Set
open scoped Classical
variable {a : ℝ} {S : Strip a} {z : ℝ × ℝ}

theorem nonneg_column (hz : z.1 ∈ unitI) {k : ℤ × ℤ} (hk : k ∈ indices S z) :
    0 ≤ k.1 := by
  by_contra h
  have he : (k.1 : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast (show k.1 ≤ -1 by omega)
  have hp : 0 < z.1 + (k.1 : ℝ) := hk.1
  linarith [hz.2]

theorem unique_in_column (hw : thin S) {k k' : ℤ × ℤ} (hk : k ∈ indices S z)
    (hk' : k' ∈ indices S z) (eq : k.1 = k'.1) : k = k' := by
  obtain ⟨hx,ha,hl,hu⟩ := hk
  obtain ⟨_,_,hl',hu'⟩ := hk'
  have h := hw _ hx ha
  simp only [shift, ← eq] at hl hu hl' hu' h
  apply Prod.ext eq
  rcases lt_trichotomy k.2 k'.2 with hlt | he | hgt
  · have b : (k.2 : ℝ) + 1 ≤ (k'.2 : ℝ) := by exact_mod_cast (show k.2 + 1 ≤ k'.2 by omega)
    linarith
  · exact he
  · have b : (k'.2 : ℝ) + 1 ≤ (k.2 : ℝ) := by exact_mod_cast (show k'.2 + 1 ≤ k.2 by omega)
    linarith

theorem column_image (S : Strip a) (hz : z.1 ∈ unitI) :
    (fun k : ℤ × ℤ => k.1.toNat) '' indices S z = ↑(hits S z) := by
  ext i
  rw [Finset.mem_coe, hits, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨x,y⟩,hk,rfl⟩
    have hx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (nonneg_column hz hk)
    have hb : z.1 + (x : ℝ) < a := hk.2.1
    refine ⟨Nat.lt_ceil.mpr ?_, y, ?_⟩
    · change (x.toNat : ℝ) < a
      rw [← Int.cast_natCast, hx]
      linarith [hz.1]
    · change shift ((x.toNat : ℤ),y) z ∈ region S
      rw [hx]
      exact hk
  · rintro ⟨_,y,hy⟩
    exact ⟨(i,y),hy,Int.toNat_natCast i⟩

theorem count_hits (hw : thin S) (hz : z.1 ∈ unitI) :
    count S z = (hits S z).card := by
  have hi : InjOn (fun k : ℤ × ℤ => k.1.toNat) (indices S z) := by
    intro k hk k' hk' eq
    apply unique_in_column hw hk hk'
    exact (Int.toNat_of_nonneg (nonneg_column hz hk)).symm.trans
      ((congrArg (fun n : ℕ => (n : ℤ)) eq).trans (Int.toNat_of_nonneg (nonneg_column hz hk')))
  rw [count, ← ncard_image_of_injOn hi, column_image S hz, ncard_coe_Finset]

theorem hits_subset_columns (S : Strip a) (z : ℝ × ℝ) :
    hits S z ⊆ columns a z.1 := by
  intro i hi
  obtain ⟨hr,k,hk⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hr, by simpa only [shift, Int.cast_natCast] using
    (show 0 < (shift (i,k) z).1 ∧ (shift (i,k) z).1 < a from ⟨hk.1,hk.2.1⟩)⟩

theorem count_columns (hw : thin S) (hz : z.1 ∈ unitI) :
    count S z ≤ (columns a z.1).card := by
  rw [count_hits hw hz]
  exact Finset.card_le_card (hits_subset_columns S z)

theorem count_bound (hw : thin S) (hz : z.1 ∈ unitI) : count S z ≤ ⌈a⌉₊ := by
  rw [count_hits hw hz]
  exact le_trans (Finset.card_filter_le _ _) (Finset.card_range _).le

theorem ae_count_bound (hw : thin S) : ∀ᵐ z ∂μ, count S z ≤ ⌈a⌉₊ :=
  ae_square.mono fun _ hz => count_bound hw hz.1

theorem ae_count_hits (hw : thin S) : ∀ᵐ z ∂μ, count S z = (hits S z).card :=
  ae_square.mono fun _ hz => count_hits hw hz.1

end J4B
