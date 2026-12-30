import J4B

/-! R3, fixed profiles. Count each open column at arbitrary height, then
add its integer part. Only coincidences at the lower edge need exclusion. -/
noncomputable section
namespace J4C
open J4B MeasureTheory Set

def columnRows (y v h : ℝ) : Finset ℤ :=
  Finset.Ioo ⌊y-v⌋ ⌈y+h-v⌉

theorem columnRows_mem (y v h : ℝ) (q : ℤ) :
    q ∈ columnRows y v h ↔ y < v + q ∧ v + q < y + h := by
  rw [columnRows, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil]
  constructor
  · rintro ⟨a,b⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    constructor <;> linarith

theorem columnRows_add (y v : ℝ) (l : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hn : ∀ q : ℤ, v + q ≠ y) :
    (columnRows y v ((l:ℝ)+h)).card = l + (columnRows y v h).card := by
  have hlo : (⌊y-v⌋ : ℝ) < y-v := by
    refine lt_of_le_of_ne (Int.floor_le _) ?_
    intro he
    apply hn ⌊y-v⌋
    linarith
  have hpos : ⌊y-v⌋ < ⌈y+h-v⌉ := Int.lt_ceil.mpr (by linarith)
  rw [columnRows, columnRows, Int.card_Ioo, Int.card_Ioo,
    show y + ((l:ℝ)+h) - v = y + h - v + l by ring, Int.ceil_add_natCast]
  omega

def fibreRows (F : ℝ → ℝ) (h : ℝ) (z : ℝ × ℝ) (i : ℕ) : Finset (ℤ × ℤ) :=
  (columnRows (F (z.1+i)) z.2 h).image fun q => ((i:ℤ),q)

theorem indices_columns (a : ℝ) (F : ℝ → ℝ) (hc : Continuous F)
    (h : ℝ) {z : ℝ × ℝ} (hz : z.1 ∈ unitI) :
    indices (band a F hc h) z = ↑((columns a z.1).biUnion (fibreRows F h z)) := by
  ext ⟨i,q⟩
  simp only [indices, band_region, mem_setOf_eq, shift, Finset.mem_coe, Finset.mem_biUnion,
    fibreRows, Finset.mem_image, columnRows_mem, Prod.mk.injEq]
  constructor
  · rintro ⟨hp,ha,hl,hu⟩
    obtain ⟨j,hj,rfl⟩ := (columns_integer_index a hz i).mp ⟨hp,ha⟩
    rw [Int.cast_natCast] at hl hu
    exact ⟨j,hj,q,⟨hl,hu⟩,rfl,rfl⟩
  · rintro ⟨j,hj,t,⟨hl,hu⟩,rfl,rfl⟩
    have hx := (Finset.mem_filter.mp hj).2
    rw [Int.cast_natCast]
    exact ⟨hx.1,hx.2,hl,hu⟩

theorem count_columns_sum (a : ℝ) (F : ℝ → ℝ) (hc : Continuous F)
    (h : ℝ) {z : ℝ × ℝ} (hz : z.1 ∈ unitI) :
    count (band a F hc h) z =
      ∑ i ∈ columns a z.1, (columnRows (F (z.1+i)) z.2 h).card := by
  have hd : (↑(columns a z.1) : Set ℕ).PairwiseDisjoint (fibreRows F h z) := by
    intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨r,_,he⟩ := Finset.mem_image.mp hk'
    exact hn (Int.ofNat_inj.mp (Prod.mk.inj he).1.symm)
  rw [count, indices_columns a F hc h hz, ncard_coe_Finset, Finset.card_biUnion hd]
  refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ ?_
  exact fun _ _ he => (Prod.mk.inj he).2

theorem band_zero (a : ℝ) (F : ℝ → ℝ) (hc : Continuous F) :
    count (band a F hc 0) = fun _ => 0 := by
  funext z
  have e : indices (band a F hc 0) z = ∅ := by
    apply Set.eq_empty_of_forall_not_mem
    intro k hk
    have hu : (shift k z).2 < F (shift k z).1 + 0 := hk.2.2.2
    rw [add_zero] at hu
    exact (not_lt_of_ge hu.le) hk.2.2.1
  rw [count, e, ncard_empty]

theorem band_add (a : ℝ) (F : ℝ → ℝ) (hc : Continuous F) (l : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ∀ᵐ z ∂μ, count (band a F hc ((l:ℝ)+h)) z =
      l * (columns a z.1).card + count (band a F hc h) z := by
  have havoid : ∀ᵐ z ∂μ, ∀ k : ℤ × ℤ, (shift k z).2 ≠ F (shift k z).1 :=
    ae_all_iff.mpr (ae_avoid_shifted_graph hc.measurable)
  filter_upwards [ae_square, havoid] with z hz hn
  rw [count_columns_sum a F hc _ hz.1, count_columns_sum a F hc h hz.1]
  have he : ∀ i : ℕ, (columnRows (F (z.1+i)) z.2 ((l:ℝ)+h)).card =
      l + (columnRows (F (z.1+i)) z.2 h).card := by
    intro i
    apply columnRows_add _ _ _ hh
    intro q
    simpa only [shift, Int.cast_natCast] using hn (i,q)
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm l]

theorem band_integer (a : ℝ) (F : ℝ → ℝ) (hc : Continuous F) (l : ℕ) :
    ∀ᵐ z ∂μ, count (band a F hc (l:ℝ)) z = l * (columns a z.1).card := by
  simpa only [add_zero, band_zero] using band_add a F hc l (le_refl (0:ℝ))

end J4C
