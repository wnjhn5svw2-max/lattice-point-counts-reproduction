import J4B.Convex
import J4B.Bridge
import J4B.Pairs

/-! Paper-facing statements about the lattice intersected with actual open sets.
An object is chosen before h. All laws are marginal; there is no common
exceptional set over an uncountable family of heights. -/
noncomputable section
namespace J4B
open MeasureTheory Set
variable {a : ℝ} {r : ℕ}

def N (D : Set (ℝ × ℝ)) (z : ℝ × ℝ) : ℕ := (lattice z ∩ D).ncard

theorem N_region (S : Strip a) : N (region S) = count S :=
  funext fun z => (count_lattice S z).symm

def profileDomain (a : ℝ) (ψ : ℝ → ℝ) (h : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 < a ∧ ψ z.1 < z.2 ∧ z.2 < ψ z.1 + h}

def deformed (P : Set (ℝ × ℝ)) (s h : ℝ) : Set (ℝ × ℝ) :=
  motion s h '' interior P

/-- Allows all normalized compact convex bodies, without demanding a list of vertices. -/
def admissible (a : ℝ) (P : Set (ℝ × ℝ)) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ Prod.fst '' P = Icc 0 a ∧
    ∀ x y z : ℝ, (x,y) ∈ P → (x,z) ∈ P → z-y ≤ 1

def momentCurves (r : ℕ) (D E : ℝ → Set (ℝ × ℝ)) : Prop :=
  ∀ h ∈ Ioo (0:ℝ) 1, ∀ j : ℕ, 1 ≤ j → j ≤ r →
    (∫ z, (N (D h) z : ℝ)^j ∂μ) = ∫ z, (N (E h) z : ℝ)^j ∂μ

def smallLaws (D E : ℝ → Set (ℝ × ℝ)) : Prop :=
  ∀ h ∈ Ioo (0:ℝ) 1, law (N (D h)) = law (N (E h))

/-- Only a representation by continuous edges is needed at a fixed height. -/
def smallSection (a : ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∃ S : Strip a, thin S ∧ D = region S

theorem profile_sections (ha : 0 < a) {ψ : ℝ → ℝ} (hp : polygonalProfile a ψ) :
    ∀ h ∈ Ioc (0:ℝ) 1, smallSection a (profileDomain a ψ h) := by
  obtain ⟨F,hF,e⟩ := polygonal_family ha hp
  exact fun h hh => ⟨band a F hF h, band_thin _ _ _ hh.2, (e h).symm⟩

theorem convex_sections (ha : 0 < a) {P : Set (ℝ × ℝ)} (hp : admissible a P) (s : ℝ) :
    ∀ h ∈ Ioc (0:ℝ) 1, smallSection a (deformed P s h) := by
  obtain ⟨hc,hv,hx,hw⟩ := hp
  obtain ⟨K,hK,_,e⟩ := convex_family ha hc hv hx hw
  exact fun h hh => ⟨vertical K s h,vertical_thin hK s hh.1 hh.2,(e s h hh.1).symm⟩

theorem small_distribution {D : Set (ℝ × ℝ)} (hd : smallSection a D) :
    (∀ z, (lattice z ∩ D).Finite) ∧ Measurable (N D) ∧
    (∀ᵐ z ∂μ, N D z ≤ ⌈a⌉₊) ∧ J4A.IsProb (weights ⌈a⌉₊ (N D)) ∧
    (∀ k : ℕ, ⌈a⌉₊ < k → law (N D) {k} = 0) ∧
    (∀ j : ℕ, J4A.raw (weights ⌈a⌉₊ (N D)) j = ∫ z, (N D z : ℝ)^j ∂μ) := by
  obtain ⟨S,hS,rfl⟩ := hd
  rw [N_region]
  exact ⟨lattice_finite S, count_measurable S, ae_count_bound hS, distribution_prob hS,
    fun _ hk => no_mass_above hS hk, distribution_raw hS⟩

theorem profile_mean (ha : 0 < a) {ψ : ℝ → ℝ} (hp : polygonalProfile a ψ)
    {h : ℝ} (h0 : 0 < h) :
    (∫ z, (N (profileDomain a ψ h) z : ℝ) ∂μ) = a * h := by
  obtain ⟨F,hF,e⟩ := polygonal_family ha hp
  unfold profileDomain
  rw [← e h, N_region]
  exact mean_band ha _ _ h0

theorem convex_mean (ha : 0 < a) {P : Set (ℝ × ℝ)} (hp : admissible a P)
    (s : ℝ) {h : ℝ} (h0 : 0 < h) :
    (∫ z, (N (deformed P s h) z : ℝ) ∂μ) = h * volume.real P := by
  obtain ⟨hc,hv,hx,hw⟩ := hp
  obtain ⟨K,_,eq,e⟩ := convex_family ha hc hv hx hw
  unfold deformed
  rw [← e s h h0, N_region, mean_vertical K s h0, eq]

theorem fixed_height_upper {D E : Set (ℝ × ℝ)} (hd : smallSection a D)
    (he : smallSection a E) (hr : ⌈a⌉₊ ≤ r)
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      (∫ z, (N D z : ℝ)^j ∂μ) = ∫ z, (N E z : ℝ)^j ∂μ) :
    law (N D) = law (N E) := by
  obtain ⟨S,hs,rfl⟩ := hd
  obtain ⟨T,ht,rfl⟩ := he
  simp only [N_region] at hm ⊢
  exact recover_count hs ht hr hm

theorem curves_upper {D E : ℝ → Set (ℝ × ℝ)}
    (hd : ∀ h ∈ Ioc (0:ℝ) 1, smallSection a (D h))
    (he : ∀ h ∈ Ioc (0:ℝ) 1, smallSection a (E h)) (hr : ⌈a⌉₊ ≤ r)
    (hm : momentCurves r D E) : smallLaws D E := by
  intro h hh
  exact fixed_height_upper (hd h ⟨hh.1,hh.2.le⟩) (he h ⟨hh.1,hh.2.le⟩) hr (hm h hh)

theorem order_positive (ha : 0 < a) (hr : ⌈a⌉₊ ≤ r) : 1 ≤ r :=
  le_trans (Nat.ceil_pos.mpr ha) hr

theorem order_width : ⌈a⌉₊ ≤ r ↔ a ≤ (r : ℝ) := Nat.ceil_le

/-- R3 Theorem 1, small-height upper implication only. -/
theorem band_upper (ha : 0 < a) {ψ φ : ℝ → ℝ}
    (hp : polygonalProfile a ψ) (hq : polygonalProfile a φ) (hr : ⌈a⌉₊ ≤ r) :
    momentCurves r (profileDomain a ψ) (profileDomain a φ) →
      smallLaws (profileDomain a ψ) (profileDomain a φ) :=
  curves_upper (profile_sections ha hp) (profile_sections ha hq) hr

/-- R3 Theorem 2, small-height upper implication only. -/
theorem convex_upper (ha : 0 < a) {P Q : Set (ℝ × ℝ)}
    (hp : admissible a P) (hq : admissible a Q) (s s' : ℝ) (hr : ⌈a⌉₊ ≤ r) :
    momentCurves r (deformed P s) (deformed Q s') →
      smallLaws (deformed P s) (deformed Q s') :=
  curves_upper (convex_sections ha hp s) (convex_sections ha hq s') hr

/-- The mean in this fixed-profile case is already specified by the known width. -/
theorem narrow_band (ha : 0 < a) (ha1 : a ≤ 1) {ψ φ : ℝ → ℝ}
    (hp : polygonalProfile a ψ) (hq : polygonalProfile a φ) :
    ∀ h ∈ Ioc (0:ℝ) 1, law (N (profileDomain a ψ h)) = law (N (profileDomain a φ h)) := by
  intro h hh
  have hr : ⌈a⌉₊ ≤ 1 := by simpa using (Nat.ceil_le (a := a) (n := 1)).mpr (by simpa)
  refine fixed_height_upper (profile_sections ha hp h hh) (profile_sections ha hq h hh) hr ?_
  intro j hj hj'
  have e : j = 1 := le_antisymm hj' hj
  simp only [e, pow_one, profile_mean ha hp hh.1, profile_mean ha hq hh.1]

end J4B
