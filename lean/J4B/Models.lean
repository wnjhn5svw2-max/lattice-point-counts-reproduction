import J4B.Base

/-! The domain is open. A closed vertical description is converted to its
topological interior before applying the paper's height and slope map.
No linearity of the two graphs is needed by the counting argument. -/
noncomputable section
namespace J4B
open Set
variable {a : ℝ}

def band (a : ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ) (h : ℝ) : Strip a where
  lo := ψ
  hi := fun x => ψ x + h
  clo := hψ
  chi := hψ.add continuous_const

theorem band_region (a : ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ) (h : ℝ) :
    region (band a ψ hψ h) = {z | 0 < z.1 ∧ z.1 < a ∧ ψ z.1 < z.2 ∧ z.2 < ψ z.1 + h} :=
  rfl

theorem band_thickness (a : ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ) (h x : ℝ) :
    (band a ψ hψ h).hi x - (band a ψ hψ h).lo x = h := by
  simp [band]

theorem band_thin (a : ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ) {h : ℝ} (h1 : h ≤ 1) :
    thin (band a ψ hψ h) := by
  intro x _ _
  rw [band_thickness]
  exact h1

def body (K : Strip a) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ a ∧ K.lo z.1 ≤ z.2 ∧ z.2 ≤ K.hi z.1}

def normalized (K : Strip a) : Prop :=
  ∀ x ∈ Icc 0 a, K.lo x ≤ K.hi x ∧ K.hi x - K.lo x ≤ 1

theorem body_closed (K : Strip a) : IsClosed (body K) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (K.clo.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (K.chi.comp continuous_fst))))

theorem body_projection {K : Strip a} (hK : normalized K) :
    Prod.fst '' body K = Icc 0 a := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp.1,hp.2.1⟩
  · intro hx
    exact ⟨(x,K.lo x), ⟨hx.1,hx.2,le_rfl,(hK x hx).1⟩, rfl⟩

theorem body_convex (K : Strip a) (hl : ConvexOn ℝ (Icc 0 a) K.lo)
    (hu : ConcaveOn ℝ (Icc 0 a) K.hi) : Convex ℝ (body K) := by
  intro p hp q hq b c hb hc hbc
  have p0 : p.1 ∈ Icc 0 a := ⟨hp.1,hp.2.1⟩
  have q0 : q.1 ∈ Icc 0 a := ⟨hq.1,hq.2.1⟩
  have m := hl.1 p0 q0 hb hc hbc
  refine ⟨m.1,m.2,(hl.2 p0 q0 hb hc hbc).trans ?_, le_trans ?_ (hu.2 p0 q0 hb hc hbc)⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hp.2.2.1 hb)
      (mul_le_mul_of_nonneg_left hq.2.2.1 hc)
  · exact add_le_add (mul_le_mul_of_nonneg_left hp.2.2.2 hb)
      (mul_le_mul_of_nonneg_left hq.2.2.2 hc)

theorem interior_body (K : Strip a) : interior (body K) = region K := by
  apply Set.Subset.antisymm
  · rintro ⟨x,y⟩ hp
    obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp isOpen_interior _ hp
    have near (u v : ℝ) (hu : |u - x| < ε) (hv : |v - y| < ε) :
        0 ≤ u ∧ u ≤ a ∧ K.lo u ≤ v ∧ v ≤ K.hi u :=
      (interior_subset (s := body K)) (hs (show (u,v) ∈ Metric.ball (x,y) ε by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt hu hv))
    have e₁ := (near (x-ε/2) y (by rw [abs_lt]; constructor <;> linarith)
      (by simpa using hε)).1
    have e₂ := (near (x+ε/2) y (by rw [abs_lt]; constructor <;> linarith)
      (by simpa using hε)).2.1
    have e₃ := (near x (y-ε/2) (by simpa using hε)
      (by rw [abs_lt]; constructor <;> linarith)).2.2.1
    have e₄ := (near x (y+ε/2) (by simpa using hε)
      (by rw [abs_lt]; constructor <;> linarith)).2.2.2
    change 0 < x ∧ x < a ∧ K.lo x < y ∧ y < K.hi x
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine interior_maximal ?_ (region_open K)
    intro p hp
    exact ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.le⟩

def motion (s h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1, s*z.1 + h*z.2)

def vertical (K : Strip a) (s h : ℝ) : Strip a where
  lo := fun x => s*x + h*K.lo x
  hi := fun x => s*x + h*K.hi x
  clo := (continuous_const.mul continuous_id).add (continuous_const.mul K.clo)
  chi := (continuous_const.mul continuous_id).add (continuous_const.mul K.chi)

theorem region_vertical (K : Strip a) (s : ℝ) {h : ℝ} (h0 : 0 < h) :
    region (vertical K s h) = motion s h '' interior (body K) := by
  rw [interior_body]
  apply Set.Subset.antisymm
  · rintro ⟨x,y⟩ hp
    change 0 < x ∧ x < a ∧ s*x+h*K.lo x < y ∧ y < s*x+h*K.hi x at hp
    refine ⟨(x,(y-s*x)/h), ⟨hp.1,hp.2.1,?_,?_⟩, ?_⟩
    · apply (lt_div_iff₀ h0).2
      change K.lo x * h < y - s*x
      linarith [hp.2.2.1]
    · apply (div_lt_iff₀ h0).2
      change y - s*x < K.hi x * h
      linarith [hp.2.2.2]
    · simp [motion, mul_div_cancel₀ _ h0.ne']
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨hp.1,hp.2.1,
      add_lt_add_left (mul_lt_mul_of_pos_left hp.2.2.1 h0) _,
      add_lt_add_left (mul_lt_mul_of_pos_left hp.2.2.2 h0) _⟩

theorem vertical_thickness (K : Strip a) (s h x : ℝ) :
    (vertical K s h).hi x - (vertical K s h).lo x = h * (K.hi x - K.lo x) := by
  simp [vertical, mul_sub]

theorem vertical_thin {K : Strip a} (hK : normalized K) (s : ℝ) {h : ℝ}
    (h0 : 0 < h) (h1 : h ≤ 1) : thin (vertical K s h) := by
  intro x hx hx'
  rw [vertical_thickness]
  exact (mul_le_mul_of_nonneg_left (hK x ⟨hx.le,hx'.le⟩).2 h0.le).trans
    (by simpa using h1)

end J4B
