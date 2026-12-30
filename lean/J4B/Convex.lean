import J4B.ModelsExtra

/-! A compact convex set with interval projection has continuous lower and
upper endpoints, including both ends of the projection. Compactness controls
one side of each limit. Chords to the ends control the opposite side. -/
noncomputable section
namespace J4B
open Set Filter
open scoped Topology
variable {a : ℝ} {P : Set (ℝ × ℝ)} {x : ℝ}

def fibre (P : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := {y | (x,y) ∈ P}

def floorEdge (P : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sInf (fibre P x)

def roofEdge (P : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sSup (fibre P x)

theorem fibre_compact (hc : IsCompact P) (x : ℝ) : IsCompact (fibre P x) := by
  have e : fibre P x = Prod.snd '' (P ∩ {z : ℝ × ℝ | z.1 = x}) := by
    ext y
    constructor
    · intro h
      exact ⟨(x,y),⟨h,rfl⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨h,he⟩,hy⟩
      change u = x at he
      change v = y at hy
      subst u v
      exact h
  rw [e]
  exact (hc.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

theorem fibre_nonempty (hp : Prod.fst '' P = Icc 0 a) (hx : x ∈ Icc 0 a) :
    (fibre P x).Nonempty := by
  rw [← hp] at hx
  obtain ⟨⟨u,v⟩,hu,he⟩ := hx
  change u = x at he
  subst u
  exact ⟨v,hu⟩

theorem fibre_convex (hv : Convex ℝ P) (x : ℝ) : Convex ℝ (fibre P x) := by
  intro y hy z hz r t hr ht hs
  have H := hv (show (x,y) ∈ P from hy) (show (x,z) ∈ P from hz) hr ht hs
  change (r • x + t • x, r • y + t • z) ∈ P at H
  rw [Convex.combo_self hs] at H
  exact H

theorem edge_bounds (hc : IsCompact P) (hp : Prod.fst '' P = Icc 0 a)
    (hx : x ∈ Icc 0 a) :
    IsLeast (fibre P x) (floorEdge P x) ∧ IsGreatest (fibre P x) (roofEdge P x) :=
  ⟨(fibre_compact hc x).isLeast_sInf (fibre_nonempty hp hx),
   (fibre_compact hc x).isGreatest_sSup (fibre_nonempty hp hx)⟩

theorem fibre_iff (hc : IsCompact P) (hv : Convex ℝ P) (hp : Prod.fst '' P = Icc 0 a)
    (x y : ℝ) :
    (x,y) ∈ P ↔ x ∈ Icc 0 a ∧ y ∈ Icc (floorEdge P x) (roofEdge P x) := by
  constructor
  · intro h
    have hx : x ∈ Icc 0 a := hp ▸ (show x ∈ Prod.fst '' P from ⟨(x,y),h,rfl⟩)
    obtain ⟨lo,hi⟩ := edge_bounds hc hp hx
    exact ⟨hx,lo.2 h,hi.2 h⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨lo,hi⟩ := edge_bounds hc hp hx
    exact (fibre_convex hv x).ordConnected.out lo.1 hi.1 hy

theorem edges_convex (hc : IsCompact P) (hv : Convex ℝ P) (hp : Prod.fst '' P = Icc 0 a) :
    ConvexOn ℝ (Icc 0 a) (floorEdge P) ∧ ConcaveOn ℝ (Icc 0 a) (roofEdge P) := by
  refine ⟨⟨convex_Icc _ _,?_⟩,⟨convex_Icc _ _,?_⟩⟩
  · intro x hx y hy b c hb hc' hs
    have ex : (x,floorEdge P x) ∈ P := (edge_bounds hc hp hx).1.1
    have ey : (y,floorEdge P y) ∈ P := (edge_bounds hc hp hy).1.1
    exact ((fibre_iff hc hv hp _ _).mp (hv ex ey hb hc' hs)).2.1
  · intro x hx y hy b c hb hc' hs
    have ex : (x,roofEdge P x) ∈ P := (edge_bounds hc hp hx).2.1
    have ey : (y,roofEdge P y) ∈ P := (edge_bounds hc hp hy).2.1
    exact ((fibre_iff hc hv hp _ _).mp (hv ex ey hb hc' hs)).2.2

theorem chord_below {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc 0 a) f)
    (hx : x ∈ Icc 0 a) {b : ℝ} (hb : f x < b) :
    ∀ᶠ y in 𝓝[Icc 0 a] x, f y < b := by
  have ha : 0 ≤ a := hx.1.trans hx.2
  have left : ∀ᶠ y in 𝓝[Icc 0 a] x, y ≤ x → f y < b := by
    rcases hx.1.eq_or_lt with h|h
    · exact eventually_mem_nhdsWithin.mono fun y hy hyx => by
        rw [hyx.antisymm (h ▸ hy.1)]
        exact hb
    let L : ℝ → ℝ := fun y => (y/x)*f x + (1-y/x)*f 0
    have ch : Continuous L :=
      ((continuous_id.div_const x).mul continuous_const).add
        ((continuous_const.sub (continuous_id.div_const x)).mul continuous_const)
    have hx' : L x < b := by simpa [L,div_self h.ne'] using hb
    have hs : ∀ᶠ y in 𝓝[Icc 0 a] x, L y < b :=
      (ch.continuousAt.tendsto.eventually_lt_const hx').filter_mono nhdsWithin_le_nhds
    refine (hs.and eventually_mem_nhdsWithin).mono ?_
    intro y hy hyx
    have t := hf.2 hx (left_mem_Icc.mpr ha) (div_nonneg hy.2.1 h.le)
      (sub_nonneg.mpr ((div_le_one h).mpr hyx)) (by ring)
    simp only [smul_eq_mul,div_mul_cancel₀ _ h.ne',mul_zero,add_zero] at t
    exact t.trans_lt hy.1
  have right : ∀ᶠ y in 𝓝[Icc 0 a] x, x ≤ y → f y < b := by
    rcases hx.2.eq_or_lt with h|h
    · exact eventually_mem_nhdsWithin.mono fun y hy hxy => by
        rw [← hxy.antisymm (h.symm ▸ hy.2)]
        exact hb
    have hpos := sub_pos.mpr h
    let R : ℝ → ℝ := fun y => ((a-y)/(a-x))*f x + (1-(a-y)/(a-x))*f a
    have ch : Continuous R := by
      have H : Continuous (fun y => (a-y)/(a-x)) :=
        (continuous_const.sub continuous_id).div_const _
      exact (H.mul continuous_const).add ((continuous_const.sub H).mul continuous_const)
    have hx' : R x < b := by simpa [R,div_self hpos.ne'] using hb
    have hs : ∀ᶠ y in 𝓝[Icc 0 a] x, R y < b :=
      (ch.continuousAt.tendsto.eventually_lt_const hx').filter_mono nhdsWithin_le_nhds
    refine (hs.and eventually_mem_nhdsWithin).mono ?_
    intro y hy hxy
    have t := hf.2 hx (right_mem_Icc.mpr ha)
      (div_nonneg (sub_nonneg.mpr hy.2.2) hpos.le)
      (sub_nonneg.mpr ((div_le_one hpos).mpr (sub_le_sub_left hxy _))) (by ring)
    have w : ((a-y)/(a-x))*x + (1-(a-y)/(a-x))*a = y := by
      calc
        _ = a - ((a-y)/(a-x))*(a-x) := by ring
        _ = y := by rw [div_mul_cancel₀ _ hpos.ne']; ring
    simp only [smul_eq_mul, w] at t
    exact t.trans_lt hy.1
  exact (left.and right).mono fun y h => (le_total y x).elim h.1 h.2

theorem floor_continuous (hc : IsCompact P) (hv : Convex ℝ P) (hp : Prod.fst '' P = Icc 0 a) :
    ContinuousOn (floorEdge P) (Icc 0 a) := by
  intro x hx
  refine tendsto_order.mpr ⟨?_,fun _ hb => chord_below (edges_convex hc hv hp).1 hx hb⟩
  intro b hb
  let D := P ∩ {z : ℝ × ℝ | z.2 ≤ b}
  have cl : IsClosed (Prod.fst '' D) :=
    ((hc.inter_right (isClosed_le continuous_snd continuous_const)).image continuous_fst).isClosed
  have ex : x ∈ (Prod.fst '' D)ᶜ := by
    rintro ⟨⟨u,v⟩,⟨h,hb'⟩,he⟩
    change u = x at he
    subst u
    exact (not_le.mpr hb) (((edge_bounds hc hp hx).1.2 h).trans hb')
  have out := (eventually_mem_set.mpr (cl.isOpen_compl.mem_nhds ex)).filter_mono
    (nhdsWithin_le_nhds (s := Icc 0 a))
  refine (out.and eventually_mem_nhdsWithin).mono ?_
  intro y hy
  apply lt_of_not_ge
  intro h
  exact hy.1 ⟨(y,floorEdge P y),⟨(edge_bounds hc hp hy.2).1.1,h⟩,rfl⟩

theorem roof_continuous (hc : IsCompact P) (hv : Convex ℝ P) (hp : Prod.fst '' P = Icc 0 a) :
    ContinuousOn (roofEdge P) (Icc 0 a) := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have ev := chord_below (edges_convex hc hv hp).2.neg hx (b := -b) (neg_lt_neg hb)
    exact ev.mono fun _ h => neg_lt_neg_iff.mp h
  intro b hb
  let D := P ∩ {z : ℝ × ℝ | b ≤ z.2}
  have cl : IsClosed (Prod.fst '' D) :=
    ((hc.inter_right (isClosed_le continuous_const continuous_snd)).image continuous_fst).isClosed
  have ex : x ∈ (Prod.fst '' D)ᶜ := by
    rintro ⟨⟨u,v⟩,⟨h,hb'⟩,he⟩
    change u = x at he
    subst u
    exact (not_le.mpr hb) (le_trans hb' ((edge_bounds hc hp hx).2.2 h))
  have out := (eventually_mem_set.mpr (cl.isOpen_compl.mem_nhds ex)).filter_mono
    (nhdsWithin_le_nhds (s := Icc 0 a))
  refine (out.and eventually_mem_nhdsWithin).mono ?_
  intro y hy
  apply lt_of_not_ge
  intro h
  exact hy.1 ⟨(y,roofEdge P y),⟨(edge_bounds hc hp hy.2).2.1,h⟩,rfl⟩

theorem convex_family (ha : 0 < a) (hc : IsCompact P) (hv : Convex ℝ P)
    (hp : Prod.fst '' P = Icc 0 a)
    (hw : ∀ x y z : ℝ, (x,y) ∈ P → (x,z) ∈ P → z-y ≤ 1) :
    ∃ K : Strip a, normalized K ∧ body K = P ∧ ∀ s h : ℝ, 0 < h →
        region (vertical K s h) = motion s h '' interior P := by
  have hw' : ∀ x ∈ Icc 0 a, floorEdge P x ≤ roofEdge P x ∧ roofEdge P x - floorEdge P x ≤ 1 := by
    intro x hx
    obtain ⟨lo,hi⟩ := edge_bounds hc hp hx
    exact ⟨lo.2 hi.1, hw x _ _ lo.1 hi.1⟩
  obtain ⟨K,hK,H,_,_,h⟩ := section_family ha (floor_continuous hc hv hp)
    (roof_continuous hc hv hp) (fibre_iff hc hv hp) hw'
  exact ⟨K,hK,H,h⟩

end J4B
