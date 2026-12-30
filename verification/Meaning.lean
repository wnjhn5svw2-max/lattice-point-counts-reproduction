import B06

/- These are audit consumers. Nothing here is imported by the submitted project. -/
noncomputable section
namespace IA
open MeasureTheory Set
def area : Measure (ℝ × ℝ) :=
  (volume.restrict (Ico (0:ℝ) 1)).prod (volume.restrict (Ico (0:ℝ) 1))

def grid (z : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Set.range (fun k : ℤ × ℤ => (z.1 + (k.1:ℝ), z.2 + (k.2:ℝ)))

def D (a : ℝ) (f : ℝ → ℝ) (h : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < a ∧ f p.1 < p.2 ∧ p.2 < f p.1 + h}

def N (a : ℝ) (f : ℝ → ℝ) (h : ℝ) (z : ℝ × ℝ) :=
  (grid z ∩ D a f h).ncard

def Profile (a : ℝ) (f : ℝ → ℝ) :=
  ContinuousOn f (Ioo 0 a) ∧
  ∃ (k : ℕ) (l r m c : Fin k → ℝ),
    (∀ x ∈ Ioo 0 a, ∃ i, x ∈ Icc (l i) (r i)) ∧
    ∀ i, ∀ x ∈ Ioo 0 a, x ∈ Icc (l i) (r i) → f x = m i * x + c i

variable {a : ℝ} {f g : ℝ → ℝ} {r : ℕ}

theorem finite (ha : 0 < a) (hf : Profile a f) :
    ∀ t z, (grid z ∩ D a f t).Finite := J4C.profile_finite ha hf

def lawAt (a : ℝ) (f : ℝ → ℝ) (h : ℝ) := area.map (N a f h)
def moment (a : ℝ) (f : ℝ → ℝ) (h : ℝ) (j : ℕ) :=
  ∫ z, (N a f h z : ℝ)^j ∂area
def observed (a : ℝ) (r : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∀ h ∈ Ioo (0:ℝ) 1, ∀ j : ℕ, 1 ≤ j → j ≤ r → moment a f h j = moment a g h j
def solves (a : ℝ) (r : ℕ) (S : Set ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, Profile a f → Profile a g → observed a r f g →
    ∀ h ∈ S, lawAt a f h = lawAt a g h

theorem statement (ha : 0 < a) (hr : 1 ≤ r) :
    (solves a r (Ioo 0 1) ↔ a ≤ (r:ℝ)) ∧
    (solves a r (Ioi 0) ↔ a ≤ (r:ℝ)) ∧
    (∀ f g : ℝ → ℝ, Profile a f → Profile a g →
       (∀ h ∈ Ioo (0:ℝ) 1, lawAt a f h = lawAt a g h) →
       ∀ t ∈ Ioi (0:ℝ), lawAt a f t = lawAt a g t) :=
  J4D.fixed_profile_theorem ha hr

theorem minimum (ha : 0 < a) :
    IsLeast {s : ℕ | 1 ≤ s ∧ solves a s (Ioo 0 1)} ⌈a⌉₊ ∧
    IsLeast {s : ℕ | 1 ≤ s ∧ solves a s (Ioi 0)} ⌈a⌉₊ :=
  J4D.minimum_order ha

theorem narrow (ha : 0 < a) (hw : a ≤ 1) : solves a 0 (Ioi 0) :=
  fun f g hf hg _ => (J4D.minimum_order_narrow ha hw).1 f g hf hg

theorem rawWitness (ha : 1 < a) (hr : 1 ≤ r) (low : (r:ℝ) < a) :
    ∃ f g : ℝ → ℝ, Profile a f ∧ Profile a g ∧ observed a r f g ∧
      lawAt a f (1/4) ≠ lawAt a g (1/4) :=
  J4D.general_witness ha hr (Nat.lt_ceil.mpr low)

theorem samePair (ha : 0 < a) (hr : 1 ≤ r) (low : (r:ℝ) < a) :
    ∃ f g : ℝ → ℝ, Profile a f ∧ Profile a g ∧
      (∀ H : ℝ, 0 < H → ∀ j : ℕ, j ≤ r → moment a f H j = moment a g H j) ∧
      lawAt a f (1/2) = lawAt a g (1/2) ∧
      (∀ k : ℕ, (lawAt a f (1/4)).real {k} - (lawAt a g (1/4)).real {k} =
         (-1:ℝ)^(k+1) * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4) * ((r+1).choose k : ℝ)) ∧
      (lawAt a f (1/4)).real {0} < (lawAt a g (1/4)).real {0} ∧
      (∑' k : ℕ, |(lawAt a f (1/4)).real {k} - (lawAt a g (1/4)).real {k}|) / 2 =
         (a-(⌈a⌉₊:ℝ)+1)/16 ∧
      IsGreatest (Set.range fun s : Set ℕ =>
        |(lawAt a f (1/4)).real s - (lawAt a g (1/4)).real s|) ((a-(⌈a⌉₊:ℝ)+1)/16) ∧
      moment a f (1/4) (r+1) - moment a g (1/4) (r+1) =
        (-1:ℝ)^r * (a-(⌈a⌉₊:ℝ)+1) / 2^(r+4) * ((r+1).factorial : ℝ) := by
  obtain ⟨u,v,hu,hv,_,_,mom,_,half,_,⟨_,atoms,zero,tv,events⟩,top⟩ :=
    J4D.sharp_pair ha hr (Nat.lt_ceil.mpr low)
  exact ⟨u,v,hu,hv,mom,half,atoms,zero,tv,events,top⟩

theorem noWitnessAtOrAbove (ha : 0 < a) (hr : 1 ≤ r) (width : a ≤ (r:ℝ)) :
    ¬ J4D.B06Witness a r := by
  rintro ⟨u,v,hf,hg,hm,bad⟩
  exact bad ((statement ha hr).1.mpr width u v hf hg hm (1/4) (by constructor <;> norm_num))

theorem edge :
    solves 2 2 (Ioi 0) ∧ ¬solves (2001/1000) 2 (Ioi 0) ∧
    solves (1999/1000) 2 (Ioi 0) ∧ ¬solves (1001/1000) 1 (Ioo 0 1) := by
  rw [(statement (a:=2) (r:=2) (by norm_num) (by decide)).2.1,
      (statement (a:=2001/1000) (r:=2) (by norm_num) (by decide)).2.1,
      (statement (a:=1999/1000) (r:=2) (by norm_num) (by decide)).2.1,
      (statement (a:=1001/1000) (r:=1) (by norm_num) (by decide)).1]
  norm_num
#print axioms IA.finite
#print axioms IA.statement
#print axioms IA.minimum
#print axioms IA.narrow
#print axioms IA.rawWitness
#print axioms IA.samePair
#print axioms IA.noWitnessAtOrAbove
#print axioms IA.edge
end IA
