import J4A
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Measurability

/-! One uniform translation for the whole lattice. -/
noncomputable section
namespace J4B
open MeasureTheory Set
open scoped Classical

def unitI : Set ℝ := Ico 0 1
def square : Set (ℝ × ℝ) := unitI ×ˢ unitI
def ν : Measure ℝ := volume.restrict unitI
def μ : Measure (ℝ × ℝ) := ν.prod ν

instance nuProbability : IsProbabilityMeasure ν where
  measure_univ := by simp [ν, unitI, Real.volume_Ico]

instance muProbability : IsProbabilityMeasure μ := by
  unfold μ
  infer_instance

theorem mu_restrict : μ = volume.restrict square := by
  rw [μ, ν, Measure.prod_restrict]
  rfl

structure Strip (a : ℝ) where
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  clo : Continuous lo
  chi : Continuous hi

variable {a : ℝ}

def thin (S : Strip a) : Prop := ∀ x : ℝ, 0 < x → x < a → S.hi x - S.lo x ≤ 1

def region (S : Strip a) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 < a ∧ S.lo z.1 < z.2 ∧ z.2 < S.hi z.1}

def shift (k : ℤ × ℤ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + (k.1 : ℝ), z.2 + (k.2 : ℝ))

def hit (S : Strip a) (i : ℕ) (z : ℝ × ℝ) : Prop :=
  ∃ k : ℤ, shift (i,k) z ∈ region S

def hits (S : Strip a) (z : ℝ × ℝ) :=
  (Finset.range ⌈a⌉₊).filter (fun i => hit S i z)

theorem region_open (S : Strip a) : IsOpen (region S) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (S.clo.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd (S.chi.comp continuous_fst))))

theorem shift_continuous (k : ℤ × ℤ) : Continuous (shift k) :=
  (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)

theorem hit_measurable (S : Strip a) (i : ℕ) : MeasurableSet {z | hit S i z} := by
  simp only [hit, setOf_exists]
  exact MeasurableSet.iUnion fun k =>
    (region_open S).measurableSet.preimage (shift_continuous (i,k)).measurable

end J4B
