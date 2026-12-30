import J4B.Rectangle
import J4B.Threshold

/-! The R3 §5.4 hypothesis concerns entire small-height laws.
Equal means alone do not give it. -/
noncomputable section
namespace J4B
open MeasureTheory Set

theorem endpoint_exclusion :
    (columns 2 0).card = 1 ∧ (columns 2 (1/2)).card = 2 ∧
    (0:ℝ) ∉ phaseArc 0 1 ∧ (1/2:ℝ) ∈ phaseArc 0 1 := by
  have e : columns 2 0 = {1} := by
    ext i
    simp only [columns,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    norm_num
    constructor
    · rintro ⟨hi,h,h'⟩
      have hn : 0 < i := by exact_mod_cast h
      omega
    · intro h
      subst i
      norm_num
  rw [e,Finset.card_singleton]
  have t := integer_width_columns (m:=2) (by decide) (t:=1/2) (by norm_num)
  norm_num only [Nat.cast_ofNat] at t
  rw [t, Finset.card_range]
  refine ⟨rfl,rfl,?_,0,?_⟩
  · intro hv
    obtain ⟨k,hk,hk'⟩ := hv
    have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ) < (k:ℝ) by linarith)
    have hk1 : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
    omega
  · norm_num

def inclined : Strip 2 :=
  ⟨fun x => x,fun x => x + 1/2,continuous_id,continuous_id.add continuous_const⟩

theorem two_rows :
    normalized inclined ∧ thin (vertical inclined 0 1) ∧
    (0,0) ∈ indices (vertical inclined 0 1) (1/4,1/2) ∧
    (1,1) ∈ indices (vertical inclined 0 1) (1/4,1/2) ∧
    inclined.hi 2 - inclined.lo 0 > 1 := by
  have h : normalized inclined := by
    intro x _
    simp only [inclined]
    constructor <;> linarith
  refine ⟨h,vertical_thin h _ zero_lt_one le_rfl,?_,?_,?_⟩ <;>
    norm_num [indices,region,shift,vertical,inclined]

def halfBox : Strip 2 :=
  ⟨fun _ => 0,fun _ => 1/2,continuous_const,continuous_const⟩

theorem effective_height :
    N (deformed (body halfBox) 0 (1/2)) = count (rectangle 2 (1/4)) ∧
    N (deformed (body halfBox) (1/2) (1/2)) = count (slopingBand (1/4)) := by
  have u : ∀ s : ℝ, deformed (body halfBox) s (1/2) = region (vertical halfBox s (1/2)) :=
    fun s => (region_vertical _ _ (by norm_num)).symm
  have e : vertical halfBox 0 (1/2) = rectangle 2 (1/4) := by
    unfold vertical rectangle band halfBox
    congr 1 <;> funext x <;> ring
  have f : vertical halfBox (1/2) (1/2) = slopingBand (1/4) := by
    unfold vertical slopingBand band halfBox
    congr 1 <;> funext x <;> ring
  rw [u,u,e,f,N_region,N_region]
  exact ⟨rfl,rfl⟩

theorem E01_actual :
    weights 2 (N (deformed (body halfBox) 0 (1/2))) = J4A.negA ∧
    weights 2 (N (deformed (body halfBox) (1/2) (1/2))) = J4A.negB ∧
    ¬smallLaws (deformed (body halfBox) 0) (deformed (body halfBox) (1/2)) := by
  rw [effective_height.1,effective_height.2]
  refine ⟨rectangle_quarter,sloping_quarter,fun h => ?_⟩
  have e := h (1/2) (by norm_num)
  rw [effective_height.1,effective_height.2] at e
  exact geometric_negative_control.2.2.2.2 e

end J4B
