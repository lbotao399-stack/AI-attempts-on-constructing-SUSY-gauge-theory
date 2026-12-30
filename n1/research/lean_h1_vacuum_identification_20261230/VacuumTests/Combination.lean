import VacuumTests.Column
import D4Bridge.LabelSums
import XuGap.SliceReading

/-! All combinations use the original finitely supported source and the original labelValue. The coefficient appears in the linear slot of the inner product. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

open NativeSchwartz

variable (Z : ContinuumSector J Λ ι)

def state : (ι →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ (column Z)

def smear (f : SpaceTest) : (ι →₀ ℂ) →ₗ[ℂ] Module.End ℂ J.resolution.smooth :=
  Finsupp.linearCombination ℂ fun i => (Z.fields.smear i f).act

theorem state_pair (x : H) (c : ι →₀ ℂ) :
    ⟪x,state Z c⟫_ℂ = labelValue Z (J.buffered x) Z.fields.vacuum c := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,inner_zero_right]
  | add a b h k => rw [map_add,map_add,inner_add_right,h,k]
  | single i z =>
    simp only [state,labelValue,Finsupp.linearCombination_single,inner_smul_right,
      column_element,smul_eq_mul]

theorem vacuum_approx (x : J.resolution.smooth) (c : ι →₀ ℂ) :
    Tendsto (fun n : ℕ => ⟪J.read (undoBuffer n) x,state Z c⟫_ℂ) atTop
      (𝓝 (labelValue Z x Z.fields.vacuum c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b h k =>
    simp only [map_add,inner_add_right]
    exact h.add k
  | single i z =>
    simp only [state,labelValue,Finsupp.linearCombination_single,inner_smul_right,smul_eq_mul]
    exact (column_approx Z i x).const_mul z

theorem vacuum_iff (c : ι →₀ ℂ) :
    state Z c = 0 ↔ ∀ a, labelValue Z a Z.fields.vacuum c = 0 := by
  constructor
  · intro h a
    apply tendsto_nhds_unique (vacuum_approx Z a c)
    simp [h]
  intro h
  exact ext_inner_left ℂ fun x => by rw [state_pair,h,inner_zero_right]

theorem smear_local {f : SpaceTest} (hf : HasCompactSupport ⇑f) (c : ι →₀ ℂ) :
    smear Z f c ∈ polynomials Z.fields := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b h k => rw [map_add]; exact Submodule.add_mem _ h k
  | single i z =>
    rw [smear,Finsupp.linearCombination_single]
    exact Submodule.smul_mem _ z (smear_polynomial Z i hf)

#print axioms XuGap.VacuumTests.state
#print axioms XuGap.VacuumTests.smear
#print axioms XuGap.VacuumTests.state_pair
#print axioms XuGap.VacuumTests.vacuum_approx
#print axioms XuGap.VacuumTests.vacuum_iff
#print axioms XuGap.VacuumTests.smear_local

end XuGap.VacuumTests
