import TargetContactJets.Measurements
import TargetContactJets.Common

/-! A measurable probability base of sectors with no integrability or common rate required of the higher derivatives. Varying cutoff geometry need not be chosen measurably. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {V : Type*} {F : Ω → (i : ι) → Frame (d i)}
abbrev ReadingsOn (V : Type*) (F : Ω → (i : ι) → Frame (d i)) :=
  (x : Ω) → (i : ι) → Measurement V (F x i)

def transforms (M : ReadingsOn V F) (x : Ω) : Functions d :=
  fun i => measured (M x i)

def Admissible (μ : Measure Ω) (c : (x : Ω) → (i : ι) → Choice (F x i))
    (M : ReadingsOn V F) := ∀ i, ∀ᵐ x ∂μ, available (c x i) (M x i)

omit [MeasurableSpace Ω] in
theorem single_moment {x : Ω} (M : ReadingsOn V F) (i : ι) (z : d i = 0) :
    transforms M x i 0 =
    (M x i).joint 0 (M x i).χ := by
  haveI : Subsingleton (Index (d i)) := by
    refine ⟨fun u v => funext fun j => ?_⟩
    have h := j.isLt
    omega
  unfold transforms measured reduced TargetPlaneJets.series
  rw [tsum_eq_single (0:Index (d i)) (fun y h => (h (Subsingleton.elim _ _)).elim)]
  unfold term
  apply congrArg ((M x i).joint 0)
  ext p
  simp [wave,dress_apply,amplitude,factor,exponent]

theorem center_from_singletons {M : ReadingsOn V F}
    (h : ∀ i, d i = 0 →
      Integrable (fun x => (M x i).joint 0 (M x i).χ) μ ∧
        (∫ x, (M x i).joint 0 (M x i).χ ∂μ) = 0) :
    Centered μ (transforms M) := by
  intro i z
  simp only [single_moment M i z]
  exact h _ z

end
end TargetContactJets

#print axioms TargetContactJets.ReadingsOn
#print axioms TargetContactJets.transforms
#print axioms TargetContactJets.Admissible
#print axioms TargetContactJets.single_moment
#print axioms TargetContactJets.center_from_singletons
