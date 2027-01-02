import ExactContacts.FaceFamily
import ExactContacts.ThinSignal

/-!
# Direct retained-sector tests using physical squares on A and on the magnetic cover
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature LatticeGap.Xi

def rejected (P : Bool) (β L : ℝ) (z : Site n → ℂ) : Set (Config n) :=
  {U | (∏ x, min (1/(2*(β+1))) ‖((4 - traceReal (Curvature.face P U x 0 1)^2 : ℝ) : ℂ) - z x‖)
    ≤ (1/(2*(β+1))*Real.exp (-L))^(n^4)}

theorem rejected_eq (P : Bool) (β L : ℝ) (z : Site n → ℂ) :
    rejected P β L z = thin P (fun x => faceDifference (z x)) (1/(2*(β+1))) L := by
  simp only [rejected,thin,productAt,faceDifference,shifted_face]

def faceDisk (L : ℝ) : Prop :=
  ∀ (tr : Trajectory) (i : ℕ)
    (z : ∀ N, List (Slot (tr.size i N)) → Site (tr.size i N) → ℂ),
    SeaDisk.Exclusion tr i ↔ retained tr i (fun N w => rejected false (tr.β i N) L (z N w))

def faceSignal (L : ℝ) : Prop :=
  ∀ {P : Programme} (X : Auxiliary P) (z : ∀ _i N : ℕ, Site (X.size N) → ℂ),
    Marked.Preserved X (fun i N => rejected true (P.tr.β i N) L (z i N))

theorem physical_tests : ∃ L : ℝ, 1 ≤ L ∧ faceDisk L ∧ faceSignal L := by
  obtain ⟨L,l,v,h⟩ := simultaneous 8 1
  refine ⟨L,l,?_,?_⟩
  · intro tr i z
    simp_rw [rejected_eq]
    apply local_disk 8 1 v
    filter_upwards [(running tr i).eventually_ge_atTop 1] with N a
    exact fun w => ⟨by positivity,0,face_family (tr.lattice i N).even a _⟩
  intro P X z
  apply local_signal v h
  refine .of_forall fun i => ?_
  filter_upwards [(running P.tr i).eventually_ge_atTop 1] with N a
  exact ⟨1/(2*(P.tr.β i N+1)),by positivity,0,_,face_family (X.lattice N).even a (z i N),
    rejected_eq _ _ _ _⟩

end ExactContacts.Fluctuation
