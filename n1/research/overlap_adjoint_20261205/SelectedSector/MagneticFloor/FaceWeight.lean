import SelectedSector.FaceSeam
import SelectedSector.FaceTrace

/-! Exact cut-face tensor product including the unnormalized collar. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

def faceWeight (β : ℝ) (u : C(X, SU2)) : C(X × X, ℝ) :=
  NormedSpace.exp ℝ ((β/2) • tracePair u) * collarPair u

theorem face_weight_apply (β : ℝ) (u : C(X, SU2)) (x y : X) :
    faceWeight β u (x,y) = plaquetteWeight β (star (fundamental (u x))*fundamental (u y)) := by
  rw [faceWeight,ContinuousMap.mul_apply,face_exp_apply]
  rfl

theorem face_weight_gram {β : ℝ} (hb : 0 ≤ β) (u : C(X, SU2)) :
    faceWeight β u ∈ closure (faceSquares X) :=
  face_mul (wilson_gram u hb) (collar_gram u)

variable {ι : Type} [Fintype ι]

def cutWeight (β : ℝ) : C((ι → SU2) × (ι → SU2), ℝ) :=
  ∏ i : ι, faceWeight β ⟨fun x => x i, continuous_apply _⟩

theorem cut_weight_apply (β : ℝ) (u v : ι → SU2) :
    cutWeight β (u,v) = ∏ i, plaquetteWeight β (star (fundamental (u i))*fundamental (v i)) := by
  rw [cutWeight,ContinuousMap.prod_apply]
  exact Finset.prod_congr rfl fun _ _ => face_weight_apply _ _ _ _

theorem cut_weight_gram {β : ℝ} (hb : 0 ≤ β) :
    cutWeight (ι := ι) β ∈ closure (faceSquares (ι → SU2)) :=
  face_product _ _ (fun _ => face_weight_gram hb _)

theorem cut_weight_conj (β : ℝ) (g u v : ι → SU2) :
    cutWeight β (fun i => g i * u i * (g i)⁻¹,fun i => g i * v i * (g i)⁻¹) =
      cutWeight β (u,v) := by
  rw [cut_weight_apply,cut_weight_apply]
  exact Finset.prod_congr rfl fun i _ => weight_rotate (g i) (u i) (v i) β

#print axioms XuGap.SelectedSector.faceWeight
#print axioms XuGap.SelectedSector.face_weight_apply
#print axioms XuGap.SelectedSector.face_weight_gram
#print axioms XuGap.SelectedSector.cutWeight
#print axioms XuGap.SelectedSector.cut_weight_apply
#print axioms XuGap.SelectedSector.cut_weight_gram
#print axioms XuGap.SelectedSector.cut_weight_conj
end XuGap.SelectedSector
