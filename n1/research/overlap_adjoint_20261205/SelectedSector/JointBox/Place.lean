import JointBox.Corners

/-! The lower-left, two neighboring and opposite patches all fit after padding by two coarse steps. Both routes to the opposite patch give the same embedding. -/
namespace XuGap.JointBox
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open ActualNativePathEdit948 (signedTransport_append)
open ActualNativeCurvatureChord851 (chord)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
open AxialSupply (Box lift site room up rise stay)
open PatchPaths (edge links edge_nonneg links_nonneg)
open AxialCopies (distance relative left_iso right_iso)
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open scoped Classical
variable {p q : ℕ}
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)

def origin : Offset := fun _ => 0

theorem lower (L : ℕ) : fits (2*L) origin := fun _ => Nat.zero_le _

theorem side (L : ℕ) (i : Fin 4) : fits (2*L) (walk origin i L) := by
  intro t
  by_cases e : t = i <;> simp [walk,origin,e]
  omega

theorem far (L : ℕ) (i j : Fin 4) : fits (2*L) (walk (walk origin i L) j L) := by
  intro t
  unfold walk origin
  split <;> split <;> omega

theorem lower_center : center b origin = b := rfl

theorem corners (L : ℕ) (i j : Fin 4) (x : Box p) :
    insertAt (far L i j) x = insertAt (far L j i) x := by
  funext t
  apply Fin.ext
  simp only [insertAt,comm origin i j L]

end
end XuGap.JointBox
#print axioms XuGap.JointBox.origin
#print axioms XuGap.JointBox.lower
#print axioms XuGap.JointBox.side
#print axioms XuGap.JointBox.far
#print axioms XuGap.JointBox.lower_center
#print axioms XuGap.JointBox.corners
