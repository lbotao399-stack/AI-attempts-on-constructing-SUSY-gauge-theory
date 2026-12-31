import ActualMidpointCARBinding
import ActualMidpointPairRoster
import MidpointEndcapReceiver432

/-! Actual physical auxiliary vacuum heat word in literal native
midpoint kernel. The mass is comparison mass, not a physical refit. -/
namespace Paper.ActualMidpointPhysicalVacuum
open Matrix TwistedVacuum Step18Aux.Boundary
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open Paper.ActualMidpointAssembleCross Paper.ActualMidpointSameHalf
open Paper.ActualMidpointSignedBasis Paper.ActualMidpointCARBinding
open Paper.ActualMidpointPairRoster
noncomputable section
variable {N : ℕ+}

def scalarOneWord : OrderedPolynomial (Component N) := [(1,[])]

/-- Actual auxiliary physical vacuum operator: original filled reference
and original full H on the literal fine field, actual relative Y and
actual comparison mass B. Identified with the midpoint heat kernel
using exactly the paired actual initial vector and mass endcap. -/
theorem actual_physical_vacuum_midpoint (P : ℕ) (hP : 0<P)
    (hN : N.val=2*P) (w : Weight N) (G : BField N 3)
    (f g : PField N 3) (hw : w.density (merge G f (reflectHalf N 3 g))≠0)
    (u m : ℝ) :
    let F := bitFermions (physicalOcc (N:=N))
    let r := halfOcc (N:=N) P
    let A := packedPairLower (initialRecords (N:=N) P)
    let B := packedPairLower (massRecords (N:=N) P)
    let H := hermitianWilson (retimedCut P 3)
      (fermionLinks (merge G f (reflectHalf N 3 g)))
    F.vacuum (exponential (m • evaluatePolynomial F (actualPhysicalB P hP hN)) *
      exponential (u • quantize F H) *
      exponential (evaluatePolynomial F (actualPhysicalY P hP hN))) =
      midpointComplex r (physicalHalfH P G) (edgeRow P hP hN) u
        (fun _=>initialVector r A) (fun _=>exponential (m•B)) r
        (fun _ : EdgeChannel (N:=N) P => (1:ℝ)) f g := by
  dsimp only
  have h := actual_physical_full_polynomial_midpoint P hP hN w G f g hw u m
    scalarOneWord (actualPhysicalB (N:=N) P hP hN) (actualPhysicalY (N:=N) P hP hN)
  dsimp only at h
  rw [actualY_pull,actualB_pull] at h
  simp only [scalarOneWord,pullPolynomial,pullSign,pullWord,evaluatePolynomial,
    List.map_cons,List.map_nil,List.prod_nil,List.sum_cons,List.sum_nil,mul_one,one_smul,
    word,List.prod_nil,add_zero,one_mul] at h
  rw [h]
  exact midpoint_kernel_pair (halfOcc P) (physicalHalfH P G) (edgeRow P hP hN)
    (fun _ : EdgeChannel (N:=N) P => (1:ℝ)) f g
    (packedPairLower (initialRecords P)) (packedPairLower (massRecords P))
    (evaluatePolynomial (twoSides (halfOcc P)) (actualPackedY P))
    (evaluatePolynomial (twoSides (halfOcc P)) (actualPackedB P))
    (actualPackedY_endcap P (halfOcc P)) (actualPackedB_endcap P (halfOcc P)) u m

end
end Paper.ActualMidpointPhysicalVacuum
#print axioms Paper.ActualMidpointPhysicalVacuum.actual_physical_vacuum_midpoint
