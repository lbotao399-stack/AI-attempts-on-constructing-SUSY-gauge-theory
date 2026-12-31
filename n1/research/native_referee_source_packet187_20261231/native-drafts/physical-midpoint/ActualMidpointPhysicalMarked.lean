import ActualMidpointCARBinding
import ActualMidpointPairRoster
import ActualPhysicalMarkedPolynomial432
import MidpointEndcapReceiver432

/-! Actual full reflected auxiliary source, arbitrary finite half-word
polynomials. Includes ordered external polynomial, physical comparison
mass and relative physical initial state. -/
namespace Paper.ActualMidpointPhysicalMarked
open Matrix TwistedVacuum Step18Aux.Boundary
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open Paper.ActualMidpointAssembleCross Paper.ActualMidpointSameHalf
open Paper.ActualMidpointSignedBasis Paper.ActualMidpointCARBinding
open Paper.ActualMidpointPairRoster
noncomputable section
variable {N : ℕ+}

def actualPhysicalExternal (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    {J K : Type} [Fintype J] [Fintype K]
    (w : J→List (Bool × HalfRow (N:=N) P))
    (z : K→List (Bool × HalfRow (N:=N) P))
    (c : J→ℂ) (d : K→ℂ) : OrderedPolynomial (Component N) :=
  pullPolynomial (signedPhysicalEquiv P hP hN).symm
    (physicalSign P ∘ (signedPhysicalEquiv P hP hN).symm)
    (physicalMarkedTerms w z c d)

def actualMarkedEnd {J : Type} [Fintype J] (P : ℕ)
    (w : J→List (Bool × HalfRow (N:=N) P)) (c : J→ℂ) (m : ℝ) :
    Carrier (HalfRow (N:=N) P) :=
  physicalHalfPolynomialEnd w c * exponential (m • packedPairLower (massRecords P))

/-- Whole exact physical auxiliary marked matrix element equals the
literal native midpoint heat expression with physical half endcaps.
Upper/reflected source w,c belongs to g; positive z,d belongs to f. -/
theorem actual_physical_marked_midpoint (P : ℕ) (hP : 0<P)
    (hN : N.val=2*P) (W : Weight N) (G : BField N 3)
    (f g : PField N 3) (hw : W.density (merge G f (reflectHalf N 3 g))≠0)
    (u m : ℝ) {J K : Type} [Fintype J] [Fintype K]
    (w : J→List (Bool × HalfRow (N:=N) P))
    (z : K→List (Bool × HalfRow (N:=N) P)) (c : J→ℂ) (d : K→ℂ) :
    let F := bitFermions (physicalOcc (N:=N))
    let r := halfOcc (N:=N) P
    let H := hermitianWilson (retimedCut P 3)
      (fermionLinks (merge G f (reflectHalf N 3 g)))
    let H' := packedXY (physicalHalfH P G f) (physicalHalfH P G g)
      (fun _ : EdgeChannel (N:=N) P => (1:ℝ))
      (edgeRow P hP hN f) (edgeRow P hP hN g)
    let U := initialVector r (packedPairLower (initialRecords P))
    F.vacuum (evaluatePolynomial F (actualPhysicalExternal P hP hN w z c d) *
      exponential (m • evaluatePolynomial F (actualPhysicalB P hP hN)) *
      exponential (u • quantize F H) *
      exponential (evaluatePolynomial F (actualPhysicalY P hP hN))) =
      both (actualMarkedEnd P z d m) (actualMarkedEnd P w c m)
        (exponential (u • quantize (twoSides r) H') (U*Uᴴ)) r r := by
  dsimp only
  have h := actual_physical_full_polynomial_midpoint P hP hN W G f g hw u m
    (actualPhysicalExternal P hP hN w z c d) (actualPhysicalB P hP hN)
    (actualPhysicalY P hP hN)
  dsimp only at h
  rw [actualY_pull,actualB_pull] at h
  have he : pullPolynomial (signedPhysicalEquiv P hP hN) (physicalSign P)
      (actualPhysicalExternal P hP hN w z c d)=physicalMarkedTerms w z c d :=
    pullPolynomial_inverse _ _ (physicalSign_sq P) _
  rw [he] at h
  rw [h]
  let r := halfOcc (N:=N) P
  let A := packedPairLower (initialRecords (N:=N) P)
  let B := packedPairLower (massRecords (N:=N) P)
  let HH := packedXY (physicalHalfH P G f) (physicalHalfH P G g)
      (fun _ : EdgeChannel (N:=N) P => (1:ℝ))
      (edgeRow P hP hN f) (edgeRow P hP hN g)
  change evaluatePolynomial (twoSides r) (physicalMarkedTerms w z c d)
    (exponential (m • evaluatePolynomial (twoSides r) (actualPackedB P))
      (exponential (u • quantize (twoSides r) HH)
        (exponential (evaluatePolynomial (twoSides r) (actualPackedY P))
          (projectorAt r)))) r r=_
  rw [initial_heat _ A r (actualPackedY_endcap P r),
    paired_action _ B (actualPackedB_endcap P r) m,physicalMarkedTerms_eval]
  unfold actualMarkedEnd
  simp only [both_apply,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end
end Paper.ActualMidpointPhysicalMarked
#print axioms Paper.ActualMidpointPhysicalMarked.actual_physical_marked_midpoint
