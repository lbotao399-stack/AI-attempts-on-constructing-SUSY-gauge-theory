import ActualMidpointPhysicalMarked
import ActualMidpointTrace
import MidpointComplexGram432

/-! Actual sampled finite auxiliary Gram over one shared fine Haar
boundary, arbitrary finite half-polynomials. Density support is the
true nonzero physical Wilson weight; zero-weight cases handled later
in the factorized Haar integration. -/
namespace Paper.ActualMidpointPhysicalGram
open Matrix TwistedVacuum Step18Aux.Boundary
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open Paper.ActualMidpointAssembleCross Paper.ActualMidpointSameHalf
open Paper.ActualMidpointTrace Paper.ActualMidpointCARBinding
open Paper.ActualMidpointPairRoster Paper.ActualMidpointPhysicalMarked
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

def actualAuxMarkedScalar (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (G : BField N 3) (f g : PField N 3) (u m : ℝ)
    {J K : Type} [Fintype J] [Fintype K]
    (w : J→List (Bool × HalfRow (N:=N) P))
    (z : K→List (Bool × HalfRow (N:=N) P)) (c : J→ℂ) (d : K→ℂ) : ℂ :=
  let F := bitFermions (physicalOcc (N:=N))
  F.vacuum (evaluatePolynomial F (actualPhysicalExternal P hP hN w z c d) *
    exponential (m • evaluatePolynomial F (actualPhysicalB P hP hN)) *
    exponential (u • quantize F (hermitianWilson (retimedCut P 3)
      (fermionLinks (merge G f (reflectHalf N 3 g))))) *
    exponential (evaluatePolynomial F (actualPhysicalY P hP hN)))

/-- Fixed common actual fine boundary: every sampled half-word uses its
own actual coefficients and actual half gauge. Physical Gram orientation
here is positive index first; conventional transpose is PSD as well. -/
theorem actualAuxMarkedFiniteGram (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (W : Weight N) (G : BField N 3) (u m : ℝ) (hu : 0≤u)
    {I J : Type} [Fintype I] [Fintype J]
    (x : I→PField N 3) (word : I→J→List (Bool × HalfRow (N:=N) P))
    (c : I→J→ℂ)
    (hs : ∀ i j,W.density (merge G (x i) (reflectHalf N 3 (x j)))≠0) :
    (Matrix.of fun i j => actualAuxMarkedScalar P hP hN G (x i) (x j) u m
      (word j) (word i) (c j) (c i)).PosSemidef := by
  classical
  let r := halfOcc (N:=N) P
  let H := fun i => physicalHalfH P G (x i)
  let v := fun i => edgeRow P hP hN (x i)
  let U := fun _ : I => initialVector r (packedPairLower (initialRecords P))
  let L := fun i => actualMarkedEnd P (word i) (c i) m
  have ht : ∀ i,Matrix.trace (H i)=0 := fun i =>
    physicalHalfH_trace P hP hN G (x i)
  have hh : ∀ i,star (H i)=H i := by
    intro i
    exact physicalHalfH_hermitian P hP hN G (x i) (x i)
      (step02 (retimedCut P 3) _ (W.regular _ (hs i i))).1
  have he : (Matrix.of fun i j => actualAuxMarkedScalar P hP hN G (x i) (x j) u m
      (word j) (word i) (c j) (c i)) =
      Matrix.of (fun i j => midpointComplex r H v u U L r (fun _=>1) i j) := by
    ext i j
    exact actual_physical_marked_midpoint P hP hN W G (x i) (x j) (hs i j)
      u m (word j) (word i) (c j) (c i)
  rw [he]
  exact midpoint_complex_psd hu r H v ht hh U L r id

end
end Paper.ActualMidpointPhysicalGram
#print axioms Paper.ActualMidpointPhysicalGram.actualAuxMarkedFiniteGram
