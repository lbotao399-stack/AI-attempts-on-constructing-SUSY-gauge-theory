import ActualMidpointSignedBasis
import ActualSignedPermutationCAR432

/-! Literal physical target-to-native CAR and packed heat binding,
with the actual positive chirality reference and exact physical R. -/
namespace Paper.ActualMidpointCARBinding
open Matrix TwistedVacuum
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open Paper.ActualMidpointAssembleCross Paper.ActualMidpointPackedXY
open Paper.ActualMidpointSignedBasis Paper.ActualMidpointSameHalf
open Step18Aux.Boundary
noncomputable section
variable {N : ℕ+} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

def physicalOcc (p : Component N) : Bool := decide (p.2.1.val<2)

def halfOcc (P : ℕ) (p : HalfRow (N:=N) P) : Bool := decide (p.2.1.val<2)

def packedPhysicalFermions (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (F : Fermions (Component N) A) : Fermions (Bool × HalfRow (N:=N) P) A :=
  signedFermions F (signedPhysicalEquiv P hP hN) (physicalSign P)

theorem physicalFermions_filled (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (F : Fermions (Component N) A) (hF : Filled F physicalOcc) :
    Filled (packedPhysicalFermions P hP hN F) (splitOcc (halfOcc P)) := by
  have hv := signed_filled F physicalOcc hF (signedPhysicalEquiv P hP hN)
    (physicalSign P) (physicalSign_sq P)
  have ho : physicalOcc∘signedPhysicalEquiv P hP hN=splitOcc (halfOcc P) := by
    funext q
    exact actual_occupancy P hP hN q
  rw [ho] at hv
  exact hv

theorem physicalFermions_quantize (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (F : Fermions (Component N) A) (H : FieldOp N) :
    quantize (packedPhysicalFermions P hP hN F) (physicalPacked P H) = quantize F H := by
  have hp : physicalPacked P H = signedMatrix (signedPhysicalEquiv P hP hN)
      (physicalSign P) H := by
    ext i j
    exact physicalPacked_signed P hP hN H i j
  rw [hp]
  exact signed_quantize F (signedPhysicalEquiv P hP hN) (physicalSign P)
    (physicalSign_sq P) H

/-- At nonzero actual physical gauge weight, literal physical generator
equals the full native midpoint generator; no new CAR ordering phase. -/
theorem physicalFermions_actual_midpoint (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (F : Fermions (Component N) A) (w : Weight N)
    (G : BField N 3) (f g : PField N 3)
    (hw : w.density (merge G f (reflectHalf N 3 g))≠0) :
    quantize (packedPhysicalFermions P hP hN F)
      (packedXY (physicalHalfH P G f) (physicalHalfH P G g)
        (fun _ : EdgeChannel (N:=N) P => (1:ℝ))
        (edgeRow P hP hN f) (edgeRow P hP hN g)) =
      quantize F (hermitianWilson (retimedCut P 3)
        (fermionLinks (merge G f (reflectHalf N 3 g)))) := by
  rw [← actual_physical_packedXY_on_support P hP hN w G f g hw]
  exact physicalFermions_quantize P hP hN F _

/-- Each old letter is the canonical pulled-back actual letter times its
literal real sign, so whole noncommuting external/mass/initial
polynomials can be moved by this identity in their given order. -/
theorem physical_old_letter (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (F : Fermions (Component N) A) (u : Letter (Component N)) :
    letter F u = physicalSign P ((signedPhysicalEquiv P hP hN).symm u.2) •
      letter (packedPhysicalFermions P hP hN F)
        (u.1,(signedPhysicalEquiv P hP hN).symm u.2) :=
  signed_old_letter F (signedPhysicalEquiv P hP hN) (physicalSign P)
    (physicalSign_sq P) u

/-- The literal full physical occupation representation, before any
midpoint reindexing, has exactly the native two-sided polynomial read
after the actual signed basis pullback. All three ordered physical
polynomials and the full heat exponential use the same basis. -/
theorem actual_physical_full_polynomial_midpoint (P : ℕ) (hP : 0<P)
    (hN : N.val=2*P) (w : Weight N) (G : BField N 3)
    (f g : PField N 3) (hw : w.density (merge G f (reflectHalf N 3 g))≠0)
    (u m : ℝ) (external mass initial : OrderedPolynomial (Component N)) :
    let F := bitFermions (physicalOcc (N:=N))
    let K := twoSides (halfOcc (N:=N) P)
    let e := signedPhysicalEquiv P hP hN
    let s := physicalSign (N:=N) P
    let H := hermitianWilson (retimedCut P 3)
      (fermionLinks (merge G f (reflectHalf N 3 g)))
    let H' := packedXY (physicalHalfH P G f) (physicalHalfH P G g)
      (fun _ : EdgeChannel (N:=N) P => (1:ℝ))
      (edgeRow P hP hN f) (edgeRow P hP hN g)
    F.vacuum (evaluatePolynomial F external *
      exponential (m • evaluatePolynomial F mass) *
      exponential (u • quantize F H) * exponential (evaluatePolynomial F initial)) =
    K.vacuum (evaluatePolynomial K (pullPolynomial e s external) *
      exponential (m • evaluatePolynomial K (pullPolynomial e s mass)) *
      exponential (u • quantize K H') *
      exponential (evaluatePolynomial K (pullPolynomial e s initial))) := by
  dsimp only
  let F := bitFermions (physicalOcc (N:=N))
  let K := twoSides (halfOcc (N:=N) P)
  let e := signedPhysicalEquiv P hP hN
  let s := physicalSign (N:=N) P
  let F' := packedPhysicalFermions P hP hN F
  let H' := packedXY (physicalHalfH P G f) (physicalHalfH P G g)
      (fun _ : EdgeChannel (N:=N) P => (1:ℝ))
      (edgeRow P hP hN f) (edgeRow P hP hN g)
  have hF' := physicalFermions_filled P hP hN F (bit_filled (physicalOcc (N:=N)))
  have hq := physicalFermions_actual_midpoint P hP hN F w G f g hw
  have he := signed_old_polynomial F e s (physicalSign_sq P) external
  have hm := signed_old_polynomial F e s (physicalSign_sq P) mass
  have hi := signed_old_polynomial F e s (physicalSign_sq P) initial
  change _ = _
  rw [he,hm,hi,← hq]
  exact filled_polynomial_thermal F' K (splitOcc (halfOcc P)) hF'
    (two_filled (halfOcc P)) H' u m (pullPolynomial e s external)
      (pullPolynomial e s mass) (pullPolynomial e s initial)

end
end Paper.ActualMidpointCARBinding
#print axioms Paper.ActualMidpointCARBinding.physicalFermions_filled
#print axioms Paper.ActualMidpointCARBinding.physicalFermions_actual_midpoint
#print axioms Paper.ActualMidpointCARBinding.physical_old_letter

#print axioms Paper.ActualMidpointCARBinding.actual_physical_full_polynomial_midpoint
