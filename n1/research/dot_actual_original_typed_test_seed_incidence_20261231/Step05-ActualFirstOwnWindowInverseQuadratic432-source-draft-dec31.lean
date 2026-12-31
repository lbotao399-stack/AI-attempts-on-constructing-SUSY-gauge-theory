import Step05ActualFirstDeterminantPhysicalAllLabelsColorSign432

/-! Exact first and second coefficient algebra for original
actual positive own-window inverse, not a global trace.
A2 is the true SECOND DERIVATIVE, not its Taylor half. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
variable {G:Type}[Fintype G][DecidableEq G]

def actualFirstOwnWindowInverseLinear432 (A B:Matrix G G ℝ)
    (O:NativeWindowRoster G)(u:ℝ)(i:G):Matrix (O.patch i) (O.patch i) ℝ:=
  let R:=(actualLocalGram A O u i)⁻¹
  -(R*B.submatrix (O.embed i) (O.embed i)*R)

def actualFirstOwnWindowInverseQuadratic432 (A B C:Matrix G G ℝ)
    (O:NativeWindowRoster G)(u:ℝ)(i:G):Matrix (O.patch i) (O.patch i) ℝ:=
  let R:=(actualLocalGram A O u i)⁻¹
  let Bp:=B.submatrix (O.embed i) (O.embed i)
  let Cp:=C.submatrix (O.embed i) (O.embed i)
  R*Bp*R*Bp*R-(1/2:ℝ) • (R*Cp*R)

/-- Linear coefficient of the true own-window inverse germ. -/
theorem actualFirstOwnWindowInverseLinearEquation432
    (A B:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)
    (u:ℝ)(hu:0≤u)(i:G):
    actualLocalGram A O u i *actualFirstOwnWindowInverseLinear432 A B O u i+
      B.submatrix (O.embed i) (O.embed i)*(actualLocalGram A O u i)⁻¹=0:=by
  let H:=actualLocalGram A O u i
  let R:=H⁻¹
  have hHR:H*R=1:=Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (actualLocalGramPosDef A hA O u hu i).isUnit)
  unfold actualFirstOwnWindowInverseLinear432
  change H * (-(R*B.submatrix (O.embed i) (O.embed i)*R))+ _=0
  noncomm_ring [hHR]

/-- Taylor coefficient with literal physical A2/2: order-two
identity A*R2+B*R1+(C/2)*R=0. -/
theorem actualFirstOwnWindowInverseQuadraticEquation432
    (A B C:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)
    (u:ℝ)(hu:0≤u)(i:G):
    actualLocalGram A O u i*actualFirstOwnWindowInverseQuadratic432 A B C O u i+
      B.submatrix (O.embed i) (O.embed i)*actualFirstOwnWindowInverseLinear432 A B O u i+
      (1/2:ℝ) • (C.submatrix (O.embed i) (O.embed i)*(actualLocalGram A O u i)⁻¹)=0:=by
  let H:=actualLocalGram A O u i
  let R:=H⁻¹
  let Bp:=B.submatrix (O.embed i) (O.embed i)
  let Cp:=C.submatrix (O.embed i) (O.embed i)
  have hHR:H*R=1:=Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (actualLocalGramPosDef A hA O u hu i).isUnit)
  unfold actualFirstOwnWindowInverseQuadratic432 actualFirstOwnWindowInverseLinear432
  change H*(R*Bp*R*Bp*R-(1/2:ℝ) • (R*Cp*R))+
    Bp*(-(R*Bp*R))+(1/2:ℝ) • (Cp*R)=0
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_neg]
  have h1:H*(R*Bp*R*Bp*R)=Bp*R*Bp*R:=by noncomm_ring [hHR]
  have h2:H*(R*Cp*R)=Cp*R:=by noncomm_ring [hHR]
  rw [h1,h2]
  have h3:Bp*(R*Bp*R)=Bp*R*Bp*R:=by noncomm_ring
  rw [h3]
  abel

/-- The actual paired local scalar, per physical scalar root,
uses -R2/2; its full block is the existing physical sum over c. -/
def actualFirstLocalPairQuadratic432
    (A B C:Matrix G G ℝ)(O:NativeWindowRoster G)(i:G):ℝ:=
  (-1/2:ℝ)*∫ u in Set.Ioi (0:ℝ),
    actualFirstOwnWindowInverseQuadratic432 A B C O u i (O.index i) (O.index i)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstOwnWindowInverseQuadraticEquation432
