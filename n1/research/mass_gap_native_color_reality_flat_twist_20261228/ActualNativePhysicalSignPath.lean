import XuGap.ActualNativeOrderedTransport
import XuGap.ActualNativeQColor
namespace XuGap.ActualNativePhysicalSignPath
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeFinitePath XuGap.ActualNativeAxisOrder XuGap.ActualNativeOrderAverage XuGap.ActualNativeOrderedTransport
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths
open XuGap.ActualNativeBandSignHaar

abbrev ColorMat:=Matrix (Fin 3) (Fin 3) ℂ

def colorLiftLM:ColorMat→ₗ[ℂ]COp where
  toFun:=colorLift
  map_add':=colorLift_add
  map_smul' c B:=by
    apply ContinuousLinearMap.ext
    intro u
    apply PiLp.ext
    intro i
    change colorLift (c • B) u i=c • colorLift B u i
    simp only [colorLift_apply,Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem colorLiftLM_apply (B:ColorMat):colorLiftLM B=colorLift B:=rfl

def matrixGridPath (n:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat):
    ActualNativeTorusWeight.Site n→List Step → ColorMat
  | _,[]=>1
  | x,a::l=>U x a*matrixGridPath n U (torusShift n x (stepVector a)) l

theorem gridPath_colorLift (n:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (x:ActualNativeTorusWeight.Site n) (l:List Step):
    gridPath n (fun x a=>(colorLift (U x a):COp)) x l=colorLift (matrixGridPath n U x l):=by
  induction l generalizing x with
  | nil=>simp [gridPath,matrixGridPath,colorLift_one]
  | cons a l ih=>simp only [gridPath,matrixGridPath,ih,colorLift_mul]

def matrixOrderTransport (n:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (x:ActualNativeTorusWeight.Site n) (r:HIndex):ColorMat:=
  (1/24:ℂ) • ∑ σ:AxisOrder,matrixGridPath n U x (orderWord r σ)

def physicalOrderTransport (n:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (x:ActualNativeTorusWeight.Site n) (r:HIndex):COp:=
  orderTransport n (fun x a=>colorLift (U x a)) x r

theorem physicalOrderTransport_color (n:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (x:ActualNativeTorusWeight.Site n) (r:HIndex):
    physicalOrderTransport n U x r=colorLift (matrixOrderTransport n U x r):=by
  unfold physicalOrderTransport orderTransport avgOrders matrixOrderTransport
  simp_rw [gridPath_colorLift]
  change (1/24:ℂ) • ∑ σ:AxisOrder,colorLiftLM (matrixGridPath n U x (orderWord r σ))=
    colorLiftLM ((1/24:ℂ) • ∑ σ:AxisOrder,matrixGridPath n U x (orderWord r σ))
  rw [map_smul,map_sum]

theorem physicalOrderTransport_commute (n:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (k:ℕ) (x:ActualNativeTorusWeight.Site n) (r s:HIndex):
    Commute (physicalOrderTransport n U x r) (QColor k s):=by
  rw [physicalOrderTransport_color]
  exact QColor_commute_color k s _

theorem physicalOrderTransport_zero (n:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (x:ActualNativeTorusWeight.Site n):physicalOrderTransport n U x 0=1:=
  orderTransport_zero n _ x

theorem physicalOrderTransport_norm (n:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (x:ActualNativeTorusWeight.Site n) (r:HIndex):‖physicalOrderTransport n U x r‖≤1:=
  orderTransport_norm n _ hU x r

theorem physicalOrderTransport_star (n:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (hstar:∀ x a,star (colorLift (U x a):COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (x:ActualNativeTorusWeight.Site n) (r:HIndex):
    star (physicalOrderTransport n U x r)=physicalOrderTransport n U (torusShift n x r) (-r):=
  orderTransport_star n _ hstar x r

end
end XuGap.ActualNativePhysicalSignPath
#print axioms XuGap.ActualNativePhysicalSignPath.colorLiftLM_apply
#print axioms XuGap.ActualNativePhysicalSignPath.gridPath_colorLift
#print axioms XuGap.ActualNativePhysicalSignPath.physicalOrderTransport_color
#print axioms XuGap.ActualNativePhysicalSignPath.physicalOrderTransport_commute
#print axioms XuGap.ActualNativePhysicalSignPath.physicalOrderTransport_zero
#print axioms XuGap.ActualNativePhysicalSignPath.physicalOrderTransport_norm
#print axioms XuGap.ActualNativePhysicalSignPath.physicalOrderTransport_star
