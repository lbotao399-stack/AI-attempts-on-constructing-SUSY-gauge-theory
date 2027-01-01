import Step05ActualOriginalOrdinaryDirectFineClassicalJet432Rebound
import Step05ActualRawTopPhysicalEllLeafSeries432Rebound
import Step05ActualOriginalEllFinitePlaneSum432

/-! Actual literal old Wilson-start ell row physical Taylor source.
The weighted coefficient premise is precisely the old actual
uniform ell-cover theorem (with route length = sum natAbs).
Keep the separately strict donor in its own import environment
because legacy selector and small physical coordinate cores collide.
No independent fitted ell row is introduced. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

def rawTopOriginalActualEllValue432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(A:RawTopPhysicalPotential432 N.val)
    (e:Site N.val×HistTwo×Fin 3)(w:ℝ):ℝ:=
  ∑' p:HistTwo×LiftVector,
    rawTopOriginalEllCoeff432 steps row p.2 e.2.1 p.1*
      rawTopRealCovFaceValue432 A w e.1 (canonicalRoute p.2)
        (orderedFaceAxis p.1 0) (orderedFaceAxis p.1 1) e.2.2

/-- Exact genuine source Taylor sum, using original actual ell
weight; every relative lift and positive plane counted once.
The signed ordinary average can be applied to this physical row
in the already native P3/P4 coefficients. -/
theorem rawTopOriginalEllPhysicalSeries432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(A:RawTopPhysicalPotential432 N.val)
    (e:Site N.val×HistTwo×Fin 3)(B u w:ℝ)(hB:0≤B)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(hu:2* |w| *B≤u)
    (hc:∀q:HistTwo,Summable (fun z:LiftVector=>
       |rawTopOriginalEllCoeff432 steps row z e.2.1 q| *Real.exp (u*(canonicalRoute z).length))):
    rawTopOriginalActualEllValue432 N steps row A e w=
      ∑' k:ℕ,w^k*rawTopOrdinaryPhysicalFineTaylorE432 N steps row A e k:=by
  let I:=HistTwo×LiftVector
  let p:=fun z:I=>canonicalRoute z.2
  let i:=fun z:I=>orderedFaceAxis z.1 0
  let j:=fun z:I=>orderedFaceAxis z.1 1
  let c:=fun z:I=>rawTopOriginalEllCoeff432 steps row z.2 e.2.1 z.1
  have hs:Summable (fun z:I=>|c z| *Real.exp (u*(p z).length)):=by
    apply (summable_prod_of_nonneg (fun z:I=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)).mpr
    exact ⟨hc,hasSum_fintype _ |>.summable⟩
  have ha:=rawTopPhysicalEllLeafAbsolute432 A e.1 p i j c e.2.2 B u w hB hA hu hs
  have hh:=rawTopPhysicalEllLeafTsum432 A e.1 p i j c e.2.2 B u w hB hA hu hs
  change rawTopOriginalActualEllValue432 N steps row A e w = _ at hh
  rw [hh]
  apply tsum_congr
  intro k
  exact rawTopOriginalFinitePlaneSeries432
    (fun q z=>rawTopOriginalEllCoeff432 steps row z e.2.1 q)
    (fun q z n=>rawTopPhysicalCovFaceCoeff432 A e.1 (canonicalRoute z)
      (orderedFaceAxis q 0) (orderedFaceAxis q 1) n e.2.2) w ha k

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalEllPhysicalSeries432
