import ActualOldOrdinaryOriginalStationaryOutputGraph432
import ActualOldOrdinaryOriginalPhysicalRateRebind432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}

theorem actualOldOrdinaryOriginalGroupedEndEndpoint432 {I J:Type}
    (raw flat:ActualCountableColorPath I J Read)(shape:∀i j,raw.Path i j≃flat.Path i j)
    (x:I→Fin 4→ZMod N)(y:J→Fin 4→ZMod N)
    (hRaw:actualOldOrdinaryPathEndpointSupport432 raw x y)(hFlat:actualOldOrdinaryPathEndpointSupport432 flat x y)
    (hLift:∀i j p,raw.lift i j p=flat.lift i j (shape i j p))
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(r:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalGroupedEnd432 N raw flat shape x U r a) x y:=by
  intro i j p hp μ
  by_cases hr:raw.coeff i j p=0
  · have hf:flat.coeff i j (shape i j p)≠0:=by intro hf;apply hp;simp [actualOldOrdinaryOriginalGroupedEnd432,hr,hf]
    change y j μ=x i μ+(raw.lift i j p μ:ZMod N)
    rw [hLift i j p]
    exact hFlat i j (shape i j p) hf μ
  · exact hRaw i j p hr μ

theorem actualOldOrdinaryOriginalCompressionResidualEndpoint432
    (F:ActualOldOrdinaryOriginalCompressionPaired432 (ActualOldOrdinaryOriginalCompression432 N M) Read)(L:ℕ)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(r:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)
    (hR:actualOldOrdinaryPathEndpointSupport432 F.raw (actualOldOrdinaryOriginalContourFineSite432 N M L) (actualOldOrdinaryOriginalContourFineSite432 N M L))
    (hF:actualOldOrdinaryPathEndpointSupport432 F.flat (actualOldOrdinaryOriginalContourFineSite432 N M L) (actualOldOrdinaryOriginalContourFineSite432 N M L)):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalCompressionResidual432 F L U r a)
      (actualOldOrdinaryOriginalContourFineSite432 N M L) (actualOldOrdinaryOriginalContourFineSite432 N M L):=by
  unfold actualOldOrdinaryOriginalCompressionResidual432
  apply actualOldOrdinaryPathEndpointScale432
  exact actualOldOrdinaryOriginalGroupedEndEndpoint432 F.raw F.flat F.shape _ _ hR hF F.sameLift U r a

theorem actualOldOrdinaryOriginalCompressionInverseEndpoint432
    (A E:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read)(L:ℕ)
    (hA:actualOldOrdinaryPathEndpointSupport432 A (actualOldOrdinaryOriginalContourFineSite432 N M L) (actualOldOrdinaryOriginalContourFineSite432 N M L))
    (hE:actualOldOrdinaryPathEndpointSupport432 E (actualOldOrdinaryOriginalContourFineSite432 N M L) (actualOldOrdinaryOriginalContourFineSite432 N M L)):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalCompressionInverse432 A E)
      (actualOldOrdinaryOriginalContourFineSite432 N M L) (actualOldOrdinaryOriginalContourFineSite432 N M L):=by
  unfold actualOldOrdinaryOriginalCompressionInverse432
  exact actualOldOrdinaryPathEndpointMul432 _ _ _ _ _ hA (actualOldOrdinaryPathEndpointSeries432 _ _ _ _ (fun k=>actualOldOrdinaryPathEndpointPow432 E _ hE k))

theorem actualOldOrdinaryOriginalCoarseOutputCoreEndpoint432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (Zinv:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read)(L:ℕ)(z:ℂ)
    (hS:actualOldOrdinaryPathEndpointSupport432 S Prod.fst (fun y=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1))
    (hZ:actualOldOrdinaryPathEndpointSupport432 Zinv (actualOldOrdinaryOriginalContourFineSite432 N M L) (actualOldOrdinaryOriginalContourFineSite432 N M L)):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalCoarseOutputCore432 S Zinv z)
      (fun y=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1) (fun y=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1):=by
  unfold actualOldOrdinaryOriginalCoarseOutputCore432
  apply actualOldOrdinaryPathEndpointScale432
  apply actualOldOrdinaryPathEndpointMul432
  · apply actualOldOrdinaryPathEndpointMul432
    · exact actualOldOrdinaryPathEndpointAdj432 _ _ _ (actualOldOrdinaryOriginalAGEndpoint432 S L (star z) hS)
    · exact hZ
  · exact actualOldOrdinaryOriginalAGEndpoint432 S L z hS

theorem actualOldOrdinaryOriginalStationaryResidualEndpoint432
    (H Y G:ActualOldOrdinaryOriginalFineBank432 M Read)(x:ActualOldOrdinaryOriginalNativeSpin432 M→Fin 4→ZMod N)
    (hH:actualOldOrdinaryPathEndpointSupport432 H x x)(hY:actualOldOrdinaryPathEndpointSupport432 Y x x)(hG:actualOldOrdinaryPathEndpointSupport432 G x x):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalStationaryResidualBank432 H Y G) x x:=by
  unfold actualOldOrdinaryOriginalStationaryResidualBank432
  apply actualOldOrdinaryPathEndpointMul432
  · apply actualOldOrdinaryPathEndpointMul432
    · exact actualOldOrdinaryPathEndpointAdd432 _ _ _ _ (actualOldOrdinaryPathEndpointOne432 x) (actualOldOrdinaryPathEndpointScale432 _ _ _ hH (-1))
    · exact actualOldOrdinaryPathEndpointAdd432 _ _ _ _ hY (actualOldOrdinaryPathEndpointScale432 _ _ _ hG (-1))
  · exact hH
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedEndEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionResidualEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionInverseEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCoarseOutputCoreEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalStationaryResidualEndpoint432
