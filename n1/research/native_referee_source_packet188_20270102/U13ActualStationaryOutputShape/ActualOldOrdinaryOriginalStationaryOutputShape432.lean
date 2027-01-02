import ActualOldOrdinaryOriginalStationaryOutputGraph432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}{Read:Type}

def actualOldOrdinaryOriginalRightShape432 {I J K:Type}{A B:ActualCountableColorPath (I⊕J) K Read}(h:ActualOldOrdinaryOriginalShape432 A B):
  ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalPathRight432 A) (actualOldOrdinaryOriginalPathRight432 B) where
  equiv i j:=h.equiv (.inr i) j
  lift_eq i j p:=h.lift_eq (.inr i) j p
  reads_eq i j p:=h.reads_eq (.inr i) j p
  weight_eq i j p:=h.weight_eq (.inr i) j p

def actualOldOrdinaryOriginalCoarseOutputCoreShape432
  {S S':ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read}
  {Z Z':ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read}
  (hS:ActualOldOrdinaryOriginalShape432 S S')(hZ:ActualOldOrdinaryOriginalShape432 Z Z')(z w:ℂ):
  ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalCoarseOutputCore432 S Z z) (actualOldOrdinaryOriginalCoarseOutputCore432 S' Z' w):=by
  unfold actualOldOrdinaryOriginalCoarseOutputCore432
  exact ((((actualOldOrdinaryOriginalColorAGShape432 hS (star z) (star w)).adj).mul hZ).mul (actualOldOrdinaryOriginalColorAGShape432 hS z w)).scale (-1) (-1)

def actualOldOrdinaryOriginalStationaryResidualShape432
  {H H' Y Y' G G':ActualOldOrdinaryOriginalFineBank432 M Read}
  (hH:ActualOldOrdinaryOriginalShape432 H H')(hY:ActualOldOrdinaryOriginalShape432 Y Y')(hG:ActualOldOrdinaryOriginalShape432 G G'):
  ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalStationaryResidualBank432 H Y G) (actualOldOrdinaryOriginalStationaryResidualBank432 H' Y' G'):=by
  unfold actualOldOrdinaryOriginalStationaryResidualBank432
  let h1:=ActualOldOrdinaryOriginalShape432.refl (ActualCountableColorPath.one:ActualOldOrdinaryOriginalFineBank432 M Read)
  exact (((h1.add (hH.scale (-1) (-1))).mul (hY.add (hG.scale (-1) (-1)))).mul hH)

def actualOldOrdinaryOriginalCompressionResidualShape432
  (F G:ActualOldOrdinaryOriginalCompressionPaired432 (ActualOldOrdinaryOriginalCompression432 N M) Read)
  (h:ActualOldOrdinaryOriginalShape432 F.raw G.raw)(L:ℕ)
  (U U':((Fin 4→ZMod N)×Fin 4)→SU2)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
  ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalCompressionResidual432 F L U readF a) (actualOldOrdinaryOriginalCompressionResidual432 G L U' readF a) where
  equiv:=h.equiv
  lift_eq:=h.lift_eq
  reads_eq i j p:=by
    change F.raw.reads i j p++(actualOldOrdinaryOriginalReadList432 N (actualOldOrdinaryOriginalContourFineSite432 N M L i) (canonicalRoute (F.raw.lift i j p))).flatMap readF = G.raw.reads i j (h.equiv i j p)++(actualOldOrdinaryOriginalReadList432 N (actualOldOrdinaryOriginalContourFineSite432 N M L i) (canonicalRoute (G.raw.lift i j (h.equiv i j p)))).flatMap readF
    rw [h.reads_eq,h.lift_eq]
  weight_eq i j p:=by
    change F.raw.weight i j p*Real.exp (a*(canonicalRoute (F.raw.lift i j p)).length)=G.raw.weight i j (h.equiv i j p)*Real.exp (a*(canonicalRoute (G.raw.lift i j (h.equiv i j p))).length)
    rw [h.weight_eq,h.lift_eq]

def actualOldOrdinaryOriginalCompressionInverseShape432
  {A A' E E':ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read}
  (hA:ActualOldOrdinaryOriginalShape432 A A')(hE:ActualOldOrdinaryOriginalShape432 E E'):
  ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalCompressionInverse432 A E) (actualOldOrdinaryOriginalCompressionInverse432 A' E'):=by
  unfold actualOldOrdinaryOriginalCompressionInverse432
  exact hA.mul (ActualOldOrdinaryOriginalShape432.series hE.pow (fun _=>1) (fun _=>1))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalRightShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCoarseOutputCoreShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalStationaryResidualShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionResidualShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionInverseShape432
