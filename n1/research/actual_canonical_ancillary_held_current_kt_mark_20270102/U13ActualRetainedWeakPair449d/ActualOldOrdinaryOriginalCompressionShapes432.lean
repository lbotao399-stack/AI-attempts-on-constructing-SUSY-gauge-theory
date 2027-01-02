import ActualOldOrdinaryOriginalCorrectedKTCore432
import ActualOldOrdinaryOriginalLeafShapes432
/-! Original selected AF/AG shape and exact composed Gram+corrector
shape, all literal intermediate labels. Wave affects coefficients
only, Gin.scale0 retains every actual path, no full giant whnf. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}{Read:Type}

def actualOldOrdinaryOriginalColorAFShape432
    {S T:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read}
    (h:ActualOldOrdinaryOriginalShape432 S T)(z w:ℂ):
    ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalColorAF432 S z) (actualOldOrdinaryOriginalColorAF432 T w) where
  equiv i j:=match i with
    | .inl _=>Equiv.refl _
    | .inr g=>h.adj.equiv g.val j
  lift_eq i j p:=by cases i with | inl _=>rfl | inr g=>exact h.adj.lift_eq g.val j p
  reads_eq i j p:=by cases i with | inl _=>rfl | inr g=>exact h.adj.reads_eq g.val j p
  weight_eq i j p:=by cases i with | inl _=>rfl | inr g=>exact h.adj.weight_eq g.val j p

def actualOldOrdinaryOriginalColorAGShape432
    {S T:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read}
    (h:ActualOldOrdinaryOriginalShape432 S T)(z w:ℂ):
    ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalColorAG432 S z) (actualOldOrdinaryOriginalColorAG432 T w) where
  equiv i j:=match i with
    | .inl f=>h.equiv f.val j
    | .inr _=>Equiv.refl _
  lift_eq i j p:=by cases i with | inl f=>exact h.lift_eq f.val j p | inr _=>rfl
  reads_eq i j p:=by cases i with | inl f=>exact h.reads_eq f.val j p | inr _=>rfl
  weight_eq i j p:=by cases i with | inl f=>exact h.weight_eq f.val j p | inr _=>rfl

def actualOldOrdinaryOriginalStationaryBShape432{Gin Gflat P Pf:ActualOldOrdinaryOriginalFineBank432 N Read}
    (hG:ActualOldOrdinaryOriginalShape432 Gin Gflat)(hP:ActualOldOrdinaryOriginalShape432 P Pf):
    ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalColorStationaryB432 Gin P)
      (actualOldOrdinaryOriginalColorStationaryB432 Gflat Pf):=by
  unfold actualOldOrdinaryOriginalColorStationaryB432 actualOldOrdinaryOriginalColorStationaryC432
  let h1:=ActualOldOrdinaryOriginalShape432.refl (ActualCountableColorPath.one:ActualOldOrdinaryOriginalFineBank432 N Read)
  exact h1.add (((h1.add (hP.scale (-1) (-1))).mul hG).mul hP)

def actualOldOrdinaryOriginalColorGramShape432
    {S Sf:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read}
    {P Pf B Bf:ActualOldOrdinaryOriginalFineBank432 N Read}{H Hf:ActualOldOrdinaryOriginalFineBank432 M Read}
    (hS:ActualOldOrdinaryOriginalShape432 S Sf)(hP:ActualOldOrdinaryOriginalShape432 P Pf)(hB:ActualOldOrdinaryOriginalShape432 B Bf)
    (hH:ActualOldOrdinaryOriginalShape432 H Hf)(z w:ℂ):
    ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalColorGram432 S P B H z)
      (actualOldOrdinaryOriginalColorGram432 Sf Pf Bf Hf w):=by
  unfold actualOldOrdinaryOriginalColorGram432
  let hRF:=(actualOldOrdinaryOriginalColorAFShape432 hS z w).mul hB
  let hRFsharp:=((actualOldOrdinaryOriginalColorAFShape432 hS (star z) (star w)).mul hB).adj
  let hRG:=actualOldOrdinaryOriginalColorAGShape432 hS z w
  let hRGsharp:=(actualOldOrdinaryOriginalColorAGShape432 hS (star z) (star w)).adj
  let hHc:=(ActualOldOrdinaryOriginalShape432.refl (ActualCountableColorPath.one:ActualOldOrdinaryOriginalFineBank432 M Read)).add (hH.scale (-1) (-1))
  exact ((hRF.mul hP).mul hRFsharp).add ((hRG.mul hHc).mul hRGsharp)

def actualOldOrdinaryOriginalCompressionProductShape432
    {S Sf:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read}
    {P Pf Gin Gflat:ActualOldOrdinaryOriginalFineBank432 N Read}{H Hf:ActualOldOrdinaryOriginalFineBank432 M Read}
    {A Af:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read}
    (hS:ActualOldOrdinaryOriginalShape432 S Sf)(hP:ActualOldOrdinaryOriginalShape432 P Pf)(hG:ActualOldOrdinaryOriginalShape432 Gin Gflat)
    (hH:ActualOldOrdinaryOriginalShape432 H Hf)(hA:ActualOldOrdinaryOriginalShape432 A Af)(z w ζ:ℂ):
    ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalCompressionProduct432 S P Gin H z ζ A)
      (actualOldOrdinaryOriginalCompressionProduct432 Sf Pf Gflat Hf w ζ Af):=by
  unfold actualOldOrdinaryOriginalCompressionProduct432
  let hGm:=actualOldOrdinaryOriginalColorGramShape432 hS hP (actualOldOrdinaryOriginalStationaryBShape432 hG hP) hH z w
  let hI:=(ActualOldOrdinaryOriginalShape432.refl (ActualCountableColorPath.one:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read)).scale (-ζ) (-ζ)
  exact (hGm.add hI).mul hA
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColorAFShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColorAGShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalStationaryBShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColorGramShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionProductShape432
