import XuGap.ActualFreeFZAnchors
noncomputable section
open scoped ComplexConjugate
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
/-- Actual original even FZ labels with their literal compact reads
and common anomaly normalization, before taking the faithful quotient. -/
def ActualFreeFZAnchors.fromLabels
    (fz:OriginalRealCompactTest→FZ F.susy) (cX:ℂ)
    (common:∀ f,(fz f).cX=cX)
    (J:Fin 2→Fin 2→ι) (X Xstar Bstar:ι)
    (gJ:∀ i k,F.parity (J i k)=false)
    (gX:F.parity X=false) (gStar:F.parity Xstar=false) (gB:F.parity Bstar=false)
    (rJ:∀ f i k,(F.smear (J i k) f.val).act=(fz f).J i k)
    (rX:∀ f,(F.smear X f.val).act=anomaly (fz f).cX (fz f).offset (fz f).scalar)
    (rStar:∀ f,(F.smear Xstar f.val).act=anomaly (conj (fz f).cX) (conj (fz f).offset) (fz f).scalarStar)
    (rB:∀ f,(fz f).curl=F.susy.dotted 1 false (F.smear Bstar f.val).act):
    ActualFreeFZAnchors F where
  fz:=fz
  cX:=cX
  common:=common
  J i k:=Finsupp.single (J i k) 1
  X:=Finsupp.single X 1
  Xstar:=Finsupp.single Xstar 1
  Bstar:=Finsupp.single Bstar 1
  hJ f p i k:=by cases p <;> simp [actualFreePointSmear,Finsupp.linearCombination_single,gJ,rJ]
  hX f p:=by cases p <;> simp [actualFreePointSmear,Finsupp.linearCombination_single,gX,rX]
  hStar f p:=by cases p <;> simp [actualFreePointSmear,Finsupp.linearCombination_single,gStar,rStar]
  hEven f:=by simp [actualFreePointSmear,Finsupp.linearCombination_single,gB]
  curl f:=by simpa [actualFreePointSmear,Finsupp.linearCombination_single,gB] using rB f
#print axioms XuGap.ActualFreeFZAnchors.fromLabels
end XuGap
