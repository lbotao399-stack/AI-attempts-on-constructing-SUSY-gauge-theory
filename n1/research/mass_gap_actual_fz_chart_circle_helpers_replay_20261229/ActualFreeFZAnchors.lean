import XuGap.ActualRawPointMultiplet
import XuGap.ActualFreePointWard
noncomputable section
open scoped ComplexConjugate
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
/-- The literal physical FZ readings and their already identified common local source vectors.
No abstract point actions or test separation are required here. -/
structure ActualFreeFZAnchors where
  fz : OriginalRealCompactTest → FZ F.susy
  cX : ℂ
  common : ∀ f,(fz f).cX=cX
  J : Fin 2→Fin 2→(ι→₀ ℂ)
  X : ι→₀ ℂ
  Xstar : ι→₀ ℂ
  Bstar : ι→₀ ℂ
  hJ : ∀ f p i k,actualFreePointSmear F f p (J i k)=if p then 0 else (fz f).J i k
  hX : ∀ f p,actualFreePointSmear F f p X=
    if p then 0 else anomaly (fz f).cX (fz f).offset (fz f).scalar
  hStar : ∀ f p,actualFreePointSmear F f p Xstar=
    if p then 0 else anomaly (conj (fz f).cX) (conj (fz f).offset) (fz f).scalarStar
  hEven : ∀ f,actualFreePointSmear F f true Bstar=0
  curl : ∀ f,(fz f).curl=F.susy.dotted 1 false (actualFreePointSmear F f false Bstar)
variable (K:ActualOperators8Labels F) (A:ActualFreeFZAnchors F)
def actualFreeRawPointMultiplet : ActualRawPointMultiplet F.susy (ι→₀ ℂ) OriginalRealCompactTest where
  fz:=A.fz
  cX:=A.cX
  common:=A.common
  smear:=actualFreePointSmear F
  Q:=actualFreePointQ F K
  bar:=actualFreePointBar F K
  deriv:=actualFreePointDeriv F K
  hQ f p i v:=actualFreePointSmear_Q F K f p i v
  hbar f p i v:=actualFreePointSmear_bar F K f p i v
  hd f p i k v:=actualFreePointSmear_deriv F K f p i k v
  J:=A.J
  X:=A.X
  Xstar:=A.Xstar
  Bstar:=A.Bstar
  hJ:=A.hJ
  hX:=A.hX
  hStar:=A.hStar
  hEven:=A.hEven
  curl:=A.curl
abbrev ActualFaithfulFieldSpace := (ι→₀ ℂ) ⧸ (actualFreeRawPointMultiplet F K A).null
def actualFaithfulPointMultiplet:PointMultiplet F.susy (ActualFaithfulFieldSpace F K A) OriginalRealCompactTest :=
  (actualFreeRawPointMultiplet F K A).faithful
theorem actualFaithfulPointSmear_mk (f:OriginalRealCompactTest) (p:Bool) (v:ι→₀ ℂ):
    (actualFaithfulPointMultiplet F K A).smear f p ((actualFreeRawPointMultiplet F K A).null.mkQ v)=
      actualFreePointSmear F f p v:=rfl
#print axioms XuGap.actualFreeRawPointMultiplet
#print axioms XuGap.actualFaithfulPointMultiplet
#print axioms XuGap.actualFaithfulPointSmear_mk
end XuGap
