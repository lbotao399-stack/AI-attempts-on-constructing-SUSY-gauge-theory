import ActualOldOrdinaryOriginalGinEnvelope432
/-! Complete actual original corrected product (Z−ζ)A envelope.
Each numerical expression is the literal pair-product tree of
the original AF B,P,analytic dual,AG,(1−H),and reference A.
Group is still raw-minus-flat before signed sum; explicit same
actual weak guard and prior Gin caps are retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1700000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}
open ActualOldOrdinaryOriginalRatePair432

structure ActualOldOrdinaryOriginalBudget432 where
  raw:ℝ≥0∞
  group:ℝ≥0∞
namespace ActualOldOrdinaryOriginalBudget432
def one:ActualOldOrdinaryOriginalBudget432:=⟨1,0⟩
def add (A B:ActualOldOrdinaryOriginalBudget432):ActualOldOrdinaryOriginalBudget432:=⟨A.raw+B.raw,A.group+B.group⟩
def scale (c:ℂ)(A:ActualOldOrdinaryOriginalBudget432):ActualOldOrdinaryOriginalBudget432:=
  ⟨ENNReal.ofReal ‖c‖*A.raw,ENNReal.ofReal ‖c‖*A.group⟩
def mul (A:ActualOldOrdinaryOriginalBudget432)(a T:ℝ)(B:ActualOldOrdinaryOriginalBudget432):ActualOldOrdinaryOriginalBudget432:=
  ⟨A.raw*B.raw,3*(3*(3*A.group)*(3*B.raw)+3*(3*A.raw)*(3*B.group)+ENNReal.ofReal (4*T*(6/a)^2)*(3*A.raw)*(3*B.raw))⟩
def adj (A:ActualOldOrdinaryOriginalBudget432)(a T:ℝ):ActualOldOrdinaryOriginalBudget432:=
  ⟨A.raw,A.group+3*ENNReal.ofReal (4*T*(6/a)^2)*(3*A.raw)⟩
def AF (a T:ℝ)(z:ℂ)(S:ActualOldOrdinaryOriginalBudget432):ActualOldOrdinaryOriginalBudget432:=
  ⟨1+ENNReal.ofReal (Real.exp (1/2))*S.raw,
    ENNReal.ofReal (Real.exp (1/2))*(S.group+3*ENNReal.ofReal (4*T*(6/a)^2)*(3*S.raw))+3*ENNReal.ofReal ‖z‖*(3*S.raw)⟩
def AG (z:ℂ)(S:ActualOldOrdinaryOriginalBudget432):ActualOldOrdinaryOriginalBudget432:=
  ⟨1+ENNReal.ofReal (Real.exp (1/2))*S.raw,ENNReal.ofReal (Real.exp (1/2))*S.group+3*ENNReal.ofReal ‖z‖*(3*S.raw)⟩
def stat (p e g:ℝ≥0∞):ActualOldOrdinaryOriginalBudget432:=
  ⟨1+(1+p)*g*p,(1+p)*g*p⟩
def product (a T:ℝ)(S P B H A:ActualOldOrdinaryOriginalBudget432)(z ζ:ℂ):ActualOldOrdinaryOriginalBudget432:=
  let RF:=(AF a T z S).mul a T B
  let RFsharp:=((AF a T (star z) S).mul a T B).adj a T
  let RG:=AG z S
  let RGsharp:=(AG (star z) S).adj a T
  let Hc:=one.add (scale (-1) H)
  let Z:=((RF.mul a T P).mul a T RFsharp).add ((RG.mul a T Hc).mul a T RGsharp)
  (Z.add (scale (-ζ) one)).mul a T A
end ActualOldOrdinaryOriginalBudget432

theorem actualOldOrdinaryOriginalCompressionEnvelope432(L:ℕ)
    (S:ActualOldOrdinaryOriginalSRatePair432 N M L Read)(P Gin:ActualOldOrdinaryOriginalPRatePair432 N Read)
    (H:ActualOldOrdinaryOriginalHRatePair432 N M L Read)(A:ActualOldOrdinaryOriginalARatePair432 N M L Read)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a T:ℝ)(ha:0<a)(hT:0≤T)
    (hWeak:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T)
    (z ζ:ℂ)(hz:‖z‖≤1)(s p b h q:ActualOldOrdinaryOriginalBudget432)
    (hS:Envelope S U readF a s.raw s.group)(hP:Envelope P U readF a p.raw p.group)
    (hB:Envelope (actualOldOrdinaryOriginalStationaryRatePair432 P Gin) U readF a b.raw b.group)
    (hH:Envelope H U readF a h.raw h.group)(hA:Envelope A U readF a q.raw q.group):
    let C:=ActualOldOrdinaryOriginalBudget432.product a T s p b h q z ζ
    Envelope (actualOldOrdinaryOriginalCompressionRatePair432 L S P Gin H A z ζ) U readF a C.raw C.group:=by
  have hRows:=actualOldOrdinaryOriginalRowEnvelope432 L S U readF a T ha hT hWeak z hz s.raw s.group hS
  have hRowsStar:=actualOldOrdinaryOriginalRowEnvelope432 L S U readF a T ha hT hWeak (star z) (by simpa using hz) s.raw s.group hS
  have hRF:=Envelope.mul ha hT hWeak hRows.1 hB
  have hRFsharp:=Envelope.adj ha hT hWeak (Envelope.mul ha hT hWeak hRowsStar.1 hB)
  have hRG:=hRows.2
  have hRGsharp:=Envelope.adj ha hT hWeak hRowsStar.2
  have hO:=Envelope.one (fun x:ActualOldOrdinaryOriginalNativeSpin432 M=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) U readF a
  have hHc:=hO.add (Envelope.scale (-1) hH)
  have hZ:=
    (Envelope.mul ha hT hWeak (Envelope.mul ha hT hWeak hRF hP) hRFsharp).add
      (Envelope.mul ha hT hWeak (Envelope.mul ha hT hWeak hRG hHc) hRGsharp)
  have hO':=Envelope.one (actualOldOrdinaryOriginalContourFineSite432 N M L) U readF a
  exact Envelope.mul ha hT hWeak (hZ.add (Envelope.scale (-ζ) hO')) hA
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionEnvelope432
