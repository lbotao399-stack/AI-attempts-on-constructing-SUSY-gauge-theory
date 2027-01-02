import ActualOldNativeGroupedResidualCommonField432
import ActualNativeCommonLabelSubJet432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix ENNReal Topology Matrix.Norms.L2Operator
open Set
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option maxHeartbeats 1800000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n m:ℕ}[NeZero n][NeZero m]{Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Comp" => ActualOldNativeSpinCompression432 n m
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
variable (F:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U0:Config n)(rm:Link n→List Read)(a:ℝ)
local notation "Ares" => actualOldNativeCompressionGroupedResidual432 F L hL hn U0 rm a

/-- Same raw path field on the residual's original occurrence type;
only residual read/weight decoration changes, not the coefficient. -/
def actualOldNativeGroupedRawField432 (f:ActualNativePathField432 F.raw X):
    ActualNativePathField432 Ares X:=fun i j p x=>f i j p x

def actualOldNativeGroupedRawEnvelope432(P:ActualNativeCommonPathJetEnvelope432 F.raw):
    ActualNativeCommonPathJetEnvelope432 Ares where
  e0:=P.e0
  e1:=P.e1
  e2:=P.e2
  pos0:=P.pos0
  pos1:=P.pos1
  pos2:=P.pos2

theorem actualOldNativeGroupedRawBound432(f:ActualNativePathField432 F.raw X)
    (P:ActualNativeCommonPathJetEnvelope432 F.raw)(s:Set X)(hf:ActualNativeCommonFieldJetBound432 F.raw f P s):
    ActualNativeCommonFieldJetBound432 Ares (actualOldNativeGroupedRawField432 F L hL hn U0 rm a f)
      (actualOldNativeGroupedRawEnvelope432 F L hL hn U0 rm a P) s:=
  ⟨hf.smooth,hf.value,hf.first,hf.second⟩

/-- Original flat/canonical compensating color block minus the literal
raw field on the SAME occurrence, not a disjoint collection. The map C
is the actual column chart projection in the physical consumer. -/
def actualOldNativeGroupedResidualField432(f:ActualNativePathField432 F.raw X)(C:X→L[ℝ]E):
    ActualNativePathField432 Ares X:=
  actualNativeCommonLabelSubField432 Ares
    (actualNativePathFieldPullback432 Ares (actualOldNativeGroupedCompensatorField432 F L hL hn U0 rm a) C)
    (actualOldNativeGroupedRawField432 F L hL hn U0 rm a f)

def actualOldNativeGroupedResidualEnvelope432(P:ActualNativeCommonPathJetEnvelope432 F.raw)(K:ℝ)(hK:0≤K):
    ActualNativeCommonPathJetEnvelope432 Ares:=
  actualNativeCommonLabelSubEnvelope432 Ares
    (actualOldNativeGroupedCompensatorEnvelope432 F L hL hn U0 rm a K hK)
    (actualOldNativeGroupedRawEnvelope432 F L hL hn U0 rm a P)

theorem actualOldNativeGroupedResidualFieldBound432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (f:ActualNativePathField432 F.raw X)(P:ActualNativeCommonPathJetEnvelope432 F.raw)(s:Set X)
    (π:X→L[ℝ]E)(hπ:‖π‖≤1)(hmap:MapsTo π s (Metric.closedBall (0:E) R))
    (hf:ActualNativeCommonFieldJetBound432 F.raw f P s):
    ActualNativeCommonFieldJetBound432 Ares (actualOldNativeGroupedResidualField432 F L hL hn U0 rm a f π)
      (actualOldNativeGroupedResidualEnvelope432 F L hL hn U0 rm a P (4*(B+C+B^2)) (by positivity)) s:=
  actualNativeCommonLabelSubBound432 Ares _ _ _ _ s
    ((actualOldNativeGroupedCompensatorCommonBound432 F L hL hn U0 rm a R B C hB hC hFrame).pullback π hπ s hmap)
    (actualOldNativeGroupedRawBound432 F L hL hn U0 rm a f P s hf)

def actualOldNativeGroupedRawFlatAt432(f:ActualNativePathField432 F.raw X)(x:X):
    ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read:=
  ⟨actualNativePathFieldAt432 F.raw f x,F.flat,F.shape,F.sameLift⟩

theorem actualOldNativeGroupedResidualFieldAt432(f:ActualNativePathField432 F.raw X)(π:X→L[ℝ]E)(x:X):
    actualNativePathFieldAt432 Ares (actualOldNativeGroupedResidualField432 F L hL hn U0 rm a f π) x=
      actualOldNativeCompressionGroupedResidual432 (actualOldNativeGroupedRawFlatAt432 F f x) L hL hn (Uexp (π x)) rm a:=rfl
#print axioms actualOldNativeGroupedResidualFieldBound432
#print axioms actualOldNativeGroupedResidualFieldAt432
end
end Step17Source.Occupied.Marked
