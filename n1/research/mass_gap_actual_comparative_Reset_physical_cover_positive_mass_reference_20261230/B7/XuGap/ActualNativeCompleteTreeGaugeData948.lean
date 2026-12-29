import XuGap.ActualNativeCompleteTreeTagReindex948
import XuGap.ActualStationaryRawHaarGaugeChart944

/-! The literal original CompleteRawStep with every actually
retained tree tag. The data fields are precisely the old complete
tree-cylinder premises. A common comparison applies the genuine
endpoint gauge multiplications after all three tag tuples are held. -/
namespace XuGap.ActualNativeCompleteTreeGaugeData948
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (Site Link SU2 gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteTreeCylinder944
open XuGap.ActualNativeCompleteTreeTagReindex948
open XuGap.ActualStationaryRawHaarGaugeChart944
variable {n m:ℕ} {A B T I J:Type} [Fintype A] [Fintype B] [Fintype T] [Fintype I] [Fintype J]
variable {S O:Type*} {β:ℝ}
noncomputable section

structure CompleteTreeData (p:Site m→Prop)(r:Link m→Prop)(q:Site m→Prop)
    [DecidablePred p][DecidablePred r][DecidablePred q] where
  D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T) (K:=I⊕J) S O β
  state:S
  w:Site m→T→ℝ
  hw:∀ k,∑ a,w k a=1
  hTree:∀ i j k,D.t state (D.U state) i j k=∏ z,w z (k z)
  bLocal:({z:Site m//p z}→A)→{e:Link m//r e}→B→ℝ
  hB:∀ i (e:{e:Link m//r e}) a,D.b state (D.U state) i e a=
      bLocal (fun z=>i z) e a
  qLocal:({z:Site m//p z}→A)→({e:Link m//r e}→B)→({z:Site m//q z}→T)→I→SU2
  hQ:∀ R:OriginalWholeTag944 m A B (Site m→T),D.Q state R∘Sum.inl=
      qLocal (fun z=>R.1 z) (fun e=>R.2.1 e) (fun z=>R.2.2 z)
  F:O→ℂ
  hF:D.Adm F
  f:({z:Site m//p z}→A)→({e:Link m//r e}→B)→({z:Site m//q z}→T)→(I→SU2)→ℂ
  hRead:∀ R V,F (D.out state R V)=
      f (fun z=>R.1 z) (fun e=>R.2.1 e) (fun z=>R.2.2 z) (V∘Sum.inl)

variable {p:Site m→Prop}{r:Link m→Prop}{q:Site m→Prop}
variable [DecidablePred p][DecidablePred r][DecidablePred q]

local notation "DType" => CompleteTreeData (n:=n) (A:=A) (B:=B) (T:=T) (I:=I) (J:=J) (S:=S) (O:=O) (β:=β) p r q

def CompleteTreeData.fullRead (D:DType):ℂ:=D.D.read D.F D.state

def CompleteTreeData.siteWeight (D:DType):{z:Site m//p z}→A→ℂ:=
  fun z a=>(D.D.s D.state (D.D.U D.state) z a:ℂ)

def CompleteTreeData.bondWeight (D:DType):({z:Site m//p z}→A)→{e:Link m//r e}→B→ℂ:=
  fun i e a=>(D.bLocal i e a:ℂ)

def CompleteTreeData.treeWeight (D:DType):{z:Site m//q z}→T→ℂ:=
  fun z a=>(D.w z a:ℂ)

def CompleteTreeData.localRead (D:DType):({z:Site m//p z}→A)→({e:Link m//r e}→B)→({z:Site m//q z}→T)→ℂ:=
  fun i j k=>∫ V:I→SU2,D.f i j k V*(originalRawRosterDensity944 β (D.qLocal i j k) V:ℂ)
    ∂(Measure.pi fun _ :I=>gaugeHaar)

theorem CompleteTreeData.full_eq (D:DType)(hβ:0≤β):
    D.fullRead=completeTreeValue D.siteWeight D.bondWeight D.treeWeight D.localRead:=
  complete_raw_retained_tree_cylinder D.D hβ D.state p r q D.w D.hw D.hTree
    D.bLocal D.hB D.qLocal D.hQ D.F D.hF D.f D.hRead

end
end XuGap.ActualNativeCompleteTreeGaugeData948

#print axioms XuGap.ActualNativeCompleteTreeGaugeData948.CompleteTreeData.full_eq
