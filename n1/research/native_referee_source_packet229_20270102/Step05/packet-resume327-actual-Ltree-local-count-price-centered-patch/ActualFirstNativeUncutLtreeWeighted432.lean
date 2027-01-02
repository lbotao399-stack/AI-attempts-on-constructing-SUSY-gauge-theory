import ActualFirstNativeUncutRowAnchor432
import ActualFirstNativeUncutFineRowSupport432
import ActualFirstNativePathMetric432

/-! Actual first Ltree matrix weighted row/column cap before period.
Each literal nonzero entry has a physical ordered support witness and
true point price from actual Q1/Wilson. Active columns are injected
into raw local sites×axis×color; rows inject into true anchors×labels.
No ambient lattice cardinal or separate analytic matrix assumption. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite (N*2).val):=nativeCoarseMetric (N*2).val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeLtreeReach432(L P:ℕ):ℕ:=2*(4*P+8*P+2*L)+1

def actualFirstNativeLtreePointCap432(L P:ℕ)(κ:ℝ):ℝ:=
    4+((1/Real.sqrt 384)*Real.sqrt κ)*((4*((8*P:ℕ):ℝ)+L)*2)

theorem actualFirstNativeUncutLtreeEntryLocal432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)(P:ℕ)(hPatch:∀h x i,|(S h).lift x i|≤(P:ℤ))
    (κ:ℝ)(r:ActualFirstNativeUncutRow432 N M)(j:↥(actualFirstNativeTreeActive432 N F))
    (hne:actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F r j≠0):
    ∃a:List Step,a.length≤actualFirstNativeLtreeReach432 L P ∧
      endSigned (actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r) a=j.val.1.1:=by
  rcases r with p|p
  · obtain ⟨_,a,ha,he⟩:=actualFirstNativeUncutLtreeFineSupport432 N M L J hL hNM cutF cutN S F κ p j hne
    exact ⟨a,ha.trans (by unfold actualFirstNativeLtreeReach432;omega),he⟩
  · exact (actualFirstNativeUncutLtreeNoiseSupport432 N M L J hL hNM cutF cutN S F P hPatch κ p.1 p.2.1 p.2.2 j hne).2

theorem actualFirstNativeUncutLtreeEntryCap432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)(P:ℕ)(hPatch:∀h x i,|(S h).lift x i|≤(P:ℤ))
    (κ:ℝ)(r:ActualFirstNativeUncutRow432 N M)(j:↥(actualFirstNativeTreeActive432 N F)):
    |actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F r j|≤actualFirstNativeLtreePointCap432 L P κ:=by
  rcases r with p|p
  · apply (actualFirstNativeUncutLtreeFinePrice432 N M L J hL hNM cutF cutN S F κ p j).trans
    unfold actualFirstNativeLtreePointCap432
    exact le_add_of_nonneg_right (by positivity)
  · exact (actualFirstNativeUncutLtreeNoisePrice432 N M L J hL hNM cutF cutN S F P hPatch κ p.1 p.2.1 p.2.2 j).trans (by unfold actualFirstNativeLtreePointCap432;linarith)

theorem actualFirstNativeUncutLtreeColLocalCount432(F:ActualAuxiliaryForestPaths (N*2).val)(root:Site (N*2).val)(R:ℕ):
    (Finset.univ.filter (fun j:↥(actualFirstNativeTreeActive432 N F)=>j.val.1.1∈actualFirstNativePathBall432 root R)).card≤(2*R+1)^4*12:=by
  classical
  let S:=Finset.univ.filter (fun j:↥(actualFirstNativeTreeActive432 N F)=>j.val.1.1∈actualFirstNativePathBall432 root R)
  let f:=fun j:↥(actualFirstNativeTreeActive432 N F)=>(j.val.1.1,j.val.1.2,j.val.2)
  have hInj:Function.Injective f:=by
    intro a b h
    have h1:a.val.1.1=b.val.1.1:=congrArg (fun q:Site (N*2).val×Fin 4×Fin 3=>q.1) h
    have h2:a.val.1.2=b.val.1.2:=congrArg (fun q:Site (N*2).val×Fin 4×Fin 3=>q.2.1) h
    have h3:a.val.2=b.val.2:=congrArg (fun q:Site (N*2).val×Fin 4×Fin 3=>q.2.2) h
    apply Subtype.ext
    exact Prod.ext (Prod.ext h1 h2) h3
  have h:=Finset.card_image_of_injective S hInj
  change S.card≤_
  rw [←h]
  calc
    _≤((actualFirstNativePathBall432 root R) ×ˢ (Finset.univ:Finset (Fin 4×Fin 3))).card:=by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hq
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).2,Finset.mem_univ _⟩
    _≤_:=by rw [Finset.card_product,Finset.card_univ]; simp only [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_le_mul_right _ (actualFirstNativePathBallCard432 root R)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutLtreeEntryLocal432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutLtreeEntryCap432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutLtreeColLocalCount432
