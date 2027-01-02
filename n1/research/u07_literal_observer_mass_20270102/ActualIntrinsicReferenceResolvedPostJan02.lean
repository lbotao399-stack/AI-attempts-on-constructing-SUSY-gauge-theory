import ActualIntrinsicReferenceResolvedWickJan02
import ActualExplicitSelectedScalarRootRebindJan02
import B7ActualOldNativeCoarseSelectedPost432
import ActualExplicitIntrinsicRegionalScalarKeyJan02

/-! Actual D and base scalar finite root transports between one
fixed pre-sector reference and reconstructed sample chart.
Original native coarse cut is the same at both endpoints.
The logarithm root keeps its original physical compression
anchor and numbered contour label. R/J/Scl/Iin use the
original fixed structural keys, not current numeric values.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open OriginalActualCompletePathMatrix948
open Paper.ActualAuthorGeneratedExteriorRead432
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
section Graph
variable {I J X Y:Type}
variable {A B:ActualCountableColorPath I J Read}
variable (u:ActualOldColorPathLiftIso432 A B)(K:∀i j,Finset (A.Path i j))
variable (f:X≃I×Fin 3)(g:Y≃J×Fin 3)

def actualIntrinsicResolvedGraphShapeJan02:
    ActualIntrinsicFiniteShapeIsoJan02
      (actualOldResolvedColorPath432 A K f g).bank
      (actualOldResolvedColorPath432 B (fun i j=>(K i j).map ((u.shape i j).toEmbedding)) f g).bank:=
  fun i j=>actualIntrinsicMappedFinsetEquivJan02 (u.shape (f i).1 (g j).1) (K (f i).1 (g j).1)
end Graph

section Scalar
variable (A F A' F':ActualRootContourPathFamily (SpinCompression N M) Read)
variable (u:ActualOldColorPathLiftIso432 (A.bank 0) (A'.bank 0))
variable (ρ:∀i,(A.bank 0).Path i i≃(F.bank 0).Path i i)
variable (ρ':∀i,(A'.bank 0).Path i i≃(F'.bank 0).Path i i)
variable (K:Finset (ActualPhysicalContourRootKey A))
variable (L:ℕ)(cutC:Paper.Lattice M)(lo hi:ℝ)
local notation "v"=>Equiv.sigmaCongrRight (fun i=>u.shape i i)
local notation "K'"=>K.map v.toEmbedding
local notation "vK"=>actualIntrinsicMappedFinsetEquivJan02 v K
local notation "Log"=>actualPhysicalContourScalarFiniteBank A F ρ L cutC lo hi K
local notation "Log'"=>actualPhysicalContourScalarFiniteBank A' F' ρ' L cutC lo hi K'

/-- The actual finite diagonal contour root maps the retained
numbered path and leaves its physical parent root unchanged.
Only raw anchor preservation is asserted, not its coefficient. -/
def actualIntrinsicResolvedLogShapeJan02:
    ActualIntrinsicFiniteShapeIsoJan02 Log Log':=by
  intro i j
  exact {
    toFun:=fun p=>⟨vK p.val,p.property.1,p.property.2⟩
    invFun:=fun q=>⟨vK.symm q.val,q.property.1,q.property.2⟩
    left_inv:=fun p=>Subtype.ext (vK.symm_apply_apply p.val)
    right_inv:=fun q=>Subtype.ext (vK.apply_symm_apply q.val) }

variable (a:ℝ)(s:ActualSmoothOccupiedStep)
variable (Scl Scl' Iin Iin':PathMatrix (Slot M) (Slot M))
variable (T T':ActualStationaryScalarTensor M)(W W':Paper.GaugeField M)
variable (keepR:Finset (ScalarRootKey M))(keepJ:Finset (UnitRootKey M))
variable (gaugeOut:List ActualOrdinaryHistoryStep)(σout:ℝ)
variable (hScl:ActualIntrinsicFiniteShapeIsoJan02 Scl Scl')
variable (hIin:ActualIntrinsicFiniteShapeIsoJan02 Iin Iin')
local notation "SL"=>explicitPositiveScalarBank a s cutC A F ρ K Scl Iin T W keepR keepJ gaugeOut σout lo hi
local notation "SL'"=>explicitPositiveScalarBank a s cutC A' F' ρ' K' Scl' Iin' T' W' keepR keepJ gaugeOut σout lo hi

/-- Preserve the exact additive R/J/Log/Scl/Iin branch and
negative/positive scalar multiplication does not modify
the underlying path type. Iin and Scl same original fixed
keys are separately reconstructed by the actual caller. -/
def actualIntrinsicResolvedBaseScalarShapeJan02:
    ActualIntrinsicFiniteShapeIsoJan02 SL SL':=
  fun i j=>Equiv.sumCongr (Equiv.sumCongr
    (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _))
      (actualIntrinsicResolvedLogShapeJan02 A F A' F' u ρ ρ' K L cutC lo hi i j))
    (hScl i j)) (hIin i j)
end Scalar

section Native
variable {Chart:Type}
local notation "PS"=>Paper.ActualAuthorGeneratedExteriorRead432.Slot M
variable (cut:Paper.Lattice M)(A B:ActualHeldPathFamily Chart PS PS)
variable (u:ActualIntrinsicFiniteShapeIsoJan02 A.shape B.shape)
def actualIntrinsicNativePostShapeJan02:
    ActualIntrinsicFiniteShapeIsoJan02
      (actualOldNativeCoarseHeldPath432 M cut A).shape
      (actualOldNativeCoarseHeldPath432 M cut B).shape:=
  fun i j=>u (actualOldNativeAuthorCoarseSlot432 M cut i) (actualOldNativeAuthorCoarseSlot432 M cut j)
end Native

section IntrinsicScalar
open Step17Source.Occupied.IntrinsicRegionalScalarKeyJan02
variable {Seed Z:Type}[Fintype Seed][DecidableEq Seed]
variable (Base0 Base1 Reg0 Reg1:PathMatrix Z Z)
variable (base:ActualIntrinsicFiniteShapeIsoJan02 Base0 Base1)
variable (reg:ActualIntrinsicFiniteShapeIsoJan02 Reg0 Reg1)
/-- The genuine pre-sector regional syntax owner key is retained.
No comparison of current physical region ranks or zeros. -/
def actualIntrinsicReferenceScalarShapeJan02:
    ActualIntrinsicFiniteShapeIsoJan02
      (intrinsicScalarShape (Seed:=Seed) Base0 Reg0)
      (intrinsicScalarShape (Seed:=Seed) Base1 Reg1):=
  fun i j=>Equiv.sumCongr (base i j)
    (Equiv.prodCongr (Equiv.refl _) (reg i j))
end IntrinsicScalar

end
end Step17Source.Occupied.Marked
