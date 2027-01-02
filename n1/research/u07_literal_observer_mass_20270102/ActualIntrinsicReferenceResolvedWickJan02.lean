import ActualIntrinsicReferenceMeasuredKeepJan02
import B7ActualOldResolvedWickSiteCommonExternalFiber432

/-! Fixed reference finite keeps transported to actual sampled
resolved primitive banks. Each native tensor endpoint is
pulled back to the original spin-zero geometric keep before
mapping through the actual cross-sample lift iso. This avoids
an unproved commutative square between arbitrary external
fiber choices. Label transport only, not coefficient equality.
Source-only, native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948
noncomputable section
variable {α β:Type}
def actualIntrinsicMappedFinsetEquivJan02 (u:α≃β)(K:Finset α):
    K≃K.map u.toEmbedding where
  toFun p:=⟨u p.val,Finset.mem_map.mpr ⟨p.val,p.property,rfl⟩⟩
  invFun q:=⟨u.symm q.val,by
    obtain ⟨v,hv,he⟩:=Finset.mem_map.mp q.property
    rw [←he]
    simpa using hv⟩
  left_inv p:=Subtype.ext (u.symm_apply_apply p.val)
  right_inv q:=Subtype.ext (u.apply_symm_apply q.val)

variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {A B:ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
variable (a:ActualOldColorPathExternalFiber432 A Prod.fst Prod.fst)
variable (b:ActualOldColorPathExternalFiber432 B Prod.fst Prod.fst)
variable (u:ActualOldColorPathLiftIso432 A B)
variable (K:ActualOldPhysicalSitePathKeep432 A)
local notation "KB"=>fun x y=>(K x y).map ((u.shape _ _).toEmbedding)

/-- Actual finite color primitive on literal physical endpoint
equivalences. Same spin-zero retained geometry on both sides. -/
def actualIntrinsicResolvedPrimitiveShapeJan02
    {I J:Type}(f:I≃SpinSite N×Fin 3)(g:J≃SpinSite M×Fin 3)(i:I)(j:J):
    (actualOldResolvedColorPath432 A (actualOldPhysicalSitePullKeep432 a K) f g).bank.Path i j≃
    (actualOldResolvedColorPath432 B (actualOldPhysicalSitePullKeep432 b KB) f g).bank.Path i j:=
  let i' := (f i).1
  let j' := (g j).1
  ((actualOldTensorGeometryKeepEquiv432 A Prod.fst Prod.fst a
      actualOldPhysicalSiteSpinZero432 actualOldPhysicalSiteSpinZero432
      (fun _=>rfl) (fun _=>rfl) K i' j').symm).trans
    ((actualIntrinsicMappedFinsetEquivJan02 (u.shape _ _) (K i'.1 j'.1)).trans
      (actualOldTensorGeometryKeepEquiv432 B Prod.fst Prod.fst b
        actualOldPhysicalSiteSpinZero432 actualOldPhysicalSiteSpinZero432
        (fun _=>rfl) (fun _=>rfl) KB i' j'))

section Nine
variable {WR WA:ActualPhysicalWickPrimitiveBank N M Read}
variable (u:ActualIntrinsicWickLiftIsoJan02 WR WA)
variable (wR:ActualOldWickPrimitiveExternal432 WR)(wA:ActualOldWickPrimitiveExternal432 WA)
variable (K:ActualOldWickSiteCommonKeep432 WR)
variable (L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
local notation "KW"=>actualIntrinsicWickKeepCrossSampleJan02 u K
local notation "R"=>actualOldResolveWick432 N M L cutF cutC WR (actualOldWickSiteCommonSelection432 wR K)
local notation "A"=>actualOldResolveWick432 N M L cutF cutC WA (actualOldWickSiteCommonSelection432 wA KW)
local notation "f"=>actualOldCenteredFineSlotEquiv432 N L cutF
local notation "g"=>actualOldCenteredCoarseSlotEquiv432 M cutC
abbrev ActualIntrinsicFiniteShapeIsoJan02 {I J:Type}(A B:PathMatrix I J):=
  ∀i j,A.Path i j≃B.Path i j

structure ActualIntrinsicResolvedWickShapeJan02 (R A:ActualOldResolvedWick432 N M Read) where
  Pplus:ActualIntrinsicFiniteShapeIsoJan02 R.Pplus.bank A.Pplus.bank
  J:ActualIntrinsicFiniteShapeIsoJan02 R.J.bank A.J.bank
  Pminus:ActualIntrinsicFiniteShapeIsoJan02 R.Pminus.bank A.Pminus.bank
  P:ActualIntrinsicFiniteShapeIsoJan02 R.P.bank A.P.bank
  Pc:ActualIntrinsicFiniteShapeIsoJan02 R.Pc.bank A.Pc.bank
  M0:ActualIntrinsicFiniteShapeIsoJan02 R.M0.bank A.M0.bank
  Mc:ActualIntrinsicFiniteShapeIsoJan02 R.Mc.bank A.Mc.bank
  Ep:ActualIntrinsicFiniteShapeIsoJan02 R.Ep.bank A.Ep.bank
  Eh:ActualIntrinsicFiniteShapeIsoJan02 R.Eh.bank A.Eh.bank

def actualIntrinsicResolvedWickShapeFromReferenceJan02:
    ActualIntrinsicResolvedWickShapeJan02 R A where
  Pplus:=actualIntrinsicResolvedPrimitiveShapeJan02 wR.plus wA.plus u.Pplus K.Pplus f f
  J:=actualIntrinsicResolvedPrimitiveShapeJan02 wR.J wA.J u.J K.J f f
  Pminus:=actualIntrinsicResolvedPrimitiveShapeJan02 wR.minus wA.minus u.Pminus K.Pminus f f
  P:=actualIntrinsicResolvedPrimitiveShapeJan02 wR.projection wA.projection u.P K.P f f
  Pc:=actualIntrinsicResolvedPrimitiveShapeJan02 wR.complement wA.complement u.Pc K.Pc f f
  M0:=actualIntrinsicResolvedPrimitiveShapeJan02 wR.internal wA.internal u.M0 K.M0 f f
  Mc:=actualIntrinsicResolvedPrimitiveShapeJan02 wR.internalComplement wA.internalComplement u.Mc K.Mc f f
  Ep:=actualIntrinsicResolvedPrimitiveShapeJan02 wR.particle wA.particle u.Ep K.Ep g f
  Eh:=actualIntrinsicResolvedPrimitiveShapeJan02 wR.hole wA.hole u.Eh K.Eh f g
end Nine

section Compose
open OriginalActualThreeListPhysicalPaths851 OriginalActualThreeListOpenPairPaths851
open OriginalOffcapInheritedThreeListPair948
namespace ActualIntrinsicFiniteShapeIsoJan02
variable {I J K:Type}
def refl (A:PathMatrix I J):ActualIntrinsicFiniteShapeIsoJan02 A A:=fun _ _=>Equiv.refl _
def mul [Fintype J]{A A':PathMatrix I J}{B B':PathMatrix J K}
    (a:ActualIntrinsicFiniteShapeIsoJan02 A A')(b:ActualIntrinsicFiniteShapeIsoJan02 B B'):
    ActualIntrinsicFiniteShapeIsoJan02 (mulPath A B) (mulPath A' B'):=
  fun i k=>Equiv.sigmaCongrRight (fun j=>Equiv.prodCongr (a i j) (b j k))
def transpose {A A':PathMatrix I J}(a:ActualIntrinsicFiniteShapeIsoJan02 A A'):
    ActualIntrinsicFiniteShapeIsoJan02 (transposePath A) (transposePath A'):=fun j i=>a i j
def adj {A A':PathMatrix I J}(a:ActualIntrinsicFiniteShapeIsoJan02 A A'):
    ActualIntrinsicFiniteShapeIsoJan02 (adjPath A) (adjPath A'):=fun j i=>a i j
def add {A A' B B':PathMatrix I J}
    (a:ActualIntrinsicFiniteShapeIsoJan02 A A')(b:ActualIntrinsicFiniteShapeIsoJan02 B B'):
    ActualIntrinsicFiniteShapeIsoJan02 (addPath A B) (addPath A' B'):=
  fun i j=>Equiv.sumCongr (a i j) (b i j)
def col {A A':PathMatrix I J}{B B':PathMatrix I K}
    (a:ActualIntrinsicFiniteShapeIsoJan02 A A')(b:ActualIntrinsicFiniteShapeIsoJan02 B B'):
    ActualIntrinsicFiniteShapeIsoJan02 (colPath A B) (colPath A' B'):=by
  intro i j;cases j with
  | inl j=>exact a i j
  | inr j=>exact b i j
def row {A A':PathMatrix J I}{B B':PathMatrix K I}
    (a:ActualIntrinsicFiniteShapeIsoJan02 A A')(b:ActualIntrinsicFiniteShapeIsoJan02 B B'):
    ActualIntrinsicFiniteShapeIsoJan02 (rowPath A B) (rowPath A' B'):=
  (a.transpose.col b.transpose).transpose
def continued(side:I→ActualList){A B:PathMatrix I I}(a:ActualIntrinsicFiniteShapeIsoJan02 A B):
    ActualIntrinsicFiniteShapeIsoJan02 (continuedPath side A) (continuedPath side B):=by
  classical
  intro i j
  by_cases h:side i=side j
  · simpa [continuedPath,chooseSource,h,antiPath] using Equiv.sumCongr (a i j) (a j i)
  · simpa [continuedPath,chooseSource,h] using a i j
end ActualIntrinsicFiniteShapeIsoJan02

variable {R A:ActualOldResolvedWick432 N M Read}(w:ActualIntrinsicResolvedWickShapeJan02 R A)
local notation "sid"=>ActualIntrinsicFiniteShapeIsoJan02.refl
local notation "creation"=>((w.Pplus.mul w.J).transpose.col
  ((w.Pc.col (sid zeroPath)).col ((sid unitPath).col (sid zeroPath))))
local notation "removal"=>(w.Pminus.row (((sid zeroPath).row w.P.adj).row
  ((sid zeroPath).row (sid unitPath))))
def actualIntrinsicResolvedOpenShapeJan02:
    ActualIntrinsicFiniteShapeIsoJan02 (actualOldResolvedOpen432 N M R).bank (actualOldResolvedOpen432 N M A).bank:=
  (w.Ep.mul creation).transpose.col (removal.mul w.Eh)
def actualIntrinsicResolvedPairShapeJan02:
    ActualIntrinsicFiniteShapeIsoJan02 (actualOldResolvedPair432 N M R).bank (actualOldResolvedPair432 N M A).bank:=
  (((removal.mul w.M0).mul creation).transpose.add ((removal.mul w.Mc).mul creation)).continued actualSide
end Compose

end
end Step17Source.Occupied.Marked
