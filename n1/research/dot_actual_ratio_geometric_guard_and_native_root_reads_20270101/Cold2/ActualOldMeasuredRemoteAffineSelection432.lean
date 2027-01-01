import ActualOldMeasuredPhysicalTreeFromNative432
import ActualOldSharedDQPhysicalCrossingRead432

/-! Direct original OLD measured same-forest remote affine selected
rows. The complete physical DQ numerical potential contains its
own true crossing sample, and the physical fine row potential
contains the actual four stored edges. The selected callback is
S's measured tree, not an independently chosen mask. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Read It J Seed Row:Type}[Fintype It][Nonempty It][DecidableEq It]
  [Fintype J][Nonempty J][DecidableEq J]
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "s" => S.source.measured.template.common.gaugeStep
local notation "hNM" => S.source.measured.template.common.hNM
local notation "cut" => S.source.measured.template.common.cutF
variable (tag:Site M.val→FrameOrder)
variable (hForest:S.source.measured.template.common.forest=
      actualOldNativeAuxiliaryForest432 s.L s.hL hNM tag)
variable (sites:Seed→Finset(NativeSite M.val))(r:ℝ)
variable (potential:Row→Finset(Link N.val))(p:Row)
variable (hfar:∀e∈potential p,∀u:Seed,∀y∈sites u,
  10*r<dist (nativeCenteredParent (m:=M.val) s.L e.1) y∧
  10*r<dist (nativeCenteredParent (m:=M.val) s.L (advance e.1 e.2)) y)

theorem actualOldMeasuredRemoteFineSelected432(hN:1<N.val)
    (x:Site N.val)(i j:Fin 4)(hij:i≠j)
    (hpot:actualOldPhysicalFaceEdges432 x i j⊆potential p):
    actualGeneratedSelectedRow sites s.L r (actualOldMeasuredPhysicalTree432 S) potential p=true:=
  actualOldRemoteFaceSelected432 sites r s.L s.hL hNM tag hN (actualOldMeasuredPhysicalTree432 S)
    (actualOldMeasuredPhysicalTreeFromNative432 S tag hForest) potential p x i j hij hpot hfar

variable {V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) s hNM cut V)

theorem actualOldMeasuredRemoteNoiseSelected432(hodd:2*((s.L-1)/2)=s.L-1)
    (hM:1<M.val)(h:ActualFirstSignedChannel432)(b:Link M.val)
    (hpot:T.physicalDQReads h b⊆potential p):
    actualGeneratedSelectedRow sites s.L r (actualOldMeasuredPhysicalTree432 S) potential p=true:=by
  obtain ⟨e,he,hcross⟩:=actualOldSharedDQPhysicalCrossingRead432 T hodd hM h b
  have hep:=hpot he
  exact actualOldRemoteCrossingSelected432 sites r s.L s.hL hNM tag
    (actualOldMeasuredPhysicalTree432 S) (actualOldMeasuredPhysicalTreeFromNative432 S tag hForest)
    potential p e hep hcross (hfar e hep)

end
end Step17Source.Occupied.Marked
