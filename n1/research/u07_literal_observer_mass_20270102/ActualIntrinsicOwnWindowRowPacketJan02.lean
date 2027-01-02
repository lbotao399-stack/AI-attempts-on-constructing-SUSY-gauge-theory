import ActualIntrinsicSelectedRowReadReplayJan02
import B7ActualOldAffineCurrentWindowPhysicalRead432

/-! Exact primitive own-window packet coverage: if a
literal actual possible selected row touches an actual
active requested window column, its original full F and
active L source operands appear in the actual pregraph
packet. No extraction by numeric nonzero and no inactive
matrix entry added as a raw numerical read. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "AP"=>ActualOldAffineReadPacket432 N M
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Row"=>ActualOldAllChannelInputRow432 N M

/-- Literal fieldwise dependency containment, not a value
or norm comparison. -/
def actualIntrinsicAffinePacketSubJan02(A B:AP):Prop:=
  A.copied⊆B.copied∧A.held⊆B.held∧A.qbar⊆B.qbar∧A.frozen⊆B.frozen∧
    A.columns⊆B.columns∧A.mean⊆B.mean

local notation A "⊆ₚ" B=>actualIntrinsicAffinePacketSubJan02 A B

theorem actualIntrinsicAffinePacketSubTransJan02(A B C:AP)(h:A⊆ₚB)(h':B⊆ₚC):A⊆ₚC:=by
  rcases h with ⟨hc,hh,hq,hf,hx,hm⟩
  rcases h' with ⟨hc',hh',hq',hf',hx',hm'⟩
  exact ⟨hc.trans hc',hh.trans hh',hq.trans hq',hf.trans hf',hx.trans hx',hm.trans hm'⟩

theorem actualIntrinsicAffinePacketUnionLeftJan02(A B:AP):A⊆ₚactualOldAffinePacketUnion432 A B:=by
  exact ⟨Finset.subset_union_left,Finset.subset_union_left,Finset.subset_union_left,
    Finset.subset_union_left,Finset.subset_union_left,Finset.subset_union_left⟩

theorem actualIntrinsicAffinePacketUnionRightJan02(A B:AP):B⊆ₚactualOldAffinePacketUnion432 A B:=by
  exact ⟨Finset.subset_union_right,Finset.subset_union_right,Finset.subset_union_right,
    Finset.subset_union_right,Finset.subset_union_right,Finset.subset_union_right⟩

theorem actualIntrinsicAffinePacketBiUnionJan02{K:Type}(s:Finset K)(P:K→AP)(k:K)(hk:k∈s):
    P k⊆ₚactualOldAffinePacketBiUnion432 s P:=by
  classical
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    intro e he <;> exact Finset.mem_biUnion.mpr ⟨k,hk,he⟩

variable {I J Seed:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J][DecidableEq J][Fintype Seed]
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)(R:ℕ)(sites:Seed→Finset (NativeSite M.val))
variable (r:ℝ)(tree:Link N.val→Bool)(tc rsel:ℝ)
variable (w:Windows J Col)
local notation "FRead" a=>actualOldAffineFRead432 T cutC R sites r tree tc rsel a
local notation "LRead" a q=>actualOldAffineLRead432 T R a q
local notation "Pact" a=>actualOldAffineActivePotential432 T R sites r tree a
local notation "Prim" q=>actualOldAffineColumnPrimitiveRead432 T cutC R sites r tree tc rsel q
local notation "Q" q=>actualOldAffineColumnWindowRoster432 w q
local notation "Win" q=>actualOldAffinePacketBiUnion432 (Q q)
  (actualOldAffineWindowPrimitive432 T cutC R sites r tree tc rsel)

/-- Actual original selected row registered by a true
active-potential column. Both original full F and all
active-potential L packets occur before own window union. -/
theorem actualIntrinsicColumnFReadIncludedJan02(a:Row)(x:Col)
    (hs:actualOldAffineRowSelected432 T R sites r tree a=true)(hx:x∈Pact a):
    FRead a⊆ₚPrim x:=by
  classical
  unfold actualOldAffineColumnPrimitiveRead432
  have h:a∈(Finset.univ.filter (fun a:Row=>actualOldAffineRowSelected432 T R sites r tree a=true∧x∈Pact a)):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hx⟩
  exact actualIntrinsicAffinePacketSubTransJan02 _ _ _
    (actualIntrinsicAffinePacketUnionLeftJan02 _ _)
    (actualIntrinsicAffinePacketBiUnionJan02 _ _ a h)

theorem actualIntrinsicColumnLReadIncludedJan02(a:Row)(x q:Col)
    (hs:actualOldAffineRowSelected432 T R sites r tree a=true)(hx:x∈Pact a)(hq:q∈Pact a):
    LRead a q⊆ₚPrim x:=by
  classical
  unfold actualOldAffineColumnPrimitiveRead432
  have h:a∈(Finset.univ.filter (fun a:Row=>actualOldAffineRowSelected432 T R sites r tree a=true∧x∈Pact a)):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hx⟩
  apply actualIntrinsicAffinePacketSubTransJan02 _ _ _
    (actualIntrinsicAffinePacketBiUnionJan02 _ _ q hq)
  exact actualIntrinsicAffinePacketSubTransJan02 _ _ _
    (actualIntrinsicAffinePacketUnionRightJan02 _ _)
    (actualIntrinsicAffinePacketBiUnionJan02 _ _ a h)

/-- Lift exact primitive inclusion through the original
fixed physical own-window roster of actual requested slot. -/
theorem actualIntrinsicOwnWindowFReadIncludedJan02(i:J)(a:Row)(x:Col)
    (hx:x∈w.patch i)(hs:actualOldAffineRowSelected432 T R sites r tree a=true)(hp:x∈Pact a):
    FRead a⊆ₚWin (w.loc i):=by
  apply actualIntrinsicAffinePacketSubTransJan02 _ _ _
    (actualIntrinsicColumnFReadIncludedJan02 T cutC R sites r tree tc rsel a x hs hp)
  exact actualIntrinsicAffinePacketBiUnionJan02 _ _ x
    (actualOldAffineOwnWindowRoster432 w i x hx)

theorem actualIntrinsicOwnWindowLReadIncludedJan02(i:J)(a:Row)(x:Col)
    (hx:x∈w.patch i)(hs:actualOldAffineRowSelected432 T R sites r tree a=true)(hp:x∈Pact a):
    LRead a x⊆ₚWin (w.loc i):=by
  apply actualIntrinsicAffinePacketSubTransJan02 _ _ _
    (actualIntrinsicColumnLReadIncludedJan02 T cutC R sites r tree tc rsel a x x hs hp hp)
  exact actualIntrinsicAffinePacketBiUnionJan02 _ _ x
    (actualOldAffineOwnWindowRoster432 w i x hx)

/-- Exact active-column membership from the actual native
window active locations and true selected physical mask.
No need to read an inactive matrix column's raw L. -/
theorem actualIntrinsicOwnWindowActivePotentialJan02(a:Row)(x:Col)
    (hpot:x.1∈actualOldAffinePotentialPhysical432 T R a)
    (ha:actualActiveLink sites step.L r tree x.1=true):
    x∈Pact a:=by
  unfold actualOldAffineActivePotential432
  exact Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨hpot,by simpa using ha⟩,Finset.mem_univ _⟩

/-- All original per-row numeric read agreements for one
true own window are recovered from agreement on the one
literal original affine packet's copied, held, qbar and
frozen fields. This is a real packet containment, not a
claim that the packet's held field equals independently
chosen outer data. -/
variable (U U':Config N.val)(V0 V1 Q0 Q1:Config M.val)(UF UF':Config N.val)
variable (i:J)
variable (hc:∀e∈(Win (w.loc i)).copied,U e=U' e)
variable (hh:∀e∈(Win (w.loc i)).held,V0 e=V1 e)
variable (hq:∀e∈(Win (w.loc i)).qbar,Q0 e=Q1 e)
variable (hf:∀e∈(Win (w.loc i)).frozen,UF e=UF' e)

theorem actualIntrinsicOwnWindowLSourceAgreementJan02(a:Row)(x:Col)
    (hx:x∈w.patch i)(hs:actualOldAffineRowSelected432 T R sites r tree a=true)
    (hp:x.1∈actualOldAffinePotentialPhysical432 T R a)
    (ha:actualActiveLink sites step.L r tree x.1=true):
    ∀e∈(LRead a x).copied,U e=U' e:=by
  have hi:=actualIntrinsicOwnWindowLReadIncludedJan02 T cutC R sites r tree tc rsel w i a x hx hs
    (actualIntrinsicOwnWindowActivePotentialJan02 T R sites r tree a x hp ha)
  intro e he
  exact hc e (hi.1 he)

theorem actualIntrinsicOwnWindowFSourceAgreementJan02(a:Row)(x:Col)
    (hx:x∈w.patch i)(hs:actualOldAffineRowSelected432 T R sites r tree a=true)
    (hp:x.1∈actualOldAffinePotentialPhysical432 T R a)
    (ha:actualActiveLink sites step.L r tree x.1=true):
    (∀e∈(FRead a).copied,U e=U' e)∧
    (∀e∈(FRead a).held,V0 e=V1 e)∧
    (∀e∈(FRead a).qbar,Q0 e=Q1 e)∧
    (∀e∈(FRead a).frozen,UF e=UF' e):=by
  have hi:=actualIntrinsicOwnWindowFReadIncludedJan02 T cutC R sites r tree tc rsel w i a x hx hs
    (actualIntrinsicOwnWindowActivePotentialJan02 T R sites r tree a x hp ha)
  exact ⟨fun e he=>hc e (hi.1 he),fun e he=>hh e (hi.2.1 he),
    fun e he=>hq e (hi.2.2.1 he),fun e he=>hf e (hi.2.2.2.1 he)⟩

/-- Direct original current-packet held projection. Unlike
physical raw UF reads, a copied argument is *always* the
literal centered replica, even if the corresponding
physical raw link is frozen. The original packet includes
all copied crossings and all identity-channel Qbar MID
copied crossings, with no active Z added for this read. -/
theorem actualIntrinsicAffinePacketCopiedHeldReplayJan02
    (P:AP)(V V':Config M.val)
    (h:∀b∈(actualOldAffinePacketCurrent432 T w P).held,V b=V' b)
    (e:Link N.val)
    (he:e∈P.copied∪actualOldAffineQbarCopiedReads432 T P):
    actualOldOrdinaryCopiedField432 N step.L V e=
      actualOldOrdinaryCopiedField432 N step.L V' e:=by
  unfold actualOldOrdinaryCopiedField432 centeredReplica
  by_cases hcross:crosses step.L e.1 e.2
  · simp only [hcross,if_true]
    apply h
    unfold actualOldAffinePacketCurrent432
    apply Finset.mem_union_right
    unfold actualOldCopiedActualCoarseRead432
    exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,by simpa using hcross⟩,rfl⟩
  · simp [hcross]

theorem actualIntrinsicAffinePacketHeldReplayJan02
    (P:AP)(V V':Config M.val)
    (h:∀b∈(actualOldAffinePacketCurrent432 T w P).held,V b=V' b):
    ∀b∈P.held,V b=V' b:=by
  intro b hb
  exact h b (by exact Finset.mem_union_left _ hb)

theorem actualIntrinsicAffinePacketQbarMIDCopiedReplayJan02
    (P:AP)(V V':Config M.val)
    (h:∀b∈(actualOldAffinePacketCurrent432 T w P).held,V b=V' b)
    (b:Link M.val)(hb:b∈P.qbar)
    (e:Link N.val)(he:e∈T.physicalDQReads actualFirstIdentityChannel432 b):
    actualOldOrdinaryCopiedField432 N step.L V e=
      actualOldOrdinaryCopiedField432 N step.L V' e:=by
  apply actualIntrinsicAffinePacketCopiedHeldReplayJan02 T w P V V' h e
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨b,hb,he⟩

end
end Step17Source.Occupied.Marked
