import ActualEmittedRetainedCoarseJan02
import ActualOldCurrentUsedColorSaturation432

/-! One genuine pregraph closure of every physical Used color's
own selected window. Its new raw links are only true frozen UF
inputs, and its explicit standardized z list is empty. Thus no
recursive additional active-coordinate expansion occurs.
Source candidate, original coimport pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N M:ℕ+}{I J Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)(R:ℕ)(sites:Seed→Finset (NativeSite M.val))
  (r:ℝ)(tree:Link N.val→Bool)(tc rsel:ℝ)
variable (w:Windows J (Link N.val×Fin 3))
local notation "AP"=>ActualOldAffineReadPacket432 N M
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val J
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Frozen"=>actualFrozenLink sites step.L r tree

private theorem affine_L_no_frozen (a:Row)(q:Col):
    (actualOldAffineLRead432 T R a q).frozen=∅:=by
  classical
  unfold actualOldAffineLRead432
  split <;> rfl

private theorem affine_F_true_frozen(a:Row)(e:Link N.val)
    (he:e∈(actualOldAffineFRead432 T cutC R sites r tree tc rsel a).frozen):
    Frozen e=true:=by
  classical
  simp only [actualOldAffineFRead432,actualOldAffinePacketUnion432,
    actualOldAffinePacketBiUnion432,actualOldAffineOffsetRead432,Finset.mem_union,
    Finset.not_mem_empty,false_or,Finset.mem_biUnion] at he
  rcases he with ⟨q,hq,heq⟩|he
  · rw [affine_L_no_frozen T R a q] at heq
    exact False.elim (Finset.not_mem_empty e heq)
  · exact (Finset.mem_filter.mp he).2

private theorem affine_primitive_true_frozen(q:Col)(e:Link N.val)
    (he:e∈(actualOldAffineColumnPrimitiveRead432 T cutC R sites r tree tc rsel q).frozen):
    Frozen e=true:=by
  classical
  unfold actualOldAffineColumnPrimitiveRead432 actualOldAffinePacketBiUnion432 at he
  obtain ⟨a,ha,he⟩:=Finset.mem_biUnion.mp he
  simp only [actualOldAffinePacketUnion432,actualOldAffinePacketBiUnion432,
    Finset.mem_union,Finset.mem_biUnion] at he
  rcases he with hF|⟨j,hj,hL⟩
  · exact affine_F_true_frozen T cutC R sites r tree tc rsel a e hF
  · rw [affine_L_no_frozen T R a j] at hL
    exact False.elim (Finset.not_mem_empty e hL)

theorem actualEmittedFullColumnRawTrueFrozenJan02(q:Col)(e:Link N.val)
    (he:e∈(actualOldAffineColumnFullCurrent432 T cutC R sites r tree tc rsel w q).raw):
    Frozen e=true:=by
  classical
  simp only [actualOldAffineColumnFullCurrent432,actualOldCurrentReadPacketUnion432,
    actualOldAffinePacketCurrent432,actualOldAffinePacketBiUnion432,Finset.union_empty] at he
  obtain ⟨j,hj,he⟩:=Finset.mem_biUnion.mp he
  exact affine_primitive_true_frozen T cutC R sites r tree tc rsel j e he

theorem actualEmittedUsedWindowRawTrueFrozenJan02(U:Finset J)(e:Link N.val)
    (he:e∈(actualEmittedUsedWindowPacketJan02 T cutC R sites r tree tc rsel w U).raw):
    Frozen e=true:=by
  classical
  unfold actualEmittedUsedWindowPacketJan02 at he
  generalize hU:U.toList=ls at he
  have hf(P:Packet)(hP:∀e∈P.raw,Frozen e=true)(l:List J)
      (e:Link N.val)(he:e∈(l.foldl
        (fun acc i=>actualOldCurrentReadPacketUnion432 acc
          (actualOldAffineColumnFullCurrent432 T cutC R sites r tree tc rsel w (w.loc i))) P).raw):
      Frozen e=true:=by
    induction l generalizing P with
    | nil=>exact hP e he
    | cons i l ih=>
      apply ih _ _ he
      intro f hf
      rcases Finset.mem_union.mp hf with h0|h1
      · exact hP f h0
      · exact actualEmittedFullColumnRawTrueFrozenJan02 T cutC R sites r tree tc rsel w (w.loc i) f h1
  exact hf {} (fun e he=>False.elim (Finset.not_mem_empty e he)) ls e he

/-- Exact finite consequence of the actual active-column roster:
adjoining any newly registered true frozen UF arguments changes
neither the raw color-saturated Used nor explicit active coordinates. -/
theorem actualEmittedFrozenAppendUsedSameJan02
    (hActive:∀i:J,Frozen (w.loc i).1=false)
    (raw extra:Finset (Link N.val))(zs:Finset J)
    (hExtra:∀e∈extra,Frozen e=true):
    actualOldUsedColorSaturated432 w (raw∪extra) zs=
      actualOldUsedColorSaturated432 w raw zs:=by
  classical
  ext i
  simp only [actualOldUsedColorSaturationMem432,Finset.mem_union]
  constructor
  · rintro ((hr|he)|hz)
    · exact Or.inl hr
    · have hf:=hExtra _ he
      rw [hActive i] at hf
      contradiction
    · exact Or.inr hz
  · rintro (hr|hz)
    · exact Or.inl (Or.inl hr)
    · exact Or.inr hz

/-- New deterministic per-key packet before graph: all own
numerical window sources plus actual nonfrozen crossing raw
replica dependencies. Every value is on the same physical
coarse held field, not a new repaired coarse token. -/
def actualEmittedKeyWindowClosureJan02
    (raw:Finset (Link N.val))(zs:Finset J):Packet:=
  let U:=actualOldUsedColorSaturated432 w raw zs
  let Q:=actualEmittedUsedWindowPacketJan02 T cutC R sites r tree tc rsel w U
  actualOldCurrentReadPacketUnion432 Q
    {held:=actualEmittedReplicaHeldJan02 step.L Frozen (raw∪Q.raw)}

theorem actualEmittedKeyWindowClosureZJan02(raw:Finset (Link N.val))(zs:Finset J):
    (actualEmittedKeyWindowClosureJan02 T cutC R sites r tree tc rsel w raw zs).z=∅:=by
  simp [actualEmittedKeyWindowClosureJan02,actualOldCurrentReadPacketUnion432,
    actualEmittedUsedWindowPacketNoZJan02]

theorem actualEmittedKeyWindowClosureRawJan02(raw:Finset (Link N.val))(zs:Finset J)
    (e:Link N.val)(he:e∈(actualEmittedKeyWindowClosureJan02 T cutC R sites r tree tc rsel w raw zs).raw):
    Frozen e=true:=by
  simp only [actualEmittedKeyWindowClosureJan02,actualOldCurrentReadPacketUnion432,Finset.union_empty] at he
  exact actualEmittedUsedWindowRawTrueFrozenJan02 T cutC R sites r tree tc rsel w _ e he

theorem actualEmittedKeyWindowClosureUsedJan02(hActive:∀i:J,Frozen (w.loc i).1=false)
    (raw:Finset (Link N.val))(zs:Finset J):
    let Q:=actualEmittedKeyWindowClosureJan02 T cutC R sites r tree tc rsel w raw zs
    actualOldUsedColorSaturated432 w (raw∪Q.raw) (zs∪Q.z)=
      actualOldUsedColorSaturated432 w raw zs:=by
  intro Q
  have hz:Q.z=∅:=actualEmittedKeyWindowClosureZJan02 T cutC R sites r tree tc rsel w raw zs
  rw [hz,Finset.union_empty]
  exact actualEmittedFrozenAppendUsedSameJan02 (step:=step) sites r tree w hActive raw Q.raw zs
    (actualEmittedKeyWindowClosureRawJan02 T cutC R sites r tree tc rsel w raw zs)

end
end Step17Source.Occupied.Marked
