import B7ActualOldAffineCurrentWindowPhysicalRead432
import B7ActualOldRHSXiPhysicalReadAttachment432
import B7ActualOrdinaryCorrectedHeldWickFixedKind432
import ActualOldEmittedPriorRoleBank432

/-! Source candidate for the actual previous physical emitted coefficient.
Retain only its actual output-held numerical coarse link arguments as
next raw links, and its true projected output site support separately.
Previous eliminated fine/raw/noise/column tokens are not new raw input
variables. Receives the actual previous completed branch packet and
full read closures before component integration/normalization. Imports
are the literal historical source modules, not replayed here. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.Sprint19
open scoped BigOperators

section RawHeld
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- The center-copy dependence of the literal previous raw chart.
A nonfrozen crossing has one physical held coarse parent link;
a frozen coordinate reads its supplied raw UF, not Ubar. -/
def actualEmittedReplicaHeldJan02 (L : ℕ)(frozen : Link n→Bool)
    (R : Finset (Link n)) : Finset (Link m) :=
  ((R.filter fun e=>!frozen e).filter fun e=>crosses L e.1 e.2).image
    (fun e=>(physicalParent L e.1,e.2))

theorem actualEmittedReplicaHeldMemJan02 (L : ℕ)(frozen : Link n→Bool)
    (R : Finset (Link n))(e : Link n)(he:e∈R)
    (hf:frozen e=false)(hc:crosses L e.1 e.2) :
    (physicalParent L e.1,e.2)∈actualEmittedReplicaHeldJan02 (m:=m) L frozen R := by
  classical
  refine Finset.mem_image.mpr ⟨e,?_,rfl⟩
  simp [he,hf,hc,actualEmittedReplicaHeldJan02]

theorem actualEmittedReplicaLocalJan02 (L : ℕ)(frozen : Link n→Bool)
    (R : Finset (Link n))(V V' : Config m)
    (h:∀b∈actualEmittedReplicaHeldJan02 L frozen R,V b=V' b)
    (e:Link n)(he:e∈R)(hf:frozen e=false) :
    centeredReplica L V e=centeredReplica L V' e := by
  unfold centeredReplica
  by_cases hc:crosses L e.1 e.2
  · rw [if_pos hc,if_pos hc]
    exact h _ (actualEmittedReplicaHeldMemJan02 L frozen R e he hf hc)
  · simp [hc]

/-- Literal prior held reconstruction at fixed original selected mask.
The own-window mean agreement is supplied by the actual retained
selected-row/window read closure, not arbitrary gauge samples. -/
theorem actualEmittedRawHeldLocalJan02 {I R : Type*}
    [Fintype I][DecidableEq I][Fintype R]
    (w:Windows I (Link n×Fin 3))(A A':Rows (Link n×Fin 3) R)(g:ℝ)
    (L:ℕ)(V V':Config m)(UF UF':Config n)(frozen:Link n→Bool)(z:I→ℝ)
    (S:Finset (Link n))
    (hm:∀i:I,(w.loc i).1∈S→w.mean A i=w.mean A' i)
    (hUF:∀e∈S,frozen e=true→UF e=UF' e)
    (hV:∀b∈actualEmittedReplicaHeldJan02 L frozen S,V b=V' b)
    (e:Link n)(he:e∈S):
    actualHeldNativeField w A g (centeredReplica L V) UF frozen z e =
      actualHeldNativeField w A' g (centeredReplica L V') UF' frozen z e := by
  unfold actualHeldNativeField
  by_cases hf:frozen e=true
  · simp [hf,hUF e he hf]
  · have hf':frozen e=false:=by simpa [Bool.not_eq_true_eq_eq_false] using hf
    rw [if_neg hf,if_neg hf,actualEmittedReplicaLocalJan02 L frozen S V V' hV e he hf']
    congr 1
    apply congrArg actualFrameExpGroup
    funext c
    unfold actualHeldCoordinate
    split
    · rename_i hi
      have hloc : (w.loc (Classical.choose hi)).1=e :=
        congrArg Prod.fst (Classical.choose_spec hi)
      rw [hm (Classical.choose hi) (hloc.symm ▸ he)]
    · rfl
end RawHeld

section PreviousStage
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

/-- Every actual Used mean/precision column gets its genuine full
selected row/own-window packet, with no new explicit z by this map. -/
def actualEmittedUsedWindowPacketJan02 (U:Finset J):
    ActualOldCurrentReadPacket432 N.val M.val J :=
  U.toList.foldl (fun acc i=>actualOldCurrentReadPacketUnion432 acc
    (actualOldAffineColumnFullCurrent432 T cutC R sites r tree tc rsel w (w.loc i))) {}

theorem actualEmittedUsedWindowPacketNoZJan02 (U:Finset J):
    (actualEmittedUsedWindowPacketJan02 T cutC R sites r tree tc rsel w U).z=∅ := by
  classical
  unfold actualEmittedUsedWindowPacketJan02
  generalize U.toList=ls
  have h (P:ActualOldCurrentReadPacket432 N.val M.val J)
      (hP:P.z=∅) (l:List J):
      (l.foldl (fun acc i=>actualOldCurrentReadPacketUnion432 acc
        (actualOldAffineColumnFullCurrent432 T cutC R sites r tree tc rsel w (w.loc i))) P).z=∅ := by
    induction l generalizing P with
    | nil => exact hP
    | cons i l ih =>
      simp only [List.foldl_cons]
      apply ih
      simp [actualOldCurrentReadPacketUnion432,hP,actualOldAffineColumnFullCurrent_noZ432]
  exact h {} rfl ls

/-- The exact previous output-held link register, with the original
complete raw and coarse role closures and actual local Used windows.
Feed every endpoint into the previous pregraph physical support;
this is NOT a post hoc new guard on the next fitted bank. -/
def actualEmittedRetainedHeldJan02
    (P:ActualOldCurrentReadPacket432 N.val M.val J)
    (fullRaw:Finset (Link N.val))(fullCoarse:Finset (Link M.val))
    (U:Finset J):Finset (Link M.val) :=
  let Q:=actualEmittedUsedWindowPacketJan02 T cutC R sites r tree tc rsel w U
  fullCoarse∪P.held∪Q.held∪
    actualEmittedReplicaHeldJan02 step.L (actualFrozenLink sites step.L r tree)
      (fullRaw∪P.raw∪Q.raw)

end PreviousStage

section NextRead
variable {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]

/-- Same earlier physical token datatype, now explicitly retained
output numerical links and full projected output sites. No old
eliminated fine argument is promoted to the new field. toList is
just the structural read support list, not the order of the
original numerical exterior word. The actual original Q keys,
ordered paths, guards, lifts and incidence remain in their records. -/
def actualEmittedRetainedReadListJan02 (H:Finset (Link m))(X:Finset (Site m)):
    List (ActualOldPhysicalRead432 n m) :=
  (H.toList.map ActualOldPhysicalRead432.coarse)++
  (X.toList.map ActualOldPhysicalRead432.coarseSite)

def actualEmittedPriorDecodeJan02 :
    ActualOldPhysicalRead432 n m→List (ActualOldPhysicalRead432 m k)
  | .coarse e=>[.raw e]
  | .coarseSite x=>[.fineSite x]
  | _=>[]

theorem actualEmittedPriorRawProjectionJan02 (H:Finset (Link m))(X:Finset (Site m)):
    ActualOldPhysicalRead432.rawSet
      ((actualEmittedRetainedReadListJan02 (n:=n) H X).flatMap
        (actualEmittedPriorDecodeJan02 (k:=k)))=H := by
  classical
  unfold actualEmittedRetainedReadListJan02 ActualOldPhysicalRead432.rawSet
  simp [List.flatMap_append,List.flatMap_map,Function.comp_def,
    actualEmittedPriorDecodeJan02,ActualOldPhysicalRead432.rawRead]

theorem actualEmittedPriorSupportProjectionJan02 (H:Finset (Link m))(X:Finset (Site m)):
    ActualOldPhysicalRead432.fineSiteSet
      ((actualEmittedRetainedReadListJan02 (n:=n) H X).flatMap
        (actualEmittedPriorDecodeJan02 (k:=k)))=X := by
  classical
  unfold actualEmittedRetainedReadListJan02 ActualOldPhysicalRead432.fineSiteSet
  simp [List.flatMap_append,List.flatMap_map,Function.comp_def,
    actualEmittedPriorDecodeJan02,ActualOldPhysicalRead432.fineSiteRead]

end NextRead
end Step17Source.Occupied.Marked
