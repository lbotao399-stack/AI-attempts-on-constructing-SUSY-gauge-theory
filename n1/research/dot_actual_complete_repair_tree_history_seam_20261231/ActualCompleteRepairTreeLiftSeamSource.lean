import XuGap.ActualStationaryCompleteTreeCylinder944
import XuGap.ActualStationaryCompleteRepairSigned944
import XuGap.ActualStationaryRawHaarGaugeChart944
import XuGap.ActualNativeCommonCoverTreeGaugeHaar948

/-! Actual original complete recorded tree/repair chart source.
Same old single-grid predictor and raw link roster; no new tag
law, no independent interacting probability, no division by a Pf.
A fixed coefficient record supplies its exact queried support,
including every negative test and frame/instruction dependency.
The complete repair observer is NOT the earlier RawStep that
omitted the whole tree. This is a source-only local seam equation. -/
noncomputable section
namespace XuGap.ActualCompleteRepairTreeLiftSeamSource
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link gaugeHaar)
open XuGap.ActualSU2HaarU01 (haar)
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteTreeCylinder944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualStationaryRawHaarGaugeChart944

variable {C Aux G X : Type*} [Fintype C] [DecidableEq C]
  [Fintype Aux] [DecidableEq Aux] [Fintype G] [Fintype X]

/-- The actual repair frames are right-translated jointly at the
held lifted record. The transformation may depend on the raw
output and colour/mark assignment (held here), not on a sampled
frame or a priority. All actual colours, marks, priorities remain
under their original laws. -/
theorem repair_aux_frame_chart (len : C → ℕ)
    (F F' : AuxObserver (Aux:=Aux) (G:=G) (X:=X) len)
    (h : Colours len → (Aux→G) → X→SU2)
    (hread : ∀ q m g t, F q m g t =
      F' q m (gaugeEquiv (fun _ : X=>1) (h q m) g) t) :
    repairAuxRead len F = repairAuxRead len F' := by
  unfold repairAuxRead
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro m _
  have hI :
      (∫ g : X→SU2, ∫ t : X→ℝ, F q m g t
        ∂(Measure.pi fun _ : X=>priorities)
        ∂(Measure.pi fun _ : X=>haar)) =
      (∫ g : X→SU2, ∫ t : X→ℝ, F' q m g t
        ∂(Measure.pi fun _ : X=>priorities)
        ∂(Measure.pi fun _ : X=>haar)) := by
    calc
      _ = ∫ g : X→SU2, ∫ t : X→ℝ,
          F' q m (gaugeEquiv (fun _ : X=>1) (h q m) g) t
          ∂(Measure.pi fun _ : X=>priorities)
          ∂(Measure.pi fun _ : X=>haar) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun g=> by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall (hread q m g))
      _ = _ := (gaugeEquiv_preserving (fun _ : X=>1) (h q m)).integral_comp'
        (fun g=>∫ t : X→ℝ,F' q m g t ∂(Measure.pi fun _ : X=>priorities))
  rw [hI]

variable {n m : ℕ} {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
  {I J : Type*} [Fintype I] [Fintype J] {S O : Type*} {y : ℝ}
variable {p : Site m→Prop} {r : Link m→Prop} {q : Site m→Prop}
  [DecidablePred p] [DecidablePred r] [DecidablePred q]

/-- One literal complete coefficient record before the raw Haar
integration, read from the actual whole-tag and repair sample.
The three retained query sets are the actual site/bond/tree
dependencies, and the repair observer still sees ALL of its
original (118.4) sample. It may use negative tests. -/
structure RepairTreeRecord
    (D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
      (K:=I⊕J) S O y) (x:S) (p:Site m→Prop) (r:Link m→Prop) (q:Site m→Prop)
    [DecidablePred p] [DecidablePred r] [DecidablePred q]
    (len:C→ℕ) where
  treeW : Site m→T→ℝ
  treeUnit : ∀ k, ∑ a,treeW k a=1
  treeLaw : ∀ i j k,D.t x (D.U x) i j k=∏ z,treeW z (k z)
  bLocal : ({z:Site m//p z}→A)→{e:Link m//r e}→B→ℝ
  bQuery : ∀ i (e:{e:Link m//r e}) a,D.b x (D.U x) i e a=
    bLocal (fun z=>i z) e a
  qLocal : ({z:Site m//p z}→A)→({e:Link m//r e}→B)→
    ({z:Site m//q z}→T)→I→SU2
  qQuery : ∀ R:OriginalWholeTag944 m A B (Site m→T),D.Q x R∘Sum.inl=
    qLocal (fun z=>R.1 z) (fun e=>R.2.1 e) (fun z=>R.2.2 z)
  F : O→AuxObserver (Aux:=Aux) (G:=G) (X:=X) len
  admitted : D.Adm (fun o=>repairAuxRead len (F o))
  localF : ({z:Site m//p z}→A)→({e:Link m//r e}→B)→
    ({z:Site m//q z}→T)→(I→SU2)→AuxObserver (Aux:=Aux) (G:=G) (X:=X) len
  readQuery : ∀ R V c a g t,F (D.out x R V) c a g t =
    localF (fun z=>R.1 z) (fun e=>R.2.1 e) (fun z=>R.2.2 z)
      (V∘Sum.inl) c a g t

variable {D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
    (K:=I⊕J) S O y} {x:S} {len:C→ℕ}

def RepairTreeRecord.read
    (R : RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D x p r q len) : ℂ :=
  completeRepairRead D len R.F x

/-- Removing only unqueried raw links and genuine unqueried tree
choices, with the entire repair observer intact. This is the
existing exact complete raw retained-tree marginal applied to
the literal (118.4) nested read. No marked coefficient refit. -/
theorem RepairTreeRecord.read_eq_local
    (R : RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D x p r q len) (hy:0≤y) :
    R.read = ∑ i:({z:Site m//p z}→A),∑ j:({e:Link m//r e}→B),
      ∑ k:({z:Site m//q z}→T),
      (∫ V:I→SU2,repairAuxRead len (R.localF i j k V)*
        (originalRawRosterDensity944 y (R.qLocal i j k) V:ℂ)
        ∂(Measure.pi fun _ :I=>gaugeHaar))*
      (∏ z:{z:Site m//p z},(D.s x (D.U x) z (i z):ℂ))*
      (∏ e:{e:Link m//r e},(R.bLocal i e (j e):ℂ))*
      (∏ z:{z:Site m//q z},(R.treeW z (k z):ℂ)) := by
  unfold RepairTreeRecord.read completeRepairRead
  exact complete_raw_retained_tree_cylinder D hy x p r q R.treeW R.treeUnit
    R.treeLaw R.bLocal R.bQuery R.qLocal R.qQuery
    (fun o=>repairAuxRead len (R.F o)) R.admitted
    (fun i j k V=>repairAuxRead len (R.localF i j k V))
    (fun tag V=>by
      congr 1
      funext c a g t
      exact R.readQuery tag V c a g t)

variable {S' O' : Type*} {J' : Type*} [Fintype J']
variable {D' : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
    (K:=I⊕J') S' O' y} {x':S'}

/-- Exact equality of the TWO original complete signed coefficient
reads on the same lifted local record. The actual query proof
must give common eligible weights, sampled-link predictor chart,
and complete repair/slot observer covariance. No assertion that
unqueried external AP and P links match, nor that their whole
histories have the same distribution. -/
theorem complete_repair_nonwinding_record
    (R : RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D x p r q len)
    (R' : RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D' x' p r q len)
    (hy:0≤y)
    (hs:∀ z:{z:Site m//p z},∀ a,D.s x (D.U x) z a=D'.s x' (D'.U x') z a)
    (hb:∀ i e a,R.bLocal i e a=R'.bLocal i e a)
    (ht:∀ z:{z:Site m//q z},∀ a,R.treeW z a=R'.treeW z a)
    (g h:({z:Site m//p z}→A)→({e:Link m//r e}→B)→
      ({z:Site m//q z}→T)→I→SU2)
    (hq:∀ i j k,R'.qLocal i j k=gaugeEquiv (g i j k) (h i j k) (R.qLocal i j k))
    (frames:({z:Site m//p z}→A)→({e:Link m//r e}→B)→
      ({z:Site m//q z}→T)→(I→SU2)→Colours len→(Aux→G)→X→SU2)
    (hread:∀ i j k V c a u t,R.localF i j k V c a u t=
      R'.localF i j k (gaugeEquiv (g i j k) (h i j k) V) c a
        (gaugeEquiv (fun _ : X=>1) (frames i j k V c a) u) t) :
    R.read=R'.read := by
  rw [R.read_eq_local hy,R'.read_eq_local hy]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  have hI :
      (∫ V:I→SU2,repairAuxRead len (R.localF i j k V)*
        (originalRawRosterDensity944 y (R.qLocal i j k) V:ℂ)
        ∂(Measure.pi fun _ :I=>gaugeHaar)) =
      (∫ V:I→SU2,repairAuxRead len (R'.localF i j k V)*
        (originalRawRosterDensity944 y (R'.qLocal i j k) V:ℂ)
        ∂(Measure.pi fun _ :I=>gaugeHaar)) := by
    rw [hq i j k]
    exact rawGaugeRead y (g i j k) (h i j k) (R.qLocal i j k)
      (fun V=>repairAuxRead len (R.localF i j k V))
      (fun V=>repairAuxRead len (R'.localF i j k V))
      (fun V=>repair_aux_frame_chart len _ _ (frames i j k V) (hread i j k V))
  rw [hI]
  simp_rw [hs,hb,ht]


/-- Exact conversion to the existing physical complete-tree
chart data. Only the actual complete repair integral becomes the
observable; all tree/bond/site/predictor data are unchanged. -/
def RepairTreeRecord.toCompleteTreeData
    (R : RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D x p r q len) :
    XuGap.ActualNativeCompleteTreeGaugeData948.CompleteTreeData
      (n:=n) (A:=A) (B:=B) (T:=T) (I:=I) (J:=J) (S:=S) (O:=O)
      (β:=y) p r q where
  D:=D
  state:=x
  w:=R.treeW
  hw:=R.treeUnit
  hTree:=R.treeLaw
  bLocal:=R.bLocal
  hB:=R.bQuery
  qLocal:=R.qLocal
  hQ:=R.qQuery
  F:=fun o=>repairAuxRead len (R.F o)
  hF:=R.admitted
  f:=fun i j k V=>repairAuxRead len (R.localF i j k V)
  hRead:=fun tag V=>by
    congr 1
    funext c a g t
    exact R.readQuery tag V c a g t

theorem RepairTreeRecord.toCompleteTreeData_read
    (R : RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D x p r q len) :
    R.toCompleteTreeData.fullRead=R.read:=rfl


section ActualLift
open XuGap.MagneticGrid
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeCommonCoverQueryEquiv948
open XuGap.ActualNativeCommonCoverSiteEquiv948
open XuGap.ActualNativeCompleteTreeGaugeData948
open XuGap.ActualNativeCommonCoverTreeGaugeHaar948

variable {n' m' : ℕ} [NeZero m] [NeZero m']
variable {Y STag BQ TTag : Type}
variable [Fintype STag] [Fintype BQ] [Fintype TTag]

/-- The literal common lifted support chooses all site, bond and
tree query identifications. The same actual complete (118.4)
repair frame reindex is applied on this chart, after raw V is
held. This uses the compiled common-cover complete-tree theorem;
there is no equality assumed between untouched whole fields. -/
theorem complete_repair_actual_common_cover_read
    (r0 : FlatSite m) (q0 : FlatSite m') (pos : Y→Index) (R0 : ℤ)
    (hp : ∀ x i, |pos x i|≤R0) (hr:2*R0<(m:ℤ)) (hq0:2*R0<(m':ℤ))
    (sv:STag→Y) (tv:TTag→Y) (u v:BQ→Y) (s:BQ→Step)
    (hstep:∀ t,pos (v t)=pos (u t)+stepVector (s t)) (hy:0≤y)
    (DA:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
      (K:=I⊕J) S O y)
    (DP:CompleteRawStep (n:=n') (m:=m') (A:=A) (B:=B) (T:=Site m'→T)
      (K:=I⊕J') S' O' y)
    (xa:S) (xp:S')
    (RA:RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) DA xa
      (fun z:Site m=>z∈actualSiteKeySet r0 pos sv)
      (fun e:Link m=>e∈actualQuerySet r0 pos u s)
      (fun z:Site m=>z∈actualSiteKeySet r0 pos tv) len)
    (RP:RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) DP xp
      (fun z:Site m'=>z∈actualSiteKeySet q0 pos sv)
      (fun e:Link m'=>e∈actualQuerySet q0 pos u s)
      (fun z:Site m'=>z∈actualSiteKeySet q0 pos tv) len)
    (hs:∀ k a,RA.toCompleteTreeData.siteWeight k a=RP.toCompleteTreeData.siteWeight
      (actualCommonSiteEquiv r0 q0 pos R0 hp hr hq0 sv k) a)
    (hb:∀ i e j,RA.toCompleteTreeData.bondWeight i e j=
      RP.toCompleteTreeData.bondWeight
      (fun k=>i ((actualCommonSiteEquiv r0 q0 pos R0 hp hr hq0 sv).symm k))
      (actualCommonQueryEquiv r0 q0 pos R0 hp hr hq0 u v s hstep e) j)
    (ht:∀ k a,RA.toCompleteTreeData.treeWeight k a=
      RP.toCompleteTreeData.treeWeight
      (actualCommonSiteEquiv r0 q0 pos R0 hp hr hq0 tv k) a)
    (g h:({z:Site m // z∈actualSiteKeySet r0 pos sv}→A)→
      ({e:Link m // e∈actualQuerySet r0 pos u s}→B)→
      ({z:Site m // z∈actualSiteKeySet r0 pos tv}→T)→I→SU2)
    (hQ:∀ i j k,RP.qLocal
      (fun z=>i ((actualCommonSiteEquiv r0 q0 pos R0 hp hr hq0 sv).symm z))
      (fun e=>j ((actualCommonQueryEquiv r0 q0 pos R0 hp hr hq0 u v s hstep).symm e))
      (fun z=>k ((actualCommonSiteEquiv r0 q0 pos R0 hp hr hq0 tv).symm z))=
      gaugeEquiv (g i j k) (h i j k) (RA.qLocal i j k))
    (frames:({z:Site m // z∈actualSiteKeySet r0 pos sv}→A)→
      ({e:Link m // e∈actualQuerySet r0 pos u s}→B)→
      ({z:Site m // z∈actualSiteKeySet r0 pos tv}→T)→
      (I→SU2)→Colours len→(Aux→G)→X→SU2)
    (hf:∀ i j k w c a f t,RA.localF i j k w c a f t=RP.localF
      (fun z=>i ((actualCommonSiteEquiv r0 q0 pos R0 hp hr hq0 sv).symm z))
      (fun e=>j ((actualCommonQueryEquiv r0 q0 pos R0 hp hr hq0 u v s hstep).symm e))
      (fun z=>k ((actualCommonSiteEquiv r0 q0 pos R0 hp hr hq0 tv).symm z))
      (gaugeEquiv (g i j k) (h i j k) w) c a
      (gaugeEquiv (fun _ : X=>1) (frames i j k w c a) f) t):
    RA.read=RP.read := by
  rw [←RA.toCompleteTreeData_read,←RP.toCompleteTreeData_read]
  exact actual_common_cover_complete_tree_haar_read r0 q0 pos R0 hp hr hq0
    sv tv u v s hstep hy RA.toCompleteTreeData RP.toCompleteTreeData hs hb ht g h hQ
    (fun i j k w=>repair_aux_frame_chart len _ _ (frames i j k w) (hf i j k w))
end ActualLift

end XuGap.ActualCompleteRepairTreeLiftSeamSource
end
#print axioms XuGap.ActualCompleteRepairTreeLiftSeamSource.repair_aux_frame_chart
#print axioms XuGap.ActualCompleteRepairTreeLiftSeamSource.complete_repair_nonwinding_record
