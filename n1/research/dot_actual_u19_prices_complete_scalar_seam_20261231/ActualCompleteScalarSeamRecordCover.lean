import ActualCompleteRepairTreeLiftSeamSource
import ActualCompleteRawRosterReindex
import XuGap.ActualNativeConnectedCoverChart948
import TwistedVacuum.Cover

/-! Actual emitted scalar record seam witness, at a held old level.
Each scalar summand is a literal complete repaired tree read from
ONE original full raw history on each sector, using the canonical
actual query/complement split. The true cover lifts its entire
record. Its matching proof is local complete-observer covariance,
not a postulated inequality on the scalar. The original absolute
weighted signed-grouped source list is still required. -/
noncomputable section
namespace XuGap.ActualCompleteScalarSeamRecordCover
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualCompleteRawRosterReindex
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualStationaryRawHaarGaugeChart944
open TwistedVacuum

variable {C Aux G X : Type*} [Fintype C] [DecidableEq C]
  [Fintype Aux] [DecidableEq Aux] [Fintype G] [Fintype X]
variable {n m : ℕ} {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
variable {I J J' : Type*} [Fintype I] [Fintype J] [Fintype J']
variable {S O S' O' : Type*} {y : ℝ}
variable {p : Site m→Prop} {r : Link m→Prop} {q : Site m→Prop}
  [DecidablePred p] [DecidablePred r] [DecidablePred q]
variable {D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
    (K:=I⊕J) S O y} {x:S} {len:C→ℕ}
variable {D' : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
    (K:=I⊕J') S' O' y} {x':S'}

/-- Actual entire record match after a common lift. Its fields
are the literal site/bond/tree weights and complete raw/repair
observer covariance, not equality of the final scalar read. -/
structure RepairTreeMatch
    (R : RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D x p r q len)
    (R' : RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D' x' p r q len) where
  hs : ∀ z:{z:Site m//p z},∀ a,D.s x (D.U x) z a=D'.s x' (D'.U x') z a
  hb : ∀ i e a,R.bLocal i e a=R'.bLocal i e a
  ht : ∀ z:{z:Site m//q z},∀ a,R.treeW z a=R'.treeW z a
  g : ({z:Site m//p z}→A)→({e:Link m//r e}→B)→
      ({z:Site m//q z}→T)→I→SU2
  h : ({z:Site m//p z}→A)→({e:Link m//r e}→B)→
      ({z:Site m//q z}→T)→I→SU2
  hq : ∀ i j k,R'.qLocal i j k=gaugeEquiv (g i j k) (h i j k) (R.qLocal i j k)
  frames : ({z:Site m//p z}→A)→({e:Link m//r e}→B)→
      ({z:Site m//q z}→T)→(I→SU2)→Colours len→(Aux→G)→X→SU2
  hread : ∀ i j k V c a u t,R.localF i j k V c a u t=
      R'.localF i j k (gaugeEquiv (g i j k) (h i j k) V) c a
        (gaugeEquiv (fun _ : X=>1) (frames i j k V c a) u) t

theorem RepairTreeMatch.read_eq
    {R : RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D x p r q len}
    {R' : RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D' x' p r q len}
    (M:RepairTreeMatch R R') (hy:0≤y): R.read=R'.read:=
  complete_repair_nonwinding_record R R' hy M.hs M.hb M.ht
    M.g M.h M.hq M.frames M.hread


/-! The scalar terms are the actual signed grouped records of
the same original level, with explicit physical query predicates.
The complete source must supply these records and their true
supported absolute bounds; no artificial independently fitted D_j. -/
section CompleteFamily
variable {K Z : Type*} [Fintype K]
variable (DA : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
    (K:=K) S O y)
variable (DP : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
    (K:=K) S' O' y)
variable (xa:S) (xp:S') (len:C→ℕ)
variable (pick:Z→K→Prop) [∀ j,DecidablePred (pick j)]
variable (ps:Z→Site m→Prop) (pb:Z→Link m→Prop) (pt:Z→Site m→Prop)
  [∀ j,DecidablePred (ps j)] [∀ j,DecidablePred (pb j)] [∀ j,DecidablePred (pt j)]

abbrev ScalarRecordA (j:Z) :=
  RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X)
    (reindex DA (queryComplementEquiv (pick j))) xa (ps j) (pb j) (pt j) len

abbrev ScalarRecordP (j:Z) :=
  RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X)
    (reindex DP (queryComplementEquiv (pick j))) xp (ps j) (pb j) (pt j) len

open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairComponentRoutes948
open XuGap.ActualNativeRepairOwnerPathWinding948
open XuGap.ActualNativeRepairCoverChart948
open XuGap.ActualNativeConnectedCoverChart948

/-- A literal native Cover witness for the actual total emitted
scalar read, once the complete prepared signed grouped source
provides its actual record list. The lift is constructed from
the actual connected ball cover. Small cover gives the exact
local complete-observer chart match, then the two raw/repair
integrals agree. No final scalar seam bound in the hypotheses.
All omitted record dependencies would violate hchart. -/
theorem actual_scalar_record_cover
    (RA : ∀ j:Z, ScalarRecordA (Aux:=Aux) (G:=G) (X:=X) DA xa len pick ps pb pt j)
    (RP : ∀ j:Z, ScalarRecordP (Aux:=Aux) (G:=G) (X:=X) DP xp len pick ps pb pt j)
    (hy:0≤y) (sc:Scale) (s:ℕ) (b R0:ℕ)
    (balls:Z→Finset (XuGap.ActualNativeTorusWeight.Site m))
    (root:Z→XuGap.ActualNativeTorusWeight.Site m)
    (hroot:∀ j,root j∈balls j)
    (hconn:∀ j,∀ x∈balls j,∀ z∈balls j,
      Relation.ReflTransGen (markJoin b (balls j)) x z)
    (hR:R0<m) (hmargin:2*R0<m)
    (hthreshold:sc.c*sc.b^s≤(R0:ℝ)/(2*b+1))
    (hchart:∀ j,
      CoverChart b R0 (balls j)
        ⟨root j,actual_padding_self b (balls j) (root j) (hroot j)⟩ →
      RepairTreeMatch (RA j) (RP j))
    (a c:ℂ) (Budget:ℝ)
    (ha:HasSum (fun j=> (RA j).read) a)
    (hp:HasSum (fun j=> (RP j).read) c)
    (hbound:HasSum (fun j=>Real.exp ((balls j).card:ℝ)*
        ‖(RA j).read-(RP j).read‖) Budget)
    (hB:Budget.re≤sc.B): Cover sc s a c := by
  refine ⟨Z,fun j=>(RA j).read,fun j=>(RP j).read,
    fun j=>((balls j).card:ℝ),Budget.re,ha,hp,?_,hbound,hB⟩
  intro j hj
  have hd:0<(2*b+1:ℝ):=by positivity
  have hcardReal : ((balls j).card:ℝ)*(2*b+1:ℝ)≤R0:=
    (le_div_iff₀ hd).mp (hj.le.trans hthreshold)
  have hcard:(balls j).card*(2*b+1)≤R0:=by exact_mod_cast hcardReal
  obtain ⟨chart⟩:=actual_connected_cover_chart b R0 (balls j)
    (hconn j) hcard hR (root j) (hroot j)
  exact (hchart j chart).read_eq hy

end CompleteFamily
end XuGap.ActualCompleteScalarSeamRecordCover
end
#print axioms XuGap.ActualCompleteScalarSeamRecordCover.actual_scalar_record_cover
