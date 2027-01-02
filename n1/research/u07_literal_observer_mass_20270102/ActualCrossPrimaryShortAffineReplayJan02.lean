import ActualCorrectedShortAffineGermJan02
import ActualCorrectedShortAffineTouchingRowsJan02
import ActualEmittedCrossHeldRawJan02

/-! Actual fixed-z analytic short affine source across held
outer fields. Change f only on true local touching rows; all
potential incident rows and selected geometry are paid by
the original one-window source. No new Gaussian, no varying z.
Source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{I J:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualFirstSignedChannel432
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
local notation "RR"=>ActualOldAllChannelInputRow432 N M
local notation "Col"=>Link N.val×Fin 3
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (A':ActualOrdinaryHeldPhysicalCoordinates N J RR)
variable (Dcopy Dcopy':H→ActualSixPhysicalRows851.Rows F B C K)
variable (sel sel':H→InputRow F B→Bool)(R R':Finset RR)
local notation "Ran"=>actualCorrectedShortAffineRowsJan02 A Dcopy sel R
local notation "Ran'"=>actualCorrectedShortAffineRowsJan02 A' Dcopy' sel' R'
variable (z:A.used→ℝ)(z':A'.used→ℝ)

/-- Actual copied pull correction for one true local row,
same selected mask and identical clipped/unmasked values on
its complete source. Unselected row is not differentiated.
Agreement of entire off-roster f is unnecessary. -/
theorem actualCrossShortAffineFJan02(a:RR)
    (hR:(a∈R∧sel a.1 a.2=true)↔(a∈R'∧sel' a.1 a.2=true))
    (hf:A.rows.f a=A'.rows.f a)
    (hp:a∈R∧sel a.1 a.2=true→pull (Dcopy a.1) a.2=pull (Dcopy' a.1) a.2)
    (han:a∈R∧sel a.1 a.2=true→
      actualOldAnalyticPull432 (Dcopy a.1) a.2=actualOldAnalyticPull432 (Dcopy' a.1) a.2):
    Ran.f a=Ran'.f a:=by
  unfold actualCorrectedShortAffineRowsJan02
  by_cases hr:a∈R∧sel a.1 a.2=true
  · simp only [if_pos hr,if_pos (hR.mp hr),hf,hp hr,han hr]
  · simp [hr,fun h'=>hr (hR.mpr h'),hf]

/-- The actual local row-current physical support is an
original complete finite potential Q. Outside Q actual
selected L is zero in both completions. The direct selected
row offset and all queried analytic relative coordinates
compare by their own-window sources. -/
theorem actualCrossShortAffineCurrentJan02(h:H)(p:InputRow F B)(Q:Finset Col)
    (hf:Ran.f (h,p)=Ran'.f (h,p))
    (hL:∀q∈Q,Ran.L (h,p) q=Ran'.L (h,p) q)
    (hzero:∀q∉Q,Ran.L (h,p) q=0∧Ran'.L (h,p) q=0)
    (ha:∀q∈Q,actualCorrectedShortAffineCoordinateJan02 A Dcopy sel R z q=
      actualCorrectedShortAffineCoordinateJan02 A' Dcopy' sel' R' z' q):
    actualCorrectedShortAffineCurrentJan02 A Dcopy sel R z h p=
      actualCorrectedShortAffineCurrentJan02 A' Dcopy' sel' R' z' h p:=by
  unfold actualCorrectedShortAffineCurrentJan02
  rw [hf]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q∈Q
  · rw [hL q hq,ha q hq]
  · simp [(hzero q hq).1,(hzero q hq).2]

/-- Actual mean row reads the same corrected fAN and L but
ZERO thermal coordinate. Compare these local means rather
than using endpoint current or scaled standardized noise. -/
theorem actualCrossShortAffineMeanJan02(h:H)(p:InputRow F B)(Q:Finset Col)
    (hf:Ran.f (h,p)=Ran'.f (h,p))
    (hL:∀q∈Q,Ran.L (h,p) q=Ran'.L (h,p) q)
    (hzero:∀q∉Q,Ran.L (h,p) q=0∧Ran'.L (h,p) q=0)
    (ha:∀q∈Q,actualHeldCoordinate A.w Ran 0 (fun _=>0) q=
      actualHeldCoordinate A'.w Ran' 0 (fun _=>0) q):
    actualCorrectedShortAffineMeanJan02 A Dcopy sel R h p=
      actualCorrectedShortAffineMeanJan02 A' Dcopy' sel' R' h p:=by
  unfold actualCorrectedShortAffineMeanJan02
  rw [hf]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q∈Q
  · rw [hL q hq,ha q hq]
  · simp [(hzero q hq).1,(hzero q hq).2]

/-- Physical fixed-z short profile with actual same two
literal fine/coarse argument lists and same root frame on
coarse endpoints. Never replace its actual fAN by A.rows.f
off the intact physical plateau. -/
theorem actualCrossShortAffineProfileJan02
    (V V':Config M.val)(g g':Site M.val→SU2)(χ:ℝ→ℝ)(rout:ℝ)
    (active active':Link N.val→Bool)(Cargs:List (Link M.val))(Fargs:List (Link N.val))
    (hcoarse:∀e∈Cargs,V e=V' e∧g e.1=g' e.1∧g (advance e.1 e.2)=g' (advance e.1 e.2))
    (hact:∀e∈Fargs,active e=active' e)
    (hFine:∀e∈Fargs,active e=true→∀c,
      actualCorrectedShortAffineCoordinateJan02 A Dcopy sel R z (e,c)=
        actualCorrectedShortAffineCoordinateJan02 A' Dcopy' sel' R' z' (e,c)):
    actualCorrectedShortAffineProfileJan02 A Dcopy sel R V g χ rout active Cargs Fargs z=
      actualCorrectedShortAffineProfileJan02 A' Dcopy' sel' R' V' g' χ rout active' Cargs Fargs z':=by
  unfold actualCorrectedShortAffineProfileJan02
  congr 1
  · apply congrArg List.prod
    apply List.map_congr_left
    intro e he
    have h:=hcoarse e he
    simp [actualCorrectedAxialRadiusJan02,h.1,h.2.1,h.2.2]
  · apply congrArg List.prod
    apply List.map_congr_left
    intro e he
    rw [←hact e he]
    split
    next ht=>
      unfold actualCorrectedShortAffineRadiusJan02
      simp only [hFine e he ht]
    next _=>rfl

end
end Step17Source.Occupied.Marked
