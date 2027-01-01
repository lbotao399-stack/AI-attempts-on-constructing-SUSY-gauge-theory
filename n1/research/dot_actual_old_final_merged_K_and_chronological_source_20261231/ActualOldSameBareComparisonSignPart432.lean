import ActualOldResolvedWickCommonChart432
import ActualOccupiedComparisonGeneratorCore432

/-! Literal SAME numerical bare P0/P1 sign part from
actualBareInitialCutColorProjectionBank. This is the actual
translated Paper-cut H/T/D grouped extension (511/512 and
original cap), not the different raw old Ddot grouped cutoff.
The I/2 identity path is removed exactly in (P−I/2)J, before
any comparison occurrence is created. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix YM.CF
open scoped Matrix BigOperators
noncomputable section
variable {N:ℕ+}{Read:Type}

def actualOldSameBareSignPartBank432(cut:Paper.Lattice N)(V:Paper.GaugeField N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let k:=actualBareSignBlockLength
  let H:=actualBarePhysicalBlockBank (actualBareCutH cut V) 1 readMap stride a
  let T:=actualBarePhysicalBlockBank (actualBareCutSlack cut V) 2 readMap stride a
  let D:=actualBarePhysicalBlockBank (actualBareCutCappedPower cut V k) (2*k) readMap stride a
  let powers:=fun j:ℕ=>ActualCountableColorPath.series
    (fun r=>(SignScalar.c (j*k+r):ℂ))
    (fun r=>if r<k then ActualCountableColorPath.mul
       (ActualCountableColorPath.pow D j) (ActualCountableColorPath.pow T r)
       else ActualCountableColorPath.zero)
  (ActualCountableColorPath.scale (1/16:ℂ)
    (ActualCountableColorPath.mul H (ActualCountableColorPath.series (fun _=>1) powers))).scale (1/2:ℂ)

/-- Every nonidentity projection label is the corresponding
literal sign-part label, with identical grouped coefficient,
lift, weight and complete callback reads. This is an equality
of source fields, not an assertion about finite truncation
being the complete physical projector. -/
def actualOldSameBareProjectionSignPath432(cut:Paper.Lattice N)(V:Paper.GaugeField N)
    (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(i j:SpinSite N):
    (actualOldSameBareSignPartBank432 cut V r stride a).Path i j→
      (actualBareInitialCutColorProjectionBank cut V r stride a).Path i j:=
  Sum.inr

theorem actualOldSameBareProjectionSignCoeff432(cut:Paper.Lattice N)(V:Paper.GaugeField N)
    (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(i j:SpinSite N)
    (p:(actualOldSameBareSignPartBank432 cut V r stride a).Path i j):
    (actualOldSameBareSignPartBank432 cut V r stride a).coeff i j p=
      (actualBareInitialCutColorProjectionBank cut V r stride a).coeff i j
        (actualOldSameBareProjectionSignPath432 cut V r stride a i j p):=rfl

theorem actualOldSameBareProjectionSignReads432(cut:Paper.Lattice N)(V:Paper.GaugeField N)
    (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(i j:SpinSite N)
    (p:(actualOldSameBareSignPartBank432 cut V r stride a).Path i j):
    (actualOldSameBareSignPartBank432 cut V r stride a).reads i j p=
      (actualBareInitialCutColorProjectionBank cut V r stride a).reads i j
        (actualOldSameBareProjectionSignPath432 cut V r stride a i j p):=rfl

theorem actualOldSameBareProjectionSignWeight432(cut:Paper.Lattice N)(V:Paper.GaugeField N)
    (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(i j:SpinSite N)
    (p:(actualOldSameBareSignPartBank432 cut V r stride a).Path i j):
    (actualOldSameBareSignPartBank432 cut V r stride a).weight i j p=
      (actualBareInitialCutColorProjectionBank cut V r stride a).weight i j
        (actualOldSameBareProjectionSignPath432 cut V r stride a i j p):=rfl

end
end Step17Source.Occupied.Marked
