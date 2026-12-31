import ActualOccupiedCenteredCellCoordinateChart432
import ActualOccupiedFirstBareColourBank432

/-! True first bare sign in centered cell coordinates: keep AP cut
translated with the raw field. The grouped Wilson source must NOT use
the old hard-coded N/2 cut after this signed coordinate translation.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix YM.CF
open scoped Matrix BigOperators
variable {N:ℕ+}{Read:Type}

def actualBareCutH (cut:Paper.Lattice N)(V:Paper.GaugeField N):Paper.FieldOp N:=
  Paper.hermitianWilson cut V

def actualBareCutSlack (cut:Paper.Lattice N)(V:Paper.GaugeField N):Paper.FieldOp N:=
  1-(1/256:ℝ) • (actualBareCutH cut V)^2

def actualBareCutCappedPower (cut:Paper.Lattice N)(V:Paper.GaugeField N)(k:ℕ):Paper.FieldOp N:=
  actualCappedMatrixBlocks k ((actualBareCutSlack cut V)^k)

def actualBareCutGroupedSign (cut:Paper.Lattice N)(V:Paper.GaugeField N):Paper.FieldOp N:=
  ((1/16:ℝ) • actualBareCutH cut V) *
    (∑'j:ℕ,∑r:Fin actualBareSignBlockLength,
      SignScalar.c (j*actualBareSignBlockLength+r.val) •
        ((actualBareCutCappedPower cut V actualBareSignBlockLength)^j*
          (actualBareCutSlack cut V)^r.val))

theorem actualBareCutGroupedSign_author (V:Paper.GaugeField N):
    actualBareCutGroupedSign (actualBareMIDCut N) V=actualBareMIDGroupedSignSource V:=rfl

def actualBareInitialCutColorProjectionBank (cut:Paper.Lattice N)(Vf:Paper.GaugeField N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let k:=actualBareSignBlockLength
  let H:=actualBarePhysicalBlockBank (actualBareCutH cut Vf) 1 readMap stride a
  let T:=actualBarePhysicalBlockBank (actualBareCutSlack cut Vf) 2 readMap stride a
  let D:=actualBarePhysicalBlockBank (actualBareCutCappedPower cut Vf k) (2*k) readMap stride a
  let powers:=fun j:ℕ=>ActualCountableColorPath.series
    (fun r=>(SignScalar.c (j*k+r):ℂ))
    (fun r=>if r<k then ActualCountableColorPath.mul
       (ActualCountableColorPath.pow D j) (ActualCountableColorPath.pow T r)
       else ActualCountableColorPath.zero)
  ActualCountableColorPath.scale (1/2:ℂ)
    (ActualCountableColorPath.add ActualCountableColorPath.one
      (ActualCountableColorPath.scale (1/16:ℂ)
        (ActualCountableColorPath.mul H (ActualCountableColorPath.series (fun _=>1) powers))))

/-- Exact cut-parameterized Wilson H agrees under physical
translation to the standard cell coordinates. Same AP cut shifted
with the links; no false equality holding cut numerically fixed. -/
theorem actualBareCutHopTranslated (cut shift:Paper.Lattice N)
    (V:Paper.GaugeField N)(μ:Fin 4)(p q:Paper.Component N):
    Paper.hopping (cut-shift) (fun e=>V (e.1+shift,e.2)) μ p q=
      Paper.hopping cut V μ (p.1+shift,p.2.1,p.2.2) (q.1+shift,q.2.1,q.2.2):=by
  unfold Paper.hopping
  simp only [Matrix.of_apply]
  have he:(p.1+Paper.unitStep μ=q.1)↔
      (p.1+shift+Paper.unitStep μ=q.1+shift):=by
    rw [add_right_comm]
    exact (add_right_cancel_iff).symm
  have hs:(p.1 μ=(cut-shift) μ)↔(p.1+shift) μ=cut μ:=by
    simp only [Pi.sub_apply,Pi.add_apply]
    exact eq_sub_iff_add_eq
  rw [he,hs]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareCutGroupedSign_author
#print axioms Step17Source.Occupied.Marked.actualBareCutHopTranslated
